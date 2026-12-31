//! A named selector can enter a LET in an instantiated operator. Its local
//! names and parameter list belong to the original lexical scope. Resolve it
//! while the declarations of all imported modules are still available.
use super::super::{Lowering, ModuleLoader, map_expr_children_mut, text_of};
use super::{Step, apply, operand, steps};
use crate::action::{free_idents, subst_expr};
use crate::ast::*;
use std::collections::{HashMap, HashSet};
use tree_sitter::{Node, Parser, Tree};

pub(crate) fn tree(parser: &mut Parser, source: &str) -> Result<Tree, String> {
    let tree = parser.parse(source, None).ok_or_else(|| "tree-sitter parse failed".to_owned())?;
    if !tree.root_node().has_error() || !source.contains("!++") {
        return Ok(tree);
    }
    // The grammar accepts a symbolic selector with arguments but rejects
    // its operator-valued form. Use the same byte offsets to read the actual
    // spelling from source. Every placeholder must be a selector.
    let temp = source.replace("!++", "!pp");
    let Some(parsed) = parser.parse(&temp, None) else { return Ok(tree) };
    let root = parsed.root_node();
    if root.has_error() {
        return Ok(tree);
    }
    for (i, _) in source.match_indices("!++") {
        let Some(n) = root.descendant_for_byte_range(i + 1, i + 3) else { return Ok(tree) };
        if matches!(
            n.kind(),
            "comment" | "block_comment" | "string" | "string_literal" | "string_content"
        ) {
            continue;
        }
        if n.kind() != "identifier_ref"
            || n.byte_range() != (i + 1..i + 3)
            || !n.parent().is_some_and(|p| {
                matches!(p.kind(), "prefixed_op" | "bound_op" | "subexpr_component")
            })
        {
            return Ok(tree);
        }
    }
    Ok(parsed)
}

type Pos = (usize, usize);
fn pos(e: &Expr) -> Pos {
    (e.span.start, e.span.end)
}

#[derive(Default)]
pub(crate) struct Index {
    paths: HashMap<Pos, Vec<Step>>,
    labels: HashMap<Pos, (String, Vec<String>)>,
    operators: HashMap<Pos, String>,
    symbolic: bool,
}
pub(crate) fn index(source: &str, root: Node<'_>) -> Index {
    let mut src = Lowering { source, symbols: HashMap::new() };
    fn visit(n: Node<'_>, src: &Lowering<'_>, out: &mut Index) {
        let key = (n.start_byte(), n.end_byte());
        match n.kind() {
            "operator_definition" => {
                if let Some(name) = n.child_by_field_name("name") {
                    out.operators.insert(key, text_of(name, src).into());
                }
            }
            "label" => {
                if let Some(name) = n.child_by_field_name("name") {
                    let params = n
                        .children_by_field_name("parameter", &mut n.walk())
                        .filter(|c| c.is_named())
                        .map(|c| text_of(c, src).to_owned())
                        .collect();
                    out.labels.insert(key, (text_of(name, src).into(), params));
                }
            }
            "subexpression" | "prefixed_op" => {
                if let Some(path) = steps(n, src) {
                    out.symbolic |=
                        path.iter().any(|s| matches!(s, Step::Named(n, _) if n == "++"));
                    out.paths.insert(key, path);
                }
            }
            _ => {}
        }
        for child in n.named_children(&mut n.walk()) {
            visit(child, src, out);
        }
    }
    let mut out = Index::default();
    for n in root.named_children(&mut root.walk()).filter(|n| n.kind() == "module") {
        for c in n.named_children(&mut n.walk()) {
            src.declare(c);
        }
        visit(n, &src, &mut out);
    }
    out
}

pub(crate) fn expand(loader: &mut ModuleLoader, root: &str, cfg: &crate::cfg::TlcConfig) {
    if !loader.selections.get(root).is_some_and(|idx| idx.symbolic)
        || cfg
            .constants
            .iter()
            .any(|c| c.module.is_some() || !matches!(c.kind, crate::cfg::AssignKind::Value(_)))
    {
        return;
    }
    let mut output = Vec::new();
    for name in loader.selections.keys() {
        let Some(module) = loader.modules.get(name) else { continue };
        let mut copy = module.clone();
        let ctx = Scope { loader, module };
        for def in &mut copy.defs {
            if def.params.is_empty() {
                def.body = ctx.walk(&def.body, 0);
            }
        }
        for a in &mut copy.assumes {
            a.expr = ctx.walk(&a.expr, 0);
        }
        for inst in &mut copy.instances {
            for (_, v) in &mut inst.substitutions {
                *v = ctx.walk(v, 0);
            }
        }
        output.push((name.clone(), copy));
    }
    loader.modules.extend(output);
}

struct Scope<'a> {
    loader: &'a ModuleLoader,
    module: &'a TlaModule,
}
type Bindings = HashMap<String, Expr>;

impl<'a> Scope<'a> {
    fn walk(&self, e: &Expr, depth: usize) -> Expr {
        // Do not resolve a local binder against a same-named global.
        if depth > 18
            || matches!(
                e.kind,
                ExprKind::Lambda { .. }
                    | ExprKind::Let { .. }
                    | ExprKind::FuncLit { .. }
                    | ExprKind::Quant { .. }
                    | ExprKind::Choose { .. }
                    | ExprKind::SetMap { .. }
                    | ExprKind::SetFilter { .. }
                    | ExprKind::UnboundedQuant { .. }
                    | ExprKind::TemporalQuant { .. }
            )
        {
            return e.clone();
        }
        if let ExprKind::ModuleRef { .. } | ExprKind::Unsupported(_) = &e.kind
            && let Some(path) =
                self.loader.selections.get(&self.module.name).and_then(|idx| idx.paths.get(&pos(e)))
            && let Some(value) = self.resolve(path, self, &Bindings::new(), depth + 1)
        {
            return value;
        }
        // Imported higher-order definitions are removed when the instance
        // is expanded. Apply them while both their arguments and the
        // source operator are still in scope.
        if let ExprKind::Apply { callee, args } = &e.kind
            && let ExprKind::Ident(name) = &callee.kind
            && !self.module.defs.iter().any(|d| d.name == *name)
            && self
                .module
                .instances
                .iter()
                .filter(|i| i.alias.is_none())
                .filter_map(|i| self.loader.modules.get(&i.module))
                .flat_map(|m| &m.defs)
                .any(|d| d.name == *name && d.params.iter().any(|p| p.arity > 0))
            && let Some(v) = self.resolve(
                &[Step::Named(name.clone(), args.clone())],
                self,
                &Bindings::new(),
                depth + 1,
            )
        {
            return v;
        }
        map_expr_children_mut(e, &mut |c| self.walk(c, depth + 1))
    }

    fn resolve(
        &self,
        path: &[Step],
        caller: &Self,
        bindings: &Bindings,
        depth: usize,
    ) -> Option<Expr> {
        if depth > 18 {
            return None;
        }
        let (Step::Named(head, actuals), tail) = path.split_first()? else { return None };
        let def = self.module.defs.iter().find(|d| d.name == *head);
        let mut imports = self.module.instances.iter().filter(|i| i.alias.is_none());
        let explicit = self.module.instances.iter().find(|i| i.alias.as_ref() == Some(head));
        if let Some(inst) = explicit.or_else(|| if def.is_none() { imports.next() } else { None }) {
            let target = self.loader.modules.get(&inst.module)?;
            if !target.variables.is_empty() || explicit.is_none() && imports.next().is_some() {
                return None;
            }
            // Resolve WITH in the parameter scope. Without an explicit
            // binding only a same-named constant is substituted implicitly.
            let mut outer = bindings.clone();
            if explicit.is_some() {
                if inst.params.len() != actuals.len() {
                    return None;
                }
                for (p, arg) in inst.params.iter().zip(actuals) {
                    outer.insert(p.name.clone(), caller.walk(arg, depth + 1));
                }
            }
            let mut inner = Bindings::new();
            for c in &target.constants {
                if let Some(arg) = outer.get(&c.name) {
                    inner.insert(c.name.clone(), arg.clone());
                }
            }
            for (key, v) in &inst.substitutions {
                inner.insert(key.clone(), subst_expr(&self.walk(v, depth + 1), &outer));
            }
            return Scope { loader: self.loader, module: target }.resolve(
                if explicit.is_some() { tail } else { path },
                caller,
                &inner,
                depth + 1,
            );
        }
        let def = def?;
        if def.is_recursive {
            return None;
        }
        let index = self.loader.selections.get(&self.module.name)?;
        let mut params = Vec::new();
        let mut current = subst_expr(&def.body, bindings);
        let actuals: Vec<_> = actuals.iter().map(|a| caller.walk(a, depth + 1)).collect();
        let names = def.params.iter().map(|p| p.name.clone()).collect();
        current = bind(names, &current, &actuals, &mut params)?;
        if tail.is_empty() {
            current = self.walk(&current, depth + 1);
        }
        let mut locals = Vec::new();
        let mut parts = tail.iter();
        while let Some(part) = parts.next() {
            use ExprKind::*;
            if matches!(part, Step::Identity) {
                continue;
            }
            if let Step::Named(n, args) = part
                && let Some((names, body)) = index.find_label(&current, n)
            {
                current = bind(names, &body, args, &mut params)?;
                continue;
            }
            while let Let { defs, body } = &current.kind {
                if !defs.is_empty() {
                    break;
                }
                current = (**body).clone();
            }
            current = match (part, &current.kind) {
                (Step::Named(n, args), Let { defs, .. }) => {
                    let [d] = defs.as_slice() else { return None };
                    // Compare the source symbol, not the Rust-friendly name
                    // generated for it. An operator named op_plusplus is distinct.
                    if index.operators.get(&(d.span.start, d.span.end)) != Some(n) {
                        return None;
                    }
                    bind(super::formals(d)?, &d.body, args, &mut params)?
                }
                (Step::Position(0), Let { defs, body }) => {
                    locals.push(defs.clone());
                    (**body).clone()
                }
                (Step::Body(_) | Step::Operator, _) => {
                    let (names, body) = binder(&current)?;
                    let args = if let Step::Body(xs) = part { xs.as_slice() } else { &[] };
                    bind(names, body, args, &mut params)?
                }
                (Step::Position(i), Case { arms, other }) => {
                    let (Step::Position(j) | Step::Angle(j)) = parts.next()? else { return None };
                    match (arms.get(*i), *j) {
                        (Some((v, _)), 0) | (Some((_, v)), 1) => v.clone(),
                        (None, 1) if *i == arms.len() => *other.clone()?,
                        _ => return None,
                    }
                }
                (Step::Angle(_), If { .. }) => return None,
                (Step::Angle(_), TupleLit(items) | SetLit(items) | Apply { args: items, .. })
                    if items.len() > 2 =>
                {
                    return None;
                }
                (Step::Position(i) | Step::Angle(i), _) => at(&current, *i)?,
                _ => return None,
            };
        }
        for defs in locals.into_iter().rev() {
            current = Expr::new(ExprKind::Let { defs, body: Box::new(current) }, def.span);
        }
        if !params.is_empty() {
            current = Expr::new(ExprKind::Lambda { params, body: Box::new(current) }, def.span);
        }
        let result = beta(&current);
        // An extracted body must not resolve a free module-local reference
        // against an identically named helper in the importing module.
        if self.module.name != caller.module.name {
            let mut free = HashSet::new();
            free_idents(&result, &mut free);
            let mut supplied = HashSet::new();
            for v in actuals.iter().chain(bindings.values()) {
                free_idents(v, &mut supplied);
            }
            if free.difference(&supplied).any(|n| {
                self.module.defs.iter().any(|d| d.name == *n)
                    || self.module.constants.iter().any(|d| d.name == *n)
            }) {
                return None;
            }
        }
        Some(result)
    }
}

fn beta(e: &Expr) -> Expr {
    let mapped = map_expr_children_mut(e, &mut beta);
    if let ExprKind::Apply { callee, args } = &mapped.kind
        && let ExprKind::Lambda { params, body } = &callee.kind
        && let Some(v) = apply(params.clone(), body, args)
    {
        return v;
    }
    mapped
}
fn bind(names: Vec<String>, body: &Expr, args: &[Expr], params: &mut Vec<String>) -> Option<Expr> {
    if args.is_empty() {
        if names.iter().any(|n| params.contains(n)) {
            return None;
        }
        params.extend(names);
        Some(body.clone())
    } else {
        apply(names, body, args)
    }
}

impl Index {
    fn find_label(&self, e: &Expr, name: &str) -> Option<(Vec<String>, Expr)> {
        if let ExprKind::Let { defs, body } = &e.kind {
            if let Some((id, params)) = self.labels.get(&pos(e)) {
                return (id == name).then(|| (params.clone(), (**body).clone()));
            }
            let (params, found) = self.find_label(body, name)?;
            return Some((
                params,
                Expr::new(ExprKind::Let { defs: defs.clone(), body: Box::new(found) }, e.span),
            ));
        }
        let mut result = None;
        crate::emit::visit_expr_children(e, &mut |c| {
            if result.is_none() {
                result = self.find_label(c, name);
            }
        });
        result
    }
}

fn binder(e: &Expr) -> Option<(Vec<String>, &Expr)> {
    use ExprKind::*;
    let (bounds, body) = match &e.kind {
        Quant { bounds, body, .. } | FuncLit { bounds, body } | SetMap { bounds, expr: body } => {
            (bounds.as_slice(), body)
        }
        SetFilter { bound, filter } => (std::slice::from_ref(bound.as_ref()), filter),
        Choose { pat, body, .. } => {
            return Some((pat.names().into_iter().map(str::to_owned).collect(), body));
        }
        UnboundedQuant { vars, body, .. } | TemporalQuant { vars, body, .. } => {
            return Some((vars.clone(), body));
        }
        _ => return None,
    };
    Some((
        bounds.iter().flat_map(|b| &b.pats).flat_map(BoundPat::names).map(str::to_owned).collect(),
        body,
    ))
}
fn at(e: &Expr, i: usize) -> Option<Expr> {
    use ExprKind::*;
    match &e.kind {
        SetLit(items) | TupleLit(items) => items.get(i).cloned(),
        SetFilter { bound, .. } if i == 0 => Some(bound.domain.clone()),
        SetMap { bounds, .. } => bounds.get(i).map(|b| b.domain.clone()),
        Choose { domain: Some(dom), .. } if i == 0 => Some((**dom).clone()),
        Infix(InfixOp::CartProd, ..) => {
            fn split<'a>(e: &'a Expr, out: &mut Vec<&'a Expr>) {
                if let ExprKind::Infix(InfixOp::CartProd, a, b) = &e.kind {
                    split(a, out);
                    split(b, out)
                } else {
                    out.push(e)
                }
            }
            let mut all = Vec::new();
            split(e, &mut all);
            all.get(i).copied().cloned()
        }
        _ => operand(e, i),
    }
}
