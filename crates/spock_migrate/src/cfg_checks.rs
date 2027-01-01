use crate::action::free_idents;
use crate::ast::{Expr, ExprKind, InfixOp, PrefixOp, TlaModule};
use crate::cfg::{AssignKind, CfgVal, TlcConfig};
use std::collections::{HashMap, HashSet};

/// Follow nullary aliases without trying to evaluate arbitrary TLA+.
fn resolve<'a>(module: &'a TlaModule, mut expr: &'a Expr) -> &'a Expr {
    for _ in 0..module.defs.len() {
        let ExprKind::Ident(name) = &expr.kind else { break };
        let Some(def) = module.defs.iter().find(|d| d.name == *name && d.params.is_empty()) else {
            break;
        };
        expr = &def.body;
    }
    expr
}

fn scalar(expr: &Expr) -> bool {
    matches!(expr.kind, ExprKind::Int(_) | ExprKind::Str(_) | ExprKind::Bool(_))
}

// TLC rejects a false constant before generating initial states. Only
// evaluate direct scalar operands here. For example x # x is a legal
// state constraint even when it excludes every reachable state.
fn false_constant(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Bool(value) => !value,
        ExprKind::Infix(op @ (InfixOp::Eq | InfixOp::Neq), left, right) => {
            let equal = match (&left.kind, &right.kind) {
                (ExprKind::Int(a), ExprKind::Int(b)) => a == b,
                (ExprKind::Bool(a), ExprKind::Bool(b)) => a == b,
                (ExprKind::Str(a), ExprKind::Str(b)) => a == b,
                _ => return false,
            };
            equal == matches!(op, InfixOp::Neq)
        }
        _ => false,
    }
}

/// Return whether a property operand is action-level. A prime inside ENABLED,
/// fairness or another modality does not make the surrounding formula an action.
/// The RFD0027 extensions use explicit step predicates in their own scopes.
struct PropertyLevels<'a> {
    module: &'a TlaModule,
    cache: HashMap<(&'a str, Vec<bool>), bool>,
}

impl<'a> PropertyLevels<'a> {
    fn operator(&mut self, name: &str, args: Vec<bool>) -> Result<bool, &'static str> {
        let Some(def) = self.module.defs.iter().find(|d| d.name == name) else {
            return Ok(args.contains(&true));
        };
        let key = (def.name.as_str(), args);
        if let Some(&level) = self.cache.get(&key) {
            return Ok(level);
        }
        // Break recursive calls and share results across aliases and properties.
        self.cache.insert(key.clone(), false);
        let params =
            def.params.iter().map(|p| p.name.as_str()).zip(key.1.iter().copied()).collect();
        let level = self.action(&def.body, &params)?;
        self.cache.insert(key, level);
        Ok(level)
    }

    fn action(
        &mut self,
        e: &'a Expr,
        params: &HashMap<&'a str, bool>,
    ) -> Result<bool, &'static str> {
        use ExprKind::*;
        use PrefixOp::*;
        let mut child = |x| self.action(x, params);
        Ok(match &e.kind {
            Postfix(..) | Prefix(Unchanged, _) | Stutter { .. } => true,
            Prefix(Enabled, _)
            | Fairness { .. }
            | TemporalQuant { .. }
            | Infix(InfixOp::Guarantees, _, _) => false,
            Prefix(op @ (Always | Eventually), body) => {
                let diamond = *op == Eventually;
                // SANY checks the bracket shape of direct operator applications,
                // not a scoped expression such as a LET or a label.
                if child(body)?
                    && !matches!(body.kind, Let { .. })
                    && !matches!(body.kind, Stutter { no_stutter, .. } if no_stutter == diamond)
                {
                    return Err(if diamond { "<> requires <<A>>_v" } else { "[] requires [A]_v" });
                }
                false
            }
            Ident(name) => match params.get(name.as_str()) {
                Some(&level) => level,
                None => self.operator(name, Vec::new())?,
            },
            Apply { callee, args } => {
                let levels = args.iter().map(child).collect::<Result<Vec<_>, _>>()?;
                if let Ident(name) = &callee.kind {
                    self.operator(name, levels)?
                } else {
                    levels.contains(&true)
                }
            }
            Prefix(_, x)
            | FieldAccess(x, _)
            | Quant { body: x, .. }
            | UnboundedQuant { body: x, .. } => child(x)?,
            // Visit both sides even when the first already has action level.
            Infix(_, a, b) => child(a)? | child(b)?,
            If { cond, then_br, else_br } => child(cond)? | child(then_br)? | child(else_br)?,
            ConjList(xs) | DisjList(xs) | SetLit(xs) | TupleLit(xs) => {
                xs.iter().try_fold(false, |level, x| child(x).map(|v| level | v))?
            }
            FuncApply { base, args } => {
                args.iter().try_fold(child(base)?, |level, x| child(x).map(|v| level | v))?
            }
            Case { arms, other } => {
                let mut level = false;
                for (guard, body) in arms {
                    level |= child(guard)? | child(body)?;
                }
                level | other.as_deref().map(child).transpose()?.unwrap_or(false)
            }
            Let { defs, body } => {
                let mut local = params.clone();
                for def in defs {
                    local.insert(&def.name, self.action(&def.body, &local)?);
                }
                self.action(body, &local)?
            }
            _ => false,
        })
    }
}

pub(super) fn validate_roots(module: &TlaModule, cfg: &TlcConfig) -> Result<(), String> {
    // A NEXT directive requires the matching initial predicate, even if
    // the module happens to contain a conventional operator called Init.
    if cfg.next.is_some() && cfg.init.is_none() {
        return Err("NEXT requires an explicit INIT in .cfg".into());
    }
    // TLC checks the level of explicitly configured roots before exploring any
    // states, even when deadlocks are allowed. A disabled branch of a larger
    // action is different and must remain legal.
    for (kind, name) in [("INIT", &cfg.init), ("NEXT", &cfg.next)] {
        if let Some(name) = name
            && let Some(def) = module.defs.iter().find(|d| d.name == *name)
            && scalar(resolve(module, &def.body))
        {
            return Err(format!("{kind} operator `{name}` in .cfg cannot be a constant"));
        }
    }
    // TLC resolves constant hooks before it creates the initial queue. In
    // particular a false constraint is an invalid configuration, not a
    // successful search over an empty state space. Do not fold predicates
    // involving variables or evaluate the unused arms of arbitrary formulas.
    for (kind, roots) in [
        ("INVARIANT", &cfg.invariants),
        ("PROPERTY", &cfg.properties),
        ("CONSTRAINT", &cfg.constraints),
        ("ACTION_CONSTRAINT", &cfg.action_constraints),
    ] {
        for name in roots {
            let Some(def) = module.defs.iter().find(|d| &d.name == name) else { continue };
            // A theorem quantifies over all behaviors. TLC can only
            // discharge Spec => P under that same configured Spec.
            if def.is_theorem
                && !(kind == "PROPERTY"
                    && matches!(&def.body.kind,
                        ExprKind::Infix(InfixOp::Implies, lhs, _)
                            if matches!(&lhs.kind, ExprKind::Ident(n) if Some(n) == cfg.specification.as_ref())
                    ))
            {
                return Err(format!(
                    "{kind} {name} is a theorem. TLC requires a PROPERTY of the form Spec => P under SPECIFICATION Spec"
                ));
            }
            if false_constant(resolve(module, &def.body)) {
                return Err(format!("{kind} operator `{name}` in .cfg is equal to FALSE"));
            }
        }
    }
    let mut levels = PropertyLevels { module, cache: HashMap::new() };
    // A state invariant has no successor. In particular, an UNCHANGED
    // operand must never silently reduce to true in a one-state scope.
    for name in &cfg.invariants {
        let action = levels
            .operator(name, Vec::new())
            .map_err(|msg| format!("INVARIANT {name} in .cfg: {msg} for an action operand"))?;
        if action {
            return Err(format!("INVARIANT {name} in .cfg must be a state predicate"));
        }
    }
    for name in &cfg.properties {
        levels
            .operator(name, Vec::new())
            .map_err(|msg| format!("PROPERTY {name} in .cfg: {msg} for an action operand"))?;
    }
    let Some(name) = &cfg.symmetry else { return Ok(()) };
    let Some(sym) = module.defs.iter().find(|op| op.name == *name) else { return Ok(()) };

    // Spock may omit a symmetry reduction, for instance on liveness checks.
    // An invalid symmetry declaration still invalidates the TLC configuration.
    let mut pending = vec![sym];
    let mut seen = HashSet::new();
    while let Some(def) = pending.pop() {
        if !seen.insert(&def.name) {
            continue;
        }
        let mut ids = HashSet::new();
        free_idents(&def.body, &mut ids);
        for param in &def.params {
            ids.remove(&param.name);
        }
        if let Some(var) = module.variables.iter().find(|var| ids.contains(*var)) {
            return Err(format!("SYMMETRY {name} in .cfg depends on state variable {var}"));
        }
        pending.extend(module.defs.iter().filter(|op| ids.contains(&op.name)));
    }

    let body = resolve(module, &sym.body);
    if scalar(body)
        || matches!(&body.kind, ExprKind::SetLit(xs) if xs.iter().any(|x| scalar(resolve(module, x))))
    {
        return Err(format!("SYMMETRY {name} in .cfg requires a set of functions"));
    }
    if let ExprKind::Apply { callee, args } = &body.kind
        && matches!(&callee.kind, ExprKind::Ident(n) if n == "Permutations")
        && let [domain] = args.as_slice()
    {
        let invalid = match &resolve(module, domain).kind {
            ExprKind::SetLit(xs) => xs.iter().any(|x| scalar(resolve(module, x))),
            ExprKind::Ident(n) => cfg.constants.iter().any(|c| {
                if c.module.is_some() || c.name != *n {
                    return false;
                }
                match &c.kind {
                    AssignKind::Value(CfgVal::Set(xs)) => {
                        xs.iter().any(|v| !matches!(v, CfgVal::ModelValue(_)))
                    }
                    AssignKind::Value(_) => true,
                    AssignKind::Override(_) => false,
                }
            }),
            _ => false,
        };
        if invalid {
            return Err(format!("SYMMETRY {name} in .cfg can only permute model values"));
        }
    }
    Ok(())
}

// Built-in infix operators are represented directly in the AST. Handle
// them before inference, so an override can also change the operand types.
fn infix(module: &TlaModule, name: &str) -> Option<InfixOp> {
    if module.constants.iter().any(|c| c.name == name) {
        return None;
    }
    if matches!(name, r"\o" | r"\circ") {
        return module.extends.iter().any(|m| m == "Sequences").then_some(InfixOp::Concat);
    }
    if !module.extends.iter().any(|m| matches!(m.as_str(), "Naturals" | "Integers" | "Reals")) {
        return None;
    }
    Some(match name {
        "+" => InfixOp::Add,
        "-" => InfixOp::Sub,
        "*" => InfixOp::Mul,
        r"\div" => InfixOp::Div,
        "%" => InfixOp::Mod,
        "^" => InfixOp::Pow,
        ".." => InfixOp::Range,
        "<" => InfixOp::Lt,
        ">" => InfixOp::Gt,
        "<=" | r"\leq" => InfixOp::Le,
        ">=" | r"\geq" => InfixOp::Ge,
        _ => return None,
    })
}

struct BuiltinOverride<'a> {
    source: &'a str,
    source_op: Option<InfixOp>,
    target: &'a str,
    target_op: Option<InfixOp>,
}

fn rewrite_calls(expr: &Expr, overrides: &[BuiltinOverride<'_>], ints: Option<&Expr>) -> Expr {
    if matches!(expr.kind, ExprKind::IntSet)
        && let Some(domain) = ints
    {
        return domain.clone();
    }
    let out = crate::parse::map_expr_children_mut(expr, &mut |e| rewrite_calls(e, overrides, ints));
    let item = overrides.iter().find(|item| match &out.kind {
        ExprKind::Apply { callee, .. } => {
            matches!(&callee.kind, ExprKind::Ident(n) if n == item.source)
        }
        ExprKind::Infix(op, _, _) => item.source_op.as_ref() == Some(op),
        _ => false,
    });
    let Some(item) = item else { return out };
    let args = match out.kind {
        ExprKind::Apply { args, .. } => args,
        ExprKind::Infix(_, a, b) => vec![*a, *b],
        _ => unreachable!(),
    };
    let kind = if let Some(op) = &item.target_op {
        match <[Expr; 2]>::try_from(args) {
            Ok([a, b]) => ExprKind::Infix(op.clone(), Box::new(a), Box::new(b)),
            Err(_) => ExprKind::Unsupported(format!("wrong arity for {}", item.source)),
        }
    } else {
        ExprKind::Apply {
            callee: Box::new(Expr::new(ExprKind::Ident(item.target.to_owned()), expr.span)),
            args,
        }
    };
    Expr::new(kind, expr.span)
}

/// TLC substitutes a boolean literal for the whole operator, so call arguments
/// are never evaluated. Spock evaluates arguments eagerly: drop them instead.
fn rewrite_literal_calls(expr: &Expr, source: &str, arity: usize, value: bool) -> Expr {
    // A private marker survives binder shadowing through `subst_expr`.
    const MARKER: &str = "\u{0}cfg_literal";
    let mut bindings = HashMap::new();
    bindings.insert(
        source.to_owned(),
        Expr::new(ExprKind::Ident(MARKER.to_owned()), expr.span),
    );
    let substituted = crate::action::subst_expr(expr, &bindings);
    fn walk(expr: &Expr, source: &str, arity: usize, value: bool) -> Expr {
        match &expr.kind {
            ExprKind::Apply { callee, .. }
                if matches!(&callee.kind, ExprKind::Ident(n) if n == MARKER) =>
            {
                return Expr::new(ExprKind::Bool(value), expr.span);
            }
            ExprKind::Ident(n) if n == MARKER => {
                if arity == 0 {
                    return Expr::new(ExprKind::Bool(value), expr.span);
                }
                return Expr::new(ExprKind::Ident(source.to_owned()), expr.span);
            }
            _ => {}
        }
        crate::parse::map_expr_children_mut(expr, &mut |c| walk(c, source, arity, value))
    }
    walk(&substituted, source, arity, value)
}

fn arity(module: &TlaModule, name: &str) -> Option<usize> {
    module
        .defs
        .iter()
        .find(|op| op.name == name)
        .map(|op| op.params.len())
        .or_else(|| module.constants.iter().find(|c| c.name == name).map(|c| c.arity))
        .or(match name {
            "Nat" | "Int" => Some(0),
            // Built-ins have no OpDef because standard modules are not loaded.
            "Seq" | "SubBag" | "Len" | "Head" | "Tail" | "Cardinality" | "IsFiniteSet" => Some(1),
            "Append" | "SelectSeq" => Some(2),
            "SubSeq" => Some(3),
            _ => infix(module, name).map(|_| 2),
        })
}

/// Instance definitions have already been qualified. Replace only their
/// bodies so calls from both the root and the instance see the assignment.
/// Replacement operators, including builtins, belong to the root namespace.
pub(super) fn apply_instance_overrides(
    module: &mut TlaModule,
    cfg: &mut TlcConfig,
    originals: &HashMap<String, TlaModule>,
) -> Result<(), String> {
    if !cfg.constants.iter().any(|entry| entry.module.is_some()) {
        return Ok(());
    }
    let mut seen = HashSet::new();
    for entry in std::mem::take(&mut cfg.constants) {
        let Some(scope) = &entry.module else {
            cfg.constants.push(entry);
            continue;
        };
        let mut instances = module.instances.iter().filter(|i| &i.module == scope).peekable();
        if instances.peek().is_none()
            || module.extends.contains(scope)
            || crate::parse::is_stdlib_module(scope)
        {
            cfg.constants.push(entry);
            continue;
        }
        let source = &entry.name;
        let original = originals
            .get(scope)
            .and_then(|m| m.defs.iter().find(|d| d.name == *source))
            .ok_or_else(|| format!("unknown definition {source} in instance of {scope}"))?;
        for instance in instances {
            let Some(alias) = &instance.alias else {
                return Err(format!("unsupported unaliased override for {scope}!{source}"));
            };
            let name = format!("{alias}_{source}");
            if !instance.params.is_empty()
                || original.params.iter().any(|p| p.arity != 0)
                || instance.substitutions.iter().any(|(n, _)| n == source)
                || !seen.insert(name.clone())
            {
                return Err(format!(
                    "unsupported or repeated .cfg assignment for {scope}!{source}"
                ));
            }
            let mut defs = module.defs.iter().enumerate().filter(|(_, d)| d.name == name);
            let Some((index, def)) = defs.next() else {
                return Err(format!("unresolved {scope}!{source}"));
            };
            if defs.next().is_some() || def.params.len() != original.params.len() {
                return Err(format!("ambiguous override for {scope}!{source}"));
            }
            let span = def.span;
            let body = match &entry.kind {
                AssignKind::Value(value) if def.params.is_empty() => match value {
                    CfgVal::Bool(b) => ExprKind::Bool(*b),
                    CfgVal::Int(n) => ExprKind::Int(*n),
                    CfgVal::Str(s) => ExprKind::Str(s.clone()),
                    _ => return Err(format!("unsupported .cfg value for {scope}!{source}")),
                },
                AssignKind::Override(target) if arity(module, target) == Some(def.params.len()) => {
                    if target == &name || def.params.iter().any(|p| &p.name == target) {
                        return Err(format!("ambiguous replacement {target} for {scope}!{source}"));
                    }
                    let callee = ExprKind::Ident(target.clone());
                    if def.params.is_empty() {
                        callee
                    } else {
                        let args = def
                            .params
                            .iter()
                            .map(|p| Expr::new(ExprKind::Ident(p.name.clone()), span))
                            .collect();
                        ExprKind::Apply { callee: Box::new(Expr::new(callee, span)), args }
                    }
                }
                _ => return Err(format!("invalid .cfg assignment for {scope}!{source}")),
            };
            module.defs[index].body = Expr::new(body, span);
        }
    }
    Ok(())
}

/// Interpret a nullary definition override before inference. The emitter already
/// handles constant assignments and calls with arguments, but references to
/// a named state expression would otherwise still call its old definition.
pub(super) fn apply_overrides(module: &mut TlaModule, cfg: &mut TlcConfig) -> Result<(), String> {
    let mut literals = Vec::new();
    let mut replace = Vec::new();
    let mut builtins = Vec::new();
    let mut literal_calls: Vec<(String, usize, bool)> = Vec::new();
    let mut drop_entries = HashSet::new();
    let mut ints = None;
    for (at, entry) in cfg.constants.iter().enumerate() {
        let source = &entry.name;
        if let Some(scope) = &entry.module
            && scope != &module.name
            && !module.extends.contains(scope)
            && !module.instances.iter().any(|i| &i.module == scope)
            && !crate::parse::is_stdlib_module(scope)
        {
            return Err(format!("unknown module {scope} in .cfg assignment for {source}"));
        }
        let AssignKind::Override(target) = &entry.kind else { continue };
        if cfg.constants.iter().any(|other| {
            other.module == entry.module
                && &other.name == target
                && matches!(other.kind, AssignKind::Override(_))
        }) {
            return Err(format!("chained overrides through {target} in .cfg"));
        }
        // TLC substitutes a truth value for the whole operator at any arity
        // without evaluating arguments. Keep a nullary constant's value, and
        // lower every other form to the literal at its call sites.
        if matches!(target.as_str(), "TRUE" | "FALSE") && entry.module.is_none() {
            let value = target == "TRUE";
            if module.constants.iter().any(|c| c.name == entry.name && c.arity == 0) {
                literals.push((at, value));
                continue;
            }
            let Some(lhs) = arity(module, source) else {
                return Err(format!("unknown identifier {source} overridden in .cfg"));
            };
            drop_entries.insert(at);
            if lhs == 0
                && let Some(index) = module.defs.iter().position(|op| &op.name == source)
            {
                replace.push((index, Expr::new(ExprKind::Bool(value), module.defs[index].span)));
            } else {
                literal_calls.push((source.clone(), lhs, value));
            }
            continue;
        }
        let rhs = arity(module, target)
            .ok_or_else(|| format!("unknown override target {target} for {source} in .cfg"))?;
        let Some(lhs) = arity(module, source) else {
            // A named INSTANCE can hide its declarations behind a prefix.
            if entry.module.is_some() {
                continue;
            }
            return Err(format!("unknown identifier {source} overridden in .cfg"));
        };
        if lhs != rhs {
            return Err(format!(
                ".cfg override {source} <- {target} requires {lhs} arguments, found {rhs}"
            ));
        }
        // Int is parsed as a built-in set, not a user-defined name. Substitute
        // a closed finite domain before inference so function spaces, membership
        // tests and ASSUME all use the same carrier without declaring a type Int.
        if source == "Int"
            && !module.defs.iter().any(|d| d.name == "Int")
            && !module.constants.iter().any(|c| c.name == "Int")
        {
            let body = module.defs.iter().find(|d| d.name == *target).map(|d| &d.body);
            let integer = |e: &Expr| {
                matches!(e.kind, ExprKind::Int(_))
                    || matches!(&e.kind, ExprKind::Prefix(PrefixOp::Neg, v) if matches!(v.kind, ExprKind::Int(_)))
            };
            let closed = match body.map(|e| &e.kind) {
                Some(ExprKind::SetLit(xs)) => xs.iter().all(integer),
                Some(ExprKind::Infix(InfixOp::Range, lo, hi)) => integer(lo) && integer(hi),
                _ => false,
            };
            if !closed
                || entry.module.is_some()
                || cfg.constants.iter().filter(|a| a.name == "Int").count() != 1
            {
                return Err(format!("unsupported Int override Int <- {target}"));
            }
            ints = body.cloned();
            continue;
        }
        let source_op = infix(module, source);
        let target_op = infix(module, target);
        // The parser lowers spellings such as \o and \circ to one operator.
        // The same alias cannot turn a rejected chain into a single rewrite.
        if let Some(op) = &target_op
            && cfg.constants.iter().any(|other| {
                other.module == entry.module
                    && infix(module, &other.name).as_ref() == Some(op)
                    && matches!(other.kind, AssignKind::Override(_))
            })
        {
            return Err(format!("chained overrides through {target} in .cfg"));
        }
        if lhs > 0
            && (source_op.is_some()
                || target_op.is_some()
                || module.constants.iter().any(|c| &c.name == source)
                    && !module.defs.iter().any(|d| &d.name == target)
                    && !module.constants.iter().any(|c| &c.name == target))
        {
            if entry.module.is_some() {
                return Err(format!("unsupported scoped operator override {source} <- {target}"));
            }
            builtins.push(BuiltinOverride { source, source_op, target, target_op });
        }
        if lhs == 0
            && let Some(index) = module.defs.iter().position(|op| &op.name == source)
            && let Some(def) = module.defs.iter().find(|op| &op.name == target)
            && (entry.module.is_none()
                || entry.module.as_ref() == Some(&module.name)
                || entry.module.as_ref().is_some_and(|m| module.extends.contains(m)))
        {
            // An override whose replacement names the original operator
            // would turn into an unbounded recursion during lowering.
            let mut refs = HashSet::new();
            free_idents(&def.body, &mut refs);
            if refs.contains(source) {
                return Err(format!("recursive .cfg override {source} <- {target}"));
            }
            replace.push((index, def.body.clone()));
        }
    }
    for (index, body) in replace {
        module.defs[index].body = body;
    }
    for (source, arity, value) in &literal_calls {
        for def in &mut module.defs {
            def.body = rewrite_literal_calls(&def.body, source, *arity, *value);
        }
        for assumption in &mut module.assumes {
            assumption.expr = rewrite_literal_calls(&assumption.expr, source, *arity, *value);
        }
        for instance in &mut module.instances {
            for (_, expr) in &mut instance.substitutions {
                *expr = rewrite_literal_calls(expr, source, *arity, *value);
            }
        }
    }
    if !builtins.is_empty() || ints.is_some() {
        for def in &mut module.defs {
            def.body = rewrite_calls(&def.body, &builtins, ints.as_ref());
        }
        for assumption in &mut module.assumes {
            assumption.expr = rewrite_calls(&assumption.expr, &builtins, ints.as_ref());
        }
    }
    for (at, value) in literals {
        cfg.constants[at].kind = AssignKind::Value(CfgVal::Bool(value));
    }
    if !drop_entries.is_empty() {
        cfg.constants = std::mem::take(&mut cfg.constants)
            .into_iter()
            .enumerate()
            .filter(|(at, _)| !drop_entries.contains(at))
            .map(|(_, entry)| entry)
            .collect();
    }
    if ints.is_some() {
        cfg.constants.retain(|entry| entry.name != "Int");
    }
    Ok(())
}
