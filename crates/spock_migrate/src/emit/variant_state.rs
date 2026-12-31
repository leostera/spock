//! Encode a single record variable whose initial alternatives have
//! incompatible field types. A disjoint, immutable tag identifies each
//! layout. The other layouts' slots are fixed, never read or updated.
use super::*;
use crate::parse::map_expr_children_mut;
use ExprKind::*;

type Domain = BTreeSet<String>;
type Domains = BTreeMap<String, Domain>;

fn strings(e: &Expr, sets: &Domains) -> Option<Domain> {
    match &e.kind {
        SetLit(items) => items
            .iter()
            .map(|v| match &v.kind {
                Str(s) => Some(s.clone()),
                _ => None,
            })
            .collect(),
        Ident(n) => sets.get(n).cloned(),
        Infix(InfixOp::Cup, l, r) => {
            let mut left = strings(l, sets)?;
            left.extend(strings(r, sets)?);
            Some(left)
        }
        _ => None,
    }
}

struct Row {
    init: String,
    fields: Vec<(String, Expr)>,
    domains: Domains,
    tags: Domain,
}
fn ident(e: &Expr, s: &str) -> bool {
    matches!(&e.kind, Ident(n) if n == s)
}
fn record<'a>(e: &'a mut Expr, var: &str) -> Option<&'a mut Vec<(String, Expr)>> {
    let (l, r) = match &mut e.kind {
        Quant { kind: QuantKind::Exists, body, .. } => return record(body, var),
        Infix(InfixOp::Eq, l, r) => (l, r),
        _ => return None,
    };
    if !ident(l, var) {
        return None;
    }
    let RecordLit(fields) = &mut r.kind else { return None };
    Some(fields)
}

fn row(d: &OpDef, var: &str, sets: &Domains) -> Option<Row> {
    let mut body = d.body.clone();
    let mut domains = Domains::new();
    let mut booleans = HashSet::new();
    let mut at = &body;
    while let Quant { kind: QuantKind::Exists, bounds, body: b } = &at.kind {
        for q in bounds {
            for pat in &q.pats {
                let BoundPat::Ident(name) = pat else { return None };
                if name == var
                    || sets.contains_key(name)
                    || booleans.contains(name)
                    || domains.contains_key(name)
                {
                    return None;
                }
                if matches!(q.domain.kind, BoolSet) {
                    booleans.insert(name.clone());
                } else {
                    domains.insert(name.clone(), strings(&q.domain, sets)?);
                }
            }
        }
        at = b;
    }
    let mut fields = record(&mut body, var)?.clone();
    let mut choices = Domains::new();
    let mut seen = HashSet::new();
    for (name, v) in &mut fields {
        if !seen.insert(to_snake(name)) {
            return None;
        }
        // Inactive slots need a single, total value of the same type. Keep
        // the exact set of possible strings separately for choosing a tag.
        v.kind = match &v.kind {
            Ident(n) if booleans.contains(n) => Bool(false),
            Bool(_) => Bool(false),
            Int(_) => Int(0),
            If { cond, then_br, else_br }
                if matches!((&then_br.kind, &else_br.kind), (Int(_), Int(_)))
                    && !mentions(cond, var) =>
            {
                Int(0)
            }
            Ident(n) => {
                choices.insert(name.clone(), domains.get(n)?.clone());
                Str(String::new())
            }
            Str(s) => {
                choices.insert(name.clone(), Domain::from([s.clone()]));
                Str(String::new())
            }
            _ => return None,
        }
    }
    Some(Row { init: d.name.clone(), fields, domains: choices, tags: Domain::new() })
}

fn mentions(e: &Expr, name: &str) -> bool {
    let mut names = HashSet::new();
    free_idents(e, &mut names);
    names.contains(name)
}

fn slot(i: usize, field: &str) -> String {
    format!("row{i}_{field}")
}

fn at(e: &Expr, k: ExprKind) -> Expr {
    Expr::new(k, e.span)
}
fn bin(e: &Expr, k: InfixOp, a: Expr, b: Expr) -> Expr {
    at(e, Infix(k, Box::new(a), Box::new(b)))
}
struct Scope<'a> {
    var: &'a str,
    tag: &'a str,
    row: &'a Row,
    index: usize,
    sets: &'a Domains,
}
impl Scope<'_> {
    fn field(&self, n: &str) -> Option<String> {
        if n == self.tag {
            return Some(n.into());
        }
        self.row.fields.iter().any(|(k, _)| k == n).then(|| slot(self.index, n))
    }
    fn guard(&self, e: &Expr) -> Expr {
        let tag = at(e, FieldAccess(Box::new(at(e, Ident(self.var.to_owned()))), self.tag.into()));
        let tags = at(e, SetLit(self.row.tags.iter().map(|s| at(e, Str(s.clone()))).collect()));
        bin(e, InfixOp::In, tag, tags)
    }
    // The only guard we can discard before a known-false conjunct is
    // total on this row. In particular, never skip a call or array lookup.
    fn string_test(&self, e: &Expr) -> bool {
        let Infix(InfixOp::Eq, l, r) = &e.kind else { return false };
        let FieldAccess(b, k) = &l.kind else { return false };
        ident(b, self.var) && self.row.domains.contains_key(k) && matches!(r.kind, Str(_))
    }

    fn known(&self, e: &Expr) -> Option<bool> {
        let Infix(op, l, r) = &e.kind else { return None };
        let FieldAccess(b, k) = &l.kind else { return None };
        if !ident(b, self.var) || k != self.tag {
            return None;
        }
        let domain = match op {
            InfixOp::Eq | InfixOp::Neq => {
                let Str(s) = &r.kind else { return None };
                Domain::from([s.clone()])
            }
            InfixOp::In => strings(r, self.sets)?,
            _ => return None,
        };
        let tags = &self.row.tags;
        if !tags.is_subset(&domain) && !tags.is_disjoint(&domain) {
            return None;
        }
        Some(tags.is_subset(&domain) != (*op == InfixOp::Neq))
    }
    fn lower(&self, e: &Expr) -> Option<Expr> {
        if let Some(value) = self.known(e) {
            return Some(at(e, Bool(value)));
        }
        match &e.kind {
            Ident(n) if n == self.var => return None,
            FieldAccess(b, n) if ident(b, self.var) => {
                return Some(at(e, FieldAccess(b.clone(), self.field(n)?)));
            }
            Infix(InfixOp::Eq, l, r) if matches!(&l.kind, Postfix(PostfixOp::Prime, v) if ident(v, self.var)) =>
            {
                let Except { base, updates } = &r.kind else { return None };
                if !ident(base, self.var) {
                    return None;
                }
                let mut updates = updates.clone();
                for u in &mut updates {
                    let [ExceptStep::Field(k)] = u.path.as_mut_slice() else { return None };
                    if k == self.tag {
                        return None;
                    }
                    *k = self.field(k)?;
                    u.value = self.lower(&u.value)?;
                }
                let rhs = at(r, Except { base: base.clone(), updates });
                return Some(bin(e, InfixOp::Eq, *l.clone(), rhs));
            }
            If { cond, then_br, else_br } => {
                let cond = self.lower(cond)?;
                if let Bool(b) = cond.kind {
                    return self.lower(if b { then_br } else { else_br });
                }
                return Some(at(
                    e,
                    If {
                        cond: Box::new(cond),
                        then_br: Box::new(self.lower(then_br)?),
                        else_br: Box::new(self.lower(else_br)?),
                    },
                ));
            }
            Infix(op @ (InfixOp::And | InfixOp::Or | InfixOp::Implies), l, r) => {
                let lhs = self.lower(l)?;
                if let Bool(b) = lhs.kind {
                    if b == (*op == InfixOp::Or) {
                        return Some(at(e, Bool(*op != InfixOp::And)));
                    }
                    return self.lower(r);
                }
                return Some(bin(e, op.clone(), lhs, self.lower(r)?));
            }
            ConjList(xs) => {
                let mut kept = Vec::new();
                let mut total = true;
                for x in xs {
                    let v = self.lower(x)?;
                    if matches!(v.kind, Bool(false)) {
                        if total {
                            return Some(v);
                        }
                        return None;
                    }
                    if !matches!(v.kind, Bool(true)) {
                        total &= self.string_test(x);
                        kept.push(v)
                    }
                }
                return Some(at(e, if kept.is_empty() { Bool(true) } else { ConjList(kept) }));
            }
            Let { defs, .. }
                if defs.iter().any(|d| {
                    d.name == self.var || self.sets.contains_key(&d.name) || !d.params.is_empty()
                }) =>
            {
                return None;
            }
            Quant { .. }
            | UnboundedQuant { .. }
            | TemporalQuant { .. }
            | Lambda { .. }
            | SetFilter { .. }
            | SetMap { .. }
            | Choose { .. }
            | FuncLit { .. } => return None,
            _ => {}
        }
        let mut good = true;
        let result = map_expr_children_mut(e, &mut |child| {
            self.lower(child).unwrap_or_else(|| {
                good = false;
                child.clone()
            })
        });
        good.then_some(result)
    }
}

pub(super) fn specialize(module: &TlaModule, cfg: &TlcConfig) -> Option<TlaModule> {
    let [var] = module.variables.as_slice() else { return None };
    if cfg.symmetry.is_some()
        || cfg.alias.is_some()
        || cfg.view.is_some()
        || cfg.postcondition.is_some()
        || !cfg.properties.is_empty()
        || !cfg.action_constraints.is_empty()
        || !cfg.constraints.is_empty()
        || !module.instances.is_empty()
        || cfg.constants.iter().any(|c| {
            c.module.is_some()
                || !matches!(c.kind, crate::cfg::AssignKind::Value(_))
                || module.defs.iter().any(|d| d.name == c.name)
        })
    {
        return None;
    }
    let spec = unpack_spec(module, cfg);
    if !spec.fairness.is_empty() || spec.next_expr.is_some() {
        return None;
    }
    let init = spec.init_op?;
    let next = spec.next_op?;
    let defs: HashMap<_, _> = module
        .defs
        .iter()
        .filter(|d| d.params.is_empty() && !d.is_recursive)
        .map(|d| (&d.name, d))
        .collect();
    let sets: Domains = module
        .defs
        .iter()
        .filter(|d| d.params.is_empty() && matches!(d.body.kind, SetLit(_)))
        .filter_map(|d| Some((d.name.clone(), strings(&d.body, &Domains::new())?)))
        .collect();
    // The conventional variable tuple is safe only as a stuttering
    // subscript. Exporting it would expose inactive slots to DOMAIN etc.
    let mut frame = None;
    if let Some(root) = &cfg.specification {
        let parts = split_conjuncts(&defs.get(root)?.body);
        let [start, always] = parts.as_slice() else { return None };
        let Prefix(PrefixOp::Always, step) = &always.kind else { return None };
        let Stutter { action, vars, no_stutter: false } = &step.kind else { return None };
        let Ident(tuple) = &vars.kind else { return None };
        let TupleLit(items) = &defs.get(tuple)?.body.kind else { return None };
        if !ident(start, &init)
            || !ident(action, &next)
            || items.len() != 1
            || !ident(&items[0], var)
        {
            return None;
        }
        frame = Some(tuple);
    }
    if module
        .assumes
        .iter()
        .any(|a| mentions(&a.expr, var) || frame.is_some_and(|n| mentions(&a.expr, n)))
    {
        return None;
    }
    let actions = split_disjuncts(&defs.get(&next)?.body);
    for action in actions {
        let Ident(n) = &action.kind else { return None };
        if !expr_has_prime(&defs.get(n)?.body) {
            return None;
        }
    }
    let initial = split_disjuncts(&defs.get(&init)?.body);
    if !(2..=8).contains(&initial.len()) {
        return None;
    }
    let mut rows: Vec<_> = initial
        .iter()
        .map(|e| {
            let Ident(n) = &e.kind else { return None };
            row(defs.get(n)?, var, &sets)
        })
        .collect::<Option<_>>()?;
    let tag = rows[0].fields.iter().map(|(k, _)| k.clone()).find(|k| {
        let mut seen = BTreeSet::new();
        rows.iter().all(|row| {
            row.domains
                .get(k)
                .is_some_and(|tags| !tags.is_empty() && tags.iter().all(|x| seen.insert(x)))
        })
    })?;
    // No two source fields may map to the same generated slot.
    let mut names = HashSet::from([to_snake(&tag)]);
    for (index, row) in rows.iter_mut().enumerate() {
        row.tags = row.domains.get(&tag)?.clone();
        for (field, _) in &row.fields {
            if field != &tag && !names.insert(to_snake(&slot(index, field))) {
                return None;
            }
        }
    }
    let mut out = module.clone();
    for def in &mut out.defs {
        if cfg.specification.as_ref() == Some(&def.name) || frame == Some(&def.name) {
            continue;
        }
        if frame.is_some_and(|n| mentions(&def.body, n)) {
            return None;
        }
        if let Some(i) = rows.iter().position(|r| r.init == def.name) {
            let fields = record(&mut def.body, var)?;
            let prev = std::mem::take(fields);
            fields.push(prev.iter().find(|(k, _)| k == &tag)?.clone());
            for (j, r) in rows.iter().enumerate() {
                for (k, v) in &r.fields {
                    if *k == tag {
                        continue;
                    }
                    let val = if i == j {
                        prev.iter().find(|(f, _)| f == k)?.1.clone()
                    } else {
                        v.clone()
                    };
                    fields.push((slot(j, k), val));
                }
            }
            continue;
        }
        if !mentions(&def.body, var) {
            continue;
        }
        if !def.params.is_empty() || def.is_recursive {
            return None;
        }
        let action = expr_has_prime(&def.body);
        let mut arms = Vec::new();
        for (index, row) in rows.iter().enumerate() {
            let ctx = Scope { var, tag: &tag, row, index, sets: &sets };
            let body = ctx.lower(&def.body)?;
            arms.push((ctx.guard(&def.body), body));
        }
        let e = &def.body;
        def.body = if action {
            let disj = arms
                .into_iter()
                .filter(|(_, body)| !matches!(body.kind, Bool(false)))
                .map(|(guard, v)| bin(e, InfixOp::And, guard, v))
                .collect::<Vec<_>>();
            if disj.is_empty() {
                return None;
            }
            at(e, DisjList(disj))
        } else {
            let mut tail = arms.pop()?.1;
            for (guard, v) in arms.into_iter().rev() {
                tail = at(
                    e,
                    If { cond: Box::new(guard), then_br: Box::new(v), else_br: Box::new(tail) },
                )
            }
            tail
        };
    }
    Some(out)
}
