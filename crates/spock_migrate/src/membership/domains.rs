//! Expose record unions to structural membership. A named union otherwise
//! needs a helper returning the entire set, even if it is only ever tested.

use super::*;
use crate::action::free_idents;
use crate::infer::flatten_cup;
use std::collections::HashSet;

// An unprimed `x \in D` can bind x during initialization. Only expand
// predicates used by invariants and not by the behavior, even indirectly.
pub(super) fn predicate_defs(
    module: &TlaModule,
    cfg: &TlcConfig,
    defs: &HashMap<String, &OpDef>,
) -> HashSet<String> {
    if cfg.invariants.is_empty() {
        return HashSet::new();
    }
    let reachable = |mut work: Vec<String>| {
        let mut seen = HashSet::new();
        while let Some(name) = work.pop() {
            if let Some(def) = defs.get(&name)
                && seen.insert(def.name.clone())
            {
                let mut deps = HashSet::new();
                free_idents(&def.body, &mut deps);
                work.extend(deps);
            }
        }
        seen
    };
    let spec = crate::action::unpack_spec(module, cfg);
    let mut roots = Vec::from_iter(cfg.specification.iter().cloned());
    roots.extend(spec.init_op);
    roots.extend(spec.next_op);
    let mut predicates = reachable(cfg.invariants.clone());
    let behavior = reachable(roots);
    predicates.retain(|name| !behavior.contains(name));
    predicates
}

// A named domain used more than once also types state fields and generated
// helpers. Keep that name wherever it appears instead of inlining its arms.
pub(super) fn shared_domains(module: &TlaModule) -> HashSet<String> {
    let mut counts: HashMap<String, usize> = HashMap::new();
    for def in &module.defs {
        let mut names = HashMap::new();
        count_idents(&def.body, &mut names);
        for (name, n) in names {
            *counts.entry(name).or_default() += n;
        }
    }
    counts.into_iter().filter_map(|(n, c)| (c > 1).then_some(n)).collect()
}

fn count_idents(expr: &Expr, out: &mut HashMap<String, usize>) {
    if let ExprKind::Ident(n) = &expr.kind {
        *out.entry(n.clone()).or_default() += 1;
    }
    crate::emit::visit_expr_children(expr, &mut |child| count_idents(child, out));
}

impl Expander<'_> {
    pub(super) fn record_domain_test(&self, value: &Expr, set: &Expr) -> Option<Expr> {
        if !matches!(value.kind, ExprKind::Ident(_))
            || !self.simple_value(value)
            || self.bound.iter().any(|(n, _)| n == "Nat")
        {
            return None;
        }
        let mut budget = 128;
        let domain = self.expose_domain(set, 0, &mut budget)?;
        if domain == *set || !record_union(&domain) {
            return None;
        }
        // A shared named union also types state fields. Keep its name at a
        // state variable's top-level test instead of inlining alternatives.
        if matches!(&value.kind, ExprKind::Ident(n) if self.variables.iter().any(|v| v == n))
            && matches!(&set.kind, ExprKind::Ident(n) if self.shared_domains.contains(n))
            && matches!(domain.kind, ExprKind::Infix(InfixOp::Cup, ..))
            && flatten_cup(&domain).iter().any(|arm| !self.is_record_arm(arm))
        {
            return None;
        }
        // A quantified value can already have the type of just one arm.
        // Test it against the original alternatives, not their common type.
        if matches!(domain.kind, ExprKind::Infix(InfixOp::Cup, ..))
            && let arms = flatten_cup(&domain)
            && arms.iter().all(|arm| self.is_record_arm(arm))
        {
            let tests = arms.into_iter().map(|arm| infix(InfixOp::In, value, arm)).collect();
            return Some(Expr::new(ExprKind::DisjList(tests), value.span));
        }
        Some(infix(InfixOp::In, value, &domain))
    }

    fn is_record_arm(&self, arm: &Expr) -> bool {
        match &arm.kind {
            ExprKind::RecordSet(_) => true,
            ExprKind::Ident(n) => self.defs.get(n).is_some_and(|d| {
                !self.bound.iter().any(|(b, _)| b == n)
                    && !d.is_recursive
                    && d.params.is_empty()
                    && matches!(d.body.kind, ExprKind::RecordSet(_))
            }),
            _ => false,
        }
    }

    // Follow domain positions only. A function's keys and the operands of
    // an arbitrary operator may genuinely need to enumerate the set.
    fn expose_domain(&self, set: &Expr, depth: usize, budget: &mut usize) -> Option<Expr> {
        if depth >= MAX_DEPTH || *budget == 0 {
            return None;
        }
        *budget -= 1;
        let mut nested = |e: &Expr| self.expose_domain(e, depth + 1, budget);
        let kind = match &set.kind {
            ExprKind::NatSet => return Some(set.clone()),
            ExprKind::Ident(n) => {
                let d = self.defs.get(n)?;
                // A shared union of records types state fields and containers
                // as one tagged enum, tested structurally. Exposing it inside
                // `Seq(D)` or a codomain would retype the container to a fresh
                // enum per site. A union with a sentinel arm still needs its
                // alternatives, or its record fields would be enumerated.
                if depth > 0
                    && self.shared_domains.contains(n)
                    && matches!(d.body.kind, ExprKind::Infix(InfixOp::Cup, ..))
                    && flatten_cup(&d.body).iter().all(|arm| self.is_record_arm(arm))
                {
                    return None;
                }
                if d.is_recursive || !d.params.is_empty() || self.bound.iter().any(|(b, _)| b == n)
                {
                    return None;
                }
                let mut names = HashSet::new();
                free_idents(&d.body, &mut names);
                if self.bound.iter().any(|(b, _)| names.contains(b)) {
                    return None;
                }
                return nested(&d.body);
            }
            ExprKind::RecordSet(fields) => {
                let mut found = false;
                let mut fields = fields.clone();
                for (_, field) in &mut fields {
                    if let Some(dom) = nested(field) {
                        found = true;
                        *field = dom;
                    }
                }
                if !found {
                    return None;
                }
                ExprKind::RecordSet(fields)
            }
            ExprKind::Infix(InfixOp::Cup, left, right) => {
                let a = nested(left);
                let b = nested(right);
                if a.is_none() && b.is_none() {
                    return None;
                }
                return Some(infix(
                    InfixOp::Cup,
                    a.as_ref().unwrap_or(left),
                    b.as_ref().unwrap_or(right),
                ));
            }
            ExprKind::FuncSet { domain, codomain } => {
                ExprKind::FuncSet { domain: domain.clone(), codomain: Box::new(nested(codomain)?) }
            }
            ExprKind::Apply { callee, args }
                if self.builtin_seq
                    && matches!(&callee.kind, ExprKind::Ident(n) if n == "Seq")
                    && !self.bound.iter().any(|(n, _)| n == "Seq")
                    && let [elements] = args.as_slice() =>
            {
                ExprKind::Apply { callee: callee.clone(), args: vec![nested(elements)?] }
            }
            _ => return None,
        };
        Some(Expr::new(kind, set.span))
    }
}

fn record_union(d: &Expr) -> bool {
    match &d.kind {
        ExprKind::Infix(InfixOp::Cup, a, b) => {
            matches!(a.kind, ExprKind::RecordSet(_))
                || matches!(b.kind, ExprKind::RecordSet(_))
                || record_union(a)
                || record_union(b)
        }
        ExprKind::RecordSet(fs) => fs.iter().any(|(_, v)| record_union(v)),
        ExprKind::FuncSet { codomain, .. } => record_union(codomain),
        ExprKind::Apply { args, .. } => args.iter().any(record_union),
        _ => false,
    }
}
