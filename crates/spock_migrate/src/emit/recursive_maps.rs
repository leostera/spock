//! TLA+ can use the same recursive fold over maps with unrelated domains.
//! Inlining that fold would recurse forever. Give each direct caller its own
//! recursive definition and let inference solve the new signature instead.

use super::{Expr, ExprKind, HashMap, HashSet, TlaModule, Ty, TypeEnv, subst_expr};

pub(super) fn specialize(module: &TlaModule, env: &TypeEnv) -> Option<TlaModule> {
    let candidates: HashMap<_, _> = module
        .defs
        .iter()
        .filter_map(|d| {
            let sig = env.ops.get(&d.name)?;
            if !d.is_recursive
                || sig.is_action
                || sig.is_step_prop
                || sig.is_temporal
                || sig.uses_state
                || env.cfg_overrides.contains_key(&d.name)
                || !sig.params.iter().any(|(_, ty)| matches!(ty, Ty::Map(_, _)))
            {
                return None;
            }
            Some((&d.name, d))
        })
        .collect();
    if candidates.is_empty() {
        return None;
    }

    let mut used: HashSet<_> = module
        .defs
        .iter()
        .map(|d| d.name.clone())
        .chain(module.defs.iter().flat_map(|d| d.params.iter().map(|p| p.name.clone())))
        .chain(module.variables.iter().cloned())
        .chain(module.constants.iter().map(|c| c.name.clone()))
        .collect();
    let mut result = None;
    let mut seen = HashSet::new();
    for (i, caller) in module.defs.iter().enumerate() {
        // Only a direct call can be inspected without a local binding scope.
        if !caller.params.is_empty() || caller.is_recursive {
            continue;
        }
        let ExprKind::Apply { callee, args } = &caller.body.kind else {
            continue;
        };
        let ExprKind::Ident(name) = &callee.kind else {
            continue;
        };
        let Some(&def) = candidates.get(name) else {
            continue;
        };
        // Keep one caller on the original definition so its argument
        // types still have a source, regardless of declaration order.
        if seen.insert(name) {
            continue;
        }

        let mut fresh = format!("{name}For{}", caller.name);
        while !used.insert(fresh.clone()) {
            fresh.push('_');
        }
        let replacement = Expr::new(ExprKind::Ident(fresh.clone()), callee.span);
        let bindings = HashMap::from([(name.clone(), replacement.clone())]);
        let mut copy = def.clone();
        copy.name = fresh;
        copy.body = subst_expr(&def.body, &bindings);
        let out = result.get_or_insert_with(|| module.clone());
        out.defs[i].body.kind =
            ExprKind::Apply { callee: Box::new(replacement), args: args.clone() };
        out.defs.push(copy);
    }
    result
}

/// Sharing a single signature for Put(files, key, value) would equate
/// the value types of otherwise independent state maps. Clone the helper
/// definition so arguments retain their original evaluation order.
pub(super) fn state_calls(module: &TlaModule, env: &TypeEnv) -> Option<TlaModule> {
    use super::{free_idents, to_snake, visit_expr_children};
    use std::collections::{BTreeMap, BTreeSet};

    let maps: HashSet<_> = env
        .vars
        .iter()
        .filter_map(|(v, t)| matches!(t, Ty::Map(..)).then_some(v.as_str()))
        .collect();
    if maps.len() < 2 || !env.cfg_overrides.is_empty() {
        return None;
    }
    let helpers: HashMap<_, _> = module
        .defs
        .iter()
        .filter_map(|d| {
            let sig = env.ops.get(&d.name)?;
            if d.is_recursive
                || sig.is_action
                || sig.is_step_prop
                || sig.is_temporal
                || sig.uses_state
                || d.params.iter().any(|p| p.arity != 0)
                || !matches!(sig.params.first(), Some((_, Ty::Map(..))))
            {
                return None;
            }
            Some((d.name.as_str(), d))
        })
        .collect();
    if helpers.is_empty() {
        return None;
    }

    fn calls(e: &Expr, maps: &HashSet<&str>, out: &mut BTreeMap<String, BTreeSet<String>>) {
        if let ExprKind::Apply { callee, args } = &e.kind
            && let ExprKind::Ident(op) = &callee.kind
            && let Some(Expr { kind: ExprKind::Ident(n), .. }) = args.first()
            && maps.contains(n.as_str())
        {
            out.entry(op.clone()).or_default().insert(n.clone());
        }
        visit_expr_children(e, &mut |c| calls(c, maps, out));
    }

    let mut used: HashSet<_> = module
        .variables
        .iter()
        .cloned()
        .chain(module.constants.iter().map(|c| c.name.clone()))
        .collect();
    for d in &module.defs {
        used.insert(d.name.clone());
        used.extend(d.params.iter().map(|p| p.name.clone()));
        free_idents(&d.body, &mut used);
    }
    for a in &module.assumes {
        free_idents(&a.expr, &mut used)
    }
    let mut used: HashSet<_> = used.iter().map(|n| to_snake(n)).collect();
    let mut first = HashMap::new();
    let mut aliases: HashMap<(String, String), String> = HashMap::new();
    let mut copies = HashMap::<String, Vec<_>>::new();
    let mut out = None;
    for (i, caller) in module.defs.iter().enumerate() {
        let mut sites = BTreeMap::new();
        calls(&caller.body, &maps, &mut sites);
        let mut replacements = HashMap::new();
        for (name, vars) in sites {
            let Some(&source) = helpers.get(name.as_str()) else { continue };
            // Keep an unambiguous specialization per caller. Use the
            // original definition for the first state map.
            if vars.len() != 1 || caller.params.iter().any(|p| p.name == name) {
                continue;
            }
            let var = vars.into_iter().next()?;
            if *first.entry(name.clone()).or_insert_with(|| var.clone()) == var {
                continue;
            }
            let alias = aliases.entry((name.clone(), var)).or_insert_with_key(|(name, var)| {
                let mut copy = source.clone();
                copy.name = format!("{name}For{var}");
                let mut serial = 0;
                while !used.insert(to_snake(&copy.name)) {
                    serial += 1;
                    copy.name = format!("{name}For{var}{serial}");
                }
                let key = copy.name.clone();
                copies.entry(name.clone()).or_default().push(copy);
                key
            });
            replacements.insert(name, Expr::new(ExprKind::Ident(alias.clone()), caller.span));
        }
        if !replacements.is_empty() {
            out.get_or_insert_with(|| module.clone()).defs[i].body =
                subst_expr(&caller.body, &replacements);
        }
    }
    let mut out = out?;
    // Introduce each new signature alongside its original definition.
    // Otherwise an earlier caller can fix an empty map <<>> to Seq<Int>
    // before the callee's function override supplies the map constraint.
    out.defs = out
        .defs
        .into_iter()
        .flat_map(|d| {
            let copies = copies.remove(&d.name).unwrap_or_default();
            std::iter::once(d).chain(copies)
        })
        .collect();
    Some(out)
}
