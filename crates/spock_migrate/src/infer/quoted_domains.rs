//! Whether configured quoted strings can use separate closed enum storage.
use std::collections::{HashMap, HashSet};

use crate::ast::{Expr, ExprKind, OpDef};
use crate::cfg::{AssignKind, CfgVal, TlcConfig};

use super::extract_string_set;

/// Whether a configured override resolves to a single string literal,
/// following nullary operator aliases. Such a scalar has the same storage
/// needs as `C = ""` in the `.cfg`.
fn scalar_string(expr: &Expr, defs: &HashMap<String, &OpDef>) -> bool {
    fn rec(
        expr: &Expr,
        defs: &HashMap<String, &OpDef>,
        seen: &mut HashSet<String>,
        depth: usize,
    ) -> bool {
        if depth > 32 {
            return false;
        }
        match &expr.kind {
            ExprKind::Str(_) => true,
            ExprKind::Ident(name) => {
                if !seen.insert(name.clone()) {
                    return false;
                }
                let Some(def) = defs.get(name.as_str()) else { return false };
                def.params.is_empty() && rec(&def.body, defs, seen, depth + 1)
            }
            ExprKind::If { cond, then_br, else_br } => {
                let ExprKind::Bool(test) = cond.kind else { return false };
                rec(if test { then_br } else { else_br }, defs, seen, depth + 1)
            }
            _ => false,
        }
    }
    rec(expr, defs, &mut HashSet::new(), 0)
}

/// String literals that live in the module itself (not the .cfg) can join a
/// configured string set: a nullary string helper such as `controlKey ==
/// "controlKey"`, or an inline set literal that overlaps a configured set
/// but also holds values outside it. Closed enums cannot hold those.
fn module_widens_string_sets(
    defs: &HashMap<String, &OpDef>,
    sets: &[HashSet<String>],
) -> (bool, bool) {
    let mut scalar_def = false;
    let mut widen = false;
    for def in defs.values() {
        if def.params.is_empty() && scalar_string(&def.body, defs) {
            scalar_def = true;
        }
        // Only an all-string set literal is a domain; a mixed literal such as
        // {"Prepared"} plus a variable is not. Walk top-level set literals.
        let mut stack: Vec<&Expr> = vec![&def.body];
        while let Some(e) = stack.pop() {
            match &e.kind {
                ExprKind::SetLit(items) => {
                    let strs: Vec<&str> = items
                        .iter()
                        .filter_map(|it| match &it.kind {
                            ExprKind::Str(s) => Some(s.as_str()),
                            _ => None,
                        })
                        .collect();
                    if strs.len() == items.len() && !strs.is_empty() {
                        let members: HashSet<&str> = strs.iter().copied().collect();
                        for set in sets {
                            let overlaps = set.iter().any(|s| members.contains(s.as_str()));
                            let inside = members.iter().all(|s| set.contains(*s));
                            if overlaps && !inside {
                                widen = true;
                            }
                        }
                    }
                    for it in items {
                        stack.push(it);
                    }
                }
                ExprKind::RecordLit(fs) | ExprKind::RecordSet(fs) => {
                    for (_, v) in fs {
                        stack.push(v);
                    }
                }
                ExprKind::Prefix(_, x) | ExprKind::Postfix(_, x) | ExprKind::FieldAccess(x, _) => {
                    stack.push(x)
                }
                ExprKind::Infix(_, a, b) => {
                    stack.push(a);
                    stack.push(b);
                }
                ExprKind::Apply { callee, args } => {
                    stack.push(callee);
                    stack.extend(args.iter());
                }
                ExprKind::FuncApply { base, args } => {
                    stack.push(base);
                    stack.extend(args.iter());
                }
                ExprKind::ConjList(xs) | ExprKind::DisjList(xs) | ExprKind::TupleLit(xs) => {
                    stack.extend(xs.iter());
                }
                ExprKind::Quant { bounds, body, .. }
                | ExprKind::SetMap { bounds, expr: body }
                | ExprKind::FuncLit { bounds, body } => {
                    for b in bounds {
                        stack.push(&b.domain);
                    }
                    stack.push(body);
                }
                ExprKind::SetFilter { bound, filter } => {
                    stack.push(&bound.domain);
                    stack.push(filter);
                }
                ExprKind::Choose { domain, body, .. } => {
                    if let Some(d) = domain {
                        stack.push(d);
                    }
                    stack.push(body);
                }
                ExprKind::If { cond, then_br, else_br } => {
                    stack.push(cond);
                    stack.push(then_br);
                    stack.push(else_br);
                }
                ExprKind::Case { arms, other } => {
                    for (g, v) in arms {
                        stack.push(g);
                        stack.push(v);
                    }
                    if let Some(o) = other {
                        stack.push(o);
                    }
                }
                ExprKind::Let { defs, body } => {
                    for d in defs {
                        stack.push(&d.body);
                    }
                    stack.push(body);
                }
                ExprKind::Except { base, updates } => {
                    stack.push(base);
                    for u in updates {
                        stack.push(&u.value);
                    }
                }
                _ => {}
            }
        }
    }
    (scalar_def, widen)
}

/// A string enum cannot hold a string outside its closed membership set.
/// Equal or overlapping configured sets, and a configured scalar string,
/// can inhabit the same field, map, or operator call. Those flows need
/// TLA+ strings; membership checks against the constants stay exact.
pub(super) fn compatible(cfg: &TlcConfig, defs: &HashMap<String, &OpDef>) -> bool {
    let mut sets: Vec<HashSet<String>> = Vec::new();
    let mut scalar = false;
    for assignment in &cfg.constants {
        if assignment.module.is_some() && assignment.name != "Nat" {
            continue;
        }
        match &assignment.kind {
            AssignKind::Value(CfgVal::Str(_)) => scalar = true,
            AssignKind::Value(CfgVal::Set(items)) => {
                let mut values = HashSet::new();
                for item in items {
                    let CfgVal::Str(value) = item else {
                        values.clear();
                        break;
                    };
                    values.insert(value.clone());
                }
                if !values.is_empty() {
                    sets.push(values);
                }
            }
            AssignKind::Value(_) => {}
            AssignKind::Override(target) => {
                let Some(def) = defs.get(target) else { continue };
                if let Some(values) = extract_string_set(&def.body, defs) {
                    sets.push(values.into_iter().collect());
                } else if scalar_string(&def.body, defs) {
                    scalar = true;
                }
            }
        }
    }
    if !sets.is_empty() {
        let (scalar_def, widen) = module_widens_string_sets(defs, &sets);
        if scalar_def || widen {
            scalar = true;
        }
    }
    if scalar && !sets.is_empty() {
        return false;
    }
    for (i, left) in sets.iter().enumerate() {
        if sets[..i].iter().any(|right| !left.is_disjoint(right)) {
            return false;
        }
    }
    true
}
