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
