//! TLC's model-value type is a property of the configured atom (A_1),
//! independent of the constant that names it or the variable holding it.

use super::{Emitter, Expr, ExprKind, HashSet, InfixOp, PrefixOp, Scope, Ty, fresh_local_name};
use crate::cfg::{AssignKind, CfgVal};
use std::collections::{BTreeMap, HashMap};

// An empty list means that the entire carrier has this one tag.
type Tags = BTreeMap<char, Vec<String>>;

#[derive(Default)]
pub(super) struct ModelTypes(HashMap<String, Tags>);

fn atom_tag(atom: &str) -> char {
    match atom.as_bytes() {
        [tag, b'_', _, ..] => *tag as char,
        _ => '\0',
    }
}

impl ModelTypes {
    pub(super) fn collect(em: &Emitter<'_>, used: &HashSet<String>) -> Self {
        let mut groups = Self::default();
        let mut renamed = HashMap::new();
        for item in &em.cfg.constants {
            if let AssignKind::Value(CfgVal::ModelValue(atom)) = &item.kind
                && item.module.is_none()
                && let Some(info) = em.env.consts.get(&item.name)
                && let Ty::Atom(carrier) = &info.ty
            {
                // Aliases can rename a member even when the constant itself
                // is unused. Keep the correspondence local to its carrier.
                if let Some(name) = &info.model_value
                    && name != atom
                {
                    renamed.insert((carrier, atom), name);
                }
                let tag = atom_tag(atom);
                if tag == '\0' || em.is_unused_bare_mv_const(info, used) {
                    continue;
                }
                groups
                    .0
                    .entry(carrier.clone())
                    .or_default()
                    .entry(tag)
                    .or_default()
                    .push(info.spock_name.clone());
            }
        }
        // A set in the configuration can introduce atoms without
        // declaring individual constants. Use a static tag only for a
        // carrier that still consists of exactly this configured set.
        for item in &em.cfg.constants {
            if let AssignKind::Value(CfgVal::Set(values)) = &item.kind
                && item.module.is_none()
                && let Some(info) = em.env.atom_types.get(&item.name)
                && let Some(CfgVal::ModelValue(first)) = values.first()
                && values.len() == info.model_atoms.len()
                && values.iter().zip(&info.model_atoms).all(|(value, name)| {
                    matches!(value, CfgVal::ModelValue(raw)
                        if atom_tag(raw) == atom_tag(first)
                            && renamed.get(&(&info.spock_name, raw)).copied().unwrap_or(raw) == name)
                })
            {
                groups.0.insert(info.spock_name.clone(), BTreeMap::from([(atom_tag(first), vec![])]));
            }
        }
        // Ordinary models have no extra work at comparison sites.
        let mut tags = groups.0.values().flat_map(|m| m.keys()).filter(|&&k| k != '\0');
        if tags.next().is_none_or(|first| tags.all(|t| t == first)) {
            return Self::default();
        }
        groups
    }
}

fn tag(value: &str, groups: &Tags) -> String {
    let mut code = String::new();
    for (kind, ids) in groups {
        if ids.is_empty() {
            return (*kind as u32).to_string();
        }
        let test = ids.iter().map(|id| format!("{value} == {id}")).collect::<Vec<_>>().join(" || ");
        code.push_str(&format!("if {test} {{ {} }} else ", *kind as u32));
    }
    code + "{ 0 }"
}

impl ModelTypes {
    // Return a custom comparison only where the native one can miss a type
    // error. Tuple equality demands fields left to right, stopping at the first
    // mismatch. Constructing a tuple still evaluates every field.
    fn checked_equality(
        &self,
        left: &str,
        lhs: &Ty,
        right: &str,
        rhs: &Ty,
        scope: &Scope,
    ) -> Option<String> {
        if let (Ty::Tuple(fields), Ty::Tuple(other)) = (lhs, rhs) {
            if fields != other || fields.len() < 2 {
                return None;
            }
            let mut checked = false;
            let mut tests = vec![];
            for (i, ty) in fields.iter().enumerate() {
                let a = format!("{left}.{i}");
                let b = format!("{right}.{i}");
                if let Some(test) = self.checked_equality(&a, ty, &b, ty, scope) {
                    tests.push(test);
                    checked = true;
                } else {
                    tests.push(format!("{a} == {b}"));
                }
            }
            return checked.then(|| format!("({})", tests.join(" && ")));
        }
        let (Ty::Atom(a), Ty::Atom(b)) = (lhs, rhs) else { return None };
        let (left_tags, right_tags) = (self.0.get(a)?, self.0.get(b)?);
        if !left_tags.keys().any(|&x| x != '\0' && right_tags.keys().any(|&y| y != '\0' && x != y))
        {
            return None;
        }
        let l = fresh_local_name("_lhs_tag", scope);
        let r = fresh_local_name("_rhs_tag", scope);
        let same = if a == b { format!("{left} == {right}") } else { "false".into() };
        Some(format!(
            "{{ let {l} = {}; let {r} = {}; \
             if {l} == 0 || {r} == 0 || {l} == {r} \
             {{ {same} }} else {{ choose _incompatible_model_values in {{true}} {{ false }} }} }}",
            tag(left, left_tags),
            tag(right, right_tags)
        ))
    }
}

fn singleton(expr: &Expr) -> Option<&Expr> {
    if let ExprKind::SetLit(items) = &expr.kind
        && let [one] = items.as_slice()
    {
        Some(one)
    } else {
        None
    }
}

impl Emitter<'_> {
    // A local or an inferred String can still represent an atom. Only
    // fold a direct, unambiguous binding from the source configuration.
    fn configured_value(&self, expr: &Expr, scope: &Scope) -> Option<&CfgVal> {
        let ExprKind::Ident(name) = &expr.kind else { return None };
        if scope.locals.contains_key(name)
            || scope.temporal_vars.contains_key(name)
            || self.env.vars.contains_key(name)
        {
            return None;
        }
        let mut bindings = self.cfg.constants.iter().filter(|a| a.name == *name);
        let binding = bindings.next()?;
        if binding.module.is_some() || bindings.next().is_some() {
            return None;
        }
        match &binding.kind {
            AssignKind::Value(value) => Some(value),
            AssignKind::Override(_) => None,
        }
    }

    pub(super) fn model_comparison(
        &mut self,
        op: &InfixOp,
        lhs: &Expr,
        rhs: &Expr,
        scope: &Scope,
    ) -> Option<String> {
        // "X" and the untyped model value X are distinct. A typed
        // model value instead raises an error when the test is demanded.
        // Do not assume the comparison order of a heterogeneous set.
        if matches!(op, InfixOp::In | InfixOp::NotIn)
            && (matches!(lhs.kind, ExprKind::Str(_))
                || matches!(self.configured_value(lhs, scope), Some(CfgVal::Str(_))))
            && let Some(CfgVal::Set(items)) = self.configured_value(rhs, scope)
            && let Some(CfgVal::ModelValue(first)) = items.first()
            && items.iter().all(|v| {
                matches!(v, CfgVal::ModelValue(atom)
                if atom_tag(atom) == atom_tag(first))
            })
        {
            return Some(if atom_tag(first) == '\0' {
                matches!(op, InfixOp::NotIn).to_string()
            } else {
                "choose _incompatible_model_values in {true} { false }".into()
            });
        }
        // TLC compares an untyped model value unequal to every set. A
        // typed one instead raises a comparison error. Use the configured
        // spelling, since a renamed atom may acquire or lose an underscore.
        if matches!(op, InfixOp::Eq | InfixOp::Neq) {
            for (value, set) in [(lhs, rhs), (rhs, lhs)] {
                if let ExprKind::SetLit(items) = &set.kind
                    && let ExprKind::Ident(name) = &value.kind
                    && !scope.locals.contains_key(name)
                    && matches!(self.guess_expr_ty(value, scope), Some(Ty::Atom(_)))
                    && let Some(atom) = self.cfg.constants.iter().find_map(|c| match &c.kind {
                        AssignKind::Value(CfgVal::ModelValue(atom))
                            if c.module.is_none() && c.name == *name =>
                        {
                            Some(atom)
                        }
                        _ => None,
                    })
                {
                    let answer = if atom_tag(atom) == '\0' {
                        matches!(op, InfixOp::Neq).to_string()
                    } else {
                        "choose _incompatible_model_values in {true} { false }".into()
                    };
                    if items.is_empty() {
                        return Some(answer);
                    }
                    // Construct the set even if the comparison is known.
                    let set = self.emit_set_value(set, scope);
                    return Some(format!("(({set}, {answer}).1)"));
                }
            }
        }
        if self.model_types.0.is_empty() {
            return None;
        }
        // A singleton subset test probes the right-hand set. Conversely,
        // adding a singleton to a literal probes the left-hand set before
        // inserting. Neither can sort the candidates before the first hit.
        let insert = matches!(op, InfixOp::Cup);
        let (probe, candidates) = match (op, &rhs.kind) {
            (InfixOp::In | InfixOp::NotIn, ExprKind::Prefix(PrefixOp::Powerset, domain)) => {
                (singleton(lhs)?, domain.as_ref())
            }
            (InfixOp::SubsetEq, _) => (singleton(lhs)?, rhs),
            (InfixOp::Cup, _) => (singleton(rhs)?, lhs),
            _ => (lhs, rhs),
        };
        let operands = match (op, &candidates.kind) {
            (InfixOp::Eq | InfixOp::Neq, _) => std::slice::from_ref(candidates),
            (
                InfixOp::In | InfixOp::NotIn | InfixOp::SubsetEq | InfixOp::Cup,
                ExprKind::SetLit(items),
            ) => items,
            _ => return None,
        };
        let ty = self.guess_expr_ty(probe, scope)?;
        if !matches!(ty, Ty::Atom(_) | Ty::Tuple(_)) {
            return None;
        }
        let left = fresh_local_name("_model_lhs", scope);
        let mut checked = false;
        let mut bindings = vec![];
        let mut tests = vec![];
        for (i, e) in operands.iter().enumerate() {
            let other = self.guess_expr_ty(e, scope)?;
            // Distinct carriers may require a heterogeneous sum representation.
            if insert && ty != other {
                return None;
            }
            let name = fresh_local_name(&format!("_model_rhs_{i}"), scope);
            if let Some(test) = self.model_types.checked_equality(&left, &ty, &name, &other, scope)
            {
                tests.push(test);
                checked = true;
            } else if ty == other {
                tests.push(format!("{left} == {name}"));
            } else if let (Ty::Atom(a), Ty::Atom(b)) = (&ty, &other)
                && self.model_types.0.contains_key(a)
                && self.model_types.0.contains_key(b)
            {
                tests.push("false".into());
            } else {
                return None;
            }
            bindings.push((name, other));
        }
        if !checked {
            return None;
        }
        // Bind all members before the first comparison, even if it will hit.
        let mut body = String::from("{ ");
        let probe_binding = format!("let {left} = {}; ", self.emit_expr(probe, scope, Some(&ty)));
        if !insert {
            body.push_str(&probe_binding);
        }
        for (e, (name, other)) in operands.iter().zip(&bindings) {
            body.push_str(&format!("let {name} = {}; ", self.emit_expr(e, scope, Some(other))));
        }
        let tests = tests.join(" || ");
        if insert {
            let set = fresh_local_name("_model_set", scope);
            let members =
                bindings.iter().map(|(name, _)| name.as_str()).collect::<Vec<_>>().join(", ");
            return Some(format!(
                "{body}{probe_binding}let {set} = {{{members}}}; if {tests} {{ {set} }} else {{ {set} | {{{left}}} }} }}"
            ));
        }
        let negate = if matches!(op, InfixOp::Neq | InfixOp::NotIn) { "!" } else { "" };
        Some(format!("{body}{negate}({tests}) }}"))
    }
}
