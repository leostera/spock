//! Structural diff between two lowered `spock_ir::Program`s.
//!
//! Compares state fields, actions (including `any` arms and `require`/`if` guards), model
//! properties (assumptions, invariants, step properties, temporal properties), and constants.

use std::collections::{BTreeMap, BTreeSet};

use serde::{Deserialize, Serialize};
use spock_ir::{
    Action, BinOp, Domain, Expr, ExprKind, Local, PathStep, Pattern, Program, Step, Ty, Type,
    TypeDefKind, UnOp,
};

#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct StructuralDiff {
    pub fields: NameChangeDiff,
    pub actions: ActionsDiff,
    pub properties: AddedRemovedDiff,
    pub consts: NameChangeDiff,
}

#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct NameChangeDiff {
    pub added: Vec<String>,
    pub removed: Vec<String>,
    pub changed: Vec<String>,
}

#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct AddedRemovedDiff {
    pub added: Vec<String>,
    pub removed: Vec<String>,
}

#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct ActionsDiff {
    pub added: Vec<String>,
    pub removed: Vec<String>,
    pub changed: Vec<ActionChange>,
}

#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct ActionChange {
    pub name: String,
    pub arms_added: Vec<String>,
    pub arms_removed: Vec<String>,
    pub guard_changed: Vec<String>,
}

impl StructuralDiff {
    pub fn is_empty(&self) -> bool {
        self.fields.added.is_empty()
            && self.fields.removed.is_empty()
            && self.fields.changed.is_empty()
            && self.actions.added.is_empty()
            && self.actions.removed.is_empty()
            && self.actions.changed.is_empty()
            && self.properties.added.is_empty()
            && self.properties.removed.is_empty()
            && self.consts.added.is_empty()
            && self.consts.removed.is_empty()
            && self.consts.changed.is_empty()
    }
}

/// Computes the structural diff from `a` (old) to `b` (new).
pub fn structural_diff(a: &Program, b: &Program) -> StructuralDiff {
    StructuralDiff {
        fields: diff_fields(a, b),
        actions: diff_actions(a, b),
        properties: diff_properties(a, b),
        consts: diff_consts(a, b),
    }
}

fn diff_fields(a: &Program, b: &Program) -> NameChangeDiff {
    let fields_of = |p: &Program| -> BTreeMap<String, String> {
        if p.types.is_empty() {
            return BTreeMap::new();
        }
        p.state_fields().iter().map(|f| (f.name.clone(), show_ty(p, f.ty))).collect()
    };
    diff_string_maps(&fields_of(a), &fields_of(b))
}

fn diff_consts(a: &Program, b: &Program) -> NameChangeDiff {
    let collect = |p: &Program| -> BTreeMap<String, String> {
        p.consts
            .iter()
            .filter(|c| !is_synthetic_const(&c.name))
            .map(|c| {
                let ty = show_ty(p, c.ty);
                let val = match &c.value {
                    Some(expr) => show_expr(p, &c.locals, expr),
                    None => "<abstract>".to_owned(),
                };
                (c.name.clone(), format!("{ty} = {val}"))
            })
            .collect()
    };
    diff_string_maps(&collect(a), &collect(b))
}

fn is_synthetic_const(name: &str) -> bool {
    // Front-end generated range bounds or internal constants often have empty or `$`/`__` names.
    name.is_empty() || name.starts_with('$') || name.starts_with("__")
}

fn diff_properties(a: &Program, b: &Program) -> AddedRemovedDiff {
    let collect = |p: &Program| -> BTreeSet<String> {
        let mut set = BTreeSet::new();
        for &id in &p.model.assumptions {
            set.insert(p.fns[id.index()].name.clone());
        }
        for &id in &p.model.invariants {
            set.insert(p.fns[id.index()].name.clone());
        }
        for &id in &p.model.step_properties {
            set.insert(p.fns[id.index()].name.clone());
        }
        for prop in &p.model.properties {
            set.insert(prop.name.clone());
        }
        set
    };
    let a_set = collect(a);
    let b_set = collect(b);
    AddedRemovedDiff {
        added: b_set.difference(&a_set).cloned().collect(),
        removed: a_set.difference(&b_set).cloned().collect(),
    }
}

fn diff_actions(a: &Program, b: &Program) -> ActionsDiff {
    let a_map: BTreeMap<&str, &Action> =
        a.actions.iter().map(|act| (act.name.as_str(), act)).collect();
    let b_map: BTreeMap<&str, &Action> =
        b.actions.iter().map(|act| (act.name.as_str(), act)).collect();

    let added: Vec<String> =
        b_map.keys().filter(|k| !a_map.contains_key(*k)).map(|k| (*k).to_owned()).collect();
    let removed: Vec<String> =
        a_map.keys().filter(|k| !b_map.contains_key(*k)).map(|k| (*k).to_owned()).collect();

    let mut changed = Vec::new();
    for (&name, &act_a) in &a_map {
        let Some(&act_b) = b_map.get(name) else { continue };
        let body_a = show_step(a, &act_a.locals, &act_a.body);
        let body_b = show_step(b, &act_b.locals, &act_b.body);
        if body_a == body_b {
            continue;
        }
        let arms_a = extract_arms(a, &act_a.locals, &act_a.body);
        let arms_b = extract_arms(b, &act_b.locals, &act_b.body);
        let arms_added: Vec<String> = arms_b.difference(&arms_a).cloned().collect();
        let arms_removed: Vec<String> = arms_a.difference(&arms_b).cloned().collect();

        let guards_a = extract_guards(a, &act_a.locals, &act_a.body);
        let guards_b = extract_guards(b, &act_b.locals, &act_b.body);
        let guard_changed = diff_guards(&guards_a, &guards_b);

        changed.push(ActionChange {
            name: name.to_owned(),
            arms_added,
            arms_removed,
            guard_changed,
        });
    }

    ActionsDiff { added, removed, changed }
}

fn diff_string_maps(a: &BTreeMap<String, String>, b: &BTreeMap<String, String>) -> NameChangeDiff {
    let added = b.keys().filter(|k| !a.contains_key(*k)).cloned().collect();
    let removed = a.keys().filter(|k| !b.contains_key(*k)).cloned().collect();
    let changed =
        a.iter().filter_map(|(k, va)| b.get(k).filter(|vb| *vb != va).map(|_| k.clone())).collect();
    NameChangeDiff { added, removed, changed }
}

/// Extracts named arms (disjunctive branches in `Step::Any` or `Step::Match`) from an action body.
fn extract_arms(p: &Program, locals: &[Local], step: &Step) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    collect_arms(p, locals, step, &mut out);
    out
}

fn collect_arms(p: &Program, locals: &[Local], step: &Step, out: &mut BTreeSet<String>) {
    match step {
        Step::Any(branches) => {
            for (i, branch) in branches.iter().enumerate() {
                if let Some(label) = arm_label(p, branch) {
                    out.insert(label);
                } else {
                    out.insert(format!("arm#{i}"));
                }
            }
        }
        Step::Match { arms, .. } => {
            for (pat, _) in arms {
                out.insert(show_pattern(p, locals, pat));
            }
        }
        Step::Let { then, .. } | Step::OneOf { then, .. } => {
            collect_arms(p, locals, then, out);
        }
        Step::If { then, otherwise, .. } => {
            collect_arms(p, locals, then, out);
            collect_arms(p, locals, otherwise, out);
        }
        Step::Bind { action, then, .. } => {
            out.insert(p.actions[action.index()].name.clone());
            collect_arms(p, locals, then, out);
        }
        Step::Yield(_) | Step::Stop | Step::Random { .. } => {}
    }
}

fn arm_label(p: &Program, step: &Step) -> Option<String> {
    match step {
        Step::Bind { action, .. } => Some(p.actions[action.index()].name.clone()),
        Step::Let { then, .. } | Step::OneOf { then, .. } => arm_label(p, then),
        Step::If { then, otherwise, .. } if matches!(otherwise.as_ref(), Step::Stop) => {
            arm_label(p, then)
        }
        _ => None,
    }
}

/// Extracts all guard expressions (`require c` and `if c`) in preorder from a step tree.
fn extract_guards(p: &Program, locals: &[Local], step: &Step) -> Vec<String> {
    let mut guards = Vec::new();
    for node in step.nodes() {
        if let Step::If { cond, .. } = node {
            guards.push(show_expr(p, locals, cond));
        }
    }
    guards
}

fn diff_guards(a: &[String], b: &[String]) -> Vec<String> {
    let a_set: BTreeSet<&String> = a.iter().collect();
    let b_set: BTreeSet<&String> = b.iter().collect();
    let removed: Vec<&String> = a.iter().filter(|g| !b_set.contains(g)).collect();
    let added: Vec<&String> = b.iter().filter(|g| !a_set.contains(g)).collect();
    if removed.len() == added.len() && !removed.is_empty() {
        removed.iter().zip(added.iter()).map(|(old, new)| format!("{old} -> {new}")).collect()
    } else {
        let mut out = Vec::new();
        for g in removed {
            out.push(format!("- {g}"));
        }
        for g in added {
            out.push(format!("+ {g}"));
        }
        out
    }
}

fn show_ty(p: &Program, ty: Ty) -> String {
    match p.ty(ty) {
        Type::Bool => "Bool".to_owned(),
        Type::Int => "Int".to_owned(),
        Type::Nat => "Nat".to_owned(),
        Type::Rational => "Rational".to_owned(),
        Type::Char => "Char".to_owned(),
        Type::String => "String".to_owned(),
        Type::BitVec(bv) => format!("{bv:?}"),
        Type::Float(fl) => format!("{fl:?}"),
        Type::Range { lo, hi } => {
            let lo_s = const_summary(p, *lo);
            let hi_s = const_summary(p, *hi);
            format!("{lo_s}..={hi_s}")
        }
        Type::Def(id) => p.def(*id).name.clone(),
        Type::Set(inner) => format!("Set<{}>", show_ty(p, *inner)),
        Type::Seq(inner) => format!("Seq<{}>", show_ty(p, *inner)),
        Type::Map(k, v) => format!("Map<{}, {}>", show_ty(p, *k), show_ty(p, *v)),
        Type::Tuple(items) => {
            let parts: Vec<String> = items.iter().map(|t| show_ty(p, *t)).collect();
            format!("({})", parts.join(", "))
        }
    }
}

fn const_summary(p: &Program, id: spock_ir::ConstId) -> String {
    let c = &p.consts[id.index()];
    if let Some(expr) = &c.value { show_expr(p, &c.locals, expr) } else { c.name.clone() }
}

fn show_step(p: &Program, locals: &[Local], step: &Step) -> String {
    match step {
        Step::Yield(expr) => format!("yield({})", show_expr(p, locals, expr)),
        Step::Stop => "stop".to_owned(),
        Step::Let { local, value, then } => format!(
            "let {} = {}; {}",
            local_name(locals, *local),
            show_expr(p, locals, value),
            show_step(p, locals, then)
        ),
        Step::OneOf { local, domain, then } => format!(
            "any {} in {} {{ {} }}",
            local_name(locals, *local),
            show_domain(p, locals, domain),
            show_step(p, locals, then)
        ),
        Step::Any(branches) => {
            let parts: Vec<String> = branches.iter().map(|b| show_step(p, locals, b)).collect();
            format!("any {{ {} }}", parts.join(", "))
        }
        Step::If { cond, then, otherwise } => {
            if matches!(otherwise.as_ref(), Step::Stop) {
                format!("require {}; {}", show_expr(p, locals, cond), show_step(p, locals, then))
            } else {
                format!(
                    "if {} {{ {} }} else {{ {} }}",
                    show_expr(p, locals, cond),
                    show_step(p, locals, then),
                    show_step(p, locals, otherwise)
                )
            }
        }
        Step::Match { scrutinee, arms } => {
            let parts: Vec<String> = arms
                .iter()
                .map(|(pat, body)| {
                    format!("{} => {}", show_pattern(p, locals, pat), show_step(p, locals, body))
                })
                .collect();
            format!("match {} {{ {} }}", show_expr(p, locals, scrutinee), parts.join(", "))
        }
        Step::Bind { local, action, args, then } => {
            let arg_s: Vec<String> = args.iter().map(|a| show_expr(p, locals, a)).collect();
            format!(
                "bind {} = {}({}); {}",
                local_name(locals, *local),
                p.actions[action.index()].name,
                arg_s.join(", "),
                show_step(p, locals, then)
            )
        }
        Step::Random { local, domain, outcome } => format!(
            "random {} in {} {{ {} }}",
            local_name(locals, *local),
            show_domain(p, locals, domain),
            show_expr(p, locals, outcome)
        ),
    }
}

fn show_domain(p: &Program, locals: &[Local], domain: &Domain) -> String {
    match domain {
        Domain::Set(e) => show_expr(p, locals, e),
        Domain::Type(ty) => show_ty(p, *ty),
    }
}

fn show_pattern(p: &Program, locals: &[Local], pat: &Pattern) -> String {
    match pat {
        Pattern::Wild => "_".to_owned(),
        Pattern::Bind(id) => local_name(locals, *id),
        Pattern::Bool(b) => b.to_string(),
        Pattern::Int(n) => n.to_string(),
        Pattern::Atom(ty, idx) => match &p.def(*ty).kind {
            TypeDefKind::Atoms(atoms) => atoms
                .get(*idx as usize)
                .cloned()
                .unwrap_or_else(|| format!("{}#{idx}", p.def(*ty).name)),
            _ => format!("{}#{idx}", p.def(*ty).name),
        },
        Pattern::Ctor(ty, idx, args) => {
            let name = match &p.def(*ty).kind {
                TypeDefKind::Variant(ctors) => ctors
                    .get(*idx as usize)
                    .map(|c| c.name.clone())
                    .unwrap_or_else(|| format!("{}#{idx}", p.def(*ty).name)),
                _ => format!("{}#{idx}", p.def(*ty).name),
            };
            if args.is_empty() {
                name
            } else {
                let parts: Vec<String> = args.iter().map(|a| show_pattern(p, locals, a)).collect();
                format!("{name}({})", parts.join(", "))
            }
        }
        Pattern::Struct(ty, fields) => {
            let parts: Vec<String> = fields.iter().map(|f| show_pattern(p, locals, f)).collect();
            format!("{} {{ {} }}", p.def(*ty).name, parts.join(", "))
        }
        Pattern::Tuple(items) => {
            let parts: Vec<String> = items.iter().map(|i| show_pattern(p, locals, i)).collect();
            format!("({})", parts.join(", "))
        }
        Pattern::Or(alts) => {
            let parts: Vec<String> = alts.iter().map(|a| show_pattern(p, locals, a)).collect();
            parts.join(" | ")
        }
        Pattern::BitVec(bv) => bv.to_string(),
        Pattern::Float(fl) => fl.to_string(),
        Pattern::Rational(r) => r.to_string(),
        Pattern::Char(c) => format!("{c:?}"),
        Pattern::Str(s) => format!("{s:?}"),
    }
}

fn show_expr(p: &Program, locals: &[Local], expr: &Expr) -> String {
    match &expr.kind {
        ExprKind::Bool(b) => b.to_string(),
        ExprKind::Int(n) => n.to_string(),
        ExprKind::Atom(ty, idx) => match &p.def(*ty).kind {
            TypeDefKind::Atoms(atoms) => atoms
                .get(*idx as usize)
                .cloned()
                .unwrap_or_else(|| format!("{}#{idx}", p.def(*ty).name)),
            _ => format!("{}#{idx}", p.def(*ty).name),
        },
        ExprKind::Const(id) => {
            let c = &p.consts[id.index()];
            if is_synthetic_const(&c.name) { const_summary(p, *id) } else { c.name.clone() }
        }
        ExprKind::Local(id) => local_name(locals, *id),
        ExprKind::Field(base, idx) => {
            let field_name = match p.ty(base.ty) {
                Type::Def(ty_id) => match &p.def(*ty_id).kind {
                    TypeDefKind::Struct(fields) => fields
                        .get(*idx as usize)
                        .map(|f| f.name.clone())
                        .unwrap_or_else(|| idx.to_string()),
                    _ => idx.to_string(),
                },
                _ => idx.to_string(),
            };
            format!("{}.{field_name}", show_expr(p, locals, base))
        }
        ExprKind::Component(base, idx) => format!("{}.{idx}", show_expr(p, locals, base)),
        ExprKind::Index(base, key) => {
            format!("{}[{}]", show_expr(p, locals, base), show_expr(p, locals, key))
        }
        ExprKind::Unary(op, inner) => {
            let sym = match op {
                UnOp::Not => "!",
                UnOp::Neg => "-",
            };
            format!("{sym}{}", show_expr(p, locals, inner))
        }
        ExprKind::Binary(op, l, r) => {
            let sym = match op {
                BinOp::And => "&&",
                BinOp::Or => "||",
                BinOp::Implies => "==>",
                BinOp::Eq => "==",
                BinOp::Ne => "!=",
                BinOp::Lt => "<",
                BinOp::Le => "<=",
                BinOp::Gt => ">",
                BinOp::Ge => ">=",
                BinOp::Add => "+",
                BinOp::Sub => "-",
                BinOp::Mul => "*",
                BinOp::Div => "/",
                BinOp::Rem => "%",
                BinOp::Union => "|",
                BinOp::Intersect => "&",
                BinOp::Diff => "-",
                BinOp::In => "in",
                BinOp::Subset => "<=",
                BinOp::Concat => "++",
            };
            format!("({} {sym} {})", show_expr(p, locals, l), show_expr(p, locals, r))
        }
        ExprKind::Builtin(b, args) => {
            let parts: Vec<String> = args.iter().map(|a| show_expr(p, locals, a)).collect();
            format!("{b:?}({})", parts.join(", "))
        }
        ExprKind::Call(fn_id, args) => {
            let parts: Vec<String> = args.iter().map(|a| show_expr(p, locals, a)).collect();
            format!("{}({})", p.fns[fn_id.index()].name, parts.join(", "))
        }
        ExprKind::If { cond, then, otherwise } => format!(
            "if {} {{ {} }} else {{ {} }}",
            show_expr(p, locals, cond),
            show_expr(p, locals, then),
            show_expr(p, locals, otherwise)
        ),
        ExprKind::Match { scrutinee, arms } => {
            let parts: Vec<String> = arms
                .iter()
                .map(|(pat, body)| {
                    format!("{} => {}", show_pattern(p, locals, pat), show_expr(p, locals, body))
                })
                .collect();
            format!("match {} {{ {} }}", show_expr(p, locals, scrutinee), parts.join(", "))
        }
        ExprKind::Let { local, value, body } => format!(
            "let {} = {}; {}",
            local_name(locals, *local),
            show_expr(p, locals, value),
            show_expr(p, locals, body)
        ),
        ExprKind::Struct(ty, values) => {
            let def = p.def(*ty);
            let parts: Vec<String> = match &def.kind {
                TypeDefKind::Struct(fields) => fields
                    .iter()
                    .zip(values)
                    .map(|(f, v)| format!("{}: {}", f.name, show_expr(p, locals, v)))
                    .collect(),
                _ => values.iter().map(|v| show_expr(p, locals, v)).collect(),
            };
            format!("{} {{ {} }}", def.name, parts.join(", "))
        }
        ExprKind::Ctor(ty, idx, args) => {
            let name = match &p.def(*ty).kind {
                TypeDefKind::Variant(ctors) => ctors
                    .get(*idx as usize)
                    .map(|c| c.name.clone())
                    .unwrap_or_else(|| format!("{}#{idx}", p.def(*ty).name)),
                _ => format!("{}#{idx}", p.def(*ty).name),
            };
            if args.is_empty() {
                name
            } else {
                let parts: Vec<String> = args.iter().map(|a| show_expr(p, locals, a)).collect();
                format!("{name}({})", parts.join(", "))
            }
        }
        ExprKind::Tuple(items) => {
            let parts: Vec<String> = items.iter().map(|i| show_expr(p, locals, i)).collect();
            format!("({})", parts.join(", "))
        }
        ExprKind::Set(items) => {
            let parts: Vec<String> = items.iter().map(|i| show_expr(p, locals, i)).collect();
            format!("{{{}}}", parts.join(", "))
        }
        ExprKind::Seq(items) => {
            let parts: Vec<String> = items.iter().map(|i| show_expr(p, locals, i)).collect();
            format!("[{}]", parts.join(", "))
        }
        ExprKind::Map(pairs) => {
            let parts: Vec<String> = pairs
                .iter()
                .map(|(k, v)| format!("{} -> {}", show_expr(p, locals, k), show_expr(p, locals, v)))
                .collect();
            format!("{{{}}}", parts.join(", "))
        }
        ExprKind::Update { base, updates } => {
            let parts: Vec<String> = updates
                .iter()
                .map(|(path, val)| {
                    let p_str: Vec<String> = path
                        .iter()
                        .map(|step| match step {
                            PathStep::Field(f) => format!(".{f}"),
                            PathStep::Component(c) => format!(".{c}"),
                            PathStep::Index(e) => format!("[{}]", show_expr(p, locals, e)),
                        })
                        .collect();
                    format!("{}: {}", p_str.join(""), show_expr(p, locals, val))
                })
                .collect();
            format!("update({}, {})", show_expr(p, locals, base), parts.join(", "))
        }
        ExprKind::Quant { exists, binders, body } => {
            let kw = if *exists { "any" } else { "all" };
            let bs: Vec<String> = binders
                .iter()
                .map(|(id, dom)| {
                    format!("{} in {}", local_name(locals, *id), show_domain(p, locals, dom))
                })
                .collect();
            format!("{kw} {} {{ {} }}", bs.join(", "), show_expr(p, locals, body))
        }
        ExprKind::Choose { local, domain, body } => format!(
            "choose {} in {} {{ {} }}",
            local_name(locals, *local),
            show_domain(p, locals, domain),
            show_expr(p, locals, body)
        ),
        ExprKind::SetOf { binders, filter, value } => {
            let bs: Vec<String> = binders
                .iter()
                .map(|(id, dom)| {
                    format!("{} in {}", local_name(locals, *id), show_domain(p, locals, dom))
                })
                .collect();
            match filter {
                Some(f) => format!(
                    "{{ {} for {} if {} }}",
                    show_expr(p, locals, value),
                    bs.join(", "),
                    show_expr(p, locals, f)
                ),
                None => format!("{{ {} for {} }}", show_expr(p, locals, value), bs.join(", ")),
            }
        }
        ExprKind::MapOf { local, domain, value } => format!(
            "{{ {} -> {} for {} in {} }}",
            local_name(locals, *local),
            show_expr(p, locals, value),
            local_name(locals, *local),
            show_domain(p, locals, domain)
        ),
        ExprKind::Enabled(action, args) => {
            let parts: Vec<String> = args.iter().map(|a| show_expr(p, locals, a)).collect();
            format!("enabled({}({}))", p.actions[action.index()].name, parts.join(", "))
        }
        ExprKind::BitVec(bv) => bv.to_string(),
        ExprKind::Float(fl) => fl.to_string(),
        ExprKind::Rational(r) => r.to_string(),
        ExprKind::Char(c) => format!("{c:?}"),
        ExprKind::Str(s) => format!("{s:?}"),
    }
}

fn local_name(locals: &[Local], id: spock_ir::LocalId) -> String {
    locals.get(id.index()).map(|l| l.name.clone()).unwrap_or_else(|| format!("_{}", id.0))
}
