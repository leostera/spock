//! A helper can update unrelated record fields at different call sites.
//! Expose the literal field name before solving its argument types. Retry
//! only a fully resolved model, with every configured root still live.
mod assumptions;

use super::*;
use crate::cfg::AssignKind;
use crate::parse::map_expr_children_mut;

pub(super) fn retry(module: &TlaModule, cfg: &TlcConfig, opts: &EmitOptions) -> Option<EmitOutput> {
    if module.assumes.is_empty()
        || cfg.alias.is_some()
        || cfg.view.is_some()
        || cfg.symmetry.is_some()
        || cfg.postcondition.is_some()
        || (!module.variables.is_empty()
            && cfg.specification.is_none()
            && (cfg.init.is_none() || cfg.next.is_none()))
        || cfg
            .constants
            .iter()
            .any(|c| c.module.is_some() || !matches!(c.kind, AssignKind::Value(_)))
        || module.instances.iter().any(|i| i.alias.is_some() || !i.substitutions.is_empty())
    {
        return None;
    }
    let setters: HashMap<_, _> =
        module.defs.iter().filter_map(|d| Some((d.name.clone(), setter(d)?))).collect();
    if setters.is_empty() {
        return None;
    }
    let mut exposed = module.clone();
    let mut changed = false;
    for def in &mut exposed.defs {
        if !def.params.iter().any(|p| setters.contains_key(&p.name)) {
            def.body = expose(&def.body, &setters, &mut changed);
        }
    }
    for a in &mut exposed.assumes {
        a.expr = expose(&a.expr, &setters, &mut changed);
    }
    if !changed {
        return None;
    }
    retain_used(&mut exposed, cfg);
    check(&exposed, cfg, opts).or_else(|| assumptions::separate(exposed, cfg, opts))
}

fn check(module: &TlaModule, cfg: &TlcConfig, opts: &EmitOptions) -> Option<EmitOutput> {
    let env = crate::infer::infer_record_scope(module, cfg);
    let out = emit_layout(module, cfg, &env, opts, None);
    (out.typecheck_errors.is_empty() && out.diagnostics.is_empty()).then_some(out)
}

// Selecting an operand never demands the enclosing record set. Its
// unreferenced aliases can otherwise create structs with guessed field
// types in an assumption-only module.
pub(super) fn assumption_records(
    module: &TlaModule,
    cfg: &TlcConfig,
    opts: &EmitOptions,
) -> Option<EmitOutput> {
    if !module.variables.is_empty()
        || module.assumes.is_empty()
        || !cfg.constants.is_empty()
        || cfg.specification.is_some()
        || cfg.view.is_some()
        || cfg.alias.is_some()
        || cfg.symmetry.is_some()
        || cfg.postcondition.is_some()
        || !module.defs.iter().any(|d| matches!(d.body.kind, ExprKind::RecordSet(_)))
    {
        return None;
    }
    let spec = unpack_spec(module, cfg);
    if spec.init_op.is_some() || spec.next_op.is_some() {
        return None;
    }
    let mut needed = module.clone();
    retain_used(&mut needed, cfg);
    if needed.defs.len() == module.defs.len() {
        return None;
    }
    let env = crate::infer::infer_module(&needed, cfg);
    let retry = emit_layout(&needed, cfg, &env, opts, None);
    (retry.typecheck_errors.is_empty() && retry.diagnostics.is_empty()).then_some(retry)
}

fn retain_used(module: &mut TlaModule, cfg: &TlcConfig) {
    let mut live: HashSet<_> = cfg
        .specification
        .iter()
        .chain(&cfg.init)
        .chain(&cfg.next)
        .chain(&cfg.invariants)
        .chain(&cfg.properties)
        .chain(&cfg.constraints)
        .chain(&cfg.action_constraints)
        .cloned()
        .collect();
    for a in &module.assumes {
        free_idents(&a.expr, &mut live);
    }
    loop {
        let old = live.len();
        for d in &module.defs {
            if live.contains(&d.name) {
                free_idents(&d.body, &mut live);
            }
        }
        if live.len() == old {
            break;
        }
    }
    module.defs.retain(|d| live.contains(&d.name));
}

// Match exactly [root EXCEPT ![i] = [root[i] EXCEPT ![field] = value]].
// Flattening evaluates the same index, preserves absent-key behavior and
// avoids making two copies of a nested call at every update.
struct Setter {
    root: usize,
    index: usize,
    field: usize,
    value: usize,
}

fn setter(def: &OpDef) -> Option<Setter> {
    if def.is_recursive || def.params.len() != 4 || def.params.iter().any(|p| p.arity != 0) {
        return None;
    }
    let position = |e: &Expr| {
        let ExprKind::Ident(name) = &e.kind else { return None };
        def.params.iter().position(|p| p.name == *name)
    };
    fn parts(e: &Expr) -> Option<(&Expr, &Expr, &Expr)> {
        let ExprKind::Except { base, updates } = &e.kind else { return None };
        let [update] = updates.as_slice() else { return None };
        let [ExceptStep::Index(args)] = update.path.as_slice() else { return None };
        let [arg] = args.as_slice() else { return None };
        Some((base, arg, &update.value))
    }
    let (root, index, inner) = parts(&def.body)?;
    let (item, key, value) = parts(inner)?;
    let ExprKind::FuncApply { base, args } = &item.kind else { return None };
    let [i] = args.as_slice() else { return None };
    let s = Setter {
        root: position(root)?,
        index: position(index)?,
        field: position(key)?,
        value: position(value)?,
    };
    (s.root == position(base)?
        && s.index == position(i)?
        && HashSet::from([s.root, s.index, s.field, s.value]).len() == 4)
        .then_some(s)
}

fn reads_old_value(expr: &Expr) -> bool {
    let mut reads = matches!(expr.kind, ExprKind::PrevFuncVal);
    visit_expr_children(expr, &mut |child| reads = reads || reads_old_value(child));
    reads
}

fn expose(e: &Expr, setters: &HashMap<String, Setter>, changed: &mut bool) -> Expr {
    if let ExprKind::Let { defs, .. } = &e.kind
        && defs.iter().any(|d| {
            setters.contains_key(&d.name) || d.params.iter().any(|p| setters.contains_key(&p.name))
        })
    {
        return e.clone();
    }
    let e = map_expr_children_mut(e, &mut |child| expose(child, setters, changed));
    if let ExprKind::Apply { callee, args } = &e.kind
        && args.len() == 4
        && let ExprKind::Ident(name) = &callee.kind
        && let Some(s) = setters.get(name)
        && let ExprKind::Str(field) = &args[s.field].kind
        && field.starts_with(|c: char| c.is_ascii_alphabetic())
        && field.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
        // An @ belonging to the caller must not bind to the new EXCEPT.
        && !reads_old_value(&args[s.value])
    {
        *changed = true;
        return Expr::new(
            ExprKind::Except {
                base: Box::new(args[s.root].clone()),
                updates: vec![ExceptUpdate {
                    path: vec![
                        ExceptStep::Index(vec![args[s.index].clone()]),
                        ExceptStep::Field(field.clone()),
                    ],
                    value: args[s.value].clone(),
                }],
            },
            e.span,
        );
    }
    e
}
