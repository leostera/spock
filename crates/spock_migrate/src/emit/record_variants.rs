//! Two record unions can share storage without sharing membership. A
//! sequence nested in one variant may only contain the other variants.
mod model_tags;
use super::*;

pub(super) fn retry(module: &TlaModule, cfg: &TlcConfig, opts: &EmitOptions) -> Option<EmitOutput> {
    let mut expanded = module.clone();
    let mut changed = false;
    for d in &mut expanded.defs {
        if d.params.is_empty()
            && let Some(body) = expand_domain(&d.body)
        {
            d.body = body;
            changed = true;
        }
    }
    let (expanded, tags) = match model_tags::Tags::resolve(&expanded, cfg) {
        Some((lowered, tags)) => (lowered, Some(tags)),
        None if changed => (expanded, None),
        None => return None,
    };
    let mut env = if tags.is_some() {
        crate::infer::infer_message_tags(&expanded, cfg)
    } else {
        crate::infer::infer_module(&expanded, cfg)
    };
    if changed {
        share_storage(&mut env)?;
    }
    if let Some(tags) = tags {
        tags.check(&mut env)?;
    }
    let out = emit_layout(&expanded, cfg, &env, opts, None);
    (out.typecheck_errors.is_empty() && out.diagnostics.is_empty()).then_some(out)
}

// LET Flat == [..] \cup [..] IN Flat \cup [.., entries: Seq(Flat)]
// Substitute only at direct, binder-free uses of the local definition.
fn expand_domain(expr: &Expr) -> Option<Expr> {
    use ExprKind::*;
    let Let { defs, body } = &expr.kind else { return None };
    let [flat] = defs.as_slice() else { return None };
    if flat.is_recursive || !flat.params.is_empty() || flat.name == "Seq" {
        return None;
    }
    let arms = flatten_cup(&flat.body);
    if arms.len() < 2 || !arms.iter().all(|e| matches!(e.kind, RecordSet(_))) {
        return None;
    }
    let mut names = HashSet::new();
    free_idents(&flat.body, &mut names);
    if names.contains(&flat.name) {
        return None;
    }
    let mut result = *body.clone();
    let Infix(InfixOp::Cup, lhs, rhs) = &mut result.kind else { return None };
    let is_flat = |e: &Expr| matches!(&e.kind,Ident(n) if *n==flat.name);
    if !is_flat(lhs) {
        return None;
    }
    **lhs = flat.body.clone();
    let RecordSet(fields) = &mut rhs.kind else { return None };
    let mut found = false;
    for (_, domain) in fields {
        if let Apply { callee, args } = &mut domain.kind
            && matches!(&callee.kind, Ident(n) if n=="Seq")
            && let [arg] = args.as_mut_slice()
            && is_flat(arg)
        {
            *arg = flat.body.clone();
            found = true;
        } else {
            free_idents(domain, &mut names);
        }
    }
    (found && !names.contains(&flat.name)).then_some(result)
}

fn share_storage(env: &mut TypeEnv) -> Option<()> {
    let mut layouts = Vec::new();
    for (outer, te) in &env.tagged_enums {
        for v in &te.variants {
            for (field, t) in &v.fields {
                let Ty::Seq(elem) = t else { continue };
                let Ty::TaggedEnum(inner) = &**elem else { continue };
                let nested = env.tagged_enums.get(inner)?;
                if nested.tag_field == te.tag_field
                    && nested.variants.len() + 1 == te.variants.len()
                    && nested.variants.iter().all(|x| {
                        x.tla_tag != v.tla_tag
                            && te
                                .variants
                                .iter()
                                .any(|y| x.tla_tag == y.tla_tag && x.fields == y.fields)
                    })
                    && !env.set_def_types.values().any(|t| t == &**elem)
                {
                    layouts.push((outer.clone(), inner.clone(), v.tla_tag.clone(), field.clone()));
                }
            }
        }
    }
    let [(outer, inner, tag, field)] = layouts.as_slice() else { return None };
    // Drop only the anonymous layout. The membership emitter still sees
    // the original narrower union and must reject the extra variant.
    env.tagged_enums.remove(inner)?;
    let variants = &mut env.tagged_enums.get_mut(outer)?.variants;
    // A constraint inside the payload is part of the invariant. Keep a
    // negative counterexample representable until that invariant runs.
    for (_, ty) in variants.iter_mut().flat_map(|v| &mut v.fields) {
        if *ty == Ty::Nat {
            *ty = Ty::Int;
        }
    }
    let variant = variants.iter_mut().find(|v| v.tla_tag == *tag)?;
    let (_, slot) = variant.fields.iter_mut().find(|(name, _)| name == field)?;
    *slot = Ty::Seq(Box::new(Ty::TaggedEnum(outer.clone())));
    Some(())
}
