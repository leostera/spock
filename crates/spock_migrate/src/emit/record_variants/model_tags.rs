//! Model atoms serving exclusively as record discriminants. The tag
//! matcher uses the atom's spelling internally. No tag may escape into a
//! TLA+ string operation, and the original kind is preserved for replay.
use super::*;
use crate::cfg::{AssignKind, CfgVal};
use crate::parse::map_expr_children_mut;

#[derive(Default)]
pub(super) struct Tags {
    candidates: HashSet<String>,
    excluded: HashSet<String>,
    compared: HashSet<String>,
    shapes: BTreeMap<String, BTreeSet<String>>,
}

impl Tags {
    pub(super) fn resolve(module: &TlaModule, cfg: &TlcConfig) -> Option<(TlaModule, Self)> {
        if cfg.symmetry.is_some()
            || cfg.alias.is_some()
            || cfg.view.is_some()
            || !module.instances.is_empty()
        {
            return None;
        }
        let mut tags = Tags::default();
        let mut names = HashSet::new();
        for c in &cfg.constants {
            let AssignKind::Value(value) = &c.kind else { return None };
            if c.module.is_some() || !names.insert(&c.name) {
                return None;
            }
            match value {
                CfgVal::ModelValue(atom)
                    if *atom == c.name
                        && module.constants.iter().any(|d| d.name == *atom && d.arity == 0) =>
                {
                    tags.candidates.insert(atom.clone());
                }
                CfgVal::Set(items)
                    if items
                        .iter()
                        .all(|v| matches!(v, CfgVal::ModelValue(_) | CfgVal::Int(_))) =>
                {
                    for item in items {
                        if let CfgVal::ModelValue(n) = item {
                            tags.excluded.insert(n.clone());
                        }
                    }
                }
                CfgVal::Bool(_) | CfgVal::Int(_) => {}
                _ => return None,
            }
        }
        if tags.candidates.len() < 2 {
            return None;
        }
        let mut result = module.clone();
        tags.excluded.extend(module.variables.iter().cloned());
        for d in &mut result.defs {
            tags.bind(d);
            d.body = tags.lower(&d.body)?;
        }
        for a in &mut result.assumes {
            a.expr = tags.lower(&a.expr)?;
        }
        if tags.shapes.len() < 2
            || tags.shapes.keys().any(|name| tags.excluded.contains(name))
            || !tags.compared.iter().all(|n| tags.shapes.contains_key(n))
        {
            return None;
        }
        Some((result, tags))
    }

    pub(super) fn check(self, env: &mut TypeEnv) -> Option<()> {
        if !env.enums.is_empty() {
            return None;
        }
        let mut actual = BTreeMap::new();
        for te in env.tagged_enums.values() {
            if te.tag_field != "type" {
                return None;
            }
            for v in &te.variants {
                let keys = v.fields.iter().map(|(n, _)| n.clone()).collect();
                if actual.insert(v.tla_tag.clone(), keys).is_some() {
                    return None;
                }
            }
        }
        // Reject missing payloads, a missing tag or a variant inferred
        // solely from a comparison instead of a constructor or domain.
        if self.shapes != actual {
            return None;
        }
        env.model_value_tags = true;
        Some(())
    }

    fn bind(&mut self, d: &OpDef) {
        self.excluded.insert(d.name.clone());
        self.excluded.extend(d.params.iter().map(|p| p.name.clone()));
    }

    fn name(&self, e: &Expr) -> Option<String> {
        let ExprKind::Ident(n) = &e.kind else {
            return None;
        };
        self.candidates.contains(n).then(|| n.clone())
    }

    fn lower(&mut self, e: &Expr) -> Option<Expr> {
        use ExprKind::*;
        let mut ban =
            |pat: &BoundPat| self.excluded.extend(pat.names().into_iter().map(str::to_owned));
        match &e.kind {
            Infix(op @ (InfixOp::Eq | InfixOp::Neq), a, b) if matches!(&a.kind, FieldAccess(_,key) if key=="type") =>
            {
                let FieldAccess(base, k) = &a.kind else { unreachable!() };
                let tag = self.name(b)?;
                self.compared.insert(tag.clone());
                let access = Expr::new(FieldAccess(Box::new(self.lower(base)?), k.clone()), a.span);
                return Some(Expr::new(
                    Infix(op.clone(), Box::new(access), Box::new(Expr::new(Str(tag), b.span))),
                    e.span,
                ));
            }
            RecordSet(fields) | RecordLit(fields) if fields.iter().any(|(k, _)| k == "type") => {
                let mut result = Vec::new();
                let mut keys = BTreeSet::new();
                let mut tag = None;
                let domain = matches!(e.kind, RecordSet(_));
                for (k, v) in fields {
                    let value = if k == "type" {
                        let raw = if domain {
                            let SetLit(items) = &v.kind else {
                                return None;
                            };
                            let [atom] = items.as_slice() else {
                                return None;
                            };
                            atom
                        } else {
                            v
                        };
                        let name = self.name(raw)?;
                        if tag.replace(name.clone()).is_some() {
                            return None;
                        }
                        let item = Expr::new(Str(name), raw.span);
                        if domain { Expr::new(SetLit(vec![item]), v.span) } else { item }
                    } else {
                        if !keys.insert(k.clone()) {
                            return None;
                        }
                        self.lower(v)?
                    };
                    result.push((k.clone(), value));
                }
                if self.shapes.entry(tag?).or_insert_with(|| keys.clone()) != &keys {
                    return None;
                }
                return Some(Expr::new(
                    if domain { RecordSet(result) } else { RecordLit(result) },
                    e.span,
                ));
            }
            FieldAccess(_, key) if key == "type" => return None,
            Except { updates, .. }
                if updates.iter().any(|u| {
                    u.path.iter().any(|step| matches!(step,ExceptStep::Field(key) if key=="type"))
                }) =>
            {
                return None;
            }
            Ident(name) => {
                self.excluded.insert(name.clone());
            }
            Let { defs, .. } => defs.iter().for_each(|d| self.bind(d)),
            Quant { bounds, .. } | FuncLit { bounds, .. } | SetMap { bounds, .. } => {
                for b in bounds {
                    b.pats.iter().for_each(&mut ban);
                }
            }
            Choose { pat, .. } => ban(pat),
            SetFilter { bound, .. } => bound.pats.iter().for_each(ban),
            Lambda { params, .. } => self.excluded.extend(params.iter().cloned()),
            Str(_)
            | StrSet
            | Unsupported(_)
            | ModuleRef { .. }
            | TemporalQuant { .. }
            | UnboundedQuant { .. }
            | Prefix(PrefixOp::Domain, _)
            | Infix(InfixOp::Other(_), ..)
            | Fairness { instance_guard: Some(_), .. } => return None,
            _ => {}
        }
        let mut valid = true;
        let result = map_expr_children_mut(e, &mut |x| {
            self.lower(x).unwrap_or_else(|| {
                valid = false;
                x.clone()
            })
        });
        valid.then_some(result)
    }
}
