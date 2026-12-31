//! Model atoms serving exclusively as record discriminants. The tag
//! matcher uses the atom's spelling internally. No tag may escape into a
//! TLA+ string operation, and the original kind is preserved for replay.
use super::*;
use crate::cfg::{AssignKind, CfgVal};
use crate::parse::map_expr_children_mut;

type Keys = BTreeSet<String>;
type Facts = BTreeMap<String, bool>;

#[derive(Default)]
pub(super) struct Tags {
    candidates: HashSet<String>,
    excluded: HashSet<String>,
    compared: HashSet<String>,
    shapes: BTreeMap<String, BTreeMap<Keys, Facts>>,
    guards: HashMap<String, (usize, usize)>,
    parameter: Option<String>,
    domains: HashSet<(String, bool)>,
}

fn is_tag(key: &str) -> bool {
    matches!(key, "type" | "mtype")
}

impl Tags {
    pub(super) fn resolve(module: &TlaModule, cfg: &TlcConfig) -> Option<(TlaModule, Self)> {
        if cfg.alias.is_some() || !module.instances.is_empty() {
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
                CfgVal::ModelValue(atom) if *atom == c.name => {
                    tags.excluded.insert(atom.clone());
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
        // A symmetry over a configured set cannot move any of the fixed
        // tags. Set members were excluded above. Leave VIEW unchanged.
        if let Some(n) = &cfg.symmetry {
            let d = module.defs.iter().find(|d| &d.name == n)?;
            let ExprKind::Apply { callee, args } = &d.body.kind else { return None };
            let [Expr { kind: ExprKind::Ident(members), .. }] = args.as_slice() else {
                return None;
            };
            if !d.params.is_empty()
                || !matches!(&callee.kind,ExprKind::Ident(f) if f=="Permutations")
                || !cfg.constants.iter().any(|c| {
                    &c.name == members && matches!(c.kind, AssignKind::Value(CfgVal::Set(_)))
                })
            {
                return None;
            }
        }
        // An ordinary first-order predicate may take the discriminant as
        // a parameter. Require every use of that formal to be a direct
        // comparison and every call to supply a configured tag.
        for d in &module.defs {
            if d.is_recursive || d.params.iter().any(|p| p.arity != 0) {
                continue;
            }
            for condition in split_conjuncts(&d.body) {
                if let ExprKind::Infix(InfixOp::Eq | InfixOp::Neq, l, r) = &condition.kind
                    && matches!(&l.kind,ExprKind::FieldAccess(_,k) if is_tag(k))
                    && let ExprKind::Ident(n) = &r.kind
                    && let Some(i) = d.params.iter().position(|p| &p.name == n)
                    && tags.guards.insert(d.name.clone(), (d.params.len(), i)).is_some()
                {
                    return None;
                }
            }
        }
        let mut result = module.clone();
        tags.excluded.extend(module.variables.iter().cloned());
        for d in &mut result.defs {
            if let Some(&(_, i)) = tags.guards.get(&d.name) {
                tags.parameter = Some(d.params[i].name.clone());
                tags.excluded.extend(d.params.iter().map(|p| p.name.clone()));
            } else {
                tags.bind(d);
            }
            d.body = tags.lower(&d.body)?;
            tags.parameter = None;
        }
        for a in &mut result.assumes {
            a.expr = tags.lower(&a.expr)?;
        }
        if tags.guards.keys().any(|n| tags.excluded.contains(n))
            || tags.shapes.len() < 2
            || tags.shapes.keys().any(|name| tags.excluded.contains(name))
            || !tags.compared.iter().all(|n| tags.shapes.contains_key(n))
        {
            return None;
        }
        Some((result, tags))
    }

    pub(super) fn check(self, env: &mut TypeEnv) -> Option<()> {
        // A domain of records could leak the string key of a tag. Permit
        // only map keys or sequence indices of state maps.
        for (name, indexed) in &self.domains {
            let Ty::Map(_, val) = env.vars.get(name)? else { return None };
            if *indexed && !matches!(&**val, Ty::Seq(_) | Ty::Map(_, _)) {
                return None;
            }
        }
        if !env.enums.is_empty() {
            return None;
        }
        let mut actual: BTreeMap<String, BTreeSet<Keys>> = BTreeMap::new();
        for te in env.tagged_enums.values() {
            if !is_tag(&te.tag_field) {
                return None;
            }
            for v in &te.variants {
                let keys = v.fields.iter().map(|(n, _)| n.clone()).collect();
                if !actual.entry(v.tla_tag.clone()).or_default().insert(keys) {
                    return None;
                }
            }
        }
        // Reject missing payloads, a missing tag or a variant inferred
        // solely from a comparison instead of a constructor or domain.
        if actual.len() != self.shapes.len() {
            return None;
        }
        for (tag, shapes) in self.shapes {
            if !actual.get(&tag)?.iter().eq(shapes.keys()) {
                return None;
            }
            if shapes.len() == 1 {
                continue;
            }
            // One mtype may carry two disjoint layouts only when a
            // common boolean field is fixed to opposite values in
            // every constructor. An omitted payload is not evidence.
            let mut layouts = shapes.iter();
            let ((ka, a), (kb, b)) = (layouts.next()?, layouts.next()?);
            if layouts.next().is_some()
                || ka.is_subset(kb)
                || kb.is_subset(ka)
                || !a.iter().any(|(key, x)| b.get(key).is_some_and(|y| x != y))
            {
                return None;
            }
        }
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
            Apply { callee, args } if matches!(&callee.kind,Ident(n) if self.guards.contains_key(n)) =>
            {
                let Ident(n) = &callee.kind else { unreachable!() };
                let (size, index) = self.guards[n];
                if args.len() != size {
                    return None;
                }
                let mut values = Vec::new();
                for (i, v) in args.iter().enumerate() {
                    if i == index {
                        let name = self.name(v)?;
                        self.compared.insert(name.clone());
                        values.push(Expr::new(Str(name), v.span));
                    } else {
                        values.push(self.lower(v)?);
                    }
                }
                return Some(Expr::new(Apply { callee: callee.clone(), args: values }, e.span));
            }
            Infix(op @ (InfixOp::Eq | InfixOp::Neq), a, b) if matches!(&a.kind, FieldAccess(_,key) if is_tag(key)) =>
            {
                let FieldAccess(base, k) = &a.kind else { unreachable!() };
                let value = if matches!(&b.kind,Ident(n) if Some(n)==self.parameter.as_ref()) {
                    b.clone()
                } else {
                    let tag = self.name(b)?;
                    self.compared.insert(tag.clone());
                    Box::new(Expr::new(Str(tag), b.span))
                };
                let access = Expr::new(FieldAccess(Box::new(self.lower(base)?), k.clone()), a.span);
                return Some(Expr::new(Infix(op.clone(), Box::new(access), value), e.span));
            }
            Prefix(PrefixOp::Domain, base) => {
                let (var, indexed) = match &base.kind {
                    Ident(n) => (n, false),
                    FuncApply { base, .. } => {
                        let Ident(n) = &base.kind else { return None };
                        (n, true)
                    }
                    _ => return None,
                };
                self.domains.insert((var.clone(), indexed));
            }
            Ident(n) if self.parameter.as_ref() == Some(n) => return None,
            Quant { .. }
            | FuncLit { .. }
            | SetMap { .. }
            | Let { .. }
            | Choose { .. }
            | SetFilter { .. }
            | Lambda { .. }
                if self.parameter.is_some() =>
            {
                return None;
            }
            RecordSet(fields) | RecordLit(fields) if fields.iter().any(|(k, _)| is_tag(k)) => {
                let mut result = Vec::new();
                let mut keys = BTreeSet::new();
                let mut tag = None;
                let domain = matches!(e.kind, RecordSet(_));
                for (k, v) in fields {
                    let value = if is_tag(k) {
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
                let mut flags = Facts::new();
                if !domain && fields.iter().any(|(k, _)| k == "mtype") {
                    for (key, value) in fields {
                        if let Bool(bit) = value.kind {
                            flags.insert(key.clone(), bit);
                        }
                    }
                }
                self.shapes
                    .entry(tag?)
                    .or_default()
                    .entry(keys)
                    .and_modify(|stable| stable.retain(|k, v| flags.get(k) == Some(v)))
                    .or_insert(flags);
                return Some(Expr::new(
                    if domain { RecordSet(result) } else { RecordLit(result) },
                    e.span,
                ));
            }
            FieldAccess(_, key) if is_tag(key) => return None,
            Except { updates, .. }
                if updates.iter().any(|u| {
                    u.path.iter().any(|step| matches!(step,ExceptStep::Field(key) if is_tag(key)))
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
