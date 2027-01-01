//! Expand constructed-record membership before inference.
//! Constructing an enum first would require a string payload to already inhabit the
//! very domain being tested. Check exact field names and each field's value instead.

mod domains;
mod products;

use std::collections::{BTreeSet, HashMap, HashSet};

use crate::action::subst_expr;
use crate::ast::*;
use crate::cfg::{AssignKind, CfgVal, TlcConfig};
use crate::infer::extract_string_set;
use crate::parse::map_expr_children_mut;

/// How many definitions a set or a value may be followed through.
const MAX_DEPTH: usize = 16;

/// A TLA+ interval with literal endpoints needs no enumeration. Leave
/// arithmetic overflow and every computed endpoint to the normal evaluator.
pub(crate) fn literal_range_len(domain: &Expr) -> Option<i32> {
    let ExprKind::Infix(InfixOp::Range, lo, hi) = &domain.kind else { return None };
    let (ExprKind::Int(first), ExprKind::Int(last)) = (&lo.kind, &hi.kind) else { return None };
    let first = i32::try_from(*first).ok()?;
    let last = i32::try_from(*last).ok()?;
    Some(last.checked_sub(first)?.checked_add(1)?.max(0))
}

fn configured_string(value: &CfgVal) -> Option<Expr> {
    let CfgVal::Str(s) = value else { return None };
    Some(Expr::new(ExprKind::Str(s.clone()), Span::default()))
}

/// Rewrite membership against declared finite domains before inference can
/// mistake the payload storage type for the set of admissible values.
pub(crate) fn expand_record_membership(module: &mut TlaModule, cfg: &TlcConfig) {
    let mut original = module.defs.clone();
    // Value assignments replace module definitions before this pass. Give
    // extraction their exact values without adding operators to the module.
    for assignment in cfg.constants.iter().filter(|a| a.module.is_none()) {
        let AssignKind::Value(value) = &assignment.kind else { continue };
        let body = match value {
            CfgVal::Set(items) => items
                .iter()
                .map(configured_string)
                .collect::<Option<Vec<_>>>()
                .map(|xs| Expr::new(ExprKind::SetLit(xs), Span::default())),
            _ => configured_string(value),
        };
        if let Some(body) = body {
            original.push(OpDef {
                name: assignment.name.clone(),
                params: vec![],
                body,
                is_local: false,
                is_theorem: false,
                is_recursive: false,
                span: Span::default(),
            });
        }
    }
    let mut defs: HashMap<_, _> = original.iter().map(|d| (d.name.clone(), d)).collect();
    // Configuration processing already replaced operators. A constant may
    // also stand for a record constructor or domain supplied by the config.
    for assignment in &cfg.constants {
        if assignment.module.is_none()
            && let AssignKind::Override(target) = &assignment.kind
            && !defs.contains_key(&assignment.name)
            && let Some(def) = defs.get(target).copied()
        {
            defs.insert(assignment.name.clone(), def);
        }
    }
    let builtin_numbers =
        cfg.constants.is_empty() && !["Int", "Nat"].iter().any(|n| defs.contains_key(*n));
    let builtin = |name: &str| {
        !defs.contains_key(name)
            && !module.variables.iter().any(|v| v == name)
            && !module.constants.iter().any(|c| c.name == name)
            && !cfg.constants.iter().any(|c| c.name == name)
    };
    let builtin_nat = builtin("Nat")
        && module.extends.iter().any(|m| matches!(m.as_str(), "Naturals" | "Integers" | "Reals"));
    let builtin_seq = builtin("Seq");
    let predicates = domains::predicate_defs(module, cfg, &defs);
    let shared_domains = domains::shared_domains(module);
    let mut expander = Expander {
        defs,
        bound: Vec::new(),
        variables: &module.variables,
        builtin_numbers,
        record_predicate: false,
        builtin_seq,
        shared_domains,
    };
    for def in &mut module.defs {
        expander.record_predicate = builtin_nat && predicates.contains(&def.name);
        expander.bound = def.params.iter().map(|p| (p.name.clone(), p.arity == 0)).collect();
        def.body = expander.walk(&def.body, 0);
    }
    expander.record_predicate = false;
    expander.bound.clear();
    for assume in &mut module.assumes {
        assume.expr = expander.walk(&assume.expr, 0);
    }
}

struct Expander<'a> {
    defs: HashMap<String, &'a OpDef>,
    // A quantifier or function argument already has a value here. A
    // LET operator may still fault when expanded, even with zero args.
    bound: Vec<(String, bool)>,
    variables: &'a [String],
    builtin_numbers: bool,
    record_predicate: bool,
    builtin_seq: bool,
    shared_domains: HashSet<String>,
}

impl Expander<'_> {
    fn walk(&mut self, expr: &Expr, depth: usize) -> Expr {
        let n = self.bound.len();
        self.bound.extend(bindings(expr, &self.defs));
        let result = self.rewrite(expr, depth);
        self.bound.truncate(n);
        result
    }

    fn rewrite(&mut self, expr: &Expr, depth: usize) -> Expr {
        let expr = map_expr_children_mut(expr, &mut |child| self.walk(child, depth));
        if let ExprKind::Prefix(PrefixOp::Domain, record) = &expr.kind
            && let ExprKind::RecordLit(fields) = &record.kind
            && let Some(keys) = empty_field_domain(fields, expr.span)
        {
            return keys;
        }
        if let ExprKind::Infix(op @ (InfixOp::Eq | InfixOp::Neq), a, b) = &expr.kind
            && let Some(test) = products::compare_empty(op, a, b)
        {
            return test;
        }
        if self.builtin_numbers
            && !self.bound.iter().any(|(n, _)| matches!(n.as_str(), "Nat" | "Int"))
            && let ExprKind::Infix(op @ (InfixOp::In | InfixOp::NotIn), value, set) = &expr.kind
            && let Some(test) = self.function_space(value, set)
        {
            return if matches!(op, InfixOp::NotIn) {
                Expr::new(ExprKind::Prefix(PrefixOp::Not, Box::new(test)), expr.span)
            } else {
                test
            };
        }
        if self.record_predicate
            && let ExprKind::Infix(op @ (InfixOp::In | InfixOp::NotIn), value, set) = &expr.kind
            && let Some(test) = self.record_domain_test(value, set)
        {
            return if matches!(op, InfixOp::NotIn) {
                Expr::new(ExprKind::Prefix(PrefixOp::Not, Box::new(test)), expr.span)
            } else {
                test
            };
        }
        // Literal domains let plain string fields stay strings. Computed
        // domains use the same exact named sets as ordinary membership.
        if depth > 0
            && let ExprKind::Infix(op @ (InfixOp::In | InfixOp::NotIn), value, set) = &expr.kind
            && let Some(strings) = extract_string_set(set, &self.defs)
        {
            let items =
                strings.into_iter().map(|s| Expr::new(ExprKind::Str(s), set.span)).collect();
            return infix(op.clone(), value, &Expr::new(ExprKind::SetLit(items), set.span));
        }
        // A LET alias of a static set is used at its declared domain. Only
        // discharge a sole alias when membership is its only use.
        if let ExprKind::Let { defs, body } = &expr.kind
            && let [alias] = defs.as_slice()
            && alias.params.is_empty()
            && !alias.is_recursive
            && let ExprKind::Ident(domain) = &alias.body.kind
            && !self.bound.iter().any(|(n, _)| n == domain)
            && self.holds_records(&alias.body, 0)
            && let ExprKind::Infix(op @ (InfixOp::In | InfixOp::NotIn), value, set) = &body.kind
            && matches!(&set.kind, ExprKind::Ident(name) if name == &alias.name)
            && self.simple_value(value)
        {
            return self.walk(&infix(op.clone(), value, &alias.body), depth);
        }
        let result = match &expr.kind {
            ExprKind::Infix(op @ (InfixOp::In | InfixOp::NotIn), value, set)
                if !self.bound.iter().any(|(name, _)| self.defs.contains_key(name))
                    && self.holds_records(set, 0)
                    && !self.scalar_literal_set(set, 0) =>
            {
                self.member(value, set, 0).map(|test| match op {
                    InfixOp::NotIn => {
                        Expr::new(ExprKind::Prefix(PrefixOp::Not, Box::new(test)), expr.span)
                    }
                    _ => test,
                })
            }
            _ => None,
        };
        // A definition brought in by the rewrite may test a record of its own.
        match result {
            Some(test) if depth < MAX_DEPTH => self.walk(&test, depth + 1),
            Some(_) => {
                Expr::new(ExprKind::Unsupported("recursive record membership".into()), expr.span)
            }
            None => expr,
        }
    }

    // An infinite function or function space cannot be built to test
    // membership. Unfold only the exact named value used in this test.
    fn function_space(&self, value: &Expr, set: &Expr) -> Option<Expr> {
        let resolve = |name: &str| {
            let d = self.defs.get(name)?;
            (d.params.is_empty() && !self.bound.iter().any(|(n, _)| n == name)).then_some(&d.body)
        };
        if let ExprKind::Prefix(PrefixOp::Domain, f) = &set.kind {
            let function = match &f.kind {
                ExprKind::Ident(name) => resolve(name)?,
                _ => f.as_ref(),
            };
            let ExprKind::FuncLit { bounds, .. } = &function.kind else { return None };
            let [bound] = bounds.as_slice() else { return None };
            let [BoundPat::Ident(_)] = bound.pats.as_slice() else { return None };
            return match &bound.domain.kind {
                ExprKind::IntSet | ExprKind::NatSet => {
                    Some(infix(InfixOp::In, value, &bound.domain))
                }
                ExprKind::Prefix(PrefixOp::Powerset, base)
                    if matches!(base.kind, ExprKind::IntSet | ExprKind::NatSet) =>
                {
                    Some(infix(InfixOp::SubsetEq, value, base))
                }
                _ => None,
            };
        }
        let family = match &set.kind {
            ExprKind::Ident(name) => resolve(name)?,
            _ => set,
        };
        let ExprKind::FuncSet { domain, codomain } = &family.kind else { return None };
        if !matches!(codomain.kind, ExprKind::NatSet | ExprKind::IntSet) {
            return None;
        }
        let required = literal_range_len(domain)? as usize;
        // Distinct keys cannot outnumber the literals in a constructor.
        // Check only total constructors so no demanded value is lost.
        let upper = match &value.kind {
            ExprKind::RecordLit(fields)
                if fields.iter().all(|(_, v)| {
                    matches!(v.kind, ExprKind::Int(_) | ExprKind::Str(_) | ExprKind::Bool(_))
                }) =>
            {
                Some(fields.len())
            }
            ExprKind::FuncLit { bounds, body }
                if let [bound] = bounds.as_slice()
                    && let [BoundPat::Ident(i)] = bound.pats.as_slice()
                    && let ExprKind::SetLit(keys) = &bound.domain.kind
                    && keys.iter().all(|k| matches!(k.kind, ExprKind::Str(_)))
                    && matches!(&body.kind, ExprKind::Ident(n) if n == i) =>
            {
                Some(keys.len())
            }
            _ => None,
        };
        if upper.is_some_and(|n| n < required) {
            return Some(Expr::new(ExprKind::Bool(false), value.span));
        }
        matches!(set.kind, ExprKind::Ident(_)).then(|| infix(InfixOp::In, value, family))
    }

    // Avoid replacing eager record construction by short-circuiting field
    // tests if a later field could fault or choose a different value.
    fn simple_value(&self, value: &Expr) -> bool {
        match &value.kind {
            ExprKind::Int(_) | ExprKind::Bool(_) | ExprKind::Str(_) => true,
            ExprKind::Ident(n) => self
                .bound
                .iter()
                .rev()
                .find(|(name, _)| name == n)
                .map_or_else(|| self.variables.contains(n), |(_, evaluated)| *evaluated),
            ExprKind::RecordLit(fs) => fs.iter().all(|(_, v)| self.simple_value(v)),
            ExprKind::SetLit(vs) => vs.iter().all(|v| self.simple_value(v)),
            _ => false,
        }
    }

    fn literal_domain(&self, e: &Expr, depth: usize) -> bool {
        match &e.kind {
            ExprKind::SetLit(vs) => vs.iter().all(|v| self.simple_value(v)),
            ExprKind::Prefix(PrefixOp::Powerset, sub) => {
                extract_string_set(sub, &self.defs).is_some()
            }
            ExprKind::RecordSet(_) => self.holds_records(e, depth + 1),
            ExprKind::Ident(_) => {
                self.simple_value(e)
                    || extract_string_set(e, &self.defs).is_some()
                    || self.holds_records(e, depth + 1)
            }
            _ => extract_string_set(e, &self.defs).is_some(),
        }
    }

    // The scalar emitter evaluates literal fields and domains eagerly and
    // reports incomparable field types at the point of use.
    fn scalar_literal_set(&self, set: &Expr, depth: usize) -> bool {
        match &set.kind {
            ExprKind::RecordSet(fields) => {
                fields.iter().all(|(_, e)| matches!(e.kind, ExprKind::SetLit(_)))
            }
            ExprKind::Ident(name) if depth < MAX_DEPTH => self.defs.get(name).is_some_and(|d| {
                d.params.is_empty() && self.scalar_literal_set(&d.body, depth + 1)
            }),
            _ => false,
        }
    }

    fn holds_records(&self, set: &Expr, depth: usize) -> bool {
        if depth > MAX_DEPTH {
            return false;
        }
        match &set.kind {
            ExprKind::RecordSet(fields) => {
                fields.iter().all(|(_, e)| self.literal_domain(e, depth))
            }
            ExprKind::Ident(name) => self
                .defs
                .get(name)
                .is_some_and(|d| d.params.is_empty() && self.holds_records(&d.body, depth + 1)),
            ExprKind::Infix(InfixOp::Cup, a, b) => {
                self.holds_records(a, depth + 1) && self.holds_records(b, depth + 1)
            }
            ExprKind::Prefix(PrefixOp::Union, sets) => match &sets.kind {
                ExprKind::SetLit(sets) => {
                    !sets.is_empty() && sets.iter().all(|s| self.holds_records(s, depth + 1))
                }
                _ => false,
            },
            ExprKind::SetFilter { bound, filter }
                if let ExprKind::Infix(InfixOp::In, lhs, rhs) = &filter.kind
                    && let ExprKind::FieldAccess(base, field) = &lhs.kind
                    && let [BoundPat::Ident(n)] = bound.pats.as_slice()
                    && matches!(&base.kind, ExprKind::Ident(name) if name == n)
                    && let ExprKind::RecordSet(fields) = &bound.domain.kind
                    && fields.iter().any(|(k, _)| k == field)
                    && extract_string_set(rhs, &self.defs).is_some() =>
            {
                self.holds_records(&bound.domain, depth + 1)
            }
            _ => false,
        }
    }

    /// `value \in set` without a record built in place, or `None` if `value` is one that something
    /// else keeps, such as a variable, so that its type already says what it holds.
    fn member(&self, value: &Expr, set: &Expr, depth: usize) -> Option<Expr> {
        let span = value.span;
        let test =
            |v: &Expr| self.member(v, set, depth + 1).unwrap_or_else(|| infix(InfixOp::In, v, set));
        let refuse = || {
            let what = "membership of a constructed value in a record set";
            Some(Expr::new(ExprKind::Unsupported(what.into()), span))
        };
        if depth > MAX_DEPTH {
            return refuse();
        }
        match &value.kind {
            ExprKind::RecordLit(fields) if self.simple_value(value) => {
                Some(self.record_member(value, fields, set, depth))
            }
            ExprKind::If { cond, then_br, else_br } => {
                let kept = self.member(then_br, set, depth + 1).is_none()
                    && self.member(else_br, set, depth + 1).is_none();
                (!kept).then(|| {
                    let kind = ExprKind::If {
                        cond: cond.clone(),
                        then_br: Box::new(test(then_br)),
                        else_br: Box::new(test(else_br)),
                    };
                    Expr::new(kind, span)
                })
            }
            ExprKind::Case { arms, other } => {
                let values = arms.iter().map(|(_, v)| v).chain(other.as_deref());
                let kept = values.into_iter().all(|v| self.member(v, set, depth + 1).is_none());
                (!kept).then(|| {
                    let kind = ExprKind::Case {
                        arms: arms.iter().map(|(c, v)| (c.clone(), test(v))).collect(),
                        other: other.as_ref().map(|v| Box::new(test(v))),
                    };
                    Expr::new(kind, span)
                })
            }
            ExprKind::Except { base, updates } => match self.except(base, updates, depth) {
                Some(record) => self.member(&record, set, depth + 1),
                None => None,
            },
            ExprKind::Apply { callee, args } => {
                let ExprKind::Ident(name) = &callee.kind else { return None };
                let def = self.defs.get(name)?;
                if def.is_recursive || def.params.len() != args.len() {
                    return refuse();
                }
                let args = def.params.iter().zip(args).map(|(p, a)| (p.name.clone(), a.clone()));
                self.member(&subst_expr(&def.body, &args.collect()), set, depth + 1)
            }
            ExprKind::Ident(name) => {
                let def = self.defs.get(name).filter(|d| d.params.is_empty())?;
                self.member(&def.body, set, depth + 1)
            }
            ExprKind::Let { defs, body } => {
                // In order: a definition may use the ones before it.
                let mut values = HashMap::new();
                for def in defs.iter().filter(|d| d.params.is_empty() && !d.is_recursive) {
                    let value = subst_expr(&def.body, &values);
                    values.insert(def.name.clone(), value);
                }
                self.member(&subst_expr(body, &values), set, depth + 1)
            }
            _ => None,
        }
    }

    /// The record `[base EXCEPT ..]` is, when `base` is written out and each update is of a field.
    fn except(&self, base: &Expr, updates: &[ExceptUpdate], depth: usize) -> Option<Expr> {
        if depth > MAX_DEPTH {
            return None;
        }
        let mut fields = match &base.kind {
            ExprKind::RecordLit(fields) if self.simple_value(base) => fields.clone(),
            ExprKind::Ident(name) => {
                let def = self.defs.get(name).filter(|d| d.params.is_empty())?;
                return self.except(&def.body, updates, depth + 1);
            }
            _ => return None,
        };
        for update in updates {
            let field = match update.path.as_slice() {
                [ExceptStep::Field(field)] => field,
                [ExceptStep::Index(index)] => match index.as_slice() {
                    [Expr { kind: ExprKind::Str(field), .. }] => field,
                    _ => return None,
                },
                _ => return None,
            };
            let (_, value) = fields.iter_mut().find(|(k, _)| k == field)?;
            *value = replace_at(&update.value, value);
            if !self.simple_value(value) {
                return None;
            }
        }
        Some(Expr::new(ExprKind::RecordLit(fields), base.span))
    }

    /// `[fields] \in set`, where `record` is that value.
    fn record_member(
        &self,
        record: &Expr,
        fields: &[(String, Expr)],
        set: &Expr,
        depth: usize,
    ) -> Expr {
        let span = record.span;
        let again = |s: &Expr| self.record_member(record, fields, s, depth + 1);
        let unchanged = || infix(InfixOp::In, record, set);
        if depth > MAX_DEPTH {
            let what = "membership of a record in a set defined too deeply";
            return Expr::new(ExprKind::Unsupported(what.into()), span);
        }
        if !self.holds_records(set, 0) {
            return unchanged();
        }
        match &set.kind {
            ExprKind::RecordSet(sets) => {
                let names = |fs: &[(String, Expr)]| {
                    fs.iter().map(|(k, _)| k.clone()).collect::<BTreeSet<_>>()
                };
                if names(fields).len() != fields.len() || names(sets).len() != sets.len() {
                    return Expr::new(ExprKind::Unsupported("duplicate record field".into()), span);
                }
                if names(fields) != names(sets) {
                    return Expr::new(ExprKind::Bool(false), span);
                }
                let tests = sets.iter().filter_map(|(field, set)| {
                    let (_, value) = fields.iter().find(|(k, _)| k == field)?;
                    if let ExprKind::Prefix(PrefixOp::Powerset, domain) = &set.kind
                        && let ExprKind::SetLit(items) = &value.kind
                        && (!items.is_empty() || extract_string_set(domain, &self.defs).is_some())
                    {
                        // The empty conjunction is true even when the enum
                        // representing the declared domain later grows.
                        let checks = items.iter().map(|v| infix(InfixOp::In, v, domain)).collect();
                        return Some(Expr::new(ExprKind::ConjList(checks), span));
                    }
                    let nested =
                        self.holds_records(set, 0).then(|| self.member(value, set, depth + 1));
                    Some(nested.flatten().unwrap_or_else(|| infix(InfixOp::In, value, set)))
                });
                Expr::new(ExprKind::ConjList(tests.collect()), span)
            }
            ExprKind::Ident(name) => match self.defs.get(name) {
                Some(def) if def.params.is_empty() => again(&def.body),
                _ => unchanged(),
            },
            ExprKind::Infix(InfixOp::Cup, a, b) => {
                Expr::new(ExprKind::DisjList(vec![again(a), again(b)]), span)
            }
            ExprKind::Prefix(PrefixOp::Union, sets) => match &sets.kind {
                ExprKind::SetLit(sets) => {
                    Expr::new(ExprKind::DisjList(sets.iter().map(again).collect()), span)
                }
                _ => unchanged(),
            },
            ExprKind::SetFilter { bound, filter } => match bound.pats.as_slice() {
                [BoundPat::Ident(name)] => {
                    let binding = HashMap::from([(name.clone(), record.clone())]);
                    let filter = project_fields(&subst_expr(filter, &binding));
                    let tests = vec![again(&bound.domain), filter];
                    Expr::new(ExprKind::ConjList(tests), span)
                }
                _ => unchanged(),
            },
            _ => unchanged(),
        }
    }
}

// DOMAIN needs field names but cannot constrain the item type of a
// literal empty collection. Evaluate all other fields in source order
// before projecting the original, case-sensitive keys.
fn empty_field_domain(fields: &[(String, Expr)], span: Span) -> Option<Expr> {
    let mut values:Vec<_>=fields.iter()
        .filter(|(_,v)| !matches!(&v.kind, ExprKind::SetLit(items)|ExprKind::TupleLit(items) if items.is_empty()))
        .map(|(_,v)|v.clone()).collect();
    if values.len() == fields.len() {
        return None;
    }
    let keys = fields.iter().map(|(n, _)| Expr::new(ExprKind::Str(n.clone()), span)).collect();
    let keys = Expr::new(ExprKind::SetLit(keys), span);
    if values.is_empty() {
        return Some(keys);
    }
    values.push(keys);
    let index = Expr::new(ExprKind::Int(values.len() as i64), span);
    let base = Box::new(Expr::new(ExprKind::TupleLit(values), span));
    Some(Expr::new(ExprKind::FuncApply { base, args: vec![index] }, span))
}

fn infix(op: InfixOp, a: &Expr, b: &Expr) -> Expr {
    Expr::new(ExprKind::Infix(op, Box::new(a.clone()), Box::new(b.clone())), a.span)
}

/// `[f |-> e, ..].f` is `e`.
fn project_fields(expr: &Expr) -> Expr {
    let expr = map_expr_children_mut(expr, &mut project_fields);
    if let ExprKind::FieldAccess(base, field) = &expr.kind
        && let ExprKind::RecordLit(fields) = &base.kind
        && let Some((_, value)) = fields.iter().find(|(k, _)| k == field)
    {
        return value.clone();
    }
    expr
}

/// Replaces `@` with the value an `EXCEPT` updates.
fn replace_at(expr: &Expr, old: &Expr) -> Expr {
    match &expr.kind {
        ExprKind::PrevFuncVal => old.clone(),
        // An inner `EXCEPT` has an `@` of its own.
        ExprKind::Except { .. } => expr.clone(),
        _ => map_expr_children_mut(expr, &mut |child| replace_at(child, old)),
    }
}

fn bindings(expr: &Expr, defs: &HashMap<String, &OpDef>) -> Vec<(String, bool)> {
    let of = |bounds: &[QuantBound]| {
        bounds
            .iter()
            .flat_map(|b| &b.pats)
            .flat_map(BoundPat::names)
            .map(|n| (n.to_owned(), true))
            .collect()
    };
    match &expr.kind {
        ExprKind::Quant { bounds, .. }
        | ExprKind::SetMap { bounds, .. }
        | ExprKind::FuncLit { bounds, .. } => of(bounds),
        ExprKind::SetFilter { bound, .. } => of(std::slice::from_ref(&**bound)),
        ExprKind::UnboundedQuant { vars, .. }
        | ExprKind::TemporalQuant { vars, .. }
        | ExprKind::Lambda { params: vars, .. } => {
            vars.iter().map(|n| (n.clone(), false)).collect()
        }
        ExprKind::Choose { pat, .. } => {
            pat.names().into_iter().map(|n| (n.to_owned(), false)).collect()
        }
        ExprKind::Let { defs: local, .. } => local
            .iter()
            .map(|d| {
                let literal = d.params.is_empty()
                    && !d.is_recursive
                    && extract_string_set(&d.body, defs).is_some();
                (d.name.clone(), literal)
            })
            .collect(),
        _ => Vec::new(),
    }
}
