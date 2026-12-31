//! [`Program::validate`]: every id in range, every arity right, and the model's functions in
//! the shapes the engine needs. It doesn't check types beyond those shapes: the front end
//! does, and a hand-built program in a test is trusted for the rest.

use std::{collections::BTreeSet, fmt};

use crate::{
    Action, ActionId, BranchFormula, ConstId, ContractOwner, Domain, Expr, ExprKind, FnId,
    Function, Local, LocalId, PathStep, Pattern, Program, Span, Step, Temporal, Ty, Type,
    TypeDefKind, TypeId,
};

/// What is wrong with a program, and where.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Invalid {
    pub message: String,
    pub span: Span,
}

impl fmt::Display for Invalid {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.message)
    }
}

impl std::error::Error for Invalid {}

type Result<T = ()> = std::result::Result<T, Invalid>;

impl Program {
    /// Checks the program's ids, arities and model, and returns the first problem.
    pub fn validate(&self) -> Result {
        let v = Validator { program: self };
        v.tables()?;
        v.model()
    }
}

struct Validator<'p> {
    program: &'p Program,
}

/// The locals an expression may use, and where it is, for messages.
struct Scope<'a> {
    locals: &'a [Local],
    what: &'a str,
    owner: Option<ContractOwner>,
}

fn invalid(span: Span, message: impl Into<String>) -> Invalid {
    Invalid { message: message.into(), span }
}

static WILD: Pattern = Pattern::Wild;

/// A constructor of a match scrutinee's type, for exhaustiveness checking.
enum MatchHead {
    Bool(bool),
    Tuple,
    Struct(TypeId),
    Ctor(TypeId, u32),
    Atom(TypeId, u32),
}

struct HeadInfo {
    kind: MatchHead,
    fields: Vec<Ty>,
}

fn flatten_or<'a>(pattern: &'a Pattern, out: &mut Vec<&'a Pattern>) {
    match pattern {
        Pattern::Or(alts) => {
            for alt in alts {
                flatten_or(alt, out);
            }
        }
        other => out.push(other),
    }
}

impl<'p> Validator<'p> {
    fn tables(&self) -> Result {
        let p = self.program;
        for ty in &p.tys {
            self.type_ids(ty)?;
        }
        for def in &p.types {
            match &def.kind {
                TypeDefKind::Struct(fields) => {
                    for field in fields {
                        self.ty(field.ty, field.span)?;
                    }
                }
                TypeDefKind::Variant(ctors) => {
                    for field in ctors.iter().flat_map(|c| &c.fields) {
                        self.ty(field.ty, field.span)?;
                    }
                }
                TypeDefKind::Atoms(_) | TypeDefKind::Abstract => {}
            }
        }
        let state = self.type_id(p.state, Span::default())?;
        if !matches!(p.def(state).kind, TypeDefKind::Struct(_)) {
            return Err(invalid(p.def(state).span, "the state type isn't a struct"));
        }
        for c in &p.consts {
            self.ty(c.ty, c.span)?;
            self.locals(&c.locals)?;
            if let Some(value) = &c.value {
                let scope = Scope { owner: None, locals: &c.locals, what: &c.name };
                self.expr(value, &scope)?;
            } else if !c.locals.is_empty() {
                return Err(invalid(c.span, "an abstract constant has no locals"));
            }
        }
        for (index, f) in p.fns.iter().enumerate() {
            self.function(FnId(index as u32), f)?;
        }
        self.const_order()?;
        for (index, a) in p.actions.iter().enumerate() {
            self.action(ActionId(index as u32), a)?;
        }
        if let Some(id) = p.recursive_action() {
            let action = &p.actions[id.index()];
            return Err(invalid(
                action.span,
                format!(
                    "action {} reaches itself through the actions it takes steps of or asks \
                     `enabled` about; actions are inlined, so none may",
                    action.name
                ),
            ));
        }
        let state_field_count = p.state_fields().len();
        for tr in &p.traits {
            self.type_id(tr.impl_type, Span::default())?;
            for &(aid, _) in &tr.actions {
                self.action_id(aid, Span::default())?;
            }
            for &fid in &tr.fns {
                self.fn_id(fid, Span::default())?;
            }
            for &fid in &tr.spec_fns {
                self.fn_id(fid, Span::default())?;
            }
        }
        for &(field_idx, trait_idx) in &p.opaque_fields {
            if (field_idx as usize) >= state_field_count {
                return Err(invalid(
                    Span::default(),
                    format!("opaque_fields index {field_idx} is out of range for State"),
                ));
            }
            if (trait_idx as usize) >= p.traits.len() {
                return Err(invalid(
                    Span::default(),
                    format!("opaque_fields trait index {trait_idx} is out of range"),
                ));
            }
        }
        for &aid in &p.total_actions {
            self.action_id(aid, Span::default())?;
        }
        Ok(())
    }

    /// `ToNat` takes one integer and gives a `Nat`: it is how a value becomes a `Nat`, so a
    /// program that gave it another shape would break what [`Type::Nat`] promises.
    fn to_nat(&self, args: &[Expr], result: Ty, span: Span) -> Result {
        let integer = |ty: Ty| {
            matches!(self.program.tys.get(ty.index()), Some(Type::Int | Type::Range { .. }))
        };
        match args {
            [arg]
                if integer(arg.ty) && self.program.tys.get(result.index()) == Some(&Type::Nat) =>
            {
                Ok(())
            }
            _ => Err(invalid(span, "ToNat takes one Int and gives a Nat")),
        }
    }

    fn type_ids(&self, ty: &Type) -> Result {
        let span = Span::default();
        match ty {
            Type::Bool
            | Type::Int
            | Type::Nat
            | Type::BitVec(_)
            | Type::Float(_)
            | Type::Rational
            | Type::Char
            | Type::String => Ok(()),
            Type::Range { lo, hi } => {
                self.const_id(*lo, span)?;
                self.const_id(*hi, span).map(drop)
            }
            Type::Def(id) => self.type_id(*id, span).map(drop),
            Type::Set(t) | Type::Seq(t) => self.ty(*t, span),
            Type::Map(k, v) => {
                self.ty(*k, span)?;
                self.ty(*v, span)
            }
            Type::Tuple(items) => items.iter().try_for_each(|t| self.ty(*t, span)),
        }
    }

    fn ty(&self, ty: Ty, span: Span) -> Result {
        if ty.index() < self.program.tys.len() {
            Ok(())
        } else {
            Err(invalid(span, format!("type {} is out of range", ty.0)))
        }
    }

    fn type_id(&self, id: TypeId, span: Span) -> Result<TypeId> {
        if id.index() < self.program.types.len() {
            Ok(id)
        } else {
            Err(invalid(span, format!("type definition {} is out of range", id.0)))
        }
    }

    /// Every constant uses only earlier ones, as the engine evaluates them in order: the
    /// constants its value names, the bounds of the types it lists, and the constants of the
    /// functions it calls, through any number of calls.
    fn const_order(&self) -> Result {
        let p = self.program;
        let fn_consts = fn_consts(p);
        for (i, c) in p.consts.iter().enumerate() {
            let mut later: Option<(ConstId, Option<FnId>)> = None;
            let mut seen = vec![false; p.tys.len()];
            let mut check = |id: ConstId, via: Option<FnId>| {
                if id.index() >= i {
                    later.get_or_insert((id, via));
                }
            };
            collect_ty_consts(p, c.ty, &mut seen, &mut |id| check(id, None));
            c.locals
                .iter()
                .for_each(|l| collect_ty_consts(p, l.ty, &mut seen, &mut |id| check(id, None)));
            let mut calls = Vec::new();
            if let Some(value) = &c.value {
                value.visit(&mut |e| {
                    match e.kind {
                        ExprKind::Const(id) => check(id, None),
                        ExprKind::Call(f, _) => calls.push(f),
                        _ => {}
                    }
                    collect_ty_consts(p, e.ty, &mut seen, &mut |id| check(id, None));
                });
            }
            for f in calls {
                fn_consts[f.index()].iter().for_each(|&id| check(id, Some(f)));
            }
            if let Some((id, via)) = later {
                let through = match via {
                    Some(f) => format!(", through the function {}", p.fns[f.index()].name),
                    None => String::new(),
                };
                let used = &p.consts[id.index()].name;
                return Err(invalid(
                    c.span,
                    format!("constant {} uses {used}, which isn't before it{through}", c.name),
                ));
            }
        }
        Ok(())
    }

    fn const_id(&self, id: ConstId, span: Span) -> Result {
        if id.index() < self.program.consts.len() {
            Ok(())
        } else {
            Err(invalid(span, format!("constant {} is out of range", id.0)))
        }
    }

    fn fn_id(&self, id: FnId, span: Span) -> Result<&'p Function> {
        self.program
            .fns
            .get(id.index())
            .ok_or_else(|| invalid(span, format!("function {} is out of range", id.0)))
    }

    fn action_id(&self, id: ActionId, span: Span) -> Result<&'p Action> {
        self.program
            .actions
            .get(id.index())
            .ok_or_else(|| invalid(span, format!("action {} is out of range", id.0)))
    }

    fn locals(&self, locals: &[Local]) -> Result {
        locals.iter().try_for_each(|l| self.ty(l.ty, l.span))
    }

    fn function(&self, id: FnId, f: &Function) -> Result {
        self.ty(f.ret, f.span)?;
        self.locals(&f.locals)?;
        if f.params as usize > f.locals.len() {
            return Err(invalid(f.span, format!("{} has more parameters than locals", f.name)));
        }
        self.expr(
            &f.body,
            &Scope { owner: Some(ContractOwner::Function(id)), locals: &f.locals, what: &f.name },
        )
    }

    fn action(&self, id: ActionId, a: &Action) -> Result {
        self.locals(&a.locals)?;
        if a.params as usize > a.locals.len() {
            return Err(invalid(a.span, format!("{} has more parameters than locals", a.name)));
        }
        self.step(
            &a.body,
            &Scope { owner: Some(ContractOwner::Action(id)), locals: &a.locals, what: &a.name },
        )
    }

    fn local(&self, id: LocalId, span: Span, scope: &Scope) -> Result {
        if id.index() < scope.locals.len() {
            Ok(())
        } else {
            Err(invalid(span, format!("local {} is out of range in {}", id.0, scope.what)))
        }
    }

    fn domain(&self, domain: &Domain, span: Span, scope: &Scope) -> Result {
        match domain {
            Domain::Set(set) => self.expr(set, scope),
            Domain::Type(ty) => {
                self.ty(*ty, span)?;
                if self.program.finite(*ty) {
                    Ok(())
                } else {
                    Err(invalid(
                        span,
                        format!(
                            "{} ranges over {}, {}",
                            scope.what,
                            self.program.show(*ty),
                            if self.program.tys.iter().any(|t| matches!(t, Type::BitVec(_))) {
                                "which this checker cannot enumerate; supply a finite set"
                            } else {
                                "which has infinitely many values"
                            }
                        ),
                    ))
                }
            }
        }
    }

    fn binders(&self, binders: &[(LocalId, Domain)], span: Span, scope: &Scope) -> Result {
        for (local, domain) in binders {
            self.local(*local, span, scope)?;
            self.domain(domain, span, scope)?;
        }
        Ok(())
    }

    fn step(&self, root: &Step, scope: &Scope) -> Result {
        let mut todo = vec![root];
        while let Some(step) = todo.pop() {
            match step {
                Step::Yield(state) => self.expr(state, scope)?,
                Step::Random { local, domain, outcome } => {
                    self.local(*local, outcome.span, scope)?;
                    self.domain(domain, outcome.span, scope)?;
                    self.expr(outcome, scope)?;
                }
                Step::Stop => {}
                Step::Let { local, value, then } => {
                    self.local(*local, value.span, scope)?;
                    self.expr(value, scope)?;
                    todo.push(then);
                }
                Step::OneOf { local, domain, then } => {
                    self.local(*local, Span::default(), scope)?;
                    self.domain(domain, Span::default(), scope)?;
                    todo.push(then);
                }
                Step::Any(branches) => todo.extend(branches.iter().rev()),
                Step::If { cond, then, otherwise } => {
                    self.expr(cond, scope)?;
                    todo.push(otherwise);
                    todo.push(then);
                }
                Step::Match { scrutinee, arms } => {
                    self.expr(scrutinee, scope)?;
                    for (pattern, _) in arms {
                        self.pattern(pattern, scrutinee.ty, scrutinee.span, scope)?;
                    }
                    self.exhaustive(scrutinee.ty, arms.iter().map(|(p, _)| p), scrutinee.span)?;
                    todo.extend(arms.iter().rev().map(|(_, arm)| arm));
                }
                Step::Bind { local, action, args, then } => {
                    let span = args.first().map_or_else(Span::default, |a| a.span);
                    self.local(*local, span, scope)?;
                    self.call(self.action_id(*action, span)?.params, args, span, scope)?;
                    todo.push(then);
                }
            }
        }
        Ok(())
    }

    /// A call of a predicate on `states` states and then `args`.
    fn predicate_call(
        &self,
        f: FnId,
        states: u32,
        args: &[Expr],
        span: Span,
        scope: &Scope,
    ) -> Result {
        let f = self.fn_id(f, span)?;
        if f.params != states + args.len() as u32 {
            return Err(invalid(
                span,
                format!(
                    "{} takes {} parameters, not {} states and {} arguments",
                    f.name,
                    f.params,
                    states,
                    args.len()
                ),
            ));
        }
        args.iter().try_for_each(|a| self.expr(a, scope))
    }

    fn call(&self, params: u32, args: &[Expr], span: Span, scope: &Scope) -> Result {
        if args.len() != params as usize {
            return Err(invalid(
                span,
                format!("a call with {} arguments to {params} parameters", args.len()),
            ));
        }
        args.iter().try_for_each(|a| self.expr(a, scope))
    }

    fn pattern(&self, pattern: &Pattern, ty: Ty, span: Span, scope: &Scope) -> Result {
        let p = self.program;
        let mut todo = vec![(pattern, p.tys.get(ty.index()))];
        while let Some((pat, expected)) = todo.pop() {
            match pat {
                Pattern::BitVec(n) if expected != Some(&Type::BitVec(n.ty())) => {
                    return Err(invalid(
                        span,
                        "fixed-width pattern must match the scrutinee's width and signedness",
                    ));
                }
                Pattern::Int(_) if matches!(expected, Some(Type::BitVec(_))) => {
                    return Err(invalid(span, "a fixed-width pattern requires a suffixed literal"));
                }
                Pattern::Wild
                | Pattern::Bool(_)
                | Pattern::Int(_)
                | Pattern::BitVec(_)
                | Pattern::Float(_)
                | Pattern::Rational(_)
                | Pattern::Char(_)
                | Pattern::Str(_) => {}
                Pattern::Bind(id) => self.local(*id, span, scope)?,
                Pattern::Atom(ty, atom) => self.atom(*ty, *atom, span)?,
                Pattern::Ctor(ty, ctor, ps) => {
                    self.ctor(*ty, *ctor, ps.len(), span)?;
                    let TypeDefKind::Variant(cs) = &p.def(*ty).kind else { unreachable!() };
                    let fields = &cs[*ctor as usize].fields;
                    todo.extend(
                        ps.iter()
                            .zip(fields)
                            .rev()
                            .map(|(pat, field)| (pat, p.tys.get(field.ty.index()))),
                    );
                }
                Pattern::Struct(id, ps) => {
                    let fields = match &p.def(*id).kind {
                        TypeDefKind::Struct(fields) => fields,
                        _ => {
                            return Err(invalid(span, "struct pattern on non-struct type"));
                        }
                    };
                    if ps.len() != fields.len() {
                        return Err(invalid(span, "struct pattern field count mismatch"));
                    }
                    todo.extend(
                        ps.iter()
                            .zip(fields)
                            .rev()
                            .map(|(pat, field)| (pat, p.tys.get(field.ty.index()))),
                    );
                }
                Pattern::Tuple(ps) => {
                    let tys = match expected {
                        Some(Type::Tuple(ts)) => ts.as_slice(),
                        _ => &[],
                    };
                    todo.extend(
                        ps.iter()
                            .enumerate()
                            .rev()
                            .map(|(i, pat)| (pat, tys.get(i).and_then(|t| p.tys.get(t.index())))),
                    );
                }
                Pattern::Or(ps) => todo.extend(ps.iter().rev().map(|pat| (pat, expected))),
            }
        }
        Ok(())
    }

    fn exhaustive<'a>(
        &self,
        ty: Ty,
        patterns: impl IntoIterator<Item = &'a Pattern>,
        span: Span,
    ) -> Result {
        let rows: Vec<Vec<&Pattern>> = patterns.into_iter().map(|p| vec![p]).collect();
        if rows.is_empty() {
            return Err(invalid(span, "a `match` needs an arm"));
        }
        if self.uncovered(&[ty], rows) {
            return Err(invalid(span, "this `match` doesn't cover every value; add an arm or `_`"));
        }
        Ok(())
    }

    /// Whether some value of `tys` is matched by no row. Maranget's usefulness check,
    /// mirroring `spock_types` lowering's exhaustiveness checker.
    fn uncovered(&self, tys: &[Ty], rows: Vec<Vec<&Pattern>>) -> bool {
        let Some((&ty, rest)) = tys.split_first() else {
            return rows.is_empty();
        };
        let mut split = Vec::new();
        for row in rows {
            let mut alts = Vec::new();
            flatten_or(row[0], &mut alts);
            for alt in alts {
                let mut row = row.clone();
                row[0] = alt;
                split.push(row);
            }
        }
        let wild = |p: &Pattern| matches!(p, Pattern::Wild | Pattern::Bind(_));
        if !split.is_empty() && split.iter().all(|row| wild(row[0])) {
            let rows = split.iter().map(|row| row[1..].to_vec()).collect();
            return self.uncovered(rest, rows);
        }
        let Some(heads) = self.match_heads(ty) else {
            // A type whose values have no constructors here is covered only by a wildcard.
            let rows =
                split.iter().filter(|row| wild(row[0])).map(|row| row[1..].to_vec()).collect();
            return self.uncovered(rest, rows);
        };
        for head in heads {
            let arity = head.fields.len();
            let rows = split
                .iter()
                .filter_map(|row| {
                    let mut out: Vec<&Pattern> = match (row[0], &head.kind) {
                        (p, _) if wild(p) => vec![&WILD; arity],
                        (Pattern::Bool(b), MatchHead::Bool(h)) if b == h => Vec::new(),
                        (Pattern::Ctor(t, c, subs), MatchHead::Ctor(ht, hc))
                            if t == ht && c == hc =>
                        {
                            subs.iter().collect()
                        }
                        (Pattern::Struct(t, items), MatchHead::Struct(ht)) if t == ht => {
                            items.iter().collect()
                        }
                        (Pattern::Tuple(items), MatchHead::Tuple) => items.iter().collect(),
                        (Pattern::Atom(t, i), MatchHead::Atom(ht, hi)) if t == ht && i == hi => {
                            Vec::new()
                        }
                        _ => return None,
                    };
                    out.extend(&row[1..]);
                    Some(out)
                })
                .collect();
            let mut fields = head.fields;
            fields.extend_from_slice(rest);
            if self.uncovered(&fields, rows) {
                return true;
            }
        }
        false
    }

    fn match_heads(&self, ty: Ty) -> Option<Vec<HeadInfo>> {
        let head = |kind, fields| HeadInfo { kind, fields };
        match self.program.ty(ty) {
            Type::Bool => Some(vec![
                head(MatchHead::Bool(false), Vec::new()),
                head(MatchHead::Bool(true), Vec::new()),
            ]),
            Type::Tuple(items) => Some(vec![head(MatchHead::Tuple, items.clone())]),
            Type::Def(id) => match &self.program.def(*id).kind {
                TypeDefKind::Variant(ctors) => Some(
                    ctors
                        .iter()
                        .enumerate()
                        .map(|(i, c)| {
                            head(
                                MatchHead::Ctor(*id, i as u32),
                                c.fields.iter().map(|f| f.ty).collect(),
                            )
                        })
                        .collect(),
                ),
                TypeDefKind::Struct(fields) => {
                    Some(vec![head(MatchHead::Struct(*id), fields.iter().map(|f| f.ty).collect())])
                }
                TypeDefKind::Atoms(atoms) => Some(
                    (0..atoms.len() as u32)
                        .map(|i| head(MatchHead::Atom(*id, i), Vec::new()))
                        .collect(),
                ),
                TypeDefKind::Abstract => None,
            },
            _ => None,
        }
    }

    fn atom(&self, ty: TypeId, atom: u32, span: Span) -> Result {
        match &self.program.def(self.type_id(ty, span)?).kind {
            TypeDefKind::Atoms(atoms) if (atom as usize) < atoms.len() => Ok(()),
            _ => Err(invalid(
                span,
                format!("atom {atom} of {} doesn't exist", self.program.def(ty).name),
            )),
        }
    }

    fn ctor(&self, ty: TypeId, ctor: u32, arity: usize, span: Span) -> Result {
        let def = self.program.def(self.type_id(ty, span)?);
        match &def.kind {
            TypeDefKind::Variant(ctors) => match ctors.get(ctor as usize) {
                Some(c) if c.fields.len() == arity => Ok(()),
                Some(c) => Err(invalid(
                    span,
                    format!("{} takes {} fields, not {arity}", c.name, c.fields.len()),
                )),
                None => {
                    Err(invalid(span, format!("constructor {ctor} of {} doesn't exist", def.name)))
                }
            },
            _ => Err(invalid(span, format!("{} isn't a variant", def.name))),
        }
    }

    fn field_count(&self, ty: TypeId, span: Span) -> Result<usize> {
        let def = self.program.def(self.type_id(ty, span)?);
        match &def.kind {
            TypeDefKind::Struct(fields) => Ok(fields.len()),
            _ => Err(invalid(span, format!("{} isn't a struct", def.name))),
        }
    }

    fn expr(&self, root: &Expr, scope: &Scope) -> Result {
        let mut todo = vec![root];
        while let Some(expr) = todo.pop() {
            self.validate_expr_node(expr, scope, &mut todo)?;
        }
        Ok(())
    }

    fn push_domain<'a>(
        &self,
        d: &'a Domain,
        span: Span,
        scope: &Scope,
        todo: &mut Vec<&'a Expr>,
    ) -> Result {
        match d {
            Domain::Set(set) => {
                todo.push(set);
                Ok(())
            }
            Domain::Type(ty) => self.domain(&Domain::Type(*ty), span, scope),
        }
    }

    fn validate_expr_node<'a>(
        &self,
        expr: &'a Expr,
        scope: &Scope,
        todo: &mut Vec<&'a Expr>,
    ) -> Result {
        let span = expr.span;
        self.ty(expr.ty, span)?;
        match &expr.kind {
            ExprKind::Bool(_)
            | ExprKind::Int(_)
            | ExprKind::Float(_)
            | ExprKind::Rational(_)
            | ExprKind::Char(_)
            | ExprKind::Str(_) => Ok(()),
            ExprKind::BitVec(n) => {
                if self.program.ty(expr.ty) != &Type::BitVec(n.ty()) {
                    return Err(invalid(
                        span,
                        "fixed-width literal has a different type from its expression",
                    ));
                }
                Ok(())
            }
            ExprKind::Builtin(crate::Builtin::Contract { owner, post }, args) => {
                if scope.owner != Some(*owner) {
                    return Err(invalid(span, "contract belongs to a different callable"));
                }
                let (params, result) = match *owner {
                    ContractOwner::Function(id) => {
                        let f = self.fn_id(id, span)?;
                        (f.params, Some(f.ret))
                    }
                    ContractOwner::Action(id) => {
                        let a = self.action_id(id, span)?;
                        (
                            a.params,
                            a.body.nodes().find_map(|step| match step {
                                Step::Yield(e) | Step::Random { outcome: e, .. } => Some(e.ty),
                                _ => None,
                            }),
                        )
                    }
                };
                if args.len() != 1 + params as usize + usize::from(*post) {
                    return Err(invalid(span, "wrong number of contract arguments"));
                }
                self.ty(args[0].ty, span)?;
                if self.program.ty(expr.ty) != &Type::Bool
                    || self.program.ty(args[0].ty) != &Type::Bool
                {
                    return Err(invalid(span, "contract predicate and assertion must be Boolean"));
                }
                for (index, arg) in args[1..].iter().enumerate() {
                    let ExprKind::Local(local) = arg.kind else {
                        return Err(invalid(span, "a contract argument must refer to a local"));
                    };
                    self.local(local, span, scope)?;
                    let position_ok = if index < params as usize {
                        local.index() == index
                    } else {
                        local.0 >= params && result.is_none_or(|ty| ty == arg.ty)
                    };
                    if !position_ok || scope.locals[local.index()].ty != arg.ty {
                        return Err(invalid(span, "invalid parameter or result in contract"));
                    }
                }
                todo.extend(args.iter().rev());
                Ok(())
            }
            ExprKind::Builtin(crate::Builtin::BitVec(op), args) => {
                op.check_types(self.program, args, expr.ty).map_err(|why| invalid(span, why))?;
                todo.extend(args.iter().rev());
                Ok(())
            }
            ExprKind::Builtin(crate::Builtin::ToNat, args) => {
                self.to_nat(args, expr.ty, span)?;
                todo.extend(args.iter().rev());
                Ok(())
            }
            ExprKind::Atom(ty, atom) => self.atom(*ty, *atom, span),
            ExprKind::Const(id) => self.const_id(*id, span),
            ExprKind::Local(id) => self.local(*id, span, scope),
            ExprKind::Field(base, field) => {
                self.ty(base.ty, base.span)?;
                match self.program.ty(base.ty) {
                    Type::Def(id) if (*field as usize) < self.field_count(*id, span)? => {
                        todo.push(base);
                        Ok(())
                    }
                    _ => Err(invalid(
                        span,
                        format!("field {field} of a {} doesn't exist", self.program.show(base.ty)),
                    )),
                }
            }
            ExprKind::Component(base, i) => {
                self.ty(base.ty, base.span)?;
                match self.program.ty(base.ty) {
                    Type::Tuple(items) if (*i as usize) < items.len() => {
                        todo.push(base);
                        Ok(())
                    }
                    _ => Err(invalid(
                        span,
                        format!("component {i} of a {} doesn't exist", self.program.show(base.ty)),
                    )),
                }
            }
            ExprKind::Index(a, b) | ExprKind::Binary(_, a, b) => {
                todo.push(b);
                todo.push(a);
                Ok(())
            }
            ExprKind::Unary(_, a) => {
                todo.push(a);
                Ok(())
            }
            ExprKind::Builtin(_, args)
            | ExprKind::Tuple(args)
            | ExprKind::Set(args)
            | ExprKind::Seq(args) => {
                todo.extend(args.iter().rev());
                Ok(())
            }
            ExprKind::Call(f, args) => {
                let params = self.fn_id(*f, span)?.params;
                if args.len() != params as usize {
                    return Err(invalid(
                        span,
                        format!("a call with {} arguments to {params} parameters", args.len()),
                    ));
                }
                todo.extend(args.iter().rev());
                Ok(())
            }
            ExprKind::If { cond, then, otherwise } => {
                todo.push(otherwise);
                todo.push(then);
                todo.push(cond);
                Ok(())
            }
            ExprKind::Match { scrutinee, arms } => {
                for (pattern, _) in arms {
                    self.pattern(pattern, scrutinee.ty, span, scope)?;
                }
                self.exhaustive(scrutinee.ty, arms.iter().map(|(p, _)| p), span)?;
                todo.extend(arms.iter().rev().map(|(_, arm)| arm));
                todo.push(scrutinee);
                Ok(())
            }
            ExprKind::Let { local, value, body } => {
                self.local(*local, span, scope)?;
                todo.push(body);
                todo.push(value);
                Ok(())
            }
            ExprKind::Struct(ty, fields) => {
                let count = self.field_count(*ty, span)?;
                if fields.len() != count {
                    return Err(invalid(
                        span,
                        format!(
                            "{} has {count} fields, not {}",
                            self.program.def(*ty).name,
                            fields.len()
                        ),
                    ));
                }
                todo.extend(fields.iter().rev());
                Ok(())
            }
            ExprKind::Ctor(ty, ctor, fields) => {
                self.ctor(*ty, *ctor, fields.len(), span)?;
                todo.extend(fields.iter().rev());
                Ok(())
            }
            ExprKind::Map(pairs) => {
                for (k, v) in pairs.iter().rev() {
                    todo.push(v);
                    todo.push(k);
                }
                Ok(())
            }
            ExprKind::Update { base, updates } => {
                for (path, value) in updates.iter().rev() {
                    todo.push(value);
                    for step in path.iter().rev() {
                        if let PathStep::Index(key) = step {
                            todo.push(key);
                        }
                    }
                }
                todo.push(base);
                Ok(())
            }
            ExprKind::Quant { binders, body, .. } => {
                todo.push(body);
                for (local, domain) in binders.iter().rev() {
                    self.local(*local, span, scope)?;
                    self.push_domain(domain, span, scope, todo)?;
                }
                Ok(())
            }
            ExprKind::Choose { local, domain, body } => {
                self.local(*local, span, scope)?;
                todo.push(body);
                self.push_domain(domain, span, scope, todo)
            }
            ExprKind::SetOf { binders, filter, value } => {
                todo.push(value);
                if let Some(filter) = filter {
                    todo.push(filter);
                }
                for (local, domain) in binders.iter().rev() {
                    self.local(*local, span, scope)?;
                    self.push_domain(domain, span, scope, todo)?;
                }
                Ok(())
            }
            ExprKind::MapOf { local, domain, value } => {
                self.local(*local, span, scope)?;
                todo.push(value);
                self.push_domain(domain, span, scope, todo)
            }
            ExprKind::Enabled(action, args) => {
                let params = self.action_id(*action, span)?.params;
                if args.len() != params as usize {
                    return Err(invalid(
                        span,
                        format!("a call with {} arguments to {params} parameters", args.len()),
                    ));
                }
                todo.extend(args.iter().rev());
                Ok(())
            }
        }
    }

    fn model(&self) -> Result {
        let p = self.program;
        let m = &p.model;
        let state = p.tys.iter().position(|t| *t == Type::Def(p.state)).map(|i| Ty(i as u32));
        let is_state = |local: Option<&Local>| local.is_some_and(|l| Some(l.ty) == state);
        let init = self.action_id(m.init, m.span)?;
        if init.params != 0 {
            return Err(invalid(init.span, format!("init action {} takes parameters", init.name)));
        }
        let next = self.action_id(m.next, m.span)?;
        if next.params != 1 || !is_state(next.locals.first()) {
            return Err(invalid(
                next.span,
                format!("next action {} must take only self: State", next.name),
            ));
        }
        for id in &m.hidden {
            let action = self.action_id(*id, m.span)?;
            if *id == m.init || *id == m.next || !is_state(action.locals.first()) {
                return Err(invalid(
                    action.span,
                    format!(
                        "hidden action {} must take self: State, and not be init or next",
                        action.name
                    ),
                ));
            }
        }
        let bool_ty = p.tys.iter().position(|t| *t == Type::Bool).map(|i| Ty(i as u32));
        let predicate = |id: FnId, states: usize, what: &str| -> Result {
            let f = self.fn_id(id, m.span)?;
            let shaped = f.params as usize == states
                && f.locals[..states].iter().all(|l| Some(l.ty) == state)
                && Some(f.ret) == bool_ty;
            if shaped {
                Ok(())
            } else {
                let params = if states == 1 { "self: State" } else { "self: State, next: State" };
                Err(invalid(f.span, format!("{what} {} must be fn({params}) -> Bool", f.name)))
            }
        };
        for id in &m.assumptions {
            let f = self.fn_id(*id, m.span)?;
            if f.params != 0 || Some(f.ret) != bool_ty {
                return Err(invalid(f.span, format!("assumption {} must be fn() -> Bool", f.name)));
            }
        }
        for id in &m.invariants {
            predicate(*id, 1, "invariant")?;
        }
        for id in &m.inductive {
            predicate(*id, 1, "inductive invariant")?;
        }
        for id in &m.constraints {
            predicate(*id, 1, "constraint")?;
        }
        for id in &m.step_properties {
            predicate(*id, 2, "step property")?;
        }
        for id in &m.step_constraints {
            predicate(*id, 2, "step constraint")?;
        }
        if let Some(view) = m.view {
            let f = self.fn_id(view, m.span)?;
            if f.params != 1 || !is_state(f.locals.first()) {
                return Err(invalid(
                    f.span,
                    format!("view {} must be fn(self: State) -> T", f.name),
                ));
            }
        }
        if let Some(terminal) = m.terminal {
            if !m.deadlock {
                return Err(invalid(m.span, "terminal is set on a model with deadlock = false"));
            }
            predicate(terminal, 1, "terminal")?;
        }
        for id in &m.symmetry {
            let def = p.def(self.type_id(*id, m.span)?);
            if !matches!(def.kind, TypeDefKind::Atoms(_)) {
                return Err(invalid(
                    def.span,
                    format!("symmetry over {}, which isn't an atom type", def.name),
                ));
            }
        }
        p.probability_model().map_err(|message| invalid(m.span, message))?;
        let has_temporal_ext = m.properties.iter().any(|prop| prop.formula.contains_temporal_ext());
        if has_temporal_ext {
            if !m.symmetry.is_empty() {
                return Err(invalid(
                    m.span,
                    "symmetry is not supported with `guarantees`, `exists_var`, or `forall_var`",
                ));
            }
            if m.view.is_some() {
                return Err(invalid(
                    m.span,
                    "state views are not supported with `guarantees`, `exists_var`, or `forall_var`",
                ));
            }
        }
        for property in &m.properties {
            self.locals(&property.locals)?;
            let scope = Scope { owner: None, locals: &property.locals, what: &property.name };
            if let Temporal::Probability(_, target) = &property.formula {
                predicate(*target, 1, "probability target")?;
            } else if let Temporal::Branch(tree) = &property.formula {
                tree.check_depth().map_err(|message| invalid(property.span, message))?;
                for (node, _) in tree.nodes() {
                    if let BranchFormula::State(f) = node {
                        predicate(*f, 1, "branching-time predicate")?;
                    }
                }
            } else if let Some(tree) = property.formula.past_safety() {
                tree.check_depth().map_err(|message| invalid(property.span, message))?;
                for (node, _) in tree.nodes() {
                    if let crate::PastFormula::State(f) = node {
                        predicate(*f, 1, "past-time predicate")?;
                    }
                }
            } else {
                property
                    .formula
                    .check_depth()
                    .map_err(|message| invalid(property.span, message))?;
                let mut all_pre = BTreeSet::new();
                let mut all_post = BTreeSet::new();
                for node in property.formula.subformulas() {
                    if let Temporal::ExistsVar { pre, post, .. }
                    | Temporal::ForallVar { pre, post, .. } = node
                    {
                        all_pre.insert(*pre);
                        all_post.insert(*post);
                    }
                }
                let mut tctx = TemporalCtx {
                    all_pre: &all_pre,
                    all_post: &all_post,
                    bound: BTreeSet::new(),
                    temporal_pre: BTreeSet::new(),
                    temporal_post: BTreeSet::new(),
                };
                self.temporal(&property.formula, false, property.span, &scope, &mut tctx)?;
            }
        }
        for fairness in &m.fairness {
            self.locals(&fairness.locals)?;
            let scope = Scope { owner: None, locals: &fairness.locals, what: "fairness" };
            self.binders(&fairness.binders, fairness.span, &scope)?;
            let action = self.action_id(fairness.action, fairness.span)?;
            if action.params as usize != fairness.args.len() + 1 || !is_state(action.locals.first())
            {
                return Err(invalid(
                    fairness.span,
                    format!("fairness of {} must give every parameter after self", action.name),
                ));
            }
            fairness.args.iter().try_for_each(|a| self.expr(a, &scope))?;
            if let Some(changes) = fairness.changes {
                self.fn_id(changes, fairness.span)?;
            }
        }
        Ok(())
    }

    /// `formula`, which `always`, `eventually` or `leads_to` encloses if `timed`. A step
    /// predicate needs one around it: it is TLA+'s `[A]_state` under `always` and
    /// `<<A>>_state` under `eventually`, and under neither it would depend on whether the
    /// first step stutters, which TLA+'s level check rejects.
    fn temporal(
        &self,
        formula: &Temporal,
        timed: bool,
        span: Span,
        scope: &Scope,
        tctx: &mut TemporalCtx<'_>,
    ) -> Result {
        match formula {
            Temporal::Branch(_) => {
                Err(invalid(span, "a branching-time formula must be a whole property"))
            }
            Temporal::Probability(..) => {
                Err(invalid(span, "a probability question must be a whole property"))
            }
            Temporal::Past(_) => Err(invalid(
                span,
                "past-time predicates need a whole property of the form always(history)",
            )),
            Temporal::State(f, args) => {
                self.predicate_call(*f, 1, args, span, scope)?;
                for arg in args {
                    if expr_uses_any_local(arg, |id| tctx.all_post.contains(&id)) {
                        return Err(invalid(
                            arg.span,
                            format!(
                                "a temporal variable's next value in {} can only be used inside a step predicate",
                                scope.what
                            ),
                        ));
                    }
                }
                Ok(())
            }
            Temporal::Step(f, args) => {
                self.predicate_call(*f, 2, args, span, scope)?;
                for arg in args {
                    if expr_uses_any_local(arg, |id| {
                        tctx.all_post.contains(&id) && !tctx.temporal_post.contains(&id)
                    }) {
                        return Err(invalid(
                            arg.span,
                            format!(
                                "a temporal variable's next value in {} is used outside its quantifier's scope",
                                scope.what
                            ),
                        ));
                    }
                }
                match timed {
                    true => Ok(()),
                    false => Err(invalid(
                        span,
                        format!(
                            "a step predicate in {} needs `always` or `eventually` around it, \
                             as TLA+'s `[][A]_v` and `<><<A>>_v`",
                            scope.what
                        ),
                    )),
                }
            }
            Temporal::Not(a) => self.temporal(a, timed, span, scope, tctx),
            Temporal::Always(a) | Temporal::Eventually(a) => {
                self.temporal(a, true, span, scope, tctx)
            }
            Temporal::And(items) | Temporal::Or(items) => {
                items.iter().try_for_each(|t| self.temporal(t, timed, span, scope, tctx))
            }
            Temporal::Implies(a, b) => {
                self.temporal(a, timed, span, scope, tctx)?;
                self.temporal(b, timed, span, scope, tctx)
            }
            Temporal::LeadsTo(a, b) => {
                self.temporal(a, true, span, scope, tctx)?;
                self.temporal(b, true, span, scope, tctx)
            }
            Temporal::Guarantees(a, b) => {
                self.temporal(a, false, span, scope, tctx)?;
                self.temporal(b, false, span, scope, tctx)
            }
            Temporal::All(local, domain, body) | Temporal::Any(local, domain, body) => {
                self.local(*local, span, scope)?;
                if tctx.temporal_pre.contains(local)
                    || tctx.temporal_post.contains(local)
                    || tctx.all_post.contains(local)
                {
                    return Err(invalid(
                        span,
                        format!(
                            "quantifier local {} in {} shadows a temporal variable local",
                            local.0, scope.what
                        ),
                    ));
                }
                self.domain(domain, span, scope)?;
                if let Domain::Set(set) = domain
                    && expr_uses_any_local(set, |id| {
                        tctx.all_pre.contains(&id) || tctx.all_post.contains(&id)
                    })
                {
                    return Err(invalid(
                        set.span,
                        format!(
                            "a quantifier domain in {} cannot depend on a temporal variable",
                            scope.what
                        ),
                    ));
                }
                let inserted = tctx.bound.insert(*local);
                let res = self.temporal(body, timed, span, scope, tctx);
                if inserted {
                    tctx.bound.remove(local);
                }
                res
            }
            Temporal::ExistsVar { pre, post, domain, body }
            | Temporal::ForallVar { pre, post, domain, body } => {
                self.local(*pre, span, scope)?;
                self.local(*post, span, scope)?;
                if pre == post {
                    return Err(invalid(
                        span,
                        format!(
                            "temporal quantifier in {} must use distinct pre and post locals",
                            scope.what
                        ),
                    ));
                }
                if scope.locals[pre.index()].ty != scope.locals[post.index()].ty {
                    return Err(invalid(
                        span,
                        format!(
                            "temporal quantifier pre and post locals in {} must have the same type",
                            scope.what
                        ),
                    ));
                }
                if tctx.bound.contains(pre) || tctx.bound.contains(post) {
                    return Err(invalid(
                        span,
                        format!(
                            "temporal quantifier in {} shadows an already-in-scope local",
                            scope.what
                        ),
                    ));
                }
                self.domain(domain, span, scope)?;
                if let Domain::Set(set) = domain
                    && expr_uses_any_local(set, |id| {
                        id == *pre
                            || id == *post
                            || tctx.all_pre.contains(&id)
                            || tctx.all_post.contains(&id)
                    })
                {
                    return Err(invalid(
                        set.span,
                        format!(
                            "a temporal quantifier domain in {} must be constant and cannot reference temporal variables",
                            scope.what
                        ),
                    ));
                }
                tctx.bound.insert(*pre);
                tctx.bound.insert(*post);
                tctx.temporal_pre.insert(*pre);
                tctx.temporal_post.insert(*post);
                let res = self.temporal(body, timed, span, scope, tctx);
                tctx.temporal_post.remove(post);
                tctx.temporal_pre.remove(pre);
                tctx.bound.remove(post);
                tctx.bound.remove(pre);
                res
            }
        }
    }
}

/// Active temporal-binder scope while validating a [`Property`]'s formula.
struct TemporalCtx<'a> {
    all_pre: &'a BTreeSet<LocalId>,
    all_post: &'a BTreeSet<LocalId>,
    bound: BTreeSet<LocalId>,
    temporal_pre: BTreeSet<LocalId>,
    temporal_post: BTreeSet<LocalId>,
}

fn expr_uses_any_local(expr: &Expr, mut pred: impl FnMut(LocalId) -> bool) -> bool {
    let mut found = false;
    expr.visit(&mut |e| {
        if let ExprKind::Local(id) = e.kind
            && pred(id)
        {
            found = true;
        }
    });
    found
}

/// The constants each function uses: those it names and the bounds of its types, and those of
/// the functions it calls, through any number of calls.
fn collect_ty_consts(p: &Program, ty: Ty, seen: &mut [bool], mut f: impl FnMut(ConstId)) {
    if ty.index() >= seen.len() || seen[ty.index()] {
        return;
    }
    let mut work = vec![ty];
    while let Some(t) = work.pop() {
        if t.index() >= seen.len() || seen[t.index()] {
            continue;
        }
        seen[t.index()] = true;
        match p.ty(t) {
            Type::Bool
            | Type::Int
            | Type::Nat
            | Type::BitVec(_)
            | Type::Float(_)
            | Type::Rational
            | Type::Char
            | Type::String => {}
            Type::Range { lo, hi } => {
                f(*lo);
                f(*hi);
            }
            Type::Set(a) | Type::Seq(a) => work.push(*a),
            Type::Map(k, v) => {
                work.push(*k);
                work.push(*v);
            }
            Type::Tuple(items) => work.extend(items.iter().copied()),
            Type::Def(id) if id.index() < p.types.len() => match &p.def(*id).kind {
                TypeDefKind::Atoms(_) | TypeDefKind::Abstract => {}
                TypeDefKind::Struct(fields) => work.extend(fields.iter().map(|fld| fld.ty)),
                TypeDefKind::Variant(ctors) => {
                    for c in ctors {
                        work.extend(c.fields.iter().map(|fld| fld.ty));
                    }
                }
            },
            Type::Def(_) => {}
        }
    }
}

fn fn_consts(p: &Program) -> Vec<BTreeSet<ConstId>> {
    let mut callees: Vec<Vec<FnId>> = Vec::with_capacity(p.fns.len());
    let mut consts: Vec<BTreeSet<ConstId>> = Vec::with_capacity(p.fns.len());
    for f in &p.fns {
        let mut named = BTreeSet::new();
        let mut calls = Vec::new();
        let mut seen = vec![false; p.tys.len()];
        collect_ty_consts(p, f.ret, &mut seen, |id| {
            named.insert(id);
        });
        for local in &f.locals {
            collect_ty_consts(p, local.ty, &mut seen, |id| {
                named.insert(id);
            });
        }
        f.body.visit(&mut |e| {
            match e.kind {
                ExprKind::Const(id) => {
                    named.insert(id);
                }
                ExprKind::Call(g, _) => calls.push(g),
                _ => {}
            }
            collect_ty_consts(p, e.ty, &mut seen, |id| {
                named.insert(id);
            });
        });
        consts.push(named);
        callees.push(calls);
    }
    // Functions may be recursive, so this repeats until no function gains a constant.
    let mut changed = true;
    while changed {
        changed = false;
        for f in 0..consts.len() {
            for g in &callees[f] {
                let gained: Vec<ConstId> =
                    consts[g.index()].difference(&consts[f]).copied().collect();
                changed |= !gained.is_empty();
                consts[f].extend(gained);
            }
        }
    }
    consts
}
