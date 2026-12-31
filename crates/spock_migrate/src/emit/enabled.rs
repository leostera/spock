//! Explicit ENABLED evaluates a relation with its own partial successor.
//! Compile its searches to nested existential tests. Each alternative must
//! satisfy the *rest* of the action with the same bindings before it wins.

use super::*;

impl Scope {
    pub(super) fn bind_let(&mut self, def: &OpDef, name: String) {
        self.locals.insert(def.name.clone(), name);
        // A use of a LET name carries no arithmetic syntax of its own.
        // Keep its integer type so a later sum-valued field can inject it.
        if matches!(super::scalar_syntax(&def.body), Some(super::Ty::Int)) {
            self.local_tys.insert(def.name.clone(), super::Ty::Int);
        }
        let alias = if self.successor_aliases.is_empty() {
            &def.body
        } else {
            &subst_expr(&def.body, &self.successor_aliases)
        };
        if expr_has_prime(alias) {
            self.successor_aliases.insert(def.name.clone(), alias.clone());
        }
    }
}

impl Emitter<'_> {
    pub(super) fn explicit_enabled(&mut self, action: &Expr, scope: &Scope) -> String {
        self.enabled_in_instance(action, scope, &[])
    }

    pub(super) fn enabled_in_instance(
        &mut self,
        action: &Expr,
        scope: &Scope,
        shadowed: &[String],
    ) -> String {
        self.enabled_search(action, scope, shadowed, None)
    }

    pub(super) fn enabled_search(
        &mut self,
        action: &Expr,
        scope: &Scope,
        shadowed: &[String],
        bare_fair_view: Option<&Expr>,
    ) -> String {
        let mut inner = scope.clone();
        inner.primed_locals.clear();
        // A LET that refers to the outer n' is call-by-name. Its prior
        // evaluation cannot supply n' to this independent witness search.
        let action = if scope.successor_aliases.is_empty() {
            action
        } else {
            &subst_expr(action, &scope.successor_aliases)
        };
        inner.in_step_prop = false;
        inner.in_init = false;
        let mut search = Search { emitter: self, shadowed, remaining: 4096 };
        let mut goals = Vec::new();
        if let Some(view) = bare_fair_view {
            goals.push(Goal::BareFairness(view));
        }
        goals.push(Goal::Action(action));
        match search.visit(goals, &inner, 0) {
            Ok(test) => format!("({test})"),
            Err(reason) => search.emitter.unresolved_expr(format!("ENABLED: {reason}")),
        }
    }
}

#[derive(Clone, Copy)]
enum Goal<'a> {
    Action(&'a Expr),
    Changed(&'a Expr),
    BareFairness(&'a Expr),
}

struct Search<'e, 'a> {
    emitter: &'e mut Emitter<'a>,
    shadowed: &'e [String],
    // Avoid exponential output from nested choices and recursive action calls.
    remaining: usize,
}

impl<'a> Search<'_, 'a> {
    // In the imported module, a shadowed name still designates a variable
    // for both UNCHANGED and the non-stuttering projection.
    fn witness_view<'e>(&self, vars: &'e Expr, scope: &Scope) -> &'e Expr
    where
        'a: 'e,
    {
        match &vars.kind {
            ExprKind::Ident(n) if self.shadowed.contains(n) => vars,
            _ => self.emitter.view_expr(vars, scope),
        }
    }

    // A use of an unbound prime is undefined only on paths that reach it.
    // A choice with no witness has the field's type and fails at the use
    // site, including inside a short-circuited predicate or conditional RHS.
    fn read_scope<'s>(
        &mut self,
        expr: &Expr,
        scope: &'s Scope,
    ) -> Result<std::borrow::Cow<'s, Scope>, String> {
        let mut reads = HashSet::new();
        primed_refs(expr, &mut reads);
        let mut inner = std::borrow::Cow::Borrowed(scope);
        for name in reads {
            if scope.primed_locals.contains_key(&name) {
                continue;
            }
            if self.shadowed.contains(&name) || name.starts_with(crate::parse::INSTANCE_WITNESS) {
                return Err(format!("unbound INSTANCE witness {name}"));
            }
            if self.emitter.var_set.contains(name.as_str()) {
                let field = Expr::new(ExprKind::Ident(name.clone()), expr.span);
                let current = self.emitter.emit_expr(&field, scope, None);
                let trap = format!("(choose _unbound in {{{current}}} {{ false }})");
                inner.to_mut().primed_locals.insert(name, trap);
            }
        }
        Ok(inner)
    }

    fn predicate(&mut self, expr: &Expr, scope: &Scope) -> Result<String, String> {
        let scope = &self.read_scope(expr, scope)?;
        // An assigned string can be checked without enumerating STRING.
        if let ExprKind::Infix(InfixOp::In, lhs, rhs) = &expr.kind
            && matches!(rhs.kind, ExprKind::StrSet)
            && self.emitter.builtin_domain("STRING")
        {
            let value = self.emitter.emit_expr(lhs, scope, Some(&Ty::Str));
            return Ok(format!("{{ let _string_value: String = {value}; true }}"));
        }
        Ok(self.emitter.emit_expr(expr, scope, Some(&Ty::Bool)))
    }

    fn visit(
        &mut self,
        mut todo: Vec<Goal<'_>>,
        scope: &Scope,
        depth: usize,
    ) -> Result<String, String> {
        let Some(goal) = todo.pop() else { return Ok("true".into()) };
        if self.remaining == 0 || depth >= 96 {
            return Err("action too large or recursive to expand".into());
        }
        self.remaining -= 1;
        let depth = depth + 1;
        let expr = match goal {
            Goal::Action(expr) => expr,
            Goal::BareFairness(view) => {
                // A free bare field can differ from its current value. Only
                // use this fact on a successful path, after intersecting all
                // assignments, choices and guards for the same successor.
                let fields = match &view.kind {
                    ExprKind::TupleLit(xs) => xs.as_slice(),
                    _ => std::slice::from_ref(view),
                };
                if !fields.iter().any(|e| {
                    matches!(&e.kind, ExprKind::Ident(n)
                    if !scope.primed_locals.contains_key(n))
                }) {
                    todo.push(Goal::Changed(view));
                }
                return self.visit(todo, scope, depth);
            }
            Goal::Changed(view) => {
                // Compare whole views after binding the candidate successor.
                // A change in the first component must not hide a fault in
                // another. Use the same type hints as the taken-edge check.
                let mut vars = std::borrow::Cow::Borrowed(&self.emitter.var_set);
                if !self.shadowed.is_empty() {
                    vars.to_mut().extend(self.shadowed.iter().map(String::as_str));
                }
                let target = prime_state_vars(view, &vars);
                let target_scope = self.read_scope(&target, scope)?;
                let next = self.emitter.emit_view(&target, &target_scope);
                let current = self.emitter.emit_view(view, scope);
                let rest = self.visit(todo, scope, depth)?;
                return Ok(format!("(({next} != {current}) && ({rest}))"));
            }
        };
        match &expr.kind {
            ExprKind::ConjList(_) | ExprKind::Infix(InfixOp::And, _, _) => {
                todo.extend(split_conjuncts(expr).into_iter().rev().map(Goal::Action));
                return self.visit(todo, scope, depth);
            }
            ExprKind::DisjList(_) | ExprKind::Infix(InfixOp::Or, _, _) => {
                let mut branches = Vec::new();
                for alt in split_disjuncts(expr) {
                    let mut next = todo.clone();
                    next.push(Goal::Action(alt));
                    branches.push(self.visit(next, scope, depth)?);
                }
                return Ok(format!("({})", branches.join(" || ")));
            }
            ExprKind::Quant { kind: QuantKind::Exists, bounds, body } => {
                let mut domains = scope.clone();
                for b in bounds {
                    domains = self.read_scope(&b.domain, &domains)?.into_owned();
                }
                let mut inner = scope.clone();
                let bindings = self.emitter.emit_binders_into(bounds, &domains, &mut inner);
                todo.push(Goal::Action(body));
                let test = self.visit(todo, &inner, depth)?;
                return Ok(format!("(exists {bindings} {{ {test} }})"));
            }
            // Each conjunct of a bounded universal acts on the same successor.
            // Instantiate literal domains in order. Nonliteral domains with no
            // fresh assignments remain ordinary quantified state predicates.
            ExprKind::Quant { kind: QuantKind::Forall, bounds, body }
                if let [bound] = bounds.as_slice()
                    && let [BoundPat::Ident(name)] = bound.pats.as_slice()
                    && let ExprKind::SetLit(values) = &bound.domain.kind
                    && values.len() <= 64
                    && values.iter().all(|v| {
                        matches!(v.kind, ExprKind::Int(_) | ExprKind::Bool(_) | ExprKind::Str(_))
                    })
                    && self.emitter.is_step_pred_expr(body) =>
            {
                let parts = values
                    .iter()
                    .map(|v| subst_expr(body, &HashMap::from([(name.clone(), v.clone())])))
                    .collect();
                let conjunction = Expr::new(ExprKind::ConjList(parts), expr.span);
                return self.visit_with(todo, &conjunction, scope, depth);
            }
            // Applying an action-valued function evaluates only the selected
            // body. An invalid index must raise an error instead of disabling
            // this branch or evaluating an arbitrary body.
            ExprKind::FuncApply { base, args }
                if let ExprKind::FuncLit { bounds, body } = &base.kind
                    && self.emitter.is_step_pred_expr(body) =>
            {
                let arity: usize = bounds.iter().map(|b| b.pats.len()).sum();
                let args = match args.as_slice() {
                    [arg]
                        if arity > 1
                            && let ExprKind::TupleLit(items) = &arg.kind =>
                    {
                        items.as_slice()
                    }
                    args => args,
                };
                if arity != args.len() {
                    return Err("wrong arity in action-valued function application".into());
                }
                let mut guards = Vec::new();
                let mut bindings = HashMap::new();
                let params = bounds.iter().flat_map(|b| b.pats.iter().map(|p| (p, &b.domain)));
                for ((pat, domain), arg) in params.zip(args) {
                    let test = Expr::new(
                        ExprKind::Infix(
                            InfixOp::In,
                            Box::new(arg.clone()),
                            Box::new(domain.clone()),
                        ),
                        expr.span,
                    );
                    guards.push(self.predicate(&test, scope)?);
                    match pat {
                        BoundPat::Ident(n) => {
                            bindings.insert(n.clone(), arg.clone());
                        }
                        BoundPat::Tuple(names) => {
                            let ExprKind::TupleLit(values) = &arg.kind else {
                                return Err(
                                    "tuple argument required for action-valued function".into()
                                );
                            };
                            if values.len() != names.len() {
                                return Err("wrong tuple arity for action-valued function".into());
                            }
                            bindings.extend(names.iter().cloned().zip(values.iter().cloned()));
                        }
                    }
                }
                let selected = subst_expr(body, &bindings);
                let test = self.visit_with(todo, &selected, scope, depth)?;
                let domain = guards.join(" && ");
                return Ok(format!(
                    "(if {domain} {{ {test} }} else {{ choose _index: Bool {{ false }} }})"
                ));
            }
            ExprKind::TemporalQuant { .. }
            | ExprKind::Fairness { .. }
            | ExprKind::Prefix(PrefixOp::Always | PrefixOp::Eventually, _)
            | ExprKind::Infix(InfixOp::LeadsTo | InfixOp::Guarantees, _, _) => {
                return Err("temporal formula where an action is required".into());
            }
            ExprKind::UnboundedQuant { .. } => {
                return Err("cannot enumerate an unbounded quantifier".into());
            }
            ExprKind::Let { defs, body } => {
                let mut bindings = HashMap::new();
                for d in defs {
                    if !d.params.is_empty() {
                        return Err(format!("cannot expand local operator {}", d.name));
                    }
                    let rhs = subst_expr(&d.body, &bindings);
                    bindings.insert(d.name.clone(), rhs);
                }
                let inner = subst_expr(body, &bindings);
                return self.visit_with(todo, &inner, scope, depth);
            }
            ExprKind::If { cond, then_br, else_br } => {
                let test = self.predicate(cond, scope)?;
                let yes = self.visit_with(todo.clone(), then_br, scope, depth)?;
                let no = self.visit_with(todo, else_br, scope, depth)?;
                return Ok(format!("(if {test} {{ {yes} }} else {{ {no} }})"));
            }
            ExprKind::Infix(InfixOp::Implies, cond, body) => {
                let test = self.predicate(cond, scope)?;
                let yes = self.visit_with(todo.clone(), body, scope, depth)?;
                let no = self.visit(todo, scope, depth)?;
                return Ok(format!("(if {test} {{ {yes} }} else {{ {no} }})"));
            }
            ExprKind::Case { arms, other } => {
                let mut branches = String::new();
                for (guard, body) in arms {
                    let test = self.predicate(guard, scope)?;
                    let found = self.visit_with(todo.clone(), body, scope, depth)?;
                    branches.push_str(&format!("if {test} {{ {found} }} else "));
                }
                let last = match other {
                    Some(o) => self.visit_with(todo, o, scope, depth)?,
                    None => "choose _case_none: Bool { false }".to_owned(),
                };
                return Ok(format!("({branches}{{ {last} }})"));
            }
            ExprKind::Prefix(PrefixOp::Unchanged, vars) => {
                let view = self.witness_view(vars, scope);
                let mut stack = vec![view];
                let mut bindings = Vec::new();
                while let Some(part) = stack.pop() {
                    if let ExprKind::TupleLit(items) = &part.kind {
                        stack.extend(items.iter().rev());
                    } else {
                        let prime = Expr::new(
                            ExprKind::Postfix(PostfixOp::Prime, Box::new(part.clone())),
                            part.span,
                        );
                        bindings.push(Expr::new(
                            ExprKind::Infix(InfixOp::Eq, Box::new(prime), Box::new(part.clone())),
                            part.span,
                        ));
                    }
                }
                let sequence = Expr::new(ExprKind::ConjList(bindings), expr.span);
                return self.visit_with(todo, &sequence, scope, depth);
            }
            ExprKind::Stutter { action, vars, no_stutter } => {
                if *no_stutter {
                    let mut todo = todo;
                    todo.push(Goal::Changed(self.witness_view(vars, scope)));
                    todo.push(Goal::Action(action));
                    return self.visit(todo, scope, depth);
                }
                let test =
                    Expr::new(ExprKind::Prefix(PrefixOp::Unchanged, vars.clone()), expr.span);
                let relation = Expr::new(
                    ExprKind::Infix(InfixOp::Or, action.clone(), Box::new(test)),
                    expr.span,
                );
                return self.visit_with(todo, &relation, scope, depth);
            }
            // A LET may name the variable being assigned, not the whole
            // action. Resolve its aliases before deciding whether the prime
            // binds a fresh successor or reads a previous witness. Keep the
            // right operand outside the local definitions' lexical scope.
            ExprKind::Infix(op @ (InfixOp::Eq | InfixOp::In | InfixOp::SubsetEq), lhs, rhs)
                if let ExprKind::Let { defs, body } = &lhs.kind
                    && defs.iter().all(|d| d.params.is_empty() && !d.is_recursive) =>
            {
                let mut bindings = HashMap::new();
                for def in defs {
                    let value = subst_expr(&def.body, &bindings);
                    bindings.insert(def.name.clone(), value);
                }
                let target = subst_expr(body, &bindings);
                let resolved = Expr::new(
                    ExprKind::Infix(op.clone(), Box::new(target), rhs.clone()),
                    expr.span,
                );
                return self.visit_with(todo, &resolved, scope, depth);
            }
            ExprKind::Infix(op @ (InfixOp::Eq | InfixOp::In | InfixOp::SubsetEq), lhs, rhs)
                if let ExprKind::Postfix(PostfixOp::Prime, inner) = &lhs.kind
                    && let ExprKind::Ident(name) = &inner.kind
                    && (self.emitter.var_set.contains(name.as_str())
                        || self.shadowed.contains(name)
                        || name.starts_with(crate::parse::INSTANCE_WITNESS))
                    && !scope.primed_locals.contains_key(name) =>
            {
                let mut inner = scope.clone();
                let scope = &*self.read_scope(rhs, scope)?;
                let local = fresh_local_name(&format!("_witness_{}", self.remaining), scope);
                // An empty set has no element type until one of its uses
                // provides it. Keep the literal in the use context.
                if matches!(&rhs.kind, ExprKind::SetLit(xs) if xs.is_empty()) {
                    if *op == InfixOp::In {
                        return Ok("false".to_owned());
                    }
                    inner.primed_locals.insert(name.clone(), "{}".into());
                    return self.visit(todo, &inner, depth);
                }
                inner.primed_locals.insert(name.clone(), local.clone());
                let rest = self.visit(todo, &inner, depth)?;
                if *op == InfixOp::SubsetEq {
                    let set = self.emitter.emit_set_value(rhs, scope);
                    return Ok(format!("(exists {local} in ({set}).subsets() {{ {rest} }})"));
                }
                if *op == InfixOp::In {
                    // A union of function spaces enumerates its left operand
                    // first. Materializing the union as a Spock Set would sort
                    // both halves together, changing which partial predicates
                    // ENABLED reaches before the first successful witness.
                    let domain = match &rhs.kind {
                        ExprKind::Ident(n) if !scope.locals.contains_key(n) => self
                            .emitter
                            .defs
                            .get(n.as_str())
                            .filter(|d| d.params.is_empty())
                            .map_or(rhs.as_ref(), |d| &d.body),
                        _ => rhs.as_ref(),
                    };
                    if let ExprKind::Infix(InfixOp::Cup, a, b) = &domain.kind
                        && matches!(a.kind, ExprKind::FuncSet { .. })
                        && matches!(b.kind, ExprKind::FuncSet { .. })
                    {
                        let left = self.emitter.emit_set_value(a, scope);
                        let right = self.emitter.emit_set_value(b, scope);
                        let sets = fresh_local_name(&format!("{local}_sets"), scope);
                        let pos = fresh_local_name(&format!("{local}_index"), scope);
                        return Ok(format!(
                            "{{ let {sets} = [{left}, {right}]; exists {pos} in 0..=1 {{ exists {local} in {sets}[{pos}] {{ {rest} }} }} }}"
                        ));
                    }
                    let set = self.emitter.emit_set_value(rhs, scope);
                    return Ok(format!("(exists {local} in {set} {{ {rest} }})"));
                }
                // Even when no later guard refers to the assignment, evaluating
                // its RHS may fail. Keep its strict let binding in this branch.
                let val = self.emitter.emit_expr(rhs, scope, None);
                return Ok(format!("{{ let {local} = {val}; {rest} }}"));
            }
            _ => {}
        }

        let call = match &expr.kind {
            ExprKind::Ident(n) => Some((n, &[][..])),
            ExprKind::Apply { callee, args } if let ExprKind::Ident(n) = &callee.kind => {
                Some((n, args.as_slice()))
            }
            _ => None,
        };
        if let Some((name, args)) = call
            && !scope.locals.contains_key(name)
            && let Some(&def) = self.emitter.defs.get(name.as_str())
            && def.params.len() == args.len()
            && self.emitter.is_step_pred_expr(expr)
        {
            let bindings =
                def.params.iter().zip(args).map(|(p, a)| (p.name.clone(), a.clone())).collect();
            let body = subst_expr(&def.body, &bindings);
            return self.visit_with(todo, &body, scope, depth);
        }

        let guard = self.predicate(expr, scope)?;
        let rest = self.visit(todo, scope, depth)?;
        Ok(format!("(({guard}) && ({rest}))"))
    }

    fn visit_with<'b>(
        &mut self,
        mut todo: Vec<Goal<'b>>,
        expr: &'b Expr,
        scope: &Scope,
        depth: usize,
    ) -> Result<String, String> {
        todo.push(Goal::Action(expr));
        self.visit(todo, scope, depth)
    }
}
