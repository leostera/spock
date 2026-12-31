//! Pass the fields read by a predicate before constructing candidate initial states.
//! Fall back to the ordinary state method whenever a predicate needs a whole state.

use super::*;

impl Emitter<'_> {
    pub(super) fn init_helper_call(
        &mut self,
        name: &str,
        args: &[Expr],
        scope: &Scope,
    ) -> Option<String> {
        if scope.in_state_method
            || scope.state_var_locals.is_empty()
            || scope.locals.contains_key(name)
        {
            return None;
        }
        let (helper, fields) = self.init_state_helpers.get(name)?;
        let helper = helper.clone();
        let mut params = fields
            .iter()
            .map(|v| scope.state_var_locals.get(v).cloned())
            .collect::<Option<Vec<_>>>()?;
        let sig = self.env.ops.get(name)?;
        if args.len() != sig.params.len() {
            return None;
        }
        for (arg, (_, ty)) in args.iter().zip(&sig.params) {
            params.push(self.emit_expr(arg, scope, Some(ty)));
        }
        Some(format!("{helper}({})", params.join(", ")))
    }

    pub(super) fn try_prepare_init_state_helpers(
        &mut self,
        post_state_guards: &[(&Expr, bool)],
        scope: &Scope,
    ) -> Option<Scope> {
        if !self.opts.optimize || !self.split_vars.is_empty() {
            return None;
        }

        let mut reachable_ops: BTreeSet<String> = BTreeSet::new();
        let mut queue: Vec<String> = Vec::new();
        let mut root_vars: HashSet<String> = HashSet::new();

        for &(g, _) in post_state_guards {
            if needs_state(g) {
                return None;
            }
            let mut ids = HashSet::new();
            free_idents(g, &mut ids);
            for id in ids {
                if self.var_set.contains(id.as_str()) {
                    root_vars.insert(id);
                } else if let Some(sig) = self.env.ops.get(&id) {
                    if sig.is_action || sig.is_temporal || sig.is_step_prop {
                        return None;
                    }
                    if sig.uses_state && reachable_ops.insert(id.clone()) {
                        queue.push(id);
                    }
                }
            }
        }

        let mut direct_vars: HashMap<String, HashSet<String>> = HashMap::new();
        let mut direct_callees: HashMap<String, HashSet<String>> = HashMap::new();

        while let Some(op) = queue.pop() {
            if self.spec.init_op.as_deref() == Some(op.as_str())
                || self.env.polymorphic_ops.contains(&op)
            {
                return None;
            }
            let &def = self.defs.get(op.as_str())?;
            let sig = self.env.ops.get(&op)?;
            if !self.op_names.contains_key(&op)
                || def.params.len() != sig.params.len()
                || def.params.iter().any(|p| p.arity > 0)
                || has_unknown(&sig.ret)
                || sig.params.iter().any(|(_, t)| has_unknown(t))
                || needs_state(&def.body)
                || self.print_wrappers.contains(&op)
            {
                return None;
            }

            let param_names: HashSet<&str> = def.params.iter().map(|p| p.name.as_str()).collect();
            let mut body_ids = HashSet::new();
            free_idents(&def.body, &mut body_ids);
            let mut dvars = HashSet::new();
            let mut dcallees = HashSet::new();
            for id in body_ids {
                if param_names.contains(id.as_str()) {
                    continue;
                }
                if self.var_set.contains(id.as_str()) {
                    dvars.insert(id);
                } else if let Some(csig) = self.env.ops.get(&id) {
                    if csig.is_action || csig.is_temporal || csig.is_step_prop {
                        return None;
                    }
                    if csig.uses_state {
                        dcallees.insert(id.clone());
                        if reachable_ops.insert(id.clone()) {
                            queue.push(id);
                        }
                    }
                }
            }
            direct_vars.insert(op.clone(), dvars);
            direct_callees.insert(op, dcallees);
        }

        if reachable_ops.is_empty() {
            return None;
        }

        // Bail out if any parameterized reachable op is passed as a bare function value (e.g. SelectSeq).
        let mut non_callee_ids = HashSet::new();
        for &(g, _) in post_state_guards {
            collect_non_callee_idents(g, &mut non_callee_ids);
        }
        for op in &reachable_ops {
            if let Some(&def) = self.defs.get(op.as_str()) {
                collect_non_callee_idents(&def.body, &mut non_callee_ids);
            }
        }
        for op in &reachable_ops {
            if self.env.ops.get(op).is_some_and(|s| !s.params.is_empty())
                && non_callee_ids.contains(op)
            {
                return None;
            }
        }

        // Propagate each newly required field to callers once, even for
        // recursive predicates. The declaration order below fixes the ABI.
        let mut callers: HashMap<&str, Vec<&str>> = HashMap::new();
        for (op, callees) in &direct_callees {
            for callee in callees {
                callers.entry(callee).or_default().push(op);
            }
        }
        let mut used_vars = direct_vars;
        let mut pending = Vec::new();
        for op in &reachable_ops {
            for field in &used_vars[op] {
                pending.push((op.as_str(), field.clone()));
            }
        }
        while let Some((op, field)) = pending.pop() {
            for &caller in callers.get(op).into_iter().flatten() {
                if used_vars.get_mut(caller)?.insert(field.clone()) {
                    pending.push((caller, field.clone()));
                }
            }
        }

        // Verify all required state variables are cleanly bound in `scope` and not split-tag vars.
        let mut all_needed_vars: HashSet<String> = root_vars;
        for vs in used_vars.values() {
            all_needed_vars.extend(vs.iter().cloned());
        }
        let mut guard_bound_names = HashSet::new();
        for &(g, _) in post_state_guards {
            collect_bound_ident_names(g, &mut guard_bound_names);
        }
        for v in &all_needed_vars {
            let local = scope.locals.get(v)?;
            if guard_bound_names.contains(local) {
                return None;
            }
            let vty = self.env.vars.get(v)?;
            if has_unknown(vty) {
                return None;
            }
        }

        // Register all reachable ops before emitting their bodies (supports recursion & any call order).
        let mut taken_names: HashSet<String> = HashSet::new();
        taken_names.extend(self.op_names.values().cloned());
        taken_names.extend(self.const_hoisted_ops.values().cloned());
        taken_names.extend(self.env.consts.values().map(|c| c.spock_name.clone()));
        taken_names.extend(scope.locals.values().cloned());
        taken_names.extend(self.var_names.values().cloned());
        taken_names.extend(self.extra_helpers.iter().map(|(n, _)| n.clone()));
        taken_names.extend(self.init_state_helpers.values().map(|(n, _)| n.clone()));

        let mut newly_added: HashSet<String> = HashSet::new();
        for op in &reachable_ops {
            if self.init_state_helpers.contains_key(op) {
                continue;
            }
            let base = format!("{}_fields", self.op_names[op]);
            let mut hname = base.clone();
            let mut idx = 2usize;
            while !taken_names.insert(hname.clone()) {
                hname = format!("{base}_{idx}");
                idx += 1;
            }
            let ordered_vars: Vec<String> = self
                .module
                .variables
                .iter()
                .filter(|v| used_vars.get(op).is_some_and(|s| s.contains(*v)))
                .cloned()
                .collect();
            self.init_state_helpers.insert(op.clone(), (hname, ordered_vars));
            newly_added.insert(op.clone());
        }

        // Emit newly registered helpers in module definition order.
        if !newly_added.is_empty() {
            let defs_order: Vec<String> = self
                .module
                .defs
                .iter()
                .filter(|d| newly_added.contains(&d.name))
                .map(|d| d.name.clone())
                .collect();
            for op in &defs_order {
                let &def = self.defs.get(op.as_str())?;
                let sig = self.env.ops.get(op)?.clone();
                let (hname, ordered_vars) = self.init_state_helpers[op].clone();

                let mut avoid_names: HashSet<String> = HashSet::new();
                for (pname, _) in &sig.params {
                    avoid_names.insert(to_snake(pname));
                }
                collect_bound_ident_names(&def.body, &mut avoid_names);

                let mut hscope = Scope::new(false);
                let mut used_pnames: HashSet<String> = HashSet::new();
                let mut param_strs: Vec<String> = Vec::new();
                for v in &ordered_vars {
                    let base = self.var_names[v].clone();
                    let mut pname = if !avoid_names.contains(&base) && !used_pnames.contains(&base)
                    {
                        base.clone()
                    } else {
                        format!("_s_{base}")
                    };
                    let mut n = 2usize;
                    while avoid_names.contains(&pname) || !used_pnames.insert(pname.clone()) {
                        pname = format!("_s_{base}_{n}");
                        n += 1;
                    }
                    hscope.reserved_locals.insert(pname.clone());
                    hscope.state_var_locals.insert(v.clone(), pname.clone());
                    let vty = self.env.vars.get(v)?;
                    param_strs.push(format!("{pname}: {}", vty.render()));
                }
                for (pname_tla, pty) in &sig.params {
                    let mut sp = fresh_local_name(pname_tla, &hscope);
                    let mut n = 2usize;
                    while !used_pnames.insert(sp.clone()) {
                        sp = format!("{}_{n}", to_snake(pname_tla));
                        n += 1;
                    }
                    hscope.locals.insert(pname_tla.clone(), sp.clone());
                    hscope.local_tys.insert(pname_tla.clone(), pty.clone());
                    param_strs.push(format!("{sp}: {}", pty.render()));
                }

                let body = self.emit_expr(&def.body, &hscope, Some(&sig.ret));
                let code = format!(
                    "fn {hname}({}) -> {} {{\n    {body}\n}}",
                    param_strs.join(", "),
                    sig.ret.render()
                );
                self.extra_helpers.push((hname, code));
            }
            self.opts_applied.push(format!(
                "passed initial fields directly to {} predicate helpers",
                defs_order.len()
            ));
        }

        let mut guard_scope = scope.clone();
        for v in &self.module.variables {
            if let Some(local) = scope.locals.get(v) {
                guard_scope.reserved_locals.insert(local.clone());
                guard_scope.state_var_locals.insert(v.clone(), local.clone());
            }
        }
        Some(guard_scope)
    }
}

fn needs_state(expr: &Expr) -> bool {
    if matches!(
        expr.kind,
        ExprKind::Postfix(PostfixOp::Prime, _)
            | ExprKind::Prefix(PrefixOp::Enabled | PrefixOp::Unchanged, _)
            | ExprKind::ModuleRef { .. }
    ) {
        return true;
    }
    let mut needed = false;
    visit_expr_children(expr, &mut |child| needed = needed || needs_state(child));
    needed
}

fn collect_non_callee_idents(expr: &Expr, out: &mut HashSet<String>) {
    match &expr.kind {
        ExprKind::Ident(n) => {
            out.insert(n.clone());
        }
        ExprKind::Apply { callee, args } => {
            if !matches!(callee.kind, ExprKind::Ident(_)) {
                collect_non_callee_idents(callee, out);
            }
            for a in args {
                collect_non_callee_idents(a, out);
            }
        }
        _ => visit_expr_children(expr, &mut |child| collect_non_callee_idents(child, out)),
    }
}

fn collect_bound_ident_names(expr: &Expr, out: &mut HashSet<String>) {
    match &expr.kind {
        ExprKind::Quant { bounds, .. }
        | ExprKind::FuncLit { bounds, .. }
        | ExprKind::SetMap { bounds, .. } => {
            for b in bounds {
                for p in &b.pats {
                    for n in p.names() {
                        out.insert(to_snake(n));
                    }
                }
            }
        }
        ExprKind::UnboundedQuant { vars, .. } => {
            for v in vars {
                out.insert(to_snake(v));
            }
        }
        ExprKind::Choose { pat, .. } => {
            for n in pat.names() {
                out.insert(to_snake(n));
            }
        }
        ExprKind::SetFilter { bound, .. } => {
            for p in &bound.pats {
                for n in p.names() {
                    out.insert(to_snake(n));
                }
            }
        }
        ExprKind::Let { defs, .. } => {
            for d in defs {
                out.insert(to_snake(&d.name));
                for p in &d.params {
                    out.insert(to_snake(&p.name));
                }
            }
        }
        ExprKind::Lambda { params, .. } => {
            for p in params {
                out.insert(to_snake(p));
            }
        }
        _ => {}
    }
    visit_expr_children(expr, &mut |child| collect_bound_ident_names(child, out));
}
