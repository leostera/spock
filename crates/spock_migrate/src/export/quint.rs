//! Export a lowered [`spock_ir::Program`] to idiomatic Quint (`.qnt`).

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use spock_ir::{
    Action, ActionId, BinOp, Builtin, ConstId, Ctor, Domain, Expr, ExprKind, Field, FnId, Function,
    Local, LocalId, PathStep, Pattern, Program, Step, Temporal, Ty, Type, TypeDefKind, TypeId,
    UnOp,
};

use super::{ExportResult, ExportTarget, Predicate, clean_ident};

const QUINT_RESERVED: &[&str] = &[
    "module",
    "import",
    "export",
    "from",
    "as",
    "type",
    "const",
    "var",
    "val",
    "def",
    "pure",
    "action",
    "temporal",
    "nondet",
    "all",
    "any",
    "if",
    "else",
    "match",
    "and",
    "or",
    "not",
    "implies",
    "iff",
    "true",
    "false",
    "int",
    "bool",
    "str",
    "Set",
    "List",
    "Map",
    "init",
    "step",
    "next",
    "always",
    "eventually",
    "exists",
    "forall",
    "filter",
    "map",
    "fold",
    "size",
    "length",
    "head",
    "tail",
    "in",
    "to",
];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum StateBinding {
    Current,
}

struct QuintEmitter<'a> {
    program: &'a Program,
    state_fields: Vec<Field>,
    var_names: Vec<String>,
    type_names: BTreeMap<TypeId, String>,
    fn_names: BTreeMap<FnId, String>,
    roles: BTreeMap<FnId, Predicate>,
    explicit: BTreeMap<FnId, String>,
    action_names: BTreeMap<ActionId, String>,
    const_names: BTreeMap<ConstId, String>,
    warnings: Vec<String>,
    warned_keys: BTreeSet<String>,
}

pub fn emit_quint(program: &Program, module_name: &str) -> ExportResult {
    let state_fields = match &program.types[program.state.index()].kind {
        TypeDefKind::Struct(fields) => fields.clone(),
        _ => Vec::new(),
    };

    let mut used: BTreeSet<String> = QUINT_RESERVED.iter().map(|s| (*s).to_owned()).collect();
    let var_names: Vec<String> =
        state_fields.iter().map(|f| alloc_name(&mut used, &clean_ident(&f.name))).collect();

    let mut type_names = BTreeMap::new();
    for (i, td) in program.types.iter().enumerate() {
        let tid = TypeId(i as u32);
        if tid == program.state {
            continue;
        }
        let name = alloc_name(&mut used, &clean_ident(&td.name));
        type_names.insert(tid, name);
    }

    let mut const_names = BTreeMap::new();
    for (i, c) in program.consts.iter().enumerate() {
        let name = alloc_name(&mut used, &clean_ident(&c.name));
        const_names.insert(ConstId(i as u32), name);
    }

    let mut fn_names = BTreeMap::new();
    for (i, f) in program.fns.iter().enumerate() {
        let short = f.name.rsplit("::").next().unwrap_or(&f.name);
        let name = alloc_name(&mut used, &clean_ident(short));
        fn_names.insert(FnId(i as u32), name);
    }

    let mut action_names = BTreeMap::new();
    for (i, a) in program.actions.iter().enumerate() {
        let aid = ActionId(i as u32);
        if aid == program.model.init {
            action_names.insert(aid, "init".to_owned());
        } else if aid == program.model.next {
            action_names.insert(aid, "step".to_owned());
        } else {
            let short = a.name.rsplit("::").next().unwrap_or(&a.name);
            let name = alloc_name(&mut used, &clean_ident(short));
            action_names.insert(aid, name);
        }
    }

    let roles = super::predicates(program);
    let explicit = super::called_predicates(program, &roles)
        .into_iter()
        .map(|fid| {
            let name = alloc_name(&mut used, &format!("{}_at", fn_names[&fid]));
            (fid, name)
        })
        .collect();

    let mut e = QuintEmitter {
        program,
        state_fields,
        var_names,
        type_names,
        fn_names,
        roles,
        explicit,
        action_names,
        const_names,
        warnings: Vec::new(),
        warned_keys: BTreeSet::new(),
    };

    let body = e.emit_module(module_name);
    ExportResult {
        target: ExportTarget::Quint,
        code: body,
        cfg: None,
        module_name: module_name.to_owned(),
        model_name: program.model.name.clone(),
        warnings: e.warnings,
    }
}

impl<'a> QuintEmitter<'a> {
    fn warn(&mut self, key: &str, msg: String) {
        if self.warned_keys.insert(key.to_owned()) {
            self.warnings.push(msg);
        }
    }

    fn emit_module(&mut self, module_name: &str) -> String {
        let mut s = String::new();
        let _ = writeln!(
            s,
            "// Exported from Spock model `{}` by `spock migrate --to quint`.",
            self.program.model.name
        );
        let _ = writeln!(s, "module {module_name} {{");

        // 1. Type declarations (atoms, structs, algebraic variants)
        for (i, td) in self.program.types.iter().enumerate() {
            let tid = TypeId(i as u32);
            if tid == self.program.state {
                continue;
            }
            let tname = self.type_names[&tid].clone();
            match &td.kind {
                TypeDefKind::Atoms(atoms) => {
                    let _ = writeln!(s, "  type {tname} = str");
                    let elems: Vec<String> = atoms.iter().map(|a| format!("\"{a}\"")).collect();
                    let _ = writeln!(
                        s,
                        "  pure val {tname}_SET: Set[{tname}] = Set({})",
                        elems.join(", ")
                    );
                }
                TypeDefKind::Abstract => {
                    let _ = writeln!(s, "  type {tname} = str");
                    let _ = writeln!(s, "  const {tname}_SET: Set[{tname}]");
                    self.warn(
                        "abstract_type",
                        format!(
                            "unbound abstract type `{tname}` exported as Quint `const {tname}_SET`"
                        ),
                    );
                }
                TypeDefKind::Struct(fields) => {
                    let fs: Vec<String> = fields
                        .iter()
                        .map(|f| format!("{}: {}", clean_ident(&f.name), self.quint_type(f.ty)))
                        .collect();
                    let _ = writeln!(s, "  type {tname} = {{ {} }}", fs.join(", "));
                }
                TypeDefKind::Variant(ctors) => {
                    let all_unit = ctors.iter().all(|c| c.fields.is_empty());
                    if all_unit {
                        let _ = writeln!(s, "  type {tname} = str");
                    } else {
                        let arms: Vec<String> = ctors
                            .iter()
                            .map(|c| {
                                if c.fields.is_empty() {
                                    format!("| {}", c.name)
                                } else if c.fields.len() == 1 {
                                    format!("| {}({})", c.name, self.quint_type(c.fields[0].ty))
                                } else {
                                    let ts: Vec<String> =
                                        c.fields.iter().map(|f| self.quint_type(f.ty)).collect();
                                    format!("| {}(({}))", c.name, ts.join(", "))
                                }
                            })
                            .collect();
                        let _ = writeln!(s, "  type {tname} =\n    {}", arms.join("\n    "));
                    }
                }
            }
        }
        let _ = writeln!(s);

        // 2. Constants
        for (i, c) in self.program.consts.iter().enumerate() {
            let cid = ConstId(i as u32);
            let cname = self.const_names[&cid].clone();
            let cty = self.quint_type(c.ty);
            match &c.value {
                Some(v) => {
                    let vs = self.emit_expr(v, &c.locals, &BTreeMap::new());
                    let _ = writeln!(s, "  pure val {cname}: {cty} = {vs}");
                }
                None => {
                    let _ = writeln!(s, "  const {cname}: {cty}");
                }
            }
        }
        if !self.program.consts.is_empty() {
            let _ = writeln!(s);
        }

        // 3. State variables
        for (i, f) in self.state_fields.iter().enumerate() {
            let vname = &self.var_names[i];
            let vty = self.quint_type(f.ty);
            let _ = writeln!(s, "  var {vname}: {vty}");
        }
        let _ = writeln!(s);

        // 4. Functions & invariants
        for (i, f) in self.program.fns.iter().enumerate() {
            let fid = FnId(i as u32);
            if let Some(name) = self.explicit.get(&fid).cloned() {
                self.emit_function(&mut s, f, &name, None);
            }
            let name = self.fn_names[&fid].clone();
            self.emit_function(&mut s, f, &name, self.roles.get(&fid).copied());
        }
        if !self.program.fns.is_empty() {
            let _ = writeln!(s);
        }

        // 5. Actions (helpers first, then `init` and `step`)
        let init_id = self.program.model.init;
        let next_id = self.program.model.next;
        for (i, a) in self.program.actions.iter().enumerate() {
            let aid = ActionId(i as u32);
            if aid == init_id || aid == next_id {
                continue;
            }
            self.emit_action(&mut s, aid, a, false);
        }
        self.emit_action(&mut s, init_id, &self.program.actions[init_id.index()], true);
        self.emit_action(&mut s, next_id, &self.program.actions[next_id.index()], false);

        // 6. Combined invariant alias `val inv = ...` for `quint run --invariant=inv`
        if !self.program.model.invariants.is_empty() {
            let invs: Vec<String> =
                self.program.model.invariants.iter().map(|id| self.fn_names[id].clone()).collect();
            let _ = writeln!(s, "  val inv = and({})", invs.join(", "));
        }

        // 7. Temporal properties
        for (idx, prop) in self.program.model.properties.iter().enumerate() {
            let pname = format!("prop_{}_{}", idx, clean_ident(&prop.name));
            let f = self.emit_temporal(&prop.formula, &prop.locals);
            let _ = writeln!(s, "  temporal {pname} = {f}");
        }

        // Warnings for Spock/TLC-only model clauses
        if !self.program.model.symmetry.is_empty() {
            self.warn(
                "symmetry",
                "Quint does not have a `symmetry` model clause; symmetry declaration was omitted"
                    .to_owned(),
            );
        }
        if self.program.model.view.is_some() {
            self.warn(
                "view",
                "Quint does not have a `view` model clause; view declaration was omitted"
                    .to_owned(),
            );
        }
        if !self.program.model.fairness.is_empty() {
            self.warn(
                "fairness",
                "model declares fairness constraints; attach `.weakFair(...)` / `.strongFair(...)` explicitly in Quint temporal properties".to_owned(),
            );
        }

        let _ = writeln!(s, "}}");
        s
    }

    fn emit_action(&mut self, out: &mut String, aid: ActionId, a: &Action, is_init: bool) {
        let name = self.action_names[&aid].clone();
        let state_ty = self.find_state_ty();
        let mut bindings = BTreeMap::new();
        let mut params = Vec::new();
        for (p_idx, local) in a.locals.iter().enumerate().take(a.params as usize) {
            let lid = LocalId(p_idx as u32);
            if p_idx == 0 && !is_init && Some(local.ty) == state_ty {
                bindings.insert(lid, StateBinding::Current);
            } else {
                let pname = self.local_name(local, lid);
                let pty = self.quint_type(local.ty);
                params.push(format!("{pname}: {pty}"));
            }
        }
        let body = self.emit_step(&a.body, &a.locals, &bindings, is_init);
        if params.is_empty() {
            let _ = writeln!(out, "  action {name} = {body}\n");
        } else {
            let _ = writeln!(out, "  action {name}({}): bool = {body}\n", params.join(", "));
        }
    }

    fn emit_step(
        &mut self,
        step: &Step,
        locals: &[Local],
        bindings: &BTreeMap<LocalId, StateBinding>,
        is_init: bool,
    ) -> String {
        match step {
            Step::Stop => "false".to_owned(),
            Step::Yield(expr) => self.emit_yield_state(expr, locals, bindings),
            Step::Let { local, value, then } => {
                let lname = self.local_name(&locals[local.index()], *local);
                let v = self.emit_expr(value, locals, bindings);
                let rest = self.emit_step(then, locals, bindings, is_init);
                format!("{{ val {lname} = {v}; {rest} }}")
            }
            Step::OneOf { local, domain, then } => {
                let lname = self.local_name(&locals[local.index()], *local);
                let d = self.emit_domain(domain, locals, bindings);
                let rest = self.emit_step(then, locals, bindings, is_init);
                format!("{{ nondet {lname} = ({d}).oneOf(); {rest} }}")
            }
            Step::Any(arms) => {
                if arms.is_empty() {
                    return "false".to_owned();
                }
                let parts: Vec<String> =
                    arms.iter().map(|arm| self.emit_step(arm, locals, bindings, is_init)).collect();
                if parts.len() == 1 {
                    parts.into_iter().next().unwrap()
                } else {
                    format!("any {{\n    {}\n  }}", parts.join(",\n    "))
                }
            }
            Step::If { cond, then, otherwise } => {
                let c = self.emit_expr(cond, locals, bindings);
                if matches!(otherwise.as_ref(), Step::Stop) {
                    let t = self.emit_step(then, locals, bindings, is_init);
                    format!("all {{ {c}, {t} }}")
                } else if matches!(then.as_ref(), Step::Stop) {
                    let o = self.emit_step(otherwise, locals, bindings, is_init);
                    format!("all {{ not({c}), {o} }}")
                } else {
                    let t = self.emit_step(then, locals, bindings, is_init);
                    let o = self.emit_step(otherwise, locals, bindings, is_init);
                    format!("if ({c}) ({t}) else ({o})")
                }
            }
            Step::Match { scrutinee, arms } => {
                let scr = self.emit_expr(scrutinee, locals, bindings);
                let mut acc = "false".to_owned();
                for (pat, arm_step) in arms.iter().rev() {
                    let (cond, binds) = self.emit_pattern(&scr, scrutinee.ty, pat, locals);
                    let body = self.emit_step(arm_step, locals, bindings, is_init);
                    let wrapped = if binds.is_empty() {
                        body
                    } else {
                        format!("{{ {}; {body} }}", binds.join("; "))
                    };
                    acc = if cond == "true" {
                        wrapped
                    } else if acc == "false" {
                        format!("all {{ {cond}, {wrapped} }}")
                    } else {
                        format!("if ({cond}) ({wrapped}) else ({acc})")
                    };
                }
                acc
            }
            Step::Bind { local, action, args, then } => {
                let is_tail = matches!(
                    then.as_ref(),
                    Step::Yield(Expr { kind: ExprKind::Local(id), .. }) if id == local
                );
                let aname = self.action_names[action].clone();
                let mut call_args = Vec::new();
                for (idx, arg) in args.iter().enumerate() {
                    if idx == 0 && !is_init {
                        continue;
                    }
                    call_args.push(self.emit_expr(arg, locals, bindings));
                }
                let call = if call_args.is_empty() {
                    aname
                } else {
                    format!("{aname}({})", call_args.join(", "))
                };
                if !is_tail {
                    self.warn(
                        "non_tail_bind",
                        "non-tail action chaining has no direct Quint 1-step equivalent; emitted tail call".to_owned(),
                    );
                }
                call
            }
            Step::Random { local, domain, outcome } => {
                self.warn(
                    "random_choice",
                    "probabilistic `random(...)` choice exported as `nondet ... = oneOf(...)` in Quint".to_owned(),
                );
                let lname = self.local_name(&locals[local.index()], *local);
                let d = self.emit_domain(domain, locals, bindings);
                let rest = self.emit_yield_state(outcome, locals, bindings);
                format!("{{ nondet {lname} = ({d}).oneOf(); {rest} }}")
            }
        }
    }

    fn emit_yield_state(
        &mut self,
        expr: &Expr,
        locals: &[Local],
        bindings: &BTreeMap<LocalId, StateBinding>,
    ) -> String {
        if Some(expr.ty) != self.find_state_ty() {
            return "true".to_owned();
        }
        match &expr.kind {
            ExprKind::Struct(tid, field_exprs) if *tid == self.program.state => {
                let mut parts = Vec::with_capacity(field_exprs.len());
                for (i, fe) in field_exprs.iter().enumerate() {
                    let rhs = self.emit_expr(fe, locals, bindings);
                    parts.push(format!("{}' = {rhs}", self.var_names[i]));
                }
                format!("all {{ {} }}", parts.join(", "))
            }
            ExprKind::Update { base, updates } if matches!(&base.kind, ExprKind::Local(id) if bindings.get(id) == Some(&StateBinding::Current)) =>
            {
                let mut field_vals: BTreeMap<usize, String> = BTreeMap::new();
                for (path, val) in updates {
                    let Some(PathStep::Field(fidx)) = path.first() else { continue };
                    let fidx = *fidx as usize;
                    let cur_expr = field_vals
                        .get(&fidx)
                        .cloned()
                        .unwrap_or_else(|| self.var_names[fidx].clone());
                    let new_val = if path.len() == 1 {
                        self.emit_expr(val, locals, bindings)
                    } else {
                        self.apply_path_update(
                            &cur_expr,
                            self.state_fields[fidx].ty,
                            &path[1..],
                            val,
                            locals,
                            bindings,
                        )
                    };
                    field_vals.insert(fidx, new_val);
                }
                let mut parts = Vec::with_capacity(self.var_names.len());
                for (i, vname) in self.var_names.iter().enumerate() {
                    if let Some(rhs) = field_vals.get(&i) {
                        parts.push(format!("{vname}' = {rhs}"));
                    } else {
                        parts.push(format!("{vname}' = {vname}"));
                    }
                }
                format!("all {{ {} }}", parts.join(", "))
            }
            ExprKind::Local(id) if bindings.get(id) == Some(&StateBinding::Current) => {
                let parts: Vec<String> =
                    self.var_names.iter().map(|v| format!("{v}' = {v}")).collect();
                format!("all {{ {} }}", parts.join(", "))
            }
            ExprKind::If { cond, then, otherwise } => {
                let c = self.emit_expr(cond, locals, bindings);
                let t = self.emit_yield_state(then, locals, bindings);
                let o = self.emit_yield_state(otherwise, locals, bindings);
                format!("if ({c}) ({t}) else ({o})")
            }
            ExprKind::Let { local, value, body } => {
                let lname = self.local_name(&locals[local.index()], *local);
                let v = self.emit_expr(value, locals, bindings);
                let b = self.emit_yield_state(body, locals, bindings);
                format!("{{ val {lname} = {v}; {b} }}")
            }
            _ => {
                let rec = self.emit_expr(expr, locals, bindings);
                let parts: Vec<String> = self
                    .state_fields
                    .iter()
                    .enumerate()
                    .map(|(i, f)| {
                        format!("{}' = ({rec}).{}", self.var_names[i], clean_ident(&f.name))
                    })
                    .collect();
                format!("all {{ {} }}", parts.join(", "))
            }
        }
    }

    fn apply_path_update(
        &mut self,
        base_str: &str,
        base_ty: Ty,
        steps: &[PathStep],
        val: &Expr,
        locals: &[Local],
        bindings: &BTreeMap<LocalId, StateBinding>,
    ) -> String {
        if steps.is_empty() {
            return self.emit_expr(val, locals, bindings);
        }
        match (&steps[0], self.program.ty(base_ty).clone()) {
            (PathStep::Field(fidx), Type::Def(tid)) => {
                let (fname, fty) = match &self.program.types[tid.index()].kind {
                    TypeDefKind::Struct(fs) => {
                        (clean_ident(&fs[*fidx as usize].name), fs[*fidx as usize].ty)
                    }
                    _ => (format!("f{fidx}"), base_ty),
                };
                let inner = format!("({base_str}).{fname}");
                let nv = self.apply_path_update(&inner, fty, &steps[1..], val, locals, bindings);
                format!("{{ ...{base_str}, {fname}: {nv} }}")
            }
            (PathStep::Index(key_expr), Type::Map(_, vty)) => {
                let k = self.emit_expr(key_expr, locals, bindings);
                let inner = format!("({base_str}).get({k})");
                let nv = self.apply_path_update(&inner, vty, &steps[1..], val, locals, bindings);
                format!("({base_str}).put({k}, {nv})")
            }
            (PathStep::Index(idx_expr), Type::Seq(ety)) => {
                let i = self.emit_expr(idx_expr, locals, bindings);
                let inner = format!("({base_str})[{i}]");
                let nv = self.apply_path_update(&inner, ety, &steps[1..], val, locals, bindings);
                format!("({base_str}).replaceAt({i}, {nv})")
            }
            _ => self.emit_expr(val, locals, bindings),
        }
    }

    fn emit_expr(
        &mut self,
        expr: &Expr,
        locals: &[Local],
        bindings: &BTreeMap<LocalId, StateBinding>,
    ) -> String {
        match &expr.kind {
            ExprKind::Bool(b) => if *b { "true" } else { "false" }.to_owned(),
            ExprKind::Int(n) => n.to_string(),
            ExprKind::Atom(tid, idx) => match &self.program.types[tid.index()].kind {
                TypeDefKind::Atoms(atoms) => format!("\"{}\"", atoms[*idx as usize]),
                _ => format!("\"atom_{idx}\""),
            },
            ExprKind::Const(cid) => self.const_names[cid].clone(),
            ExprKind::Local(lid) => match bindings.get(lid) {
                Some(StateBinding::Current) => self.state_record_expr(false),
                None => self.local_name(&locals[lid.index()], *lid),
            },
            ExprKind::Field(base, fidx) => {
                if let ExprKind::Local(lid) = &base.kind
                    && let Some(StateBinding::Current) = bindings.get(lid)
                {
                    return self.var_names[*fidx as usize].clone();
                }
                let b = self.emit_expr(base, locals, bindings);
                let fname = match self.program.ty(base.ty) {
                    Type::Def(tid) => match &self.program.types[tid.index()].kind {
                        TypeDefKind::Struct(fs) => clean_ident(&fs[*fidx as usize].name),
                        _ => format!("f{fidx}"),
                    },
                    _ => format!("f{fidx}"),
                };
                format!("({b}).{fname}")
            }
            ExprKind::Component(base, cidx) => {
                let b = self.emit_expr(base, locals, bindings);
                format!("({b})._{}", cidx + 1)
            }
            ExprKind::Index(base, idx) => {
                let b = self.emit_expr(base, locals, bindings);
                let i = self.emit_expr(idx, locals, bindings);
                match self.program.ty(base.ty) {
                    Type::Map(_, _) => format!("({b}).get({i})"),
                    _ => format!("({b})[{i}]"),
                }
            }
            ExprKind::Unary(op, inner) => {
                let x = self.emit_expr(inner, locals, bindings);
                match op {
                    UnOp::Not => format!("not({x})"),
                    UnOp::Neg => format!("(-({x}))"),
                }
            }
            ExprKind::Binary(op, lhs, rhs) => {
                let l = self.emit_expr(lhs, locals, bindings);
                let r = self.emit_expr(rhs, locals, bindings);
                match op {
                    BinOp::And => format!("({l} and {r})"),
                    BinOp::Or => format!("({l} or {r})"),
                    BinOp::Implies => format!("({l} implies {r})"),
                    BinOp::Eq => format!("({l} == {r})"),
                    BinOp::Ne => format!("({l} != {r})"),
                    BinOp::Lt => format!("({l} < {r})"),
                    BinOp::Le => format!("({l} <= {r})"),
                    BinOp::Gt => format!("({l} > {r})"),
                    BinOp::Ge => format!("({l} >= {r})"),
                    BinOp::Add => format!("({l} + {r})"),
                    BinOp::Sub => format!("({l} - {r})"),
                    BinOp::Mul => format!("({l} * {r})"),
                    BinOp::Div => format!("({l} / {r})"),
                    BinOp::Rem => format!("({l} % {r})"),
                    BinOp::Union => format!("({l}).union({r})"),
                    BinOp::Intersect => format!("({l}).intersect({r})"),
                    BinOp::Diff => format!("({l}).exclude({r})"),
                    BinOp::In => format!("({r}).contains({l})"),
                    BinOp::Subset => format!("({l}).subseteq({r})"),
                    BinOp::Concat => format!("({l}).concat({r})"),
                }
            }
            ExprKind::Builtin(b, args) => self.emit_builtin(*b, args, locals, bindings),
            ExprKind::Call(fid, args) => {
                // A prime on the entire call would also prime its other arguments.
                let fname = self.explicit.get(fid).unwrap_or(&self.fn_names[fid]).clone();
                let rendered: Vec<String> =
                    args.iter().map(|a| self.emit_expr(a, locals, bindings)).collect();
                if rendered.is_empty() {
                    fname
                } else {
                    format!("{fname}({})", rendered.join(", "))
                }
            }
            ExprKind::If { cond, then, otherwise } => {
                let c = self.emit_expr(cond, locals, bindings);
                let t = self.emit_expr(then, locals, bindings);
                let o = self.emit_expr(otherwise, locals, bindings);
                format!("(if ({c}) ({t}) else ({o}))")
            }
            ExprKind::Match { scrutinee, arms } => {
                let scr = self.emit_expr(scrutinee, locals, bindings);
                let mut acc = arms
                    .last()
                    .map(|(_, e)| self.emit_expr(e, locals, bindings))
                    .unwrap_or_else(|| "false".to_owned());
                for (pat, arm_expr) in arms[..arms.len().saturating_sub(1)].iter().rev() {
                    let (cond, binds) = self.emit_pattern(&scr, scrutinee.ty, pat, locals);
                    let body = self.emit_expr(arm_expr, locals, bindings);
                    let wrapped = if binds.is_empty() {
                        body
                    } else {
                        format!("{{ {}; {body} }}", binds.join("; "))
                    };
                    acc = if cond == "true" {
                        wrapped
                    } else {
                        format!("(if ({cond}) ({wrapped}) else ({acc}))")
                    };
                }
                acc
            }
            ExprKind::Let { local, value, body } => {
                let lname = self.local_name(&locals[local.index()], *local);
                let v = self.emit_expr(value, locals, bindings);
                let b = self.emit_expr(body, locals, bindings);
                format!("{{ val {lname} = {v}; {b} }}")
            }
            ExprKind::Struct(tid, field_exprs) => {
                let fields = match &self.program.types[tid.index()].kind {
                    TypeDefKind::Struct(fs) => fs.clone(),
                    _ => Vec::new(),
                };
                let parts: Vec<String> = fields
                    .iter()
                    .zip(field_exprs)
                    .map(|(f, fe)| {
                        format!(
                            "{}: {}",
                            clean_ident(&f.name),
                            self.emit_expr(fe, locals, bindings)
                        )
                    })
                    .collect();
                format!("{{ {} }}", parts.join(", "))
            }
            ExprKind::Ctor(tid, cidx, payload) => {
                let (ctors, all_unit) = self.variant_info(*tid);
                let cname = &ctors[*cidx as usize].name;
                if all_unit {
                    format!("\"{cname}\"")
                } else if payload.is_empty() {
                    cname.clone()
                } else if payload.len() == 1 {
                    format!("{cname}({})", self.emit_expr(&payload[0], locals, bindings))
                } else {
                    let ps: Vec<String> =
                        payload.iter().map(|p| self.emit_expr(p, locals, bindings)).collect();
                    format!("{cname}(({}))", ps.join(", "))
                }
            }
            ExprKind::Tuple(xs) => {
                let ps: Vec<String> =
                    xs.iter().map(|x| self.emit_expr(x, locals, bindings)).collect();
                format!("({})", ps.join(", "))
            }
            ExprKind::Set(xs) => {
                let ps: Vec<String> =
                    xs.iter().map(|x| self.emit_expr(x, locals, bindings)).collect();
                format!("Set({})", ps.join(", "))
            }
            ExprKind::Seq(xs) => {
                let ps: Vec<String> =
                    xs.iter().map(|x| self.emit_expr(x, locals, bindings)).collect();
                format!("List({})", ps.join(", "))
            }
            ExprKind::Map(pairs) => {
                let ps: Vec<String> = pairs
                    .iter()
                    .map(|(k, v)| {
                        format!(
                            "({}, {})",
                            self.emit_expr(k, locals, bindings),
                            self.emit_expr(v, locals, bindings)
                        )
                    })
                    .collect();
                format!("Map({})", ps.join(", "))
            }
            ExprKind::Update { base, updates } => {
                let mut cur = self.emit_expr(base, locals, bindings);
                for (path, val) in updates {
                    cur = self.apply_path_update(&cur, base.ty, path, val, locals, bindings);
                }
                cur
            }
            ExprKind::Quant { exists, binders, body } => {
                let op = if *exists { "exists" } else { "forall" };
                let mut b = self.emit_expr(body, locals, bindings);
                for (lid, dom) in binders.iter().rev() {
                    let lname = self.local_name(&locals[lid.index()], *lid);
                    let d = self.emit_domain(dom, locals, bindings);
                    b = format!("({d}).{op}({lname} => {b})");
                }
                b
            }
            ExprKind::Choose { local, domain, body } => {
                let lname = self.local_name(&locals[local.index()], *local);
                let d = self.emit_domain(domain, locals, bindings);
                let b = self.emit_expr(body, locals, bindings);
                self.warn(
                    "choose",
                    "Quint has no deterministic `choose` operator; exported as `.filter(...).fold(...)` / `.oneOf()` note".to_owned(),
                );
                format!("(({d}).filter({lname} => {b})).oneOf()")
            }
            ExprKind::SetOf { binders, filter, value } => {
                if binders.len() == 1 {
                    let (lid, dom) = &binders[0];
                    let lname = self.local_name(&locals[lid.index()], *lid);
                    let d = self.emit_domain(dom, locals, bindings);
                    let base = match filter {
                        Some(f) => format!(
                            "({d}).filter({lname} => {})",
                            self.emit_expr(f, locals, bindings)
                        ),
                        None => format!("({d})"),
                    };
                    if matches!(&value.kind, ExprKind::Local(id) if id == lid) {
                        base
                    } else {
                        let v = self.emit_expr(value, locals, bindings);
                        format!("{base}.map({lname} => {v})")
                    }
                } else {
                    let v = self.emit_expr(value, locals, bindings);
                    let mut acc = match filter {
                        Some(f) => format!(
                            "if ({}) Set({v}) else Set()",
                            self.emit_expr(f, locals, bindings)
                        ),
                        None => format!("Set({v})"),
                    };
                    for (lid, dom) in binders.iter().rev() {
                        let lname = self.local_name(&locals[lid.index()], *lid);
                        let d = self.emit_domain(dom, locals, bindings);
                        acc = format!("({d}).map({lname} => {acc}).flatten()");
                    }
                    acc
                }
            }
            ExprKind::MapOf { local, domain, value } => {
                let lname = self.local_name(&locals[local.index()], *local);
                let d = self.emit_domain(domain, locals, bindings);
                let v = self.emit_expr(value, locals, bindings);
                format!("({d}).mapBy({lname} => {v})")
            }
            ExprKind::Enabled(aid, _) => {
                self.warn(
                    "enabled",
                    format!(
                        "`enabled({})` is not a built-in expression in Quint; emitted `true` placeholder",
                        self.action_names[aid]
                    ),
                );
                "true".to_owned()
            }
            ExprKind::BitVec(bv) => {
                self.warn(
                    "bitvec",
                    "fixed-width bitvec values are approximated as Quint `int`".to_owned(),
                );
                bv.to_int().to_string()
            }
            ExprKind::Float(fv) => {
                self.warn(
                    "float",
                    "IEEE-754 / FP8 float values are not supported in Quint; emitted string literal"
                        .to_owned(),
                );
                format!("\"{fv}\"")
            }
            ExprKind::Rational(r) => {
                self.warn(
                    "rational",
                    "exact Rational values are not native in Quint; emitted `{ num, den }` record"
                        .to_owned(),
                );
                format!("{{ num: {}, den: {} }}", r.num(), r.den())
            }
            ExprKind::Char(c) => format!("\"{}\"", c.escape_default()),
            ExprKind::Str(s) => format!("\"{}\"", s.escape_default()),
        }
    }

    fn emit_builtin(
        &mut self,
        b: Builtin,
        args: &[Expr],
        locals: &[Local],
        bindings: &BTreeMap<LocalId, StateBinding>,
    ) -> String {
        let a: Vec<String> = args.iter().map(|e| self.emit_expr(e, locals, bindings)).collect();
        match b {
            Builtin::Contract { .. } => {
                self.warn("contract", "The target cannot enforce Spock function or action contracts. The exported predicate alone does not check the contract.".to_owned());
                a[0].clone()
            }
            Builtin::Len => match self.program.ty(args[0].ty) {
                Type::Seq(_) => format!("({}).length()", a[0]),
                Type::Map(_, _) => format!("({}).keys().size()", a[0]),
                _ => format!("({}).size()", a[0]),
            },
            Builtin::Keys => format!("({}).keys()", a[0]),
            Builtin::HasKey => format!("({}).keys().contains({})", a[0], a[1]),
            Builtin::Remove => {
                format!(
                    "({}).keys().exclude(Set({})).mapBy(__k => ({}).get(__k))",
                    a[0], a[1], a[0]
                )
            }
            Builtin::RangeSet => format!("({}).to({})", a[0], a[1]),
            Builtin::RangeSetExcl => format!("({}).to(({}) - 1)", a[0], a[1]),
            Builtin::UnionAll => format!("({}).flatten()", a[0]),
            Builtin::Subsets => format!("({}).powerset()", a[0]),
            Builtin::Maps => format!("({}).setOfMaps({})", a[0], a[1]),
            Builtin::Push => format!("({}).append({})", a[0], a[1]),
            Builtin::Head => format!("({}).head()", a[0]),
            Builtin::Tail => format!("({}).tail()", a[0]),
            Builtin::Slice => format!("({}).slice({}, {})", a[0], a[1], a[2]),
            Builtin::Elements => {
                format!("({}).foldl(Set(), (__s, __x) => __s.union(Set(__x)))", a[0])
            }
            Builtin::Min => format!(
                "({}).fold(9223372036854775807, (__a, __b) => if (__a < __b) __a else __b)",
                a[0]
            ),
            Builtin::Max => format!(
                "({}).fold(-9223372036854775807, (__a, __b) => if (__a > __b) __a else __b)",
                a[0]
            ),
            Builtin::ToNat => a[0].clone(),
            Builtin::BitVec(_) | Builtin::Float(_) | Builtin::Rational(_) | Builtin::Text(_) => {
                self.warn(
                    "spock_builtin",
                    "Spock-specific bitvec/float/rational/text builtin approximated in Quint output"
                        .to_owned(),
                );
                a.first().cloned().unwrap_or_else(|| "0".to_owned())
            }
        }
    }

    fn emit_pattern(
        &mut self,
        scr: &str,
        scr_ty: Ty,
        pat: &Pattern,
        locals: &[Local],
    ) -> (String, Vec<String>) {
        match pat {
            Pattern::Wild => ("true".to_owned(), Vec::new()),
            Pattern::Bind(lid) => {
                let lname = self.local_name(&locals[lid.index()], *lid);
                ("true".to_owned(), vec![format!("val {lname} = {scr}")])
            }
            Pattern::Bool(b) => {
                (format!("({scr} == {})", if *b { "true" } else { "false" }), Vec::new())
            }
            Pattern::Int(n) => (format!("({scr} == {n})"), Vec::new()),
            Pattern::Atom(tid, idx) => match &self.program.types[tid.index()].kind {
                TypeDefKind::Atoms(atoms) => {
                    (format!("({scr} == \"{}\")", atoms[*idx as usize]), Vec::new())
                }
                _ => (format!("({scr} == \"atom_{idx}\")"), Vec::new()),
            },
            Pattern::Ctor(tid, cidx, subpats) => {
                let (ctors, all_unit) = self.variant_info(*tid);
                let ctor = &ctors[*cidx as usize];
                if all_unit {
                    (format!("({scr} == \"{}\")", ctor.name), Vec::new())
                } else {
                    // Use Quint `match` expression to test variant tag & extract payload.
                    let cond = format!(
                        "match ({scr}) {{ | {} => true | _ => false }}",
                        if ctor.fields.is_empty() {
                            ctor.name.clone()
                        } else {
                            format!("{}(_)", ctor.name)
                        }
                    );
                    let mut binds = Vec::new();
                    if subpats.len() == 1
                        && let Pattern::Bind(lid) = &subpats[0]
                    {
                        let lname = self.local_name(&locals[lid.index()], *lid);
                        binds.push(format!(
                            "val {lname} = match ({scr}) {{ | {}(__v) => __v | _ => {} }}",
                            ctor.name,
                            self.default_val(ctor.fields[0].ty)
                        ));
                    }
                    (cond, binds)
                }
            }
            Pattern::Tuple(subpats) => {
                let tys = match self.program.ty(scr_ty) {
                    Type::Tuple(ts) => ts.clone(),
                    _ => Vec::new(),
                };
                let mut conds = Vec::new();
                let mut binds = Vec::new();
                for (i, sp) in subpats.iter().enumerate() {
                    let sub_ty = tys.get(i).copied().unwrap_or(scr_ty);
                    let sub_scr = format!("({scr})._{}", i + 1);
                    let (sc, sb) = self.emit_pattern(&sub_scr, sub_ty, sp, locals);
                    if sc != "true" {
                        conds.push(sc);
                    }
                    binds.extend(sb);
                }
                let cond = if conds.is_empty() { "true".to_owned() } else { conds.join(" and ") };
                (cond, binds)
            }
            Pattern::Or(alts) => {
                let mut conds = Vec::new();
                for a in alts {
                    let (c, _) = self.emit_pattern(scr, scr_ty, a, locals);
                    conds.push(c);
                }
                (format!("({})", conds.join(" or ")), Vec::new())
            }
            _ => ("true".to_owned(), Vec::new()),
        }
    }

    fn emit_domain(
        &mut self,
        dom: &Domain,
        locals: &[Local],
        bindings: &BTreeMap<LocalId, StateBinding>,
    ) -> String {
        match dom {
            Domain::Set(e) => self.emit_expr(e, locals, bindings),
            Domain::Type(ty) => match self.program.ty(*ty) {
                Type::Bool => "Set(false, true)".to_owned(),
                Type::Range { lo, hi } => {
                    format!("({}).to({})", self.const_names[lo], self.const_names[hi])
                }
                Type::Def(tid) => match &self.program.types[tid.index()].kind {
                    TypeDefKind::Atoms(_) | TypeDefKind::Abstract => {
                        format!("{}_SET", self.type_names[tid])
                    }
                    TypeDefKind::Variant(ctors) if ctors.iter().all(|c| c.fields.is_empty()) => {
                        let ns: Vec<String> =
                            ctors.iter().map(|c| format!("\"{}\"", c.name)).collect();
                        format!("Set({})", ns.join(", "))
                    }
                    _ => "Set()".to_owned(),
                },
                _ => "Set()".to_owned(),
            },
        }
    }

    fn emit_temporal(&mut self, t: &Temporal, locals: &[Local]) -> String {
        match t {
            Temporal::State(fid, args) | Temporal::Step(fid, args) => {
                let fname = self.fn_names[fid].clone();
                if args.is_empty() {
                    fname
                } else {
                    let xs: Vec<String> =
                        args.iter().map(|a| self.emit_expr(a, locals, &BTreeMap::new())).collect();
                    format!("{fname}({})", xs.join(", "))
                }
            }
            Temporal::Not(x) => format!("not({})", self.emit_temporal(x, locals)),
            Temporal::And(xs) => {
                let ps: Vec<String> = xs.iter().map(|x| self.emit_temporal(x, locals)).collect();
                format!("and({})", ps.join(", "))
            }
            Temporal::Or(xs) => {
                let ps: Vec<String> = xs.iter().map(|x| self.emit_temporal(x, locals)).collect();
                format!("or({})", ps.join(", "))
            }
            Temporal::Implies(a, b) => {
                format!(
                    "({} implies {})",
                    self.emit_temporal(a, locals),
                    self.emit_temporal(b, locals)
                )
            }
            Temporal::Always(x) => format!("always({})", self.emit_temporal(x, locals)),
            Temporal::Eventually(x) => format!("eventually({})", self.emit_temporal(x, locals)),
            Temporal::LeadsTo(a, b) => {
                format!(
                    "always(({}) implies eventually({}))",
                    self.emit_temporal(a, locals),
                    self.emit_temporal(b, locals)
                )
            }
            Temporal::All(lid, dom, inner) => {
                let lname = self.local_name(&locals[lid.index()], *lid);
                let d = self.emit_domain(dom, locals, &BTreeMap::new());
                format!("({d}).forall({lname} => {})", self.emit_temporal(inner, locals))
            }
            Temporal::Any(lid, dom, inner) => {
                let lname = self.local_name(&locals[lid.index()], *lid);
                let d = self.emit_domain(dom, locals, &BTreeMap::new());
                format!("({d}).exists({lname} => {})", self.emit_temporal(inner, locals))
            }
            Temporal::Guarantees(..) => {
                self.warn(
                    "temporal_guarantees",
                    "temporal `guarantees` (`-+->`) has no native Quint equivalent; emitted `true` placeholder".to_owned(),
                );
                "true".to_owned()
            }
            Temporal::ExistsVar { .. } | Temporal::ForallVar { .. } => {
                self.warn(
                    "temporal_quant",
                    "behavioral temporal quantifier (`exists_var`/`forall_var`) has no native Quint equivalent; emitted `true` placeholder".to_owned(),
                );
                "true".to_owned()
            }
            Temporal::Branch(_) | Temporal::Past(_) | Temporal::Probability(_, _) => {
                self.warn(
                    "temporal_ext",
                    "extended temporal property has no native Quint equivalent; emitted `true` placeholder".to_owned(),
                );
                "true".to_owned()
            }
        }
    }

    fn quint_type(&self, ty: Ty) -> String {
        match self.program.ty(ty) {
            Type::Bool => "bool".to_owned(),
            Type::Int | Type::Nat | Type::Range { .. } | Type::BitVec(_) => "int".to_owned(),
            Type::Float(_) | Type::Char | Type::String => "str".to_owned(),
            Type::Rational => "{ num: int, den: int }".to_owned(),
            Type::Def(tid) => {
                if *tid == self.program.state {
                    let fs: Vec<String> = self
                        .state_fields
                        .iter()
                        .map(|f| format!("{}: {}", clean_ident(&f.name), self.quint_type(f.ty)))
                        .collect();
                    format!("{{ {} }}", fs.join(", "))
                } else {
                    self.type_names.get(tid).cloned().unwrap_or_else(|| "int".to_owned())
                }
            }
            Type::Set(inner) => format!("Set[{}]", self.quint_type(*inner)),
            Type::Seq(inner) => format!("List[{}]", self.quint_type(*inner)),
            Type::Map(k, v) => format!("{} -> {}", self.quint_type(*k), self.quint_type(*v)),
            Type::Tuple(ts) => {
                let ps: Vec<String> = ts.iter().map(|t| self.quint_type(*t)).collect();
                format!("({})", ps.join(", "))
            }
        }
    }

    fn default_val(&self, ty: Ty) -> String {
        match self.program.ty(ty) {
            Type::Bool => "false".to_owned(),
            Type::Int | Type::Nat | Type::Range { .. } | Type::BitVec(_) => "0".to_owned(),
            Type::Set(_) => "Set()".to_owned(),
            Type::Seq(_) => "List()".to_owned(),
            Type::Map(_, _) => "Map()".to_owned(),
            _ => "\"\"".to_owned(),
        }
    }

    fn find_state_ty(&self) -> Option<Ty> {
        self.program
            .tys
            .iter()
            .position(|t| matches!(t, Type::Def(tid) if *tid == self.program.state))
            .map(|i| Ty(i as u32))
    }

    fn emit_function(&mut self, s: &mut String, f: &Function, name: &str, role: Option<Predicate>) {
        let mut bindings = BTreeMap::new();
        let mut params = Vec::new();
        for (p_idx, local) in f.locals.iter().enumerate().take(f.params as usize) {
            let lid = LocalId(p_idx as u32);
            if p_idx == 0 && role.is_some() {
                bindings.insert(lid, StateBinding::Current);
            } else {
                let pname = self.local_name(local, lid);
                let pty = self.quint_type(local.ty);
                params.push(format!("{pname}: {pty}"));
            }
        }
        if f.recursive {
            self.warn(
                    "recursive_fn",
                    format!(
                        "recursive function `{}` exported directly; Quint does not support general recursion (consider replacing with `fold`)",
                        f.name
                    ),
                );
        }
        let ret_ty = self.quint_type(f.ret);
        let body = self.emit_expr(&f.body, &f.locals, &bindings);
        if role.is_some() && params.is_empty() {
            let _ = writeln!(s, "  val {name}: {ret_ty} = {body}");
        } else if params.is_empty() {
            let _ = writeln!(s, "  pure val {name}: {ret_ty} = {body}");
        } else {
            let kw = if role.is_some() { "def" } else { "pure def" };
            let _ = writeln!(s, "  {kw} {name}({}): {ret_ty} = {body}", params.join(", "));
        }
    }

    fn variant_info(&self, tid: TypeId) -> (Vec<Ctor>, bool) {
        match &self.program.types[tid.index()].kind {
            TypeDefKind::Variant(ctors) => {
                let all_unit = ctors.iter().all(|c| c.fields.is_empty());
                (ctors.clone(), all_unit)
            }
            _ => (Vec::new(), true),
        }
    }

    fn state_record_expr(&self, primed: bool) -> String {
        let suf = if primed { "'" } else { "" };
        let parts: Vec<String> = self
            .state_fields
            .iter()
            .enumerate()
            .map(|(i, f)| format!("{}: {}{suf}", clean_ident(&f.name), self.var_names[i]))
            .collect();
        format!("{{ {} }}", parts.join(", "))
    }

    fn local_name(&self, local: &Local, lid: LocalId) -> String {
        let base = if let Some(stripped) = local.name.strip_suffix('\'') {
            format!("{}_next", clean_ident(stripped))
        } else {
            clean_ident(&local.name)
        };
        if QUINT_RESERVED.contains(&base.as_str()) || self.var_names.contains(&base) {
            format!("{base}_{}", lid.0)
        } else {
            base
        }
    }
}

fn alloc_name(used: &mut BTreeSet<String>, base: &str) -> String {
    if used.insert(base.to_owned()) {
        return base.to_owned();
    }
    let mut n = 1usize;
    loop {
        let cand = format!("{base}_{n}");
        if used.insert(cand.clone()) {
            return cand;
        }
        n += 1;
    }
}
