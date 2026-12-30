//! Export a lowered [`spock_ir::Program`] to valid, TLC-runnable TLA+ (`.tla` + `.cfg`).

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use spock_ir::{
    Action, ActionId, BinOp, Builtin, ConstId, Ctor, Domain, Expr, ExprKind, Field, FnId, Function,
    Local, LocalId, PathStep, Pattern, Program, Step, Temporal, Ty, Type, TypeDefKind, TypeId,
    UnOp,
};

use super::{ExportResult, ExportTarget, Predicate, clean_ident, pascal_ident};

const TLA_RESERVED: &[&str] = &[
    "ASSUME",
    "ASSUMPTION",
    "AXIOM",
    "BOOLEAN",
    "BY",
    "CASE",
    "CHOOSE",
    "CONSTANT",
    "CONSTANTS",
    "COROLLARY",
    "DEF",
    "DEFINE",
    "DEFS",
    "DOMAIN",
    "ELSE",
    "ENABLED",
    "EXCEPT",
    "EXTENDS",
    "FALSE",
    "HAVE",
    "HIDE",
    "IF",
    "IN",
    "INSTANCE",
    "LAMBDA",
    "LEMMA",
    "LET",
    "LOCAL",
    "MODULE",
    "NEW",
    "OBVIOUS",
    "OMITTED",
    "ONLY",
    "OTHER",
    "PICK",
    "PROOF",
    "PROPOSITION",
    "PROVE",
    "QED",
    "RECURSIVE",
    "SF_",
    "STATE",
    "STRING",
    "SUBSET",
    "SUFFICES",
    "TAKE",
    "TEMPORAL",
    "THEOREM",
    "THEN",
    "TRUE",
    "UNCHANGED",
    "UNION",
    "USE",
    "VARIABLE",
    "VARIABLES",
    "WF_",
    "WITH",
    "WITNESS",
    "Init",
    "Next",
    "Spec",
    "TypeOK",
    "vars",
];

/// How a `LocalId` is rendered in TLA+: either a `State` value projected via `.field`
/// or an explicit name (used for temporal variable binders `x` / `x'` and disambiguated params).
#[derive(Clone, Debug, PartialEq, Eq)]
enum StateBinding {
    /// Current state variables (`x`).
    Current,
    /// Primed state variables (`x'`).
    Primed,
    /// Explicit TLA+ expression/name (e.g. `guess`, `guess'`, or disambiguated param).
    Exact(String),
}

struct TlaEmitter<'a> {
    program: &'a Program,
    state_fields: Vec<Field>,
    var_names: Vec<String>,
    fn_names: BTreeMap<FnId, String>,
    roles: BTreeMap<FnId, Predicate>,
    explicit: BTreeMap<FnId, String>,
    action_names: BTreeMap<ActionId, String>,
    const_names: BTreeMap<ConstId, String>,
    atom_type_names: BTreeMap<TypeId, String>,
    referenced_atoms: BTreeSet<String>,
    /// Helper flags for emitting only the auxiliary TLA+ operators actually needed.
    need_sequences: bool,
    need_finitesets: bool,
    need_tlc: bool,
    need_map_put: bool,
    need_map_remove: bool,
    need_min: bool,
    need_max: bool,
    need_seq_elements: bool,
    need_trunc_div: bool,
    warnings: Vec<String>,
    warned_keys: BTreeSet<String>,
}

pub fn emit_tla(program: &Program, module_name: &str) -> ExportResult {
    let state_fields = match &program.types[program.state.index()].kind {
        TypeDefKind::Struct(fields) => fields.clone(),
        _ => Vec::new(),
    };

    let mut used_names: BTreeSet<String> = TLA_RESERVED.iter().map(|s| (*s).to_owned()).collect();
    let var_names: Vec<String> =
        state_fields.iter().map(|f| alloc_name(&mut used_names, &clean_ident(&f.name))).collect();

    let mut atom_type_names = BTreeMap::new();
    for (i, td) in program.types.iter().enumerate() {
        if matches!(td.kind, TypeDefKind::Atoms(_) | TypeDefKind::Abstract) {
            let name = alloc_name(&mut used_names, &clean_ident(&td.name));
            atom_type_names.insert(TypeId(i as u32), name);
        }
    }

    let mut const_names = BTreeMap::new();
    for (i, c) in program.consts.iter().enumerate() {
        let base = clean_ident(&c.name);
        let name = alloc_name(&mut used_names, &base);
        const_names.insert(ConstId(i as u32), name);
    }

    let mut fn_names = BTreeMap::new();
    for (i, f) in program.fns.iter().enumerate() {
        let short = f.name.rsplit("::").next().unwrap_or(&f.name);
        let name = alloc_name(&mut used_names, &pascal_ident(short));
        fn_names.insert(FnId(i as u32), name);
    }

    let mut action_names = BTreeMap::new();
    for (i, a) in program.actions.iter().enumerate() {
        let aid = ActionId(i as u32);
        if aid == program.model.init {
            action_names.insert(aid, "Init".to_owned());
        } else if aid == program.model.next {
            action_names.insert(aid, "Next".to_owned());
        } else {
            let short = a.name.rsplit("::").next().unwrap_or(&a.name);
            let name = alloc_name(&mut used_names, &pascal_ident(short));
            action_names.insert(aid, name);
        }
    }

    let roles = super::predicates(program);
    let explicit = super::called_predicates(program, &roles)
        .into_iter()
        .map(|fid| {
            let name = alloc_name(&mut used_names, &format!("{}At", fn_names[&fid]));
            (fid, name)
        })
        .collect();

    let mut e = TlaEmitter {
        program,
        state_fields,
        var_names,
        fn_names,
        roles,
        explicit,
        action_names,
        const_names,
        atom_type_names,
        referenced_atoms: BTreeSet::new(),
        need_sequences: false,
        need_finitesets: false,
        need_tlc: !program.model.symmetry.is_empty(),
        need_map_put: false,
        need_map_remove: false,
        need_min: false,
        need_max: false,
        need_seq_elements: false,
        need_trunc_div: false,
        warnings: Vec::new(),
        warned_keys: BTreeSet::new(),
    };

    let body = e.emit_body();
    let mut tla = String::new();
    let _ = writeln!(tla, "---- MODULE {module_name} ----");
    let mut extends = vec!["Integers"];
    if e.need_sequences {
        extends.push("Sequences");
    }
    if e.need_finitesets {
        extends.push("FiniteSets");
    }
    if e.need_tlc {
        extends.push("TLC");
    }
    let _ = writeln!(tla, "EXTENDS {}", extends.join(", "));
    let _ =
        writeln!(tla, "\\* Exported from Spock model `{}` by `spock migrate`.", program.model.name);
    let _ = writeln!(tla);

    // Constants block (atom types + scalar model constants + directly referenced atoms)
    let mut const_decls: Vec<String> = Vec::new();
    let mut cfg_const_lines: Vec<String> = Vec::new();
    let atom_types: Vec<(TypeId, String)> =
        e.atom_type_names.iter().map(|(&tid, n)| (tid, n.clone())).collect();
    for (tid, name) in atom_types {
        const_decls.push(name.clone());
        match &program.types[tid.index()].kind {
            TypeDefKind::Atoms(atoms) => {
                let list = atoms.join(", ");
                cfg_const_lines.push(format!("    {name} = {{{list}}}"));
            }
            TypeDefKind::Abstract => {
                e.warn(
                    "abstract_type",
                    format!(
                        "unbound abstract type `{name}` has no concrete atoms; fill in `{name} = {{...}}` in the .cfg file"
                    ),
                );
                cfg_const_lines.push(format!("    \\* {name} = {{a1, a2}}"));
            }
            _ => {}
        }
    }
    for atom in &e.referenced_atoms {
        if !const_decls.contains(atom) {
            const_decls.push(atom.clone());
            cfg_const_lines.push(format!("    {atom} = {atom}"));
        }
    }

    let mut const_op_defs = String::new();
    for (i, c) in program.consts.iter().enumerate() {
        let cid = ConstId(i as u32);
        let cname = e.const_names[&cid].clone();
        match &c.value {
            Some(val_expr) => {
                let expr_str = e.emit_expr(val_expr, &c.locals, &BTreeMap::new());
                // Emit simple scalar constants as operators so the `.tla` is self-contained and
                // never fights synthetic range-bound constant names in `.cfg`.
                let _ = writeln!(const_op_defs, "{cname} == {expr_str}");
            }
            None => {
                const_decls.push(cname.clone());
                cfg_const_lines.push(format!("    \\* {cname} = ..."));
                e.warn(
                    "unbound_const",
                    format!("unbound constant `{}` needs a value in the .cfg file", c.name),
                );
            }
        }
    }

    if !const_decls.is_empty() {
        let _ = writeln!(tla, "CONSTANTS {}", const_decls.join(", "));
        let _ = writeln!(tla);
    }

    if !e.var_names.is_empty() {
        let _ = writeln!(tla, "VARIABLES {}", e.var_names.join(", "));
        let _ = writeln!(tla);
        let _ = writeln!(tla, "vars == <<{}>>", e.var_names.join(", "));
        let _ = writeln!(tla);
    }

    if !const_op_defs.is_empty() {
        tla.push_str(&const_op_defs);
        tla.push('\n');
    }

    // Auxiliary helpers (only emitted when referenced)
    let helpers = e.emit_helpers();
    if !helpers.is_empty() {
        tla.push_str(&helpers);
        tla.push('\n');
    }

    tla.push_str(&body);
    let _ = writeln!(tla, "====");

    let cfg = e.emit_cfg(&cfg_const_lines);

    ExportResult {
        target: ExportTarget::Tla,
        code: tla,
        cfg: Some(cfg),
        module_name: module_name.to_owned(),
        model_name: program.model.name.clone(),
        warnings: e.warnings,
    }
}

impl<'a> TlaEmitter<'a> {
    fn warn(&mut self, key: &str, msg: String) {
        if self.warned_keys.insert(key.to_owned()) {
            self.warnings.push(msg);
        }
    }

    fn emit_helpers(&self) -> String {
        let mut s = String::new();
        if self.need_map_put {
            let _ = writeln!(
                s,
                "SpockMapPut(m, k, v) == [x \\in (DOMAIN m) \\cup {{k}} |-> IF x = k THEN v ELSE m[x]]"
            );
        }
        if self.need_map_remove {
            let _ = writeln!(s, "SpockMapRemove(m, k) == [x \\in (DOMAIN m) \\ {{k}} |-> m[x]]");
        }
        if self.need_min {
            let _ = writeln!(s, "SpockMin(S) == CHOOSE x \\in S : \\A y \\in S : x <= y");
        }
        if self.need_max {
            let _ = writeln!(s, "SpockMax(S) == CHOOSE x \\in S : \\A y \\in S : x >= y");
        }
        if self.need_seq_elements {
            let _ = writeln!(s, "SpockSeqElems(seq) == {{seq[i] : i \\in 1..Len(seq)}}");
        }
        if self.need_trunc_div {
            let _ = writeln!(s, "SpockDiv(a, b) == IF a >= 0 THEN a \\div b ELSE -((-a) \\div b)");
            let _ = writeln!(s, "SpockRem(a, b) == a - SpockDiv(a, b) * b");
        }
        s
    }

    fn emit_body(&mut self) -> String {
        let mut s = String::new();

        // 1. TypeOK synthesized from State field types (preserves Spock's range checks in TLC)
        let typeok_conjuncts: Vec<String> = self
            .state_fields
            .iter()
            .enumerate()
            .filter_map(|(i, f)| {
                let dom = self.type_domain_expr(f.ty)?;
                Some(format!("{} \\in {dom}", self.var_names[i]))
            })
            .collect();
        if !typeok_conjuncts.is_empty() {
            let _ = writeln!(s, "TypeOK ==");
            for c in &typeok_conjuncts {
                let _ = writeln!(s, "    /\\ {c}");
            }
            let _ = writeln!(s);
        }

        // 2. Pure functions (skipping functions only used as direct state predicates? Keep all
        //    so invariants, step_properties, constraints, view, and helpers are all defined!)
        for (i, f) in self.program.fns.iter().enumerate() {
            let fid = FnId(i as u32);
            if let Some(name) = self.explicit.get(&fid).cloned() {
                self.emit_function(&mut s, f, &name, None);
            }
            let name = self.fn_names[&fid].clone();
            self.emit_function(&mut s, f, &name, self.roles.get(&fid).copied());
        }
        // 3. Assumptions (`ASSUME ...`)
        for &fid in &self.program.model.assumptions {
            let fname = &self.fn_names[&fid];
            let _ = writeln!(s, "ASSUME {fname}");
        }
        if !self.program.model.assumptions.is_empty() {
            let _ = writeln!(s);
        }

        // 4. Helper actions first (anything other than Init and Next)
        let init_id = self.program.model.init;
        let next_id = self.program.model.next;
        for (i, a) in self.program.actions.iter().enumerate() {
            let aid = ActionId(i as u32);
            if aid == init_id || aid == next_id {
                continue;
            }
            self.emit_action_def(&mut s, aid, a, false);
        }

        // 5. Init & Next
        self.emit_action_def(&mut s, init_id, &self.program.actions[init_id.index()], true);
        self.emit_action_def(&mut s, next_id, &self.program.actions[next_id.index()], false);

        // 6. Step properties wrapped as `[][P]_vars` for TLC PROPERTY
        for &fid in &self.program.model.step_properties {
            let fname = &self.fn_names[&fid];
            let _ = writeln!(s, "StepProp_{fname} == [][{fname}]_vars");
            let _ = writeln!(s);
        }

        // 7. Temporal properties
        for (idx, prop) in self.program.model.properties.iter().enumerate() {
            let pname = format!("Prop_{}_{}", idx, clean_ident(&prop.name));
            let formula = self.emit_temporal(&prop.formula, &prop.locals, &BTreeMap::new());
            let _ = writeln!(s, "{pname} == {formula}");
            let _ = writeln!(s);
        }

        // 8. Symmetry operator (if declared)
        if !self.program.model.symmetry.is_empty() {
            let perms: Vec<String> = self
                .program
                .model
                .symmetry
                .iter()
                .filter_map(|tid| self.atom_type_names.get(tid))
                .map(|n| format!("Permutations({n})"))
                .collect();
            if !perms.is_empty() {
                let _ = writeln!(s, "Symmetry == {}", perms.join(" \\cup "));
                let _ = writeln!(s);
            }
        }

        // 9. Spec formula (with fairness when present)
        let mut spec = "Init /\\ [][Next]_vars".to_owned();
        for fair in &self.program.model.fairness {
            let tag = if fair.strong { "SF" } else { "WF" };
            let aname = self.action_names[&fair.action].clone();
            let args: Vec<String> = fair
                .args
                .iter()
                .map(|arg| self.emit_expr(arg, &fair.locals, &BTreeMap::new()))
                .collect();
            let call =
                if args.is_empty() { aname } else { format!("{aname}({})", args.join(", ")) };
            let target_vars = match fair.changes {
                Some(fid) => self.fn_names[&fid].clone(),
                None => "vars".to_owned(),
            };
            let mut clause = format!("{tag}_{target_vars}({call})");
            for (lid, dom) in fair.binders.iter().rev() {
                let lname = self.local_name(&fair.locals[lid.index()], *lid);
                let d = self.emit_domain(dom, &fair.locals, &BTreeMap::new());
                clause = format!("(\\A {lname} \\in {d} : {clause})");
            }
            spec.push_str(&format!("\n    /\\ {clause}"));
        }
        let _ = writeln!(s, "Spec ==\n    /\\ {spec}");
        let _ = writeln!(s);

        if let Some(term_fid) = self.program.model.terminal {
            let tname = &self.fn_names[&term_fid];
            self.warn(
                "terminal",
                format!(
                    "model uses `terminal = {tname}`; TLC does not have a native `terminal` clause (consider adding `({tname} /\\ UNCHANGED vars)` to Next)"
                ),
            );
        }

        s
    }

    fn emit_cfg(&self, cfg_const_lines: &[String]) -> String {
        let mut cfg = String::new();
        let use_spec =
            !self.program.model.properties.is_empty() || !self.program.model.fairness.is_empty();
        if use_spec {
            let _ = writeln!(cfg, "SPECIFICATION Spec");
        } else {
            let _ = writeln!(cfg, "INIT Init");
            let _ = writeln!(cfg, "NEXT Next");
        }
        if !cfg_const_lines.is_empty() {
            let _ = writeln!(cfg, "CONSTANTS");
            for line in cfg_const_lines {
                let _ = writeln!(cfg, "{line}");
            }
        }

        // Emit TypeOK if we generated it
        let has_typeok = self.state_fields.iter().any(|f| self.type_domain_expr(f.ty).is_some());
        if has_typeok {
            let _ = writeln!(cfg, "INVARIANT TypeOK");
        }
        for &fid in &self.program.model.invariants {
            let _ = writeln!(cfg, "INVARIANT {}", self.fn_names[&fid]);
        }
        for &fid in &self.program.model.step_properties {
            let _ = writeln!(cfg, "PROPERTY StepProp_{}", self.fn_names[&fid]);
        }
        for (idx, prop) in self.program.model.properties.iter().enumerate() {
            let _ = writeln!(cfg, "PROPERTY Prop_{}_{}", idx, clean_ident(&prop.name));
        }
        for &fid in &self.program.model.constraints {
            let _ = writeln!(cfg, "CONSTRAINT {}", self.fn_names[&fid]);
        }
        for &fid in &self.program.model.step_constraints {
            let _ = writeln!(cfg, "ACTION_CONSTRAINT {}", self.fn_names[&fid]);
        }
        if let Some(vfid) = self.program.model.view {
            let _ = writeln!(cfg, "VIEW {}", self.fn_names[&vfid]);
        }
        if !self.program.model.symmetry.is_empty() {
            let _ = writeln!(cfg, "SYMMETRY Symmetry");
        }
        if !self.program.model.deadlock {
            let _ = writeln!(cfg, "CHECK_DEADLOCK FALSE");
        }
        cfg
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
        let mut param_names = Vec::new();
        for (p_idx, local) in f.locals.iter().enumerate().take(f.params as usize) {
            let lid = LocalId(p_idx as u32);
            if p_idx == 0 && role.is_some() {
                bindings.insert(lid, StateBinding::Current);
            } else if p_idx == 1 && role == Some(Predicate::Step) {
                bindings.insert(lid, StateBinding::Primed);
            } else {
                let mut pname = self.local_name(local, lid);
                if param_names.contains(&pname) {
                    pname = format!("{pname}_{}", lid.0);
                    bindings.insert(lid, StateBinding::Exact(pname.clone()));
                }
                param_names.push(pname);
            }
        }

        if f.recursive {
            let unders = vec!["_"; param_names.len()].join(", ");
            if param_names.is_empty() {
                let _ = writeln!(s, "RECURSIVE {name}");
            } else {
                let _ = writeln!(s, "RECURSIVE {name}({unders})");
            }
        }

        let body_str = self.emit_expr(&f.body, &f.locals, &bindings);
        if param_names.is_empty() {
            let _ = writeln!(s, "{name} == {body_str}");
        } else {
            let _ = writeln!(s, "{name}({}) == {body_str}", param_names.join(", "));
        }
        let _ = writeln!(s);
    }

    fn emit_action_def(&mut self, out: &mut String, aid: ActionId, a: &Action, is_init: bool) {
        let name = self.action_names[&aid].clone();
        let state_ty = self.find_state_ty();
        let mut bindings = BTreeMap::new();
        let mut param_names = Vec::new();
        for (p_idx, local) in a.locals.iter().enumerate().take(a.params as usize) {
            let lid = LocalId(p_idx as u32);
            if p_idx == 0 && !is_init && Some(local.ty) == state_ty {
                bindings.insert(lid, StateBinding::Current);
            } else {
                param_names.push(self.local_name(local, lid));
            }
        }
        let body = self.emit_step(&a.body, &a.locals, &bindings, is_init);
        if param_names.is_empty() {
            let _ = writeln!(out, "{name} ==\n    {body}\n");
        } else {
            let _ = writeln!(out, "{name}({}) ==\n    {body}\n", param_names.join(", "));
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
            Step::Stop => "FALSE".to_owned(),
            Step::Yield(expr) => self.emit_yield_state(expr, locals, bindings, is_init),
            Step::Let { local, value, then } => {
                let lname = self.local_name(&locals[local.index()], *local);
                let val_s = self.emit_expr(value, locals, bindings);
                let rest = self.emit_step(then, locals, bindings, is_init);
                format!("(LET {lname} == {val_s} IN {rest})")
            }
            Step::OneOf { local, domain, then } => {
                let lname = self.local_name(&locals[local.index()], *local);
                let dom_s = self.emit_domain(domain, locals, bindings);
                let rest = self.emit_step(then, locals, bindings, is_init);
                format!("(\\E {lname} \\in {dom_s} : {rest})")
            }
            Step::Any(arms) => {
                if arms.is_empty() {
                    return "FALSE".to_owned();
                }
                let parts: Vec<String> =
                    arms.iter().map(|arm| self.emit_step(arm, locals, bindings, is_init)).collect();
                if parts.len() == 1 {
                    parts.into_iter().next().unwrap()
                } else {
                    format!("({})", parts.join(" \\/ "))
                }
            }
            Step::If { cond, then, otherwise } => {
                let c = self.emit_expr(cond, locals, bindings);
                if matches!(otherwise.as_ref(), Step::Stop) {
                    let t = self.emit_step(then, locals, bindings, is_init);
                    format!("({c} /\\ {t})")
                } else if matches!(then.as_ref(), Step::Stop) {
                    let o = self.emit_step(otherwise, locals, bindings, is_init);
                    format!("((~({c})) /\\ {o})")
                } else {
                    let t = self.emit_step(then, locals, bindings, is_init);
                    let o = self.emit_step(otherwise, locals, bindings, is_init);
                    format!("(IF {c} THEN {t} ELSE {o})")
                }
            }
            Step::Match { scrutinee, arms } => {
                let scr = self.emit_expr(scrutinee, locals, bindings);
                self.emit_match_steps(&scr, scrutinee.ty, arms, locals, bindings, is_init)
            }
            Step::Bind { local, action, args, then } => {
                // Tail call `self.foo(a, b)` -> `Foo(a, b)`
                let is_tail = matches!(
                    then.as_ref(),
                    Step::Yield(Expr { kind: ExprKind::Local(id), .. }) if id == local
                );
                let aname = self.action_names[action].clone();
                let mut call_args = Vec::new();
                for (idx, arg) in args.iter().enumerate() {
                    if idx == 0 && !is_init {
                        // Drop `self` argument because TLA+ action operators read variables directly.
                        continue;
                    }
                    call_args.push(self.emit_expr(arg, locals, bindings));
                }
                let call = if call_args.is_empty() {
                    aname
                } else {
                    format!("{aname}({})", call_args.join(", "))
                };
                if is_tail {
                    call
                } else {
                    self.warn(
                        "non_tail_bind",
                        "non-tail action chaining (`let s = self.a(); ...`) has no direct 1-step TLA+ equivalent; emitted tail approximation".to_owned(),
                    );
                    call
                }
            }
            Step::Random { local, domain, outcome } => {
                self.warn(
                    "random_choice",
                    "probabilistic `random(...)` choice exported as nondeterministic `\\E` in TLA+"
                        .to_owned(),
                );
                let lname = self.local_name(&locals[local.index()], *local);
                let dom_s = self.emit_domain(domain, locals, bindings);
                let rest = self.emit_yield_state(outcome, locals, bindings, is_init);
                format!("(\\E {lname} \\in {dom_s} : {rest})")
            }
        }
    }

    fn emit_match_steps(
        &mut self,
        scr: &str,
        scr_ty: Ty,
        arms: &[(Pattern, Step)],
        locals: &[Local],
        bindings: &BTreeMap<LocalId, StateBinding>,
        is_init: bool,
    ) -> String {
        let mut acc = "FALSE".to_owned();
        for (pat, arm_step) in arms.iter().rev() {
            let (cond, pat_lets) = self.emit_pattern(scr, scr_ty, pat, locals);
            let mut body = self.emit_step(arm_step, locals, bindings, is_init);
            if !pat_lets.is_empty() {
                body = format!("(LET {} IN {body})", pat_lets.join(" "));
            }
            acc = if cond == "TRUE" {
                body
            } else if acc == "FALSE" {
                format!("({cond} /\\ {body})")
            } else {
                format!("(IF {cond} THEN {body} ELSE {acc})")
            };
        }
        acc
    }

    fn emit_yield_state(
        &mut self,
        expr: &Expr,
        locals: &[Local],
        bindings: &BTreeMap<LocalId, StateBinding>,
        is_init: bool,
    ) -> String {
        if Some(expr.ty) != self.find_state_ty() {
            // Non-State yield (e.g. abstract refinement `init_to`/`next_to` actions checked via `enabled`).
            return "TRUE".to_owned();
        }
        let suffix = if is_init { "" } else { "'" };
        match &expr.kind {
            ExprKind::Struct(tid, field_exprs) if *tid == self.program.state => {
                let mut parts = Vec::with_capacity(field_exprs.len());
                for (i, fe) in field_exprs.iter().enumerate() {
                    let rhs = self.emit_expr(fe, locals, bindings);
                    parts.push(format!("{}{suffix} = {rhs}", self.var_names[i]));
                }
                if parts.is_empty() {
                    "TRUE".to_owned()
                } else {
                    format!("({})", parts.join(" /\\ "))
                }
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
                let mut parts = Vec::new();
                let mut unchanged = Vec::new();
                for (i, vname) in self.var_names.iter().enumerate() {
                    if let Some(rhs) = field_vals.get(&i) {
                        parts.push(format!("{vname}{suffix} = {rhs}"));
                    } else if !is_init {
                        unchanged.push(vname.clone());
                    }
                }
                if !unchanged.is_empty() {
                    if unchanged.len() == 1 {
                        parts.push(format!("UNCHANGED {}", unchanged[0]));
                    } else {
                        parts.push(format!("UNCHANGED <<{}>>", unchanged.join(", ")));
                    }
                }
                if parts.is_empty() {
                    "TRUE".to_owned()
                } else {
                    format!("({})", parts.join(" /\\ "))
                }
            }
            ExprKind::Local(id) if !is_init && bindings.get(id) == Some(&StateBinding::Current) => {
                "UNCHANGED vars".to_owned()
            }
            ExprKind::If { cond, then, otherwise } => {
                let c = self.emit_expr(cond, locals, bindings);
                let t = self.emit_yield_state(then, locals, bindings, is_init);
                let o = self.emit_yield_state(otherwise, locals, bindings, is_init);
                format!("(IF {c} THEN {t} ELSE {o})")
            }
            ExprKind::Let { local, value, body } => {
                let lname = self.local_name(&locals[local.index()], *local);
                let v = self.emit_expr(value, locals, bindings);
                let b = self.emit_yield_state(body, locals, bindings, is_init);
                format!("(LET {lname} == {v} IN {b})")
            }
            _ => {
                let rec = self.emit_expr(expr, locals, bindings);
                let parts: Vec<String> = self
                    .state_fields
                    .iter()
                    .enumerate()
                    .map(|(i, f)| {
                        format!("{}{suffix} = ({rec}).{}", self.var_names[i], clean_ident(&f.name))
                    })
                    .collect();
                format!("({})", parts.join(" /\\ "))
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
                let inner_base = format!("({base_str}).{fname}");
                let new_inner =
                    self.apply_path_update(&inner_base, fty, &steps[1..], val, locals, bindings);
                format!("[{base_str} EXCEPT !.{fname} = {new_inner}]")
            }
            (PathStep::Component(cidx), Type::Tuple(ts)) => {
                let cty = ts[*cidx as usize];
                let idx1 = cidx + 1;
                let inner_base = format!("({base_str})[{idx1}]");
                let new_inner =
                    self.apply_path_update(&inner_base, cty, &steps[1..], val, locals, bindings);
                format!("[{base_str} EXCEPT ![{idx1}] = {new_inner}]")
            }
            (PathStep::Index(key_expr), Type::Map(_, vty)) => {
                self.need_map_put = true;
                let k = self.emit_expr(key_expr, locals, bindings);
                let inner_base = format!("({base_str})[{k}]");
                let new_inner =
                    self.apply_path_update(&inner_base, vty, &steps[1..], val, locals, bindings);
                format!("SpockMapPut({base_str}, {k}, {new_inner})")
            }
            (PathStep::Index(idx_expr), Type::Seq(ety)) => {
                self.need_sequences = true;
                let i = self.emit_expr(idx_expr, locals, bindings);
                let idx1 = format!("({i}) + 1");
                let inner_base = format!("({base_str})[{idx1}]");
                let new_inner =
                    self.apply_path_update(&inner_base, ety, &steps[1..], val, locals, bindings);
                format!("[{base_str} EXCEPT ![{idx1}] = {new_inner}]")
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
            ExprKind::Bool(b) => if *b { "TRUE" } else { "FALSE" }.to_owned(),
            ExprKind::Int(n) => n.to_string(),
            ExprKind::Atom(tid, idx) => match &self.program.types[tid.index()].kind {
                TypeDefKind::Atoms(atoms) => {
                    let atom = atoms[*idx as usize].clone();
                    self.referenced_atoms.insert(atom.clone());
                    atom
                }
                _ => format!("\"atom_{idx}\""),
            },
            ExprKind::Const(cid) => self.const_names[cid].clone(),
            ExprKind::Local(lid) => match bindings.get(lid) {
                Some(StateBinding::Current) => self.state_record_expr(false),
                Some(StateBinding::Primed) => self.state_record_expr(true),
                Some(StateBinding::Exact(name)) => name.clone(),
                None => self.local_name(&locals[lid.index()], *lid),
            },
            ExprKind::Field(base, fidx) => {
                if let ExprKind::Local(lid) = &base.kind
                    && let Some(sb) = bindings.get(lid)
                {
                    match sb {
                        StateBinding::Current => return self.var_names[*fidx as usize].clone(),
                        StateBinding::Primed => {
                            return format!("{}'", self.var_names[*fidx as usize]);
                        }
                        StateBinding::Exact(_) => {}
                    }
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
                format!("({b})[{}]", cidx + 1)
            }
            ExprKind::Index(base, idx) => {
                let b = self.emit_expr(base, locals, bindings);
                let i = self.emit_expr(idx, locals, bindings);
                match self.program.ty(base.ty) {
                    Type::Seq(_) => {
                        self.need_sequences = true;
                        format!("({b})[({i}) + 1]")
                    }
                    _ => format!("({b})[{i}]"),
                }
            }
            ExprKind::Unary(op, inner) => {
                let x = self.emit_expr(inner, locals, bindings);
                match op {
                    UnOp::Not => format!("(~({x}))"),
                    UnOp::Neg => format!("(-({x}))"),
                }
            }
            ExprKind::Binary(op, lhs, rhs) => {
                let l = self.emit_expr(lhs, locals, bindings);
                let r = self.emit_expr(rhs, locals, bindings);
                match op {
                    BinOp::And => format!("({l} /\\ {r})"),
                    BinOp::Or => format!("({l} \\/ {r})"),
                    BinOp::Implies => format!("({l} => {r})"),
                    BinOp::Eq => format!("({l} = {r})"),
                    BinOp::Ne => format!("({l} /= {r})"),
                    BinOp::Lt => format!("({l} < {r})"),
                    BinOp::Le => format!("({l} <= {r})"),
                    BinOp::Gt => format!("({l} > {r})"),
                    BinOp::Ge => format!("({l} >= {r})"),
                    BinOp::Add => format!("({l} + {r})"),
                    BinOp::Sub => format!("({l} - {r})"),
                    BinOp::Mul => format!("({l} * {r})"),
                    BinOp::Div => {
                        self.need_trunc_div = true;
                        format!("SpockDiv({l}, {r})")
                    }
                    BinOp::Rem => {
                        self.need_trunc_div = true;
                        format!("SpockRem({l}, {r})")
                    }
                    BinOp::Union => format!("({l} \\cup {r})"),
                    BinOp::Intersect => format!("({l} \\cap {r})"),
                    BinOp::Diff => format!("({l} \\ {r})"),
                    BinOp::In => format!("({l} \\in {r})"),
                    BinOp::Subset => format!("({l} \\subseteq {r})"),
                    BinOp::Concat => {
                        self.need_sequences = true;
                        format!("({l} \\o {r})")
                    }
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
                format!("(IF {c} THEN {t} ELSE {o})")
            }
            ExprKind::Match { scrutinee, arms } => {
                let scr = self.emit_expr(scrutinee, locals, bindings);
                let mut acc = "CHOOSE x \\in {} : TRUE".to_owned();
                for (pat, arm_expr) in arms.iter().rev() {
                    let (cond, pat_lets) = self.emit_pattern(&scr, scrutinee.ty, pat, locals);
                    let mut body = self.emit_expr(arm_expr, locals, bindings);
                    if !pat_lets.is_empty() {
                        body = format!("(LET {} IN {body})", pat_lets.join(" "));
                    }
                    acc = if cond == "TRUE" {
                        body
                    } else {
                        format!("(IF {cond} THEN {body} ELSE {acc})")
                    };
                }
                acc
            }
            ExprKind::Let { local, value, body } => {
                let lname = self.local_name(&locals[local.index()], *local);
                let v = self.emit_expr(value, locals, bindings);
                let b = self.emit_expr(body, locals, bindings);
                format!("(LET {lname} == {v} IN {b})")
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
                            "{} |-> {}",
                            clean_ident(&f.name),
                            self.emit_expr(fe, locals, bindings)
                        )
                    })
                    .collect();
                format!("[{}]", parts.join(", "))
            }
            ExprKind::Ctor(tid, cidx, payload) => {
                let (ctors, all_unit) = self.variant_info(*tid);
                let cname = &ctors[*cidx as usize].name;
                if all_unit {
                    format!("\"{cname}\"")
                } else {
                    let mut parts = vec![format!("tag |-> \"{cname}\"")];
                    for (i, pe) in payload.iter().enumerate() {
                        parts.push(format!("v{i} |-> {}", self.emit_expr(pe, locals, bindings)));
                    }
                    format!("[{}]", parts.join(", "))
                }
            }
            ExprKind::Tuple(xs) | ExprKind::Seq(xs) => {
                if matches!(&expr.kind, ExprKind::Seq(_)) {
                    self.need_sequences = true;
                }
                let parts: Vec<String> =
                    xs.iter().map(|x| self.emit_expr(x, locals, bindings)).collect();
                format!("<<{}>>", parts.join(", "))
            }
            ExprKind::Set(xs) => {
                let parts: Vec<String> =
                    xs.iter().map(|x| self.emit_expr(x, locals, bindings)).collect();
                format!("{{{}}}", parts.join(", "))
            }
            ExprKind::Map(pairs) => {
                if pairs.is_empty() {
                    "[x \\in {} |-> x]".to_owned()
                } else {
                    let ks: Vec<String> =
                        pairs.iter().map(|(k, _)| self.emit_expr(k, locals, bindings)).collect();
                    let mut body = self.emit_expr(&pairs.last().unwrap().1, locals, bindings);
                    for ((_, v), k_str) in pairs[..pairs.len() - 1].iter().zip(&ks).rev() {
                        let vs = self.emit_expr(v, locals, bindings);
                        body = format!("IF __k = {k_str} THEN {vs} ELSE {body}");
                    }
                    format!("[__k \\in {{{}}} |-> {body}]", ks.join(", "))
                }
            }
            ExprKind::Update { base, updates } => {
                let mut cur = self.emit_expr(base, locals, bindings);
                for (path, val) in updates {
                    cur = self.apply_path_update(&cur, base.ty, path, val, locals, bindings);
                }
                cur
            }
            ExprKind::Quant { exists, binders, body } => {
                let q = if *exists { "\\E" } else { "\\A" };
                let mut b = self.emit_expr(body, locals, bindings);
                for (lid, dom) in binders.iter().rev() {
                    let lname = self.local_name(&locals[lid.index()], *lid);
                    let d = self.emit_domain(dom, locals, bindings);
                    b = format!("({q} {lname} \\in {d} : {b})");
                }
                b
            }
            ExprKind::Choose { local, domain, body } => {
                let lname = self.local_name(&locals[local.index()], *local);
                let d = self.emit_domain(domain, locals, bindings);
                let b = self.emit_expr(body, locals, bindings);
                format!("(CHOOSE {lname} \\in {d} : {b})")
            }
            ExprKind::SetOf { binders, filter, value } => {
                // Single binder with no transform -> `{x \in D : P}`, else `{v : x \in {x \in D : P}}`
                if binders.len() == 1 {
                    let (lid, dom) = &binders[0];
                    let lname = self.local_name(&locals[lid.index()], *lid);
                    let d = self.emit_domain(dom, locals, bindings);
                    let v = self.emit_expr(value, locals, bindings);
                    if let Some(f) = filter {
                        let fs = self.emit_expr(f, locals, bindings);
                        if matches!(&value.kind, ExprKind::Local(id) if id == lid) {
                            format!("{{{lname} \\in {d} : {fs}}}")
                        } else {
                            format!("{{{v} : {lname} \\in {{{lname} \\in {d} : {fs}}}}}")
                        }
                    } else {
                        format!("{{{v} : {lname} \\in {d}}}")
                    }
                } else {
                    // Multi-binder set comprehension via nested UNION
                    let v = self.emit_expr(value, locals, bindings);
                    let mut acc = match filter {
                        Some(f) => {
                            let fs = self.emit_expr(f, locals, bindings);
                            format!("(IF {fs} THEN {{{v}}} ELSE {{}})")
                        }
                        None => format!("{{{v}}}"),
                    };
                    for (lid, dom) in binders.iter().rev() {
                        let lname = self.local_name(&locals[lid.index()], *lid);
                        let d = self.emit_domain(dom, locals, bindings);
                        acc = format!("UNION {{{acc} : {lname} \\in {d}}}");
                    }
                    acc
                }
            }
            ExprKind::MapOf { local, domain, value } => {
                let lname = self.local_name(&locals[local.index()], *local);
                let d = self.emit_domain(domain, locals, bindings);
                let v = self.emit_expr(value, locals, bindings);
                format!("[{lname} \\in {d} |-> {v}]")
            }
            ExprKind::Enabled(aid, args) => {
                let aname = self.action_names[aid].clone();
                let act = &self.program.actions[aid.index()];
                let state_ty = self.find_state_ty();
                let first_is_state = act.params >= 1 && Some(act.locals[0].ty) == state_ty;
                let skip_n = usize::from(first_is_state);
                let rendered: Vec<String> =
                    args.iter().skip(skip_n).map(|a| self.emit_expr(a, locals, bindings)).collect();
                let call = if rendered.is_empty() {
                    aname
                } else {
                    format!("{aname}({})", rendered.join(", "))
                };
                if first_is_state { format!("ENABLED {call}") } else { call }
            }
            ExprKind::BitVec(bv) => {
                self.warn(
                    "bitvec",
                    "fixed-width bitvec literals/ops are approximated as TLA+ integers (wrapping/bitwise semantics may differ)".to_owned(),
                );
                bv.to_int().to_string()
            }
            ExprKind::Float(fv) => {
                self.warn(
                    "float",
                    "IEEE-754 / FP8 float values have no exact TLC representation; emitted string/comment approximation".to_owned(),
                );
                format!("\"{fv}\"")
            }
            ExprKind::Rational(r) => {
                self.warn(
                    "rational",
                    "exact Rational values have no native TLC representation; emitted record `[num |-> ..., den |-> ...]`".to_owned(),
                );
                format!("[num |-> {}, den |-> {}]", r.num(), r.den())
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
                Type::Seq(_) => {
                    self.need_sequences = true;
                    format!("Len({})", a[0])
                }
                Type::Map(_, _) => {
                    self.need_finitesets = true;
                    format!("Cardinality(DOMAIN ({}))", a[0])
                }
                _ => {
                    self.need_finitesets = true;
                    format!("Cardinality({})", a[0])
                }
            },
            Builtin::Keys => format!("(DOMAIN ({}))", a[0]),
            Builtin::HasKey => format!("(({}) \\in DOMAIN ({}))", a[1], a[0]),
            Builtin::Remove => {
                self.need_map_remove = true;
                format!("SpockMapRemove({}, {})", a[0], a[1])
            }
            Builtin::RangeSet => format!("(({})..({}))", a[0], a[1]),
            Builtin::RangeSetExcl => format!("(({})..(({}) - 1))", a[0], a[1]),
            Builtin::UnionAll => format!("(UNION ({}))", a[0]),
            Builtin::Subsets => format!("(SUBSET ({}))", a[0]),
            Builtin::Maps => format!("[({}) -> ({})]", a[0], a[1]),
            Builtin::Push => {
                self.need_sequences = true;
                format!("Append({}, {})", a[0], a[1])
            }
            Builtin::Head => {
                self.need_sequences = true;
                format!("Head({})", a[0])
            }
            Builtin::Tail => {
                self.need_sequences = true;
                format!("Tail({})", a[0])
            }
            Builtin::Slice => {
                self.need_sequences = true;
                format!("SubSeq({}, ({}) + 1, {})", a[0], a[1], a[2])
            }
            Builtin::Elements => {
                self.need_sequences = true;
                self.need_seq_elements = true;
                format!("SpockSeqElems({})", a[0])
            }
            Builtin::Min => {
                self.need_min = true;
                format!("SpockMin({})", a[0])
            }
            Builtin::Max => {
                self.need_max = true;
                format!("SpockMax({})", a[0])
            }
            Builtin::ToNat => a[0].clone(),
            Builtin::BitVec(_) => {
                self.warn(
                    "bitvec",
                    "fixed-width bitvec operations have no exact native TLA+ equivalent; approximated over Integers".to_owned(),
                );
                if a.len() == 1 { a[0].clone() } else { format!("({} + {})", a[0], a[1]) }
            }
            Builtin::Float(_) => {
                self.warn(
                    "float",
                    "floating-point operations are not supported by TLC; emitted placeholder"
                        .to_owned(),
                );
                a.first().cloned().unwrap_or_else(|| "0".to_owned())
            }
            Builtin::Rational(_) => {
                self.warn(
                    "rational",
                    "exact Rational operations have no native TLC equivalent; emitted placeholder"
                        .to_owned(),
                );
                a.first().cloned().unwrap_or_else(|| "[num |-> 0, den |-> 1]".to_owned())
            }
            Builtin::Text(_) => {
                self.warn(
                    "text",
                    "Unicode Char/String operations have limited TLC support; emitted approximation".to_owned(),
                );
                a.first().cloned().unwrap_or_else(|| "\"\"".to_owned())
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
            Pattern::Wild => ("TRUE".to_owned(), Vec::new()),
            Pattern::Bind(lid) => {
                let lname = self.local_name(&locals[lid.index()], *lid);
                ("TRUE".to_owned(), vec![format!("{lname} == {scr}")])
            }
            Pattern::Bool(b) => {
                (format!("({scr} = {})", if *b { "TRUE" } else { "FALSE" }), Vec::new())
            }
            Pattern::Int(n) => (format!("({scr} = {n})"), Vec::new()),
            Pattern::Atom(tid, idx) => {
                let a = match &self.program.types[tid.index()].kind {
                    TypeDefKind::Atoms(atoms) => {
                        let s = atoms[*idx as usize].clone();
                        self.referenced_atoms.insert(s.clone());
                        s
                    }
                    _ => format!("\"atom_{idx}\""),
                };
                (format!("({scr} = {a})"), Vec::new())
            }
            Pattern::Ctor(tid, cidx, subpats) => {
                let (ctors, all_unit) = self.variant_info(*tid);
                let ctor = &ctors[*cidx as usize];
                if all_unit {
                    (format!("({scr} = \"{}\")", ctor.name), Vec::new())
                } else {
                    let mut conds = vec![format!("(({scr}).tag = \"{}\")", ctor.name)];
                    let mut lets = Vec::new();
                    for (i, (sp, field)) in subpats.iter().zip(&ctor.fields).enumerate() {
                        let sub_scr = format!("({scr}).v{i}");
                        let (sc, sl) = self.emit_pattern(&sub_scr, field.ty, sp, locals);
                        if sc != "TRUE" {
                            conds.push(sc);
                        }
                        lets.extend(sl);
                    }
                    (format!("({})", conds.join(" /\\ ")), lets)
                }
            }
            Pattern::Struct(tid, subpats) => {
                let fields = match &self.program.types[tid.index()].kind {
                    TypeDefKind::Struct(fs) => fs.clone(),
                    _ => Vec::new(),
                };
                let mut conds = Vec::new();
                let mut lets = Vec::new();
                for (f, sp) in fields.iter().zip(subpats) {
                    let sub_scr = format!("({scr}).{}", clean_ident(&f.name));
                    let (sc, sl) = self.emit_pattern(&sub_scr, f.ty, sp, locals);
                    if sc != "TRUE" {
                        conds.push(sc);
                    }
                    lets.extend(sl);
                }
                let cond = if conds.is_empty() { "TRUE".to_owned() } else { conds.join(" /\\ ") };
                (cond, lets)
            }
            Pattern::Tuple(subpats) => {
                let tys = match self.program.ty(scr_ty) {
                    Type::Tuple(ts) => ts.clone(),
                    _ => Vec::new(),
                };
                let mut conds = Vec::new();
                let mut lets = Vec::new();
                for (i, sp) in subpats.iter().enumerate() {
                    let sub_ty = tys.get(i).copied().unwrap_or(scr_ty);
                    let sub_scr = format!("({scr})[{}]", i + 1);
                    let (sc, sl) = self.emit_pattern(&sub_scr, sub_ty, sp, locals);
                    if sc != "TRUE" {
                        conds.push(sc);
                    }
                    lets.extend(sl);
                }
                let cond = if conds.is_empty() { "TRUE".to_owned() } else { conds.join(" /\\ ") };
                (cond, lets)
            }
            Pattern::Or(alts) => {
                let mut conds = Vec::new();
                let mut lets = Vec::new();
                for a in alts {
                    let (c, l) = self.emit_pattern(scr, scr_ty, a, locals);
                    conds.push(c);
                    if lets.is_empty() {
                        lets = l;
                    }
                }
                (format!("({})", conds.join(" \\/ ")), lets)
            }
            Pattern::BitVec(bv) => (format!("({scr} = {})", bv.to_int()), Vec::new()),
            Pattern::Float(fv) => (format!("({scr} = \"{fv}\")"), Vec::new()),
            Pattern::Rational(r) => {
                (format!("({scr} = [num |-> {}, den |-> {}])", r.num(), r.den()), Vec::new())
            }
            Pattern::Char(c) => (format!("({scr} = \"{}\")", c.escape_default()), Vec::new()),
            Pattern::Str(s) => (format!("({scr} = \"{}\")", s.escape_default()), Vec::new()),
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
            Domain::Type(ty) => self.type_domain_expr(*ty).unwrap_or_else(|| "Int".to_owned()),
        }
    }

    fn type_domain_expr(&self, ty: Ty) -> Option<String> {
        match self.program.ty(ty) {
            Type::Bool => Some("BOOLEAN".to_owned()),
            Type::Int => Some("Int".to_owned()),
            Type::Nat => Some("Nat".to_owned()),
            Type::Range { lo, hi } => {
                Some(format!("({}..{})", self.const_names[lo], self.const_names[hi]))
            }
            Type::Def(tid) => match &self.program.types[tid.index()].kind {
                TypeDefKind::Atoms(_) | TypeDefKind::Abstract => {
                    self.atom_type_names.get(tid).cloned()
                }
                TypeDefKind::Struct(fields) => {
                    let mut parts = Vec::new();
                    for f in fields {
                        let d = self.type_domain_expr(f.ty)?;
                        parts.push(format!("{}: {d}", clean_ident(&f.name)));
                    }
                    Some(format!("[{}]", parts.join(", ")))
                }
                TypeDefKind::Variant(ctors) => {
                    let all_unit = ctors.iter().all(|c| c.fields.is_empty());
                    if all_unit {
                        let names: Vec<String> =
                            ctors.iter().map(|c| format!("\"{}\"", c.name)).collect();
                        Some(format!("{{{}}}", names.join(", ")))
                    } else {
                        let mut parts = Vec::new();
                        for c in ctors {
                            let mut fields = vec![format!("tag: {{\"{}\"}}", c.name)];
                            for (i, f) in c.fields.iter().enumerate() {
                                let d = self.type_domain_expr(f.ty)?;
                                fields.push(format!("v{i}: {d}"));
                            }
                            parts.push(format!("[{}]", fields.join(", ")));
                        }
                        Some(format!("({})", parts.join(" \\cup ")))
                    }
                }
            },
            Type::Set(inner) => Some(format!("SUBSET ({})", self.type_domain_expr(*inner)?)),
            Type::Map(k, v) => {
                // Spock maps can hold any subset of keys (`SUBSET K`); skip infinite or huge TypeOK
                // unless both key and value are finite, using `[K -> V]` only when total.
                let _ = (k, v);
                None
            }
            Type::Seq(_)
            | Type::Tuple(_)
            | Type::BitVec(_)
            | Type::Float(_)
            | Type::Rational
            | Type::Char
            | Type::String => None,
        }
    }

    fn emit_temporal(
        &mut self,
        t: &Temporal,
        locals: &[Local],
        bindings: &BTreeMap<LocalId, StateBinding>,
    ) -> String {
        match t {
            Temporal::State(fid, args) | Temporal::Step(fid, args) => {
                let fname = self.fn_names[fid].clone();
                if args.is_empty() {
                    fname
                } else {
                    let xs: Vec<String> =
                        args.iter().map(|a| self.emit_expr(a, locals, bindings)).collect();
                    format!("{fname}({})", xs.join(", "))
                }
            }
            Temporal::Not(inner) => format!("(~({}))", self.emit_temporal(inner, locals, bindings)),
            Temporal::And(xs) => {
                let ps: Vec<String> =
                    xs.iter().map(|x| self.emit_temporal(x, locals, bindings)).collect();
                format!("({})", ps.join(" /\\ "))
            }
            Temporal::Or(xs) => {
                let ps: Vec<String> =
                    xs.iter().map(|x| self.emit_temporal(x, locals, bindings)).collect();
                format!("({})", ps.join(" \\/ "))
            }
            Temporal::Implies(a, b) => {
                format!(
                    "({} => {})",
                    self.emit_temporal(a, locals, bindings),
                    self.emit_temporal(b, locals, bindings)
                )
            }
            Temporal::Always(inner) => {
                format!("[]({})", self.emit_temporal(inner, locals, bindings))
            }
            Temporal::Eventually(inner) => {
                format!("<>({})", self.emit_temporal(inner, locals, bindings))
            }
            Temporal::LeadsTo(a, b) => {
                format!(
                    "({} ~> {})",
                    self.emit_temporal(a, locals, bindings),
                    self.emit_temporal(b, locals, bindings)
                )
            }
            Temporal::Guarantees(a, b) => {
                if !box_safety(b) {
                    self.warn(
                        "guarantees-liveness",
                        "TLA+ -+-> also requires implication on the complete behavior. With a liveness consequent it can be stronger than Spock guarantees.".into(),
                    );
                }
                format!(
                    "(({}) -+-> ({}))",
                    self.emit_temporal(a, locals, bindings),
                    self.emit_temporal(b, locals, bindings)
                )
            }
            Temporal::All(lid, dom, inner) => {
                let lname = self.local_name(&locals[lid.index()], *lid);
                let d = self.emit_domain(dom, locals, bindings);
                format!("(\\A {lname} \\in {d} : {})", self.emit_temporal(inner, locals, bindings))
            }
            Temporal::Any(lid, dom, inner) => {
                let lname = self.local_name(&locals[lid.index()], *lid);
                let d = self.emit_domain(dom, locals, bindings);
                format!("(\\E {lname} \\in {d} : {})", self.emit_temporal(inner, locals, bindings))
            }
            Temporal::ExistsVar { pre, post, domain, body } => {
                let mut vname = self.local_name(&locals[pre.index()], *pre);
                if bindings.values().any(|b| matches!(b, StateBinding::Exact(n) if n == &vname)) {
                    vname = format!("{vname}_{}", pre.0);
                }
                let d = self.emit_domain(domain, locals, bindings);
                let mut inner_bindings = bindings.clone();
                inner_bindings.insert(*pre, StateBinding::Exact(vname.clone()));
                inner_bindings.insert(*post, StateBinding::Exact(format!("{vname}'")));
                let inner = self.emit_temporal(body, locals, &inner_bindings);
                format!("(\\EE {vname} : ({vname} \\in {d} /\\ []({vname}' \\in {d}) /\\ {inner}))")
            }
            Temporal::ForallVar { pre, post, domain, body } => {
                let mut vname = self.local_name(&locals[pre.index()], *pre);
                if bindings.values().any(|b| matches!(b, StateBinding::Exact(n) if n == &vname)) {
                    vname = format!("{vname}_{}", pre.0);
                }
                let d = self.emit_domain(domain, locals, bindings);
                let mut inner_bindings = bindings.clone();
                inner_bindings.insert(*pre, StateBinding::Exact(vname.clone()));
                inner_bindings.insert(*post, StateBinding::Exact(format!("{vname}'")));
                let inner = self.emit_temporal(body, locals, &inner_bindings);
                format!(
                    "(\\AA {vname} : (({vname} \\in {d} /\\ []({vname}' \\in {d})) => {inner}))"
                )
            }
            Temporal::Branch(_) => {
                self.warn(
                    "branching",
                    "branching-time formula (`possibly`/`inevitably`/`within`) is not expressible in standard TLA+/TLC; emitted `TRUE` placeholder".to_owned(),
                );
                "TRUE \\* unsupported branching-time formula".to_owned()
            }
            Temporal::Past(_) => {
                self.warn(
                    "past",
                    "past-time temporal formula (`previously`/`once`/`since`) is not supported by TLC; emitted `TRUE` placeholder".to_owned(),
                );
                "TRUE \\* unsupported past-time formula".to_owned()
            }
            Temporal::Probability(_, _) => {
                self.warn(
                    "probability",
                    "qualitative probability (`almost_surely`) is not supported by TLC; emitted `TRUE` placeholder".to_owned(),
                );
                "TRUE \\* unsupported probability formula".to_owned()
            }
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
            .map(|(i, f)| format!("{} |-> {}{suf}", clean_ident(&f.name), self.var_names[i]))
            .collect();
        format!("[{}]", parts.join(", "))
    }

    fn local_name(&self, local: &Local, lid: LocalId) -> String {
        let base = if let Some(stripped) = local.name.strip_suffix('\'') {
            format!("{}_next", clean_ident(stripped))
        } else {
            clean_ident(&local.name)
        };
        if TLA_RESERVED.contains(&base.as_str()) || self.var_names.contains(&base) {
            format!("{base}_{}", lid.0)
        } else {
            base
        }
    }
}

/// Sufficient for the implication in TLA+ while-plus to follow from
/// Spock's prefix condition. Keep negative occurrences inside predicates.
fn box_safety(t: &Temporal) -> bool {
    match t {
        Temporal::Always(p) | Temporal::All(_, _, p) => box_safety(p),
        Temporal::And(ps) => ps.iter().all(box_safety),
        _ => t.subformulas().all(|p| {
            matches!(
                p,
                Temporal::State(..)
                    | Temporal::Step(..)
                    | Temporal::Not(_)
                    | Temporal::And(_)
                    | Temporal::Or(_)
                    | Temporal::Implies(..)
                    | Temporal::All(..)
                    | Temporal::Any(..)
            )
        }),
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
