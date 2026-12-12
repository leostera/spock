//! The compiler from spock_ir to bytecode (RFD0004).
//!
//! Each action's step tree becomes code with explicit loops and branches. A yield emits the
//! state to the search, binds it for the rest of an action that called this one, or, under
//! `enabled`, says that the action has a successor. A function that doesn't recurse is
//! inlined; a recursive one is a subroutine with a frame for each call. Constants are compiled
//! and run first, so the rest of the code uses their values as literals. The state is never
//! built as a value unless the code uses it as one: `self.f` reads the field.

use std::{collections::HashMap, rc::Rc};

use spock_ir::{
    ActionId, BinOp, Builtin, Domain, Expr, ExprKind, FnId, LocalId, PathStep, Pattern, Program,
    Span, Step, Ty, Type, TypeDefKind, UnOp,
};

use crate::{
    Backend,
    code::*,
    hoist::Hoist,
    layout::Layout,
    order::int_of,
    rt::{Error, Heap, MAX_ELEMENTS},
    types::TypeChecks,
    vm::Native,
    vm::Vm,
    word::Word,
};

type R<T> = std::result::Result<T, Error>;

/// The most instructions a model compiles to.
const MAX_INSTS: usize = 1 << 23;
/// The most calls inlined inside one another before emitting a subroutine call (`CallFn`)
/// instead. Keeps non-recursive call chains from exhausting the compiler's call stack —
/// especially in wasm, where the stack is the JavaScript engine's (P2-BB, RFD0011).
#[cfg(not(target_arch = "wasm32"))]
const MAX_INLINED: usize = 256;
#[cfg(target_arch = "wasm32")]
const MAX_INLINED: usize = 16;
/// The most elements of a finite type whose sets `Domain::Type` enumerates.
const MAX_SET_ELEMENTS: usize = 20;

/// An action being compiled.
struct Frame {
    action: ActionId,
    /// Its arguments after `self`.
    args: Vec<Bind>,
    /// Whether it names the steps it emits. A trace names a step by the innermost action it
    /// reaches through tail calls on `self`, as TLC names a step by the innermost disjunct it
    /// went through: a call on a state an action made belongs to the action that made it, so
    /// `let s = self.a(); s.b()` names the action it is in, not `b`.
    names: bool,
}

/// What a local is bound to.
#[derive(Clone, Copy, Debug)]
enum Bind {
    Reg(Reg),
    /// A state that isn't built: its fields are read from the current state or the next one.
    State(Src),
    /// A single field of an unbuilt state, kept lazy until indexed, updated in-place into
    /// the next state, or materialized as a value.
    StateField(Src, u32),
    /// The `idx`-th map of `maps(keys, vals)`, kept uninterned until stored straight into a
    /// slotted map field (`StoreMapAt`) or materialized via `Op3::MapAt`.
    MapAt {
        keys: Reg,
        vals: Reg,
        idx: Reg,
    },
}

/// The locals of the body being compiled, by id.
#[derive(Clone)]
struct Scope {
    locals: Vec<Option<Bind>>,
    /// The depth of each local: the level of the deepest loop of the action being compiled
    /// whose iterations can change its value, 0 for none, `UNKNOWN` when not worked out.
    depths: Vec<u32>,
}

/// The depth of a local whose value may change anywhere.
const UNKNOWN: u32 = u32::MAX;

impl Scope {
    fn new(n: usize) -> Scope {
        Scope { locals: vec![None; n], depths: vec![UNKNOWN; n] }
    }

    fn set(&mut self, id: LocalId, bind: Bind) {
        self.set_at(id, bind, UNKNOWN);
    }

    fn set_at(&mut self, id: LocalId, bind: Bind, depth: u32) {
        self.locals[id.index()] = Some(bind);
        self.depths[id.index()] = depth;
    }

    /// The depth of `e`: the deepest of the locals it reads. A local it binds itself isn't
    /// bound yet, and doesn't count.
    fn depth(&self, e: &Expr) -> u32 {
        let mut depth = 0;
        e.visit(&mut |e| {
            if let ExprKind::Local(l) = e.kind
                && self.locals[l.index()].is_some()
            {
                depth = depth.max(self.depths[l.index()]);
            }
        });
        depth
    }
}

/// The most integers in a range built when compiling.
const FOLD_MAX: usize = 1 << 12;

/// The element of `e`, if it is a set literal with one.
/// Whether a domain is streamed without first building its set (`Compiler::each`).
fn is_streamed(domain: &Domain) -> bool {
    matches!(
        domain,
        Domain::Set(set)
            if matches!(
                set.kind,
                ExprKind::Builtin(
                    Builtin::RangeSet
                        | Builtin::RangeSetExcl
                        | Builtin::Maps
                        | Builtin::Subsets,
                    _
                )
            )
    )
}

/// Whether loops over `domains` can run more times than a collection that exists has
/// elements: there are several, or the one is streamed without materializing a set. What a
/// comprehension collects in such loops is limited (`Code::limited`); `Hoist::can_fail` knows
/// the same of it.
pub(crate) fn unbounded<'d>(mut domains: impl Iterator<Item = &'d Domain>) -> bool {
    match (domains.next(), domains.next()) {
        (None, _) => false,
        (Some(only), None) => is_streamed(only),
        (Some(_), Some(_)) => true,
    }
}

fn only_element(e: &Expr) -> Option<&Expr> {
    match &e.kind {
        ExprKind::Set(elements) if elements.len() == 1 => Some(&elements[0]),
        _ => None,
    }
}

/// What a binary operation does once its left operand is in a register.
enum AfterLeft<'e> {
    /// `a && b`, `a || b` and `a ==> b`: `right` unless `a` is `when`, and then `value`.
    Short { when: bool, value: bool, right: &'e Expr },
    /// `op` of `a` and `right`.
    Op2 { op: Op2, right: &'e Expr },
}

/// What `a op b` does once `a` is in a register, if it compiles `a` before anything else, as
/// all but `x in s` and `{x} | s` do.
fn after_left<'e>(op: BinOp, a: &'e Expr, b: &'e Expr) -> Option<AfterLeft<'e>> {
    let short = |when, value| Some(AfterLeft::Short { when, value, right: b });
    let op = match op {
        BinOp::And => return short(false, false),
        BinOp::Or => return short(true, true),
        BinOp::Implies => return short(false, true),
        BinOp::In => return None,
        // A set with one element more or less, without building `{x}`.
        BinOp::Union | BinOp::Diff if let Some(x) = only_element(b) => {
            let op = if op == BinOp::Union { Op2::With } else { Op2::Without };
            return Some(AfterLeft::Op2 { op, right: x });
        }
        BinOp::Union if only_element(a).is_some() => return None,
        BinOp::Eq => Op2::Eq,
        BinOp::Ne => Op2::Ne,
        BinOp::Lt => Op2::Lt,
        BinOp::Le => Op2::Le,
        BinOp::Gt => Op2::Gt,
        BinOp::Ge => Op2::Ge,
        BinOp::Add => Op2::Add,
        BinOp::Sub => Op2::Sub,
        BinOp::Mul => Op2::Mul,
        BinOp::Div => Op2::Div,
        BinOp::Rem => Op2::Rem,
        BinOp::Union => Op2::Union,
        BinOp::Intersect => Op2::Intersect,
        BinOp::Diff => Op2::Diff,
        BinOp::Subset => Op2::Subset,
        BinOp::Concat => Op2::Concat,
    };
    Some(AfterLeft::Op2 { op, right: b })
}

fn is_local_component(e: &Expr, local: LocalId, idx: u32) -> bool {
    matches!(
        &e.kind,
        ExprKind::Component(inner, i) if *i == idx && matches!(inner.kind, ExprKind::Local(l) if l == local)
    )
}

fn expr_mentions_local(e: &Expr, target: LocalId) -> bool {
    let mut found = false;
    e.visit(&mut |sub| {
        if matches!(sub.kind, ExprKind::Local(l) if l == target) {
            found = true;
        }
    });
    found
}

/// Matches relational composition `{ (p.0, q.1) for p in r1, q in r2 if p.1 == q.0 }`
/// (where `r2` does not depend on `p`), allowing `compile` to emit O(|E1| + |E2| + |out|)
/// `Op2::RelJoin` while keeping pure `SetOf` IR for SMT and GPU backends.
fn match_rel_join_setof<'a>(
    binders: &'a [(LocalId, Domain)],
    filter: Option<&'a Expr>,
    value: &'a Expr,
) -> Option<(&'a Expr, &'a Expr)> {
    let [(p, Domain::Set(r1)), (q, Domain::Set(r2))] = binders else {
        return None;
    };
    if expr_mentions_local(r2, *p) {
        return None;
    }
    let ExprKind::Tuple(elems) = &value.kind else {
        return None;
    };
    if elems.len() != 2
        || !is_local_component(&elems[0], *p, 0)
        || !is_local_component(&elems[1], *q, 1)
    {
        return None;
    }
    let ExprKind::Binary(BinOp::Eq, lhs, rhs) = &filter?.kind else {
        return None;
    };
    let eq_ok = (is_local_component(lhs, *p, 1) && is_local_component(rhs, *q, 0))
        || (is_local_component(lhs, *q, 0) && is_local_component(rhs, *p, 1));
    eq_ok.then_some((r1, r2))
}

/// Whether `e` loops or calls, so that computing it once is worth a cache.
fn costly(e: &Expr) -> bool {
    let mut costly = false;
    e.visit(&mut |e| {
        costly |= matches!(
            e.kind,
            ExprKind::Quant { .. }
                | ExprKind::SetOf { .. }
                | ExprKind::MapOf { .. }
                | ExprKind::Choose { .. }
                | ExprKind::Call(..)
                | ExprKind::Enabled(..)
        );
    });
    costly
}

/// How the next state gets a field.
#[derive(Clone, Copy)]
enum Write {
    /// Copied from the current state when the state is emitted.
    Copy,
    /// Stored from a register when the state is emitted.
    Reg(Reg),
    /// Written straight into a slotted map field from a streamed `maps(keys, vals)` loop.
    MapAt { keys: Reg, vals: Reg, idx: Reg },
    /// Already written into the next state.
    Done,
}

/// Where a step's yields go.
#[derive(Clone, Copy)]
enum Yield {
    /// To the search, as the action `action` made it.
    Emit,
    /// Into `reg`, then into the rest of the calling action, the subroutine at `at`.
    Cont { reg: Reg, at: Label },
    /// For `enabled`: set `reg` to true, unwind to `mark` and jump to `done`.
    Flag { reg: Reg, mark: Reg, done: Label },
}

/// Machine code for `code`, run from the instructions `entries` (RFD0004, slice 5), or none
/// when `backend` is the VM's loop, which runs it then (RFD0011).
fn machine_code(
    backend: Backend,
    code: &Code,
    entries: &[usize],
    store: &crate::store::Store,
) -> R<Option<Native>> {
    match backend {
        Backend::Vm => Ok(None),
        Backend::MachineCode => native(code, entries, store).map(Some),
    }
}

#[cfg(not(target_family = "wasm"))]
fn native(code: &Code, entries: &[usize], store: &crate::store::Store) -> R<Native> {
    Native::compile(code, entries, store)
        .map_err(|e| Error::new(format!("the engine couldn't make machine code: {e}")))
}

#[cfg(target_family = "wasm")]
fn native(_: &Code, _: &[usize], _: &crate::store::Store) -> R<Native> {
    Err(Error::new("wasm can't run machine code made at run time: check with the VM's loop"))
}

/// Compiles `program` for the search, with `initial` checked on every initial state, and
/// `live`, each with how many states it takes and how many arguments after them, for the
/// liveness check. Its constants are run, and interned in `heap`.
pub(crate) fn compile(
    program: &Program,
    initial: &[FnId],
    live: &[(FnId, usize, usize)],
    heap: &mut Heap,
    backend: Backend,
) -> R<Compiled> {
    compile_with_por(program, initial, live, heap, backend, false)
}

pub(crate) fn compile_with_por(
    program: &Program,
    initial: &[FnId],
    live: &[(FnId, usize, usize)],
    heap: &mut Heap,
    backend: Backend,
    por: bool,
) -> R<Compiled> {
    let model = &program.model;
    let unsupported = |what: &str| -> R<Compiled> {
        Err(Error::new(format!("the engine doesn't check {what} yet")).at(model.span))
    };
    // A view changes which states count, so a check without it would give other answers.
    if model.view.is_some() {
        return unsupported("views");
    }
    for def in &program.types {
        if matches!(def.kind, TypeDefKind::Abstract) {
            return Err(Error::new(format!(
                "type {} is unbound: bind `type {} = {{a, b}};` for `spock check`, or run \
                 `spock prove` / `spock check --symbolic`",
                def.name, def.name
            ))
            .at(def.span));
        }
    }
    for k in &program.consts {
        if k.value.is_none() {
            return Err(Error::new(format!(
                "constant {} is unbound: bind `const {} = ..;` for `spock check`, or run \
                 `spock prove` / `spock check --symbolic`",
                k.name, k.name
            ))
            .at(k.span));
        }
    }
    let mut c = Compiler::new(program, heap, backend);
    c.constants()?;
    c.hoist.ints = c.consts.iter().map(|w| w.as_small()).collect();
    c.code.layout = Layout::new(program, c.heap, &c.consts);
    let types = TypeChecks::new(program, &c.code.layout, |bound| {
        int_of(c.heap.store, c.consts[bound.index()])
    });
    types.constants(program, c.heap.store, &c.consts)?;
    c.splits = true;
    let init = c.action_entry(model.init, false)?;
    c.splits = false;
    let next = c.action_entry(model.next, true)?;
    let mut por_candidates = Vec::new();
    if por {
        for plan in crate::por::plan(program) {
            let ample = c.step_entry(plan.owner, &plan.ample)?;
            let guard_disabled = match &plan.guard_disabled {
                Some(g) => Some(c.step_entry(plan.owner, g)?),
                None => None,
            };
            por_candidates.push(PorCandidate { ample, guard_disabled });
        }
    }
    let mut checks = |fns: &[FnId], srcs: &[Src]| -> R<Vec<Predicate>> {
        fns.iter()
            .map(|f| {
                let (entry, reads) = c.predicate(*f, srcs)?;
                Ok(Predicate { name: program.fns[f.index()].name.clone(), entry, reads })
            })
            .collect()
    };
    let assumptions = checks(&model.assumptions, &[])?;
    let mut inv_ids = model.invariants.clone();
    for &fid in &model.inductive {
        if !inv_ids.contains(&fid) {
            inv_ids.push(fid);
        }
    }
    let invariants = checks(&inv_ids, &[Src::Cur])?;
    let initial = checks(initial, &[Src::Cur])?;
    let step_properties = checks(&model.step_properties, &[Src::Cur, Src::Next])?;
    let constraints = checks(&model.constraints, &[Src::Cur])?;
    let step_constraints = checks(&model.step_constraints, &[Src::Cur, Src::Next])?;
    let terminal = model
        .terminal
        .map(|f| {
            let (entry, reads) = c.predicate(f, &[Src::Cur])?;
            Ok(Predicate { name: program.fns[f.index()].name.clone(), entry, reads })
        })
        .transpose()?;
    let mut params = HashMap::new();
    for &(f, states, extra) in live {
        let param = c.parametric(f, &[Src::Cur, Src::Next][..states], extra)?;
        params.insert(f, param);
    }
    c.functions()?;
    c.code.resolve();
    // Every entry the search, the checks and the liveness check run.
    let predicates =
        [&assumptions, &invariants, &initial, &step_properties, &constraints, &step_constraints];
    let entries = [init, next]
        .into_iter()
        .chain(
            por_candidates.iter().flat_map(|pc| std::iter::once(pc.ample).chain(pc.guard_disabled)),
        )
        .chain(predicates.into_iter().flatten().map(|p| p.entry))
        .chain(terminal.iter().map(|p| p.entry))
        .chain(params.values().map(|p| p.entry))
        .map(|e| c.code.pos(e.at))
        .collect::<Vec<_>>();
    c.code.native = machine_code(c.backend, &c.code, &entries, c.heap.store)?;
    let vars = c.code.layout.slots;
    Ok(Compiled {
        code: c.code,
        vars,
        init,
        next,
        assumptions,
        types,
        invariants,
        initial,
        step_properties,
        constraints,
        step_constraints,
        params,
        consts: std::mem::take(&mut c.consts),
        symmetry: None,
        deadlock: model.deadlock,
        terminal,
        por_candidates,
    })
}

struct Compiler<'p, 'h, 's> {
    p: &'p Program,
    heap: &'h mut Heap<'s>,
    code: Code,
    consts: Vec<Word>,
    /// Recursive functions with code, or code to come: their index in `code.functions`.
    fns: HashMap<FnId, u32>,
    pending: Vec<FnId>,
    type_values: HashMap<Ty, Word>,
    masks: HashMap<Vec<u32>, u32>,
    /// The register that holds each constant word, in `code.consts`.
    pool: HashMap<Word, Reg>,
    /// While compiling a predicate of one state: the fields of it the code reads.
    reads: Option<Fields>,
    /// The loops of the action being compiled that enclose the code being compiled, outside
    /// in: the iterator of each. A local the loop at level `n` binds has depth `n`.
    loops: Vec<u32>,
    hoist: Hoist<'p>,
    /// Each action's body with what can leave its loops moved out of them.
    bodies: Bodies,
    /// Where an error in the code emitted now is reported.
    span: Span,
    /// The actions being compiled, inside one another: to catch an action calling itself, and
    /// to name the action that emits each state.
    actions: Vec<Frame>,
    inlined: usize,
    /// Whether the code being compiled is `init`'s, whose choices are split among workers.
    splits: bool,
    /// What runs the code, its constants' too.
    backend: Backend,
}

/// The bodies of the actions compiled, each with what can leave its loops moved out of it.
/// They're copies, as deep as their lets, `require`s and `else if`s, deeper than wasm's stack
/// holds their drop glue in some engines (RFD0011), so they're dropped in a loop, as the
/// program is (`spock_ir::drop_step`).
#[derive(Default)]
struct Bodies(HashMap<ActionId, Rc<Step>>);

impl Drop for Bodies {
    fn drop(&mut self) {
        for (_, body) in self.0.drain() {
            // The compiler holds no other copy of a body once it's done.
            if let Ok(body) = Rc::try_unwrap(body) {
                spock_ir::drop_step(body);
            }
        }
    }
}

impl<'p, 'h, 's> Compiler<'p, 'h, 's> {
    fn new(p: &'p Program, heap: &'h mut Heap<'s>, backend: Backend) -> Self {
        Compiler {
            p,
            heap,
            backend,
            code: Code::default(),
            consts: Vec::new(),
            fns: HashMap::new(),
            pending: Vec::new(),
            type_values: HashMap::new(),
            masks: HashMap::new(),
            pool: HashMap::new(),
            reads: None,
            loops: Vec::new(),
            hoist: Hoist::new(p),
            bodies: Bodies::default(),
            span: p.model.span,
            actions: Vec::new(),
            inlined: 0,
            splits: false,
        }
    }

    fn error(&self, message: impl Into<String>) -> Error {
        Error::new(message).at(self.span)
    }

    fn emit(&mut self, inst: Inst) {
        self.code.insts.push(inst);
        self.code.spans.push(self.span);
    }

    fn reg(&mut self) -> Reg {
        self.code.regs += 1;
        self.code.regs - 1
    }

    fn label(&mut self) -> Label {
        self.code.labels.push(u32::MAX);
        Label(self.code.labels.len() as u32 - 1)
    }

    fn place(&mut self, label: Label) {
        self.code.labels[label.0 as usize] = self.code.insts.len() as u32;
    }

    /// A register that holds `w`, which no instruction may write.
    fn konst(&mut self, w: Word) -> Reg {
        if let Some(reg) = self.pool.get(&w) {
            return *reg;
        }
        let reg = self.reg();
        self.code.consts.push((reg, w));
        self.pool.insert(w, reg);
        reg
    }

    /// A register of its own set to `w` each time the code gets here, for code that writes
    /// it after.
    fn fresh(&mut self, w: Word) -> Reg {
        let dst = self.reg();
        self.emit(Inst::Const { dst, w });
        dst
    }

    fn op1(&mut self, op: Op1, a: Reg) -> Reg {
        let dst = self.reg();
        self.emit(Inst::Op1 { op, dst, a });
        dst
    }

    fn op2(&mut self, op: Op2, a: Reg, b: Reg) -> Reg {
        let dst = self.reg();
        self.emit(Inst::Op2 { op, dst, a, b });
        dst
    }

    fn fail(&mut self, message: &str) {
        self.code.messages.push(message.to_string());
        let message = self.code.messages.len() as u32 - 1;
        self.emit(Inst::Fail { message });
    }

    fn mask(&mut self, vars: Vec<u32>) -> u32 {
        if let Some(m) = self.masks.get(&vars) {
            return *m;
        }
        self.code.masks.push(vars.clone());
        let m = self.code.masks.len() as u32 - 1;
        self.masks.insert(vars, m);
        m
    }

    fn check_size(&self) -> R<()> {
        if self.code.insts.len() > MAX_INSTS {
            return Err(
                self.error(format!("the model compiles to more than {MAX_INSTS} instructions"))
            );
        }
        Ok(())
    }

    fn bound(&self, scope: &Scope, id: LocalId) -> R<Bind> {
        scope.locals[id.index()].ok_or_else(|| self.error(format!("local {} isn't bound", id.0)))
    }

    // Entries.

    /// Runs each constant, in order, and keeps its value.
    fn constants(&mut self) -> R<()> {
        let p = self.p;
        for k in &p.consts {
            let main = std::mem::take(&mut self.code);
            let fns = std::mem::take(&mut self.fns);
            let pool = std::mem::take(&mut self.pool);
            self.span = k.span;
            let at = self.label();
            self.place(at);
            let mut scope = Scope::new(k.locals.len());
            let Some(value) = &k.value else {
                return Err(Error::new(format!("constant {} is unbound", k.name)).at(k.span));
            };
            let result = self.expr(value, &mut scope)?;
            self.emit(Inst::Ret);
            self.functions()?;
            self.code.resolve();
            let mut code = std::mem::replace(&mut self.code, main);
            self.fns = fns;
            self.pool = pool;
            code.native = machine_code(self.backend, &code, &[code.pos(at)], self.heap.store)?;
            let mut vm = Vm::new(&code, 0);
            vm.run(self.heap, &Entry { at, result }, &[], &mut |_, _, _| Ok(true))
                .map_err(|e| e.context(&format!("the constant {}", k.name)))?;
            self.consts.push(vm.regs[result as usize]);
        }
        Ok(())
    }

    fn action_entry(&mut self, id: ActionId, has_self: bool) -> R<Entry> {
        let p = self.p;
        let a = &p.actions[id.index()];
        self.span = a.span;
        let at = self.label();
        self.place(at);
        let mut scope = Scope::new(a.locals.len());
        if has_self {
            scope.set_at(LocalId(0), Bind::State(Src::Cur), 0);
        }
        self.actions.push(Frame { action: id, args: Vec::new(), names: true });
        let body = self.body(id);
        self.step(&body, &mut scope, Yield::Emit)?;
        self.actions.pop();
        self.emit(Inst::Ret);
        self.check_size()?;
        Ok(Entry { at, result: 0 })
    }

    /// Compiles a standalone sub-step of `owner` (used for POR ample-set candidates).
    fn step_entry(&mut self, owner: ActionId, body: &Step) -> R<Entry> {
        let a = &self.p.actions[owner.index()];
        self.span = a.span;
        let at = self.label();
        self.place(at);
        let mut scope = Scope::new(a.locals.len());
        scope.set_at(LocalId(0), Bind::State(Src::Cur), 0);
        self.actions.push(Frame { action: owner, args: Vec::new(), names: true });
        self.step(body, &mut scope, Yield::Emit)?;
        self.actions.pop();
        self.emit(Inst::Ret);
        self.check_size()?;
        Ok(Entry { at, result: 0 })
    }

    /// A check on the state, or on a step: `self`, and `next`, read the fields of `srcs`.
    /// A predicate's code, and the fields of the state it reads: all of them for one on a
    /// step.
    fn predicate(&mut self, f: FnId, srcs: &[Src]) -> R<(Entry, Fields)> {
        let p = self.p;
        let func = &p.fns[f.index()];
        self.span = func.span;
        let at = self.label();
        self.place(at);
        let mut scope = Scope::new(func.locals.len());
        for (i, src) in srcs.iter().enumerate() {
            scope.set(LocalId(i as u32), Bind::State(*src));
        }
        self.reads = (srcs == [Src::Cur]).then_some(Fields::NONE);
        let result = self.expr(&func.body, &mut scope)?;
        let reads = self.reads.take().unwrap_or(Fields::ALL);
        self.emit(Inst::Ret);
        self.check_size()?;
        Ok((Entry { at, result }, reads))
    }

    /// Compiles `f`, whose first locals are the states `srcs` and whose next `extra` are
    /// arguments, for the liveness check to run with any arguments (RFD0006).
    fn parametric(&mut self, f: FnId, srcs: &[Src], extra: usize) -> R<Param> {
        let p = self.p;
        let func = &p.fns[f.index()];
        self.span = func.span;
        let at = self.label();
        self.place(at);
        let mut scope = Scope::new(func.locals.len());
        for (i, src) in srcs.iter().enumerate() {
            scope.set(LocalId(i as u32), Bind::State(*src));
        }
        let params: Vec<Reg> = (0..extra)
            .map(|i| {
                let r = self.reg();
                scope.set(LocalId((srcs.len() + i) as u32), Bind::Reg(r));
                r
            })
            .collect();
        self.reads = None;
        let result = self.expr(&func.body, &mut scope)?;
        self.emit(Inst::Ret);
        self.check_size()?;
        Ok(Param { entry: Entry { at, result }, params })
    }

    /// Notes that the code reads field `i` of the state `src`, for the predicate being
    /// compiled. Every read of a state goes through here: a field loaded or built whole, or
    /// a key of a map field read from its slots.
    fn read(&mut self, src: Src, i: u32) {
        if let (Src::Cur, Some(reads)) = (src, &mut self.reads) {
            reads.0 |= Fields::of(i as usize).0;
        }
    }

    /// Compiles the subroutine functions called so far (recursive, or past `MAX_INLINED`),
    /// each into registers of its own.
    fn functions(&mut self) -> R<()> {
        let p = self.p;
        while let Some(f) = self.pending.pop() {
            let func = &p.fns[f.index()];
            let index = self.fns[&f] as usize;
            let (regs, iters, builders) = (self.code.regs, self.code.iters, self.code.builders);
            let mut scope = Scope::new(func.locals.len());
            let params: Vec<Reg> = (0..func.params)
                .map(|i| {
                    let r = self.reg();
                    scope.set(LocalId(i), Bind::Reg(r));
                    r
                })
                .collect();
            self.span = func.span;
            let at = self.code.functions[index].at;
            self.place(at);
            let result = self.expr(&func.body, &mut scope)?;
            self.emit(Inst::RetFn { src: result });
            self.check_size()?;
            let code = &mut self.code;
            code.functions[index] = FnCode {
                at,
                params,
                regs: (regs, code.regs),
                iters: (iters, code.iters),
                builders: (builders, code.builders),
            };
        }
        Ok(())
    }

    // Steps.

    /// `s`. Lets, `require`s and `else if`s nest each in the last, as deep as a spec writes
    /// them, deeper than wasm's stack holds in some engines (RFD0011), so down a chain of them
    /// in a loop, to the code the recursion would emit. A `require` is an `if` whose `else`
    /// stops, and the chain goes on in its `then`; after an `else if`, in its `else`. The
    /// labels after the `if`s are placed at the chain's end, the last `if`'s first.
    fn step(&mut self, s: &Step, scope: &mut Scope, y: Yield) -> R<()> {
        let mut labels = Vec::new();
        let mut s = s;
        loop {
            // Pre-commit `enabled()` slicing: under `Yield::Flag` (enabledness / fairness /
            // guard coverage), once we reach a step proved total (cannot stop) and error-free,
            // it is guaranteed to yield a successor without executing its post-commit body.
            if let Yield::Flag { reg, mark, done } = y
                && self.p.step_is_total(s)
                && !self.hoist.step_can_fail(s)
            {
                self.emit(Inst::Const { dst: reg, w: Word::TRUE });
                self.emit(Inst::StackReset { src: mark });
                self.emit(Inst::Jump { to: done });
                break;
            }
            match s {
                Step::Let { local, value, then } => {
                    let depth = scope.depth(value);
                    let bind = if self.state_of(value, scope).is_some()
                        || self.state_field_of(value, scope).is_some()
                    {
                        self.bind_value(value, scope)?
                    } else {
                        match self.cache_level(value, depth) {
                            Some(level) => Bind::Reg(self.cached(value, scope, level)?),
                            None => self.bind_value(value, scope)?,
                        }
                    };
                    scope.set_at(*local, bind, depth);
                    s = then;
                }
                Step::If { cond, then, otherwise } => {
                    let c = match self.cache_level(cond, scope.depth(cond)) {
                        Some(level) => self.cached(cond, scope, level)?,
                        None => self.expr(cond, scope)?,
                    };
                    let (other, end) = (self.label(), self.label());
                    self.emit(Inst::Test { cond: c, when: false, to: other });
                    if matches!(**otherwise, Step::Stop) {
                        labels.extend([end, other]);
                        s = then;
                    } else {
                        self.step(then, scope, y)?;
                        self.emit(Inst::Jump { to: end });
                        self.place(other);
                        labels.push(end);
                        s = otherwise;
                    }
                }
                _ => {
                    self.step_one(s, scope, y)?;
                    break;
                }
            }
        }
        for label in labels.into_iter().rev() {
            self.place(label);
        }
        Ok(())
    }

    /// `s`, but for a `let` or an `if`, which [`Compiler::step`] takes.
    fn step_one(&mut self, s: &Step, scope: &mut Scope, y: Yield) -> R<()> {
        match s {
            Step::Let { .. } | Step::If { .. } => unreachable!("`step` takes lets and ifs"),
            Step::Yield(e) => self.yield_state(e, scope, y),
            Step::Stop => Ok(()),
            Step::OneOf { local, domain, then } if self.splits => {
                let nested = self.has_choice(then);
                let it = self.code.iters;
                let defer_map = matches!(y, Yield::Emit)
                    && matches!(domain, Domain::Set(s) if matches!(s.kind, ExprKind::Builtin(Builtin::Maps, _)))
                    && only_stored_in_slotted_fields(then, *local, &self.code.layout);
                self.each_bind(domain, scope, Some((it, nested)), defer_map, |c, scope, bind| {
                    c.loops.push(it);
                    scope.set_at(*local, bind, c.loops.len() as u32);
                    c.step(then, scope, y)?;
                    c.loops.pop();
                    Ok(())
                })
            }
            Step::OneOf { local, domain, then } => {
                let it = self.code.iters;
                let defer_map = matches!(y, Yield::Emit)
                    && matches!(domain, Domain::Set(s) if matches!(s.kind, ExprKind::Builtin(Builtin::Maps, _)))
                    && only_stored_in_slotted_fields(then, *local, &self.code.layout);
                self.each_bind(domain, scope, None, defer_map, |c, scope, bind| {
                    c.loops.push(it);
                    scope.set_at(*local, bind, c.loops.len() as u32);
                    c.step(then, scope, y)?;
                    c.loops.pop();
                    Ok(())
                })
            }
            Step::Random { local, domain, outcome } => {
                let it = self.code.iters;
                self.each(domain, scope, |c, scope, elem| {
                    c.loops.push(it);
                    scope.set_at(*local, Bind::Reg(elem), c.loops.len() as u32);
                    // The loop body is compiled once and allocates one Emitted.site.
                    // Replay uses this site for the arm, not the enclosing action ID.
                    c.yield_state(outcome, scope, y)?;
                    c.loops.pop();
                    Ok(())
                })
            }
            Step::Any(branches) => {
                for b in branches {
                    self.step(b, scope, y)?;
                }
                Ok(())
            }
            Step::Match { scrutinee, arms } => {
                let v = self.expr(scrutinee, scope)?;
                let end = self.label();
                for (pattern, arm) in arms {
                    let next = self.label();
                    self.pattern(pattern, v, scrutinee.ty, scope, next)?;
                    self.step(arm, scope, y)?;
                    self.emit(Inst::Jump { to: end });
                    self.place(next);
                }
                let saved = std::mem::replace(&mut self.span, scrutinee.span);
                self.fail("no arm of the match matched");
                self.span = saved;
                self.place(end);
                Ok(())
            }
            Step::Bind { local, action, args, then } => {
                self.bind_action(*local, *action, args, then, scope, y)
            }
        }
    }

    /// The body of action `id`, with what can leave its loops moved out of them.
    fn body(&mut self, id: ActionId) -> Rc<Step> {
        if let Some(body) = self.bodies.0.get(&id) {
            return body.clone();
        }
        let body = Rc::new(self.hoist.step(&self.p.actions[id.index()].body));
        self.bodies.0.insert(id, body.clone());
        body
    }

    /// The loop that `e`, of depth `depth`, is computed once in each time it starts, if it is
    /// worth it: the outermost loop around the code whose iterations don't change `e`.
    fn cache_level(&self, e: &Expr, depth: u32) -> Option<usize> {
        ((depth as usize) < self.loops.len() && costly(e)).then_some(depth as usize)
    }

    /// Compiles `e` to be computed once each time the loop at `level` starts. Each evaluation
    /// gives the value `e` would have, since none of the loop's iterations change what it
    /// reads; evaluations stay where they were, so an error is still where it was.
    fn cached(&mut self, e: &Expr, scope: &mut Scope, level: usize) -> R<Reg> {
        let it = self.loops[level];
        let (dst, epoch, have) = (self.reg(), self.reg(), self.label());
        self.emit(Inst::Cached { epoch, it, to: have });
        let src = self.expr(e, scope)?;
        self.emit(Inst::Cache { dst, src, epoch, it });
        self.place(have);
        Ok(dst)
    }

    /// Whether `step` holds a choice of `init`'s that can be split: a `one_of`, here or in
    /// an action it calls.
    fn has_choice(&self, step: &Step) -> bool {
        // The steps still to look in, on a stack: lets, `require`s and `else if`s nest as deep
        // as a spec writes them.
        let mut todo = vec![step];
        while let Some(step) = todo.pop() {
            match step {
                Step::Yield(_) | Step::Stop => {}
                Step::OneOf { .. } => return true,
                Step::Random { .. } => {} // Valid only in next, which is not split.
                Step::Let { then, .. } => todo.push(then),
                Step::Any(branches) => todo.extend(branches),
                Step::If { then, otherwise, .. } => todo.extend([&**then, &**otherwise]),
                Step::Match { arms, .. } => todo.extend(arms.iter().map(|(_, arm)| arm)),
                // Actions don't recurse (spock_ir validates it), so this ends.
                Step::Bind { action, then, .. } => {
                    todo.extend([&self.p.actions[action.index()].body, &**then]);
                }
            }
        }
        false
    }

    /// `then` with `local` bound to each successor of `action(args)`.
    fn bind_action(
        &mut self,
        local: LocalId,
        action: ActionId,
        args: &[Expr],
        then: &Step,
        scope: &mut Scope,
        y: Yield,
    ) -> R<()> {
        let p = self.p;
        let a = &p.actions[action.index()];
        if self.actions.iter().any(|f| f.action == action) {
            return Err(Error::new(format!("the action {} calls itself", a.name)).at(a.span));
        }
        let mut inner = Scope::new(a.locals.len());
        let mut binds = Vec::with_capacity(args.len());
        for (i, arg) in args.iter().enumerate() {
            let bind = match self.bind_value(arg, scope)? {
                Bind::StateField(Src::Next, f) => Bind::Reg(self.load_field(Src::Next, f)),
                other => other,
            };
            inner.set_at(LocalId(i as u32), bind, scope.depth(arg));
            binds.push(bind);
        }
        let tail =
            matches!(then, Step::Yield(Expr { kind: ExprKind::Local(l), .. }) if *l == local);
        // A frame that names has the current state as `self`, so a call on `self` is one whose
        // `self` is the current state. Only a tail call can name: any other yields into
        // `then`, which is compiled outside its frame.
        let on_self = match a.locals.first().is_some_and(|l| l.name == "self") {
            true => matches!(binds.remove(0), Bind::State(Src::Cur)),
            false => true,
        };
        let names = on_self && self.actions.last().is_some_and(|f| f.names);
        let frame = Frame { action, args: binds, names };
        if tail {
            self.actions.push(frame);
            let body = self.body(action);
            self.step(&body, &mut inner, y)?;
            self.actions.pop();
            return Ok(());
        }
        let reg = self.reg();
        let (rest, over) = (self.label(), self.label());
        self.emit(Inst::Jump { to: over });
        self.place(rest);
        scope.set(local, Bind::Reg(reg));
        self.step(then, scope, y)?;
        self.emit(Inst::Ret);
        self.place(over);
        self.actions.push(frame);
        let body = self.body(action);
        self.step(&body, &mut inner, Yield::Cont { reg, at: rest })?;
        self.actions.pop();
        Ok(())
    }

    fn yield_state(&mut self, e: &Expr, scope: &mut Scope, y: Yield) -> R<()> {
        let saved = std::mem::replace(&mut self.span, e.span);
        match y {
            Yield::Emit => {
                self.emit(Inst::Fresh);
                let fields = self.next_fields(e, scope)?;
                let mut copied = Vec::new();
                for (i, write) in fields.into_iter().enumerate() {
                    let layout = &self.code.layout;
                    let (f, width) = (layout.fields[i], layout.width(i) as u32);
                    let field = i as u32;
                    match write {
                        Write::Copy => copied.extend(f.slot..f.slot + width),
                        Write::Reg(src) if f.keys.is_some() => {
                            self.emit(Inst::StoreField { field, src })
                        }
                        Write::Reg(src) => self.emit(Inst::StoreNext { var: f.slot, src }),
                        Write::MapAt { keys, vals, idx } => {
                            self.emit(Inst::StoreMapAt { field, keys, vals, idx })
                        }
                        Write::Done => {}
                    }
                }
                let mask = self.mask(copied);
                let (action, binds) = {
                    let namer = self.actions.iter().rev().find(|f| f.names);
                    let Frame { action, args, .. } = namer.expect("an action being compiled");
                    (*action, args.clone())
                };
                let args: Vec<Arg> = binds
                    .iter()
                    .map(|bind| match bind {
                        Bind::Reg(reg) => Arg::Reg(*reg),
                        Bind::State(Src::Cur) => Arg::Cur,
                        Bind::State(Src::Next) => Arg::Next,
                        Bind::StateField(src, field) => Arg::Reg(self.load_field(*src, *field)),
                        Bind::MapAt { .. } => unreachable!("action arguments are materialized"),
                    })
                    .collect();
                let site = Site { action: action.0, args };
                self.code.sites.push(site);
                let site = self.code.sites.len() as u32 - 1;
                self.emit(Inst::Emit { mask, site });
            }
            Yield::Cont { reg, at } => {
                let v = self.expr(e, scope)?;
                self.emit(Inst::Move { dst: reg, src: v });
                self.emit(Inst::Call { to: at });
            }
            Yield::Flag { reg, mark, done } => {
                // The successor must exist, so it is computed: an error in it is an error. It
                // is built as a value, since `enabled` can run while a state is being built.
                self.expr(e, scope)?;
                self.emit(Inst::Const { dst: reg, w: Word::TRUE });
                self.emit(Inst::StackReset { src: mark });
                self.emit(Inst::Jump { to: done });
            }
        }
        self.span = saved;
        Ok(())
    }

    /// How the next state gets each field of the yielded state `e`. A key of a map field
    /// with a slot per key is written into the next state at once.
    fn next_fields(&mut self, e: &Expr, scope: &mut Scope) -> R<Vec<Write>> {
        let p = self.p;
        let n = p.state_fields().len();
        if self.state_of(e, scope) == Some(Src::Cur) {
            return Ok(vec![Write::Copy; n]);
        }
        match &e.kind {
            ExprKind::Struct(_, fields) => {
                fields.iter().enumerate().map(|(i, f)| self.field_write(i, f, scope)).collect()
            }
            ExprKind::Update { base, updates } if self.state_of(base, scope) == Some(Src::Cur) => {
                let mut fields = vec![Write::Copy; n];
                for (path, value) in updates {
                    let Some((PathStep::Field(i), rest)) = path.split_first() else {
                        return Err(self.error("an update of the state that doesn't name a field"));
                    };
                    let i = *i as usize;
                    if rest.is_empty() {
                        if self.try_slot_update(i, &mut fields[i], value, scope)? {
                            continue;
                        }
                        fields[i] = self.field_write(i, value, scope)?;
                        continue;
                    }
                    let ty = p.state_fields()[i].ty;
                    if let (Some(_), Some((PathStep::Index(key), rest)), Type::Map(_, vty)) =
                        (self.code.layout.fields[i].keys, rest.split_first(), p.ty(ty))
                    {
                        self.start_field(i, &mut fields[i]);
                        let field = i as u32;
                        let key = self.expr(key, scope)?;
                        let src = if rest.is_empty() {
                            self.expr(value, scope)?
                        } else {
                            let entry = self.reg();
                            self.emit(Inst::GetSlot { dst: entry, src: Src::Next, field, key });
                            self.update_path(entry, *vty, rest, value, scope)?
                        };
                        self.emit(Inst::PutSlot { field, key, src });
                        continue;
                    }
                    let current = match fields[i] {
                        Write::Reg(r) => r,
                        Write::MapAt { keys, vals, idx } => {
                            let dst = self.reg();
                            self.emit(Inst::Op3 { op: Op3::MapAt, dst, a: keys, b: vals, c: idx });
                            dst
                        }
                        Write::Copy => self.load_field(Src::Cur, i as u32),
                        Write::Done => self.load_field(Src::Next, i as u32),
                    };
                    fields[i] = Write::Reg(self.update_path(current, ty, rest, value, scope)?);
                }
                Ok(fields)
            }
            _ => {
                let v = self.expr(e, scope)?;
                Ok((0..n)
                    .map(|i| {
                        let dst = self.reg();
                        self.emit(Inst::Field { dst, src: v, index: i as u32 });
                        Write::Reg(dst)
                    })
                    .collect())
            }
        }
    }

    /// Before a key of the map field `i` is written into the next state: the field's slots
    /// there, copied from the current state or laid out from a value assigned to it before.
    fn start_field(&mut self, i: usize, write: &mut Write) {
        let field = i as u32;
        match *write {
            Write::Copy => self.emit(Inst::CopyField { field }),
            Write::Reg(src) => self.emit(Inst::StoreField { field, src }),
            Write::MapAt { keys, vals, idx } => {
                self.emit(Inst::StoreMapAt { field, keys, vals, idx })
            }
            Write::Done => {}
        }
        *write = Write::Done;
    }

    fn field_write(&mut self, i: usize, e: &Expr, scope: &mut Scope) -> R<Write> {
        if self.state_field_of(e, scope) == Some((Src::Cur, i as u32)) {
            return Ok(Write::Copy);
        }
        if self.code.layout.fields[i].keys.is_some()
            && let ExprKind::Local(l) = e.kind
            && let Some(Bind::MapAt { keys, vals, idx }) = scope.locals[l.index()]
        {
            return Ok(Write::MapAt { keys, vals, idx });
        }
        Ok(Write::Reg(self.expr(e, scope)?))
    }

    /// Returns whether `e` is a chain of `Map::update` / non-recursive helper calls rooted
    /// at the current state's slotted map field `i` (so it can be emitted in-place with
    /// `CopyField` + `PutSlot` and zero heap map allocation).
    fn can_slot_update(&self, i: usize, e: &Expr, scope: &Scope, depth: usize) -> bool {
        if depth > 8 {
            return false;
        }
        if self.state_field_of(e, scope) == Some((Src::Cur, i as u32)) {
            return true;
        }
        match &e.kind {
            ExprKind::Update { base, updates } => {
                !updates.is_empty()
                    && updates
                        .iter()
                        .all(|(path, _)| matches!(path.first(), Some(PathStep::Index(_))))
                    && self.can_slot_update(i, base, scope, depth + 1)
            }
            ExprKind::Call(f, args) => {
                let func = &self.p.fns[f.index()];
                if func.recursive || self.inlined + depth >= MAX_INLINED {
                    return false;
                }
                let mut inner = Scope::new(func.locals.len());
                let mut has_target = false;
                for (idx, arg) in args.iter().enumerate() {
                    if let Some((src, fidx)) = self.state_field_of(arg, scope) {
                        if src == Src::Cur && fidx == i as u32 {
                            has_target = true;
                        }
                        inner.set(LocalId(idx as u32), Bind::StateField(src, fidx));
                    } else if let Some(src) = self.state_of(arg, scope) {
                        inner.set(LocalId(idx as u32), Bind::State(src));
                    }
                }
                has_target && self.can_slot_update(i, &func.body, &inner, depth + 1)
            }
            _ => false,
        }
    }

    /// Emits an in-place slotted map update for state field `i` if `e` is rooted at
    /// `StateField(Src::Cur, i)`. Returns `true` if handled in place.
    fn try_slot_update(
        &mut self,
        i: usize,
        write: &mut Write,
        e: &Expr,
        scope: &mut Scope,
    ) -> R<bool> {
        if self.code.layout.fields[i].keys.is_none() || !matches!(*write, Write::Copy) {
            return Ok(false);
        }
        if !self.can_slot_update(i, e, scope, 0) {
            return Ok(false);
        }
        self.emit_slot_update(i, write, e, scope)?;
        Ok(true)
    }

    fn emit_slot_update(
        &mut self,
        i: usize,
        write: &mut Write,
        e: &Expr,
        scope: &mut Scope,
    ) -> R<()> {
        if self.state_field_of(e, scope) == Some((Src::Cur, i as u32)) {
            return Ok(());
        }
        match &e.kind {
            ExprKind::Update { base, updates } => {
                self.emit_slot_update(i, write, base, scope)?;
                let ty = self.p.state_fields()[i].ty;
                let Type::Map(_, vty) = *self.p.ty(ty) else {
                    unreachable!("slotted field is a map");
                };
                let field = i as u32;
                for (path, value) in updates {
                    let Some((PathStep::Index(key), rest)) = path.split_first() else {
                        unreachable!("checked by can_slot_update");
                    };
                    self.start_field(i, write);
                    let key = self.expr(key, scope)?;
                    let src = if rest.is_empty() {
                        self.expr(value, scope)?
                    } else {
                        let entry = self.reg();
                        self.emit(Inst::GetSlot { dst: entry, src: Src::Next, field, key });
                        self.update_path(entry, vty, rest, value, scope)?
                    };
                    self.emit(Inst::PutSlot { field, key, src });
                }
                Ok(())
            }
            ExprKind::Call(f, args) => {
                let func = &self.p.fns[f.index()];
                let mut inner = Scope::new(func.locals.len());
                for (idx, arg) in args.iter().enumerate() {
                    let bind = self.bind_value(arg, scope)?;
                    inner.set(LocalId(idx as u32), bind);
                }
                self.inlined += 1;
                let res = self.emit_slot_update(i, write, &func.body, &mut inner);
                self.inlined -= 1;
                res
            }
            _ => unreachable!("checked by can_slot_update"),
        }
    }

    /// Field `i` of an unbuilt state, as a value: a map with a slot per key is built.
    fn load_field(&mut self, src: Src, i: u32) -> Reg {
        self.read(src, i);
        let dst = self.reg();
        let f = self.code.layout.fields[i as usize];
        self.emit(match (f.keys, src) {
            (Some(_), _) => Inst::LoadField { dst, src, field: i },
            (None, Src::Cur) => Inst::LoadCur { dst, var: f.slot },
            (None, Src::Next) => Inst::LoadNext { dst, var: f.slot },
        });
        dst
    }

    /// The unbuilt state and field index that `e` aliases, if any.
    fn state_field_of(&self, e: &Expr, scope: &Scope) -> Option<(Src, u32)> {
        match &e.kind {
            ExprKind::Field(base, i) => Some((self.state_of(base, scope)?, *i)),
            ExprKind::Local(l) => match scope.locals[l.index()] {
                Some(Bind::StateField(src, i)) => Some((src, i)),
                _ => None,
            },
            _ => None,
        }
    }

    /// The unbuilt state and the field that `e` reads, if it is a map with a slot per key.
    fn map_field_of(&self, e: &Expr, scope: &Scope) -> Option<(Src, u32)> {
        let (src, i) = self.state_field_of(e, scope)?;
        self.code.layout.fields[i as usize].keys.map(|_| (src, i))
    }

    // Expressions.

    /// What a `let` or an argument binds: a state or a state field stays unbuilt if it is one.
    fn bind_value(&mut self, e: &Expr, scope: &mut Scope) -> R<Bind> {
        if let Some(src) = self.state_of(e, scope) {
            return Ok(Bind::State(src));
        }
        if let Some((src, i)) = self.state_field_of(e, scope) {
            return Ok(Bind::StateField(src, i));
        }
        Ok(Bind::Reg(self.expr(e, scope)?))
    }

    /// The state `e` reads its fields from, if it is a local bound to an unbuilt state.
    fn state_of(&self, e: &Expr, scope: &Scope) -> Option<Src> {
        match e.kind {
            ExprKind::Local(l) => match scope.locals[l.index()] {
                Some(Bind::State(src)) => Some(src),
                _ => None,
            },
            _ => None,
        }
    }

    /// Builds an unbuilt state, because the code uses it as a value.
    fn build_state(&mut self, src: Src) -> Reg {
        let n = self.p.state_fields().len();
        let b = self.builder();
        self.emit(Inst::BuildStart { b });
        for i in 0..n as u32 {
            let r = self.load_field(src, i);
            self.emit(Inst::BuildPush { b, src: r });
        }
        let dst = self.reg();
        self.emit(Inst::BuildFinish { b, dst, kind: Build::Tuple });
        dst
    }

    fn builder(&mut self) -> u32 {
        self.code.builders += 1;
        self.code.limited.push(None);
        self.code.builders - 1
    }

    /// A builder for what a comprehension over `domains` collects, a `kind`: limited to as
    /// many elements as the runtime builds unless one collection bounds its loops.
    fn collector<'d>(&mut self, kind: Build, domains: impl Iterator<Item = &'d Domain>) -> u32 {
        let b = self.builder();
        if unbounded(domains) {
            self.code.limited[b as usize] = Some(kind);
        }
        b
    }

    fn expr(&mut self, e: &Expr, scope: &mut Scope) -> R<Reg> {
        let saved = std::mem::replace(&mut self.span, e.span);
        let r = self.expr_kind(e, scope);
        self.span = saved;
        r
    }

    /// `e`, a `let` or an `if`. A block's lets nest each in the last, as an `if`'s `else if`s
    /// do, as deep as a spec writes them, deeper than wasm's stack holds in some engines
    /// (RFD0011), so down a chain of them in a loop, to the code the recursion would emit:
    /// each `if` moves its value into its register at the chain's end, the last `if` first.
    fn chain(&mut self, e: &Expr, scope: &mut Scope) -> R<Reg> {
        // Each `if` passed: its register, the label after it, and its span.
        let mut ifs = Vec::new();
        let mut e = e;
        while matches!(e.kind, ExprKind::Let { .. } | ExprKind::If { .. }) {
            // As `expr` sets it for each expression it compiles. Neither is a literal.
            self.span = e.span;
            match &e.kind {
                ExprKind::Let { local, value, body } => {
                    let bind = self.bind_value(value, scope)?;
                    scope.set(*local, bind);
                    e = body;
                }
                ExprKind::If { cond, then, otherwise } => {
                    let c = self.expr(cond, scope)?;
                    let dst = self.reg();
                    let (other, end) = (self.label(), self.label());
                    self.emit(Inst::Test { cond: c, when: false, to: other });
                    let t = self.expr(then, scope)?;
                    self.emit(Inst::Move { dst, src: t });
                    self.emit(Inst::Jump { to: end });
                    self.place(other);
                    ifs.push((dst, end, e.span));
                    e = otherwise;
                }
                _ => unreachable!("only a `let` or an `if` is in the chain"),
            }
        }
        let mut value = self.expr(e, scope)?;
        for (dst, end, span) in ifs.into_iter().rev() {
            self.span = span;
            self.emit(Inst::Move { dst, src: value });
            self.place(end);
            value = dst;
        }
        Ok(value)
    }

    fn expr_kind(&mut self, e: &Expr, scope: &mut Scope) -> R<Reg> {
        let p = self.p;
        if self.is_literal(e) {
            let w = self.literal(e);
            return Ok(self.konst(w));
        }
        Ok(match &e.kind {
            ExprKind::Bool(b) => self.konst(Word::bool(*b)),
            ExprKind::Int(n) => {
                let w = self.heap.int(*n);
                self.konst(w)
            }
            ExprKind::BitVec(v) => {
                let w = self.heap.bitvec(*v);
                self.konst(w)
            }
            ExprKind::Float(v) => {
                let w = self.heap.float(*v);
                self.konst(w)
            }
            ExprKind::Rational(r) => {
                let w = self.heap.rational(*r);
                self.konst(w)
            }
            ExprKind::Char(c) => self.konst(Word::char(*c)),
            ExprKind::Str(s) => {
                let w = self.heap.string(s);
                self.konst(w)
            }
            ExprKind::Atom(ty, i) => self.konst(Word::atom(ty.0, *i)),
            ExprKind::Const(id) => self.konst(self.consts[id.index()]),
            ExprKind::Local(l) => match self.bound(scope, *l)? {
                Bind::Reg(r) => r,
                Bind::State(src) => self.build_state(src),
                Bind::StateField(src, i) => self.load_field(src, i),
                Bind::MapAt { keys, vals, idx } => {
                    let dst = self.reg();
                    self.emit(Inst::Op3 { op: Op3::MapAt, dst, a: keys, b: vals, c: idx });
                    dst
                }
            },
            ExprKind::Field(base, i) => match self.state_of(base, scope) {
                Some(src) => self.load_field(src, *i),
                None => {
                    let src = self.expr(base, scope)?;
                    let dst = self.reg();
                    self.emit(Inst::Field { dst, src, index: *i });
                    dst
                }
            },
            ExprKind::Component(base, i) => {
                let src = self.expr(base, scope)?;
                let dst = self.reg();
                self.emit(Inst::Field { dst, src, index: *i });
                dst
            }
            ExprKind::Index(base, key)
                if let Some((src, field)) = self.map_field_of(base, scope) =>
            {
                let key = self.expr(key, scope)?;
                let dst = self.reg();
                self.read(src, field);
                self.emit(Inst::GetSlot { dst, src, field, key });
                dst
            }
            ExprKind::Index(base, key) => {
                let op = match p.ty(base.ty) {
                    Type::Map(..) => Op2::Get,
                    Type::Seq(_) => Op2::Index,
                    _ => return Err(self.error("indexing a value that isn't a map or a sequence")),
                };
                let (b, k) = (self.expr(base, scope)?, self.expr(key, scope)?);
                self.op2(op, b, k)
            }
            ExprKind::Unary(op, a) => {
                let a = self.expr(a, scope)?;
                self.op1(
                    match op {
                        UnOp::Not => Op1::Not,
                        UnOp::Neg => Op1::Neg,
                    },
                    a,
                )
            }
            ExprKind::Binary(op, a, b) => self.binary(*op, a, b, scope)?,
            ExprKind::Builtin(b, args) => {
                if let Builtin::BitVec(op) = b {
                    op.check_types(p, args, e.ty).map_err(|why| self.error(why))?;
                }
                self.builtin(*b, args, e.ty, scope)?
            }
            ExprKind::Call(f, args) => self.call(*f, args, scope)?,
            ExprKind::If { .. } | ExprKind::Let { .. } => self.chain(e, scope)?,
            ExprKind::Match { scrutinee, arms } => {
                if let Some(dst) = self.try_deforest_match(scrutinee, arms, scope)? {
                    dst
                } else {
                    let v = self.expr(scrutinee, scope)?;
                    let dst = self.reg();
                    let end = self.label();
                    for (pattern, arm) in arms {
                        let next = self.label();
                        self.pattern(pattern, v, scrutinee.ty, scope, next)?;
                        let r = self.expr(arm, scope)?;
                        self.emit(Inst::Move { dst, src: r });
                        self.emit(Inst::Jump { to: end });
                        self.place(next);
                    }
                    self.fail("no arm of the match matched");
                    self.place(end);
                    dst
                }
            }
            ExprKind::Struct(_, fields) | ExprKind::Tuple(fields) => {
                self.build(Build::Tuple, None, fields, scope)?
            }
            ExprKind::Ctor(ty, i, fields) if fields.is_empty() => self.konst(Word::ctor(ty.0, *i)),
            ExprKind::Ctor(ty, i, fields) => {
                self.build(Build::Data, Some(Word::ctor(ty.0, *i)), fields, scope)?
            }
            ExprKind::Set(items) => self.build(Build::Set, None, items, scope)?,
            ExprKind::Seq(items) => self.build(Build::Seq, None, items, scope)?,
            ExprKind::Map(pairs) => {
                let b = self.builder();
                self.emit(Inst::BuildStart { b });
                for (k, v) in pairs {
                    let k = self.expr(k, scope)?;
                    self.emit(Inst::BuildPush { b, src: k });
                    let v = self.expr(v, scope)?;
                    self.emit(Inst::BuildPush { b, src: v });
                }
                let dst = self.reg();
                self.emit(Inst::BuildFinish { b, dst, kind: Build::Map });
                dst
            }
            ExprKind::Update { base, updates } => {
                let mut v = self.expr(base, scope)?;
                for (path, value) in updates {
                    v = self.update_path(v, base.ty, path, value, scope)?;
                }
                v
            }
            ExprKind::Quant { exists, binders, body } => {
                let dst = self.fresh(Word::bool(!exists));
                let out = self.label();
                let exists = *exists;
                self.nest(binders, scope, &mut |c, scope| {
                    let b = c.expr(body, scope)?;
                    let skip = c.label();
                    // `all` goes on while its body holds, `any` while it doesn't.
                    c.emit(Inst::Test { cond: b, when: !exists, to: skip });
                    c.emit(Inst::Const { dst, w: Word::bool(exists) });
                    c.emit(Inst::Jump { to: out });
                    c.place(skip);
                    Ok(())
                })?;
                self.place(out);
                dst
            }
            ExprKind::Choose { local, domain, body } => {
                let dst = self.reg();
                let found = self.label();
                self.each(domain, scope, |c, scope, elem| {
                    scope.set(*local, Bind::Reg(elem));
                    let b = c.expr(body, scope)?;
                    let skip = c.label();
                    c.emit(Inst::Test { cond: b, when: false, to: skip });
                    c.emit(Inst::Move { dst, src: elem });
                    c.emit(Inst::Jump { to: found });
                    c.place(skip);
                    Ok(())
                })?;
                self.fail("choose found no element for which its condition holds");
                self.place(found);
                dst
            }
            ExprKind::SetOf { binders, filter, value } => {
                if let Some((r1, r2)) = match_rel_join_setof(binders, filter.as_deref(), value) {
                    let r1_reg = self.expr(r1, scope)?;
                    let dst = self.reg();
                    let empty_lbl = self.label();
                    let done_lbl = self.label();
                    let len = self.op1(Op1::Len, r1_reg);
                    let zero = self.reg();
                    self.emit(Inst::Const { dst: zero, w: Word::int(0) });
                    let is_empty = self.op2(Op2::Eq, len, zero);
                    self.emit(Inst::Test { cond: is_empty, when: true, to: empty_lbl });
                    let r2_reg = self.expr(r2, scope)?;
                    let joined = self.op2(Op2::RelJoin, r1_reg, r2_reg);
                    self.emit(Inst::Move { dst, src: joined });
                    self.emit(Inst::Jump { to: done_lbl });
                    self.place(empty_lbl);
                    self.emit(Inst::Move { dst, src: r1_reg });
                    self.place(done_lbl);
                    return Ok(dst);
                }
                let b = self.collector(Build::Set, binders.iter().map(|(_, domain)| domain));
                self.emit(Inst::BuildStart { b });
                self.nest(binders, scope, &mut |c, scope| {
                    let skip = c.label();
                    if let Some(filter) = filter {
                        let t = c.expr(filter, scope)?;
                        c.emit(Inst::Test { cond: t, when: false, to: skip });
                    }
                    let v = c.expr(value, scope)?;
                    c.emit(Inst::BuildPush { b, src: v });
                    c.place(skip);
                    Ok(())
                })?;
                let dst = self.reg();
                self.emit(Inst::BuildFinish { b, dst, kind: Build::Set });
                dst
            }
            ExprKind::MapOf { local, domain, value } => {
                let b = self.collector(Build::SortedMap, std::iter::once(&**domain));
                self.emit(Inst::BuildStart { b });
                self.each(domain, scope, |c, scope, elem| {
                    scope.set(*local, Bind::Reg(elem));
                    let v = c.expr(value, scope)?;
                    c.emit(Inst::BuildPush { b, src: elem });
                    c.emit(Inst::BuildPush { b, src: v });
                    Ok(())
                })?;
                let dst = self.reg();
                // A domain is a set, iterated in order, so the keys come sorted and distinct.
                self.emit(Inst::BuildFinish { b, dst, kind: Build::SortedMap });
                dst
            }
            ExprKind::Enabled(action, args) => self.enabled(*action, args, scope)?,
        })
    }

    /// Whether `e`'s value needs no state, no local and nothing that can fail: integer
    /// arithmetic that doesn't overflow or divide by zero, and sets, sequences, tuples, structs
    /// and constructors of literals and constants, and ranges between known integers of at most
    /// `FOLD_MAX` of them. Such a value is built once, when compiling.
    fn is_literal(&self, e: &Expr) -> bool {
        let leaf = |e: &Expr| match &e.kind {
            ExprKind::Bool(_)
            | ExprKind::Int(_)
            | ExprKind::BitVec(_)
            | ExprKind::Float(_)
            | ExprKind::Rational(_)
            | ExprKind::Char(_)
            | ExprKind::Str(_)
            | ExprKind::Atom(..) => true,
            ExprKind::Const(id) => id.index() < self.consts.len(),
            ExprKind::Ctor(_, _, fields) => fields.is_empty(),
            _ => false,
        };
        let all = |items: &[Expr]| items.iter().all(|item| leaf(item) || self.is_literal(item));
        match &e.kind {
            ExprKind::Unary(UnOp::Neg, _) | ExprKind::Binary(..) => self.known_int(e).is_some(),
            ExprKind::Set(items)
            | ExprKind::Seq(items)
            | ExprKind::Tuple(items)
            | ExprKind::Struct(_, items) => all(items),
            ExprKind::Ctor(_, _, fields) => !fields.is_empty() && all(fields),
            ExprKind::Builtin(Builtin::RangeSet, args) => {
                match (self.known_int(&args[0]), self.known_int(&args[1])) {
                    (Some(lo), Some(hi)) => hi < lo || (hi as i128 - lo as i128) < FOLD_MAX as i128,
                    _ => false,
                }
            }
            ExprKind::Builtin(Builtin::RangeSetExcl, args) => {
                match (self.known_int(&args[0]), self.known_int(&args[1])) {
                    (Some(lo), Some(hi)) => hi <= lo || hi.abs_diff(lo) <= FOLD_MAX as u64,
                    _ => false,
                }
            }
            _ => false,
        }
    }

    /// The integer `e` is, if it is a literal, a constant, or arithmetic on them that doesn't
    /// fail: what `Heap::arith` would give.
    fn known_int(&self, e: &Expr) -> Option<i64> {
        // `a + b + c` nests down its left side as deep as it is long, so down that side in a
        // loop (RFD0011). Each right operand on the way, so that a chain of unknowns, as
        // `self.x + self.y + ..`, gives up at its top.
        let mut rights = Vec::new();
        let mut left = e;
        while let ExprKind::Binary(op, a, b) = &left.kind {
            if !matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem) {
                return None;
            }
            rights.push((*op, self.known_int(b)?));
            left = a;
        }
        let mut x = match &left.kind {
            ExprKind::Int(n) => *n,
            ExprKind::Const(id) => self.consts.get(id.index())?.as_small()?,
            ExprKind::Unary(UnOp::Neg, a) => self.known_int(a)?.checked_neg()?,
            _ => return None,
        };
        for (op, y) in rights.into_iter().rev() {
            x = match op {
                BinOp::Add => x.checked_add(y),
                BinOp::Sub => x.checked_sub(y),
                BinOp::Mul => x.checked_mul(y),
                BinOp::Div => x.checked_div(y),
                BinOp::Rem => x.checked_rem(y),
                _ => unreachable!("arithmetic"),
            }?;
        }
        Some(x)
    }

    /// The value of `e`, a leaf or one for which `is_literal` holds.
    fn literal(&mut self, e: &Expr) -> Word {
        let all = |c: &mut Self, items: &[Expr]| -> Vec<Word> {
            items.iter().map(|item| c.literal(item)).collect()
        };
        match &e.kind {
            ExprKind::Bool(b) => Word::bool(*b),
            ExprKind::BitVec(v) => self.heap.bitvec(*v),
            ExprKind::Float(v) => self.heap.float(*v),
            ExprKind::Rational(r) => self.heap.rational(*r),
            ExprKind::Char(c) => Word::char(*c),
            ExprKind::Str(s) => self.heap.string(s),
            ExprKind::Atom(ty, i) => Word::atom(ty.0, *i),
            ExprKind::Const(id) => self.consts[id.index()],
            ExprKind::Int(_) | ExprKind::Unary(..) | ExprKind::Binary(..) => {
                let n = self.known_int(e).expect("a known integer");
                self.heap.int(n)
            }
            ExprKind::Ctor(ty, i, fields) if fields.is_empty() => Word::ctor(ty.0, *i),
            ExprKind::Ctor(ty, i, fields) => {
                let fields = all(self, fields);
                self.heap.data(Word::ctor(ty.0, *i), &fields)
            }
            ExprKind::Struct(_, fields) | ExprKind::Tuple(fields) => {
                let fields = all(self, fields);
                self.heap.tuple(&fields)
            }
            ExprKind::Set(items) => {
                let mut items = all(self, items);
                self.heap.set(&mut items)
            }
            ExprKind::Seq(items) => {
                let items = all(self, items);
                self.heap.seq(&items)
            }
            ExprKind::Builtin(Builtin::RangeSet, args) => {
                let (lo, hi) = (self.literal(&args[0]), self.literal(&args[1]));
                self.heap.range(lo, hi).expect("a range of at most FOLD_MAX integers")
            }
            ExprKind::Builtin(Builtin::RangeSetExcl, args) => {
                let (lo, hi) = (self.literal(&args[0]), self.literal(&args[1]));
                self.heap.range_excl(lo, hi).expect("a range of at most FOLD_MAX integers")
            }
            kind => unreachable!("not a literal: {kind:?}"),
        }
    }

    fn build(
        &mut self,
        kind: Build,
        first: Option<Word>,
        items: &[Expr],
        scope: &mut Scope,
    ) -> R<Reg> {
        let b = self.builder();
        self.emit(Inst::BuildStart { b });
        if let Some(w) = first {
            let r = self.konst(w);
            self.emit(Inst::BuildPush { b, src: r });
        }
        for item in items {
            let r = self.expr(item, scope)?;
            self.emit(Inst::BuildPush { b, src: r });
        }
        let dst = self.reg();
        self.emit(Inst::BuildFinish { b, dst, kind });
        Ok(dst)
    }

    fn binary(&mut self, op: BinOp, a: &Expr, b: &Expr, scope: &mut Scope) -> R<Reg> {
        let Some(then) = after_left(op, a, b) else {
            if op == BinOp::In {
                return self.membership(a, b, scope);
            }
            // `{x} | s`, without building `{x}`: `x` first, so operands are evaluated in order.
            let x = only_element(a).expect("`{x} | s`");
            let (x, s) = (self.expr(x, scope)?, self.expr(b, scope)?);
            return Ok(self.op2(Op2::With, s, x));
        };
        // A chain such as `a || b || c` or `a + b + c` nests down its left side as deep as it
        // is long, deeper than wasm's stack holds in some engines (RFD0011). So down that side
        // in a loop, while each level compiles its left operand first, and then each level's
        // own code, the deepest's first: the code the recursion would emit, at each level's
        // span.
        let mut levels = vec![(self.span, then)];
        let mut left = a;
        while let ExprKind::Binary(op, a, b) = &left.kind
            && !self.is_literal(left)
            && let Some(then) = after_left(*op, a, b)
        {
            levels.push((left.span, then));
            left = a;
        }
        let span = self.span;
        let mut x = self.expr(left, scope)?;
        for (at, then) in levels.into_iter().rev() {
            self.span = at;
            x = match then {
                AfterLeft::Short { when, value, right } => {
                    // `x` decides it when `x == when`, and then the result is `value`.
                    let dst = self.fresh(Word::bool(value));
                    let end = self.label();
                    self.emit(Inst::Test { cond: x, when, to: end });
                    let y = self.expr(right, scope)?;
                    self.emit(Inst::Move { dst, src: y });
                    self.place(end);
                    dst
                }
                AfterLeft::Op2 { op, right } => {
                    let y = self.expr(right, scope)?;
                    self.op2(op, x, y)
                }
            };
        }
        self.span = span;
        Ok(x)
    }

    /// `x in s`, without building `s` when it is a range or the subsets of a set.
    fn membership(&mut self, x: &Expr, s: &Expr, scope: &mut Scope) -> R<Reg> {
        match &s.kind {
            ExprKind::Builtin(Builtin::RangeSet, args) => {
                let x = self.expr(x, scope)?;
                let (lo, hi) = (self.expr(&args[0], scope)?, self.expr(&args[1], scope)?);
                let dst = self.op2(Op2::Le, lo, x);
                let end = self.label();
                self.emit(Inst::Test { cond: dst, when: false, to: end });
                self.emit(Inst::Op2 { op: Op2::Le, dst, a: x, b: hi });
                self.place(end);
                Ok(dst)
            }
            ExprKind::Builtin(Builtin::RangeSetExcl, args) => {
                let x = self.expr(x, scope)?;
                let (lo, hi) = (self.expr(&args[0], scope)?, self.expr(&args[1], scope)?);
                let dst = self.op2(Op2::Le, lo, x);
                let end = self.label();
                self.emit(Inst::Test { cond: dst, when: false, to: end });
                self.emit(Inst::Op2 { op: Op2::Lt, dst, a: x, b: hi });
                self.place(end);
                Ok(dst)
            }
            ExprKind::Builtin(Builtin::Subsets, args) => {
                let (x, t) = (self.expr(x, scope)?, self.expr(&args[0], scope)?);
                Ok(self.op2(Op2::Subset, x, t))
            }
            ExprKind::Builtin(Builtin::Maps, args) => {
                let x = self.expr(x, scope)?;
                let (keys, vals) = (self.expr(&args[0], scope)?, self.expr(&args[1], scope)?);
                let dst = self.reg();
                self.emit(Inst::Op3 { op: Op3::InMaps, dst, a: x, b: keys, c: vals });
                Ok(dst)
            }
            _ => {
                let (x, s) = (self.expr(x, scope)?, self.expr(s, scope)?);
                Ok(self.op2(Op2::In, x, s))
            }
        }
    }

    fn builtin(&mut self, b: Builtin, args: &[Expr], ret_ty: Ty, scope: &mut Scope) -> R<Reg> {
        if let (Builtin::HasKey, [map, key]) = (b, args)
            && let Some((src, field)) = self.map_field_of(map, scope)
        {
            let key = self.expr(key, scope)?;
            let dst = self.reg();
            self.read(src, field);
            self.emit(Inst::HasSlot { dst, src, field, key });
            return Ok(dst);
        }
        // How many elements a range has is its bounds' to say: the set isn't built to be
        // counted, though one too large to build is the same error, where the range is. A
        // loop that counts a range each time round kept every one it built (128 MB each at
        // 2^24 elements) until the check ended.
        if let (Builtin::Len, [set]) = (b, args) {
            match &set.kind {
                ExprKind::Builtin(range @ (Builtin::RangeSet | Builtin::RangeSetExcl), bounds) => {
                    let (lo, hi) = (self.expr(&bounds[0], scope)?, self.expr(&bounds[1], scope)?);
                    let op =
                        if *range == Builtin::RangeSet { Op2::RangeLen } else { Op2::RangeLenExcl };
                    let outer = std::mem::replace(&mut self.span, set.span);
                    let dst = self.op2(op, lo, hi);
                    self.span = outer;
                    return Ok(dst);
                }
                ExprKind::Builtin(Builtin::Maps, map_args) => {
                    let (keys, vals) =
                        (self.expr(&map_args[0], scope)?, self.expr(&map_args[1], scope)?);
                    let outer = std::mem::replace(&mut self.span, set.span);
                    let dst = self.op2(Op2::MapsLen, keys, vals);
                    self.span = outer;
                    return Ok(dst);
                }
                ExprKind::Builtin(Builtin::Subsets, sub_args) => {
                    let src = self.expr(&sub_args[0], scope)?;
                    let outer = std::mem::replace(&mut self.span, set.span);
                    let dst = self.op1(Op1::SubsetsLen, src);
                    self.span = outer;
                    return Ok(dst);
                }
                _ => {}
            }
        }
        let regs: Vec<Reg> = args.iter().map(|a| self.expr(a, scope)).collect::<R<_>>()?;
        let arg = |i: usize| regs[i];
        Ok(match b {
            Builtin::Len => self.op1(Op1::Len, arg(0)),
            Builtin::Keys => self.op1(Op1::Keys, arg(0)),
            Builtin::HasKey => self.op2(Op2::HasKey, arg(0), arg(1)),
            Builtin::Remove => self.op2(Op2::Remove, arg(0), arg(1)),
            Builtin::RangeSet => self.op2(Op2::Range, arg(0), arg(1)),
            Builtin::RangeSetExcl => self.op2(Op2::RangeExcl, arg(0), arg(1)),
            Builtin::UnionAll => self.op1(Op1::UnionAll, arg(0)),
            Builtin::Subsets => self.op1(Op1::Subsets, arg(0)),
            Builtin::Maps => self.op2(Op2::Maps, arg(0), arg(1)),
            Builtin::Push => self.op2(Op2::Push, arg(0), arg(1)),
            Builtin::Head => self.op1(Op1::Head, arg(0)),
            Builtin::Tail => self.op1(Op1::Tail, arg(0)),
            Builtin::Slice => {
                let dst = self.reg();
                self.emit(Inst::Op3 { op: Op3::Slice, dst, a: arg(0), b: arg(1), c: arg(2) });
                dst
            }
            Builtin::Elements => self.op1(Op1::Elements, arg(0)),
            Builtin::Min => self.op1(Op1::Min, arg(0)),
            Builtin::Max => self.op1(Op1::Max, arg(0)),
            Builtin::ToNat => self.op1(Op1::ToNat, arg(0)),
            Builtin::BitVec(op) => {
                let dst = self.reg();
                self.emit(Inst::BitVec { op, dst, a: arg(0), b: regs.get(1).copied() });
                dst
            }
            Builtin::Float(op) => {
                let dst = self.reg();
                self.emit(Inst::Float { op, dst, a: arg(0), b: regs.get(1).copied() });
                dst
            }
            Builtin::Rational(op) => {
                let dst = self.reg();
                self.emit(Inst::Rational { op, dst, a: arg(0), b: regs.get(1).copied() });
                dst
            }
            Builtin::Text(op) => {
                let dst = self.reg();
                let option_ty = match self.p.ty(ret_ty) {
                    Type::Def(id) => Some(id.0),
                    _ => None,
                };
                self.emit(Inst::Text {
                    op,
                    dst,
                    a: arg(0),
                    b: regs.get(1).copied(),
                    c: regs.get(2).copied(),
                    option_ty,
                });
                dst
            }
        })
    }

    /// Constructor-destructor fusion (deforestation) for `Option` / `Result` / `?` and
    /// simple enum matches: when `scrutinee` directly yields `Ctor(...)` (possibly through
    /// `let`, an inlined non-recursive helper call, or a 2-arm `if/else` like `if ok { Ok(v) }
    /// else { Err(e) }`), dispatch directly to the matching arm without heap-allocating the
    /// intermediate `Data` constructor.
    fn try_deforest_match(
        &mut self,
        scrutinee: &Expr,
        arms: &[(Pattern, Expr)],
        scope: &mut Scope,
    ) -> R<Option<Reg>> {
        let simple_arms = arms.iter().all(|(p, _)| match p {
            Pattern::Wild => true,
            Pattern::Ctor(_, _, sub) => {
                sub.iter().all(|s| matches!(s, Pattern::Bind(_) | Pattern::Wild))
            }
            _ => false,
        });
        if !simple_arms || !self.can_deforest_ctor(scrutinee, arms.len() <= 2, 0) {
            return Ok(None);
        }
        let dst = self.reg();
        self.emit_deforest_match(scrutinee, None, arms, scope, dst)?;
        Ok(Some(dst))
    }

    fn can_deforest_ctor(&self, e: &Expr, allow_if: bool, depth: usize) -> bool {
        if depth > 6 {
            return false;
        }
        match &e.kind {
            ExprKind::Ctor(..) => true,
            ExprKind::Let { body, .. } => self.can_deforest_ctor(body, allow_if, depth + 1),
            ExprKind::If { then, otherwise, .. } if allow_if => {
                // Only branch-split once so nested `if`s cannot duplicate arm code exponentially.
                self.can_deforest_ctor(then, false, depth + 1)
                    && self.can_deforest_ctor(otherwise, false, depth + 1)
            }
            ExprKind::Call(f, _) => {
                let func = &self.p.fns[f.index()];
                !func.recursive
                    && self.inlined + depth < MAX_INLINED
                    && self.can_deforest_ctor(&func.body, allow_if, depth + 1)
            }
            _ => false,
        }
    }

    fn emit_deforest_match(
        &mut self,
        scrutinee: &Expr,
        mut scr_scope: Option<&mut Scope>,
        arms: &[(Pattern, Expr)],
        arm_scope: &mut Scope,
        dst: Reg,
    ) -> R<()> {
        match &scrutinee.kind {
            ExprKind::Ctor(tid, var, fields) => {
                // Evaluate every payload field strictly left-to-right (preserving any eval error).
                let mut binds = Vec::with_capacity(fields.len());
                for f in fields {
                    let s = match scr_scope.as_deref_mut() {
                        Some(s) => s,
                        None => arm_scope,
                    };
                    binds.push(self.bind_value(f, s)?);
                }
                for (pat, arm) in arms {
                    match pat {
                        Pattern::Wild => {
                            let r = self.expr(arm, arm_scope)?;
                            self.emit(Inst::Move { dst, src: r });
                            return Ok(());
                        }
                        Pattern::Ctor(pt, pv, sub) if pt == tid && pv == var => {
                            let mut branch_scope = arm_scope.clone();
                            for (sp, bind) in sub.iter().zip(binds) {
                                if let Pattern::Bind(l) = sp {
                                    branch_scope.set(*l, bind);
                                }
                            }
                            let r = self.expr(arm, &mut branch_scope)?;
                            self.emit(Inst::Move { dst, src: r });
                            return Ok(());
                        }
                        _ => {}
                    }
                }
                self.fail("no arm of the match matched");
                Ok(())
            }
            ExprKind::Let { local, value, body } => {
                if let Some(s) = scr_scope {
                    let mut next_scr = s.clone();
                    let bind = self.bind_value(value, &mut next_scr)?;
                    next_scr.set(*local, bind);
                    self.emit_deforest_match(body, Some(&mut next_scr), arms, arm_scope, dst)
                } else {
                    let mut next_arm = arm_scope.clone();
                    let bind = self.bind_value(value, &mut next_arm)?;
                    next_arm.set(*local, bind);
                    self.emit_deforest_match(body, None, arms, &mut next_arm, dst)
                }
            }
            ExprKind::If { cond, then, otherwise } => {
                let c = {
                    let s = match scr_scope.as_deref_mut() {
                        Some(s) => s,
                        None => arm_scope,
                    };
                    self.expr(cond, s)?
                };
                let (other, end) = (self.label(), self.label());
                self.emit(Inst::Test { cond: c, when: false, to: other });
                let mut then_arm = arm_scope.clone();
                let mut then_scr = scr_scope.as_deref().cloned();
                self.emit_deforest_match(then, then_scr.as_mut(), arms, &mut then_arm, dst)?;
                self.emit(Inst::Jump { to: end });
                self.place(other);
                let mut else_arm = arm_scope.clone();
                let mut else_scr = scr_scope.as_deref().cloned();
                self.emit_deforest_match(otherwise, else_scr.as_mut(), arms, &mut else_arm, dst)?;
                self.place(end);
                Ok(())
            }
            ExprKind::Call(f, args) => {
                let func = &self.p.fns[f.index()];
                let mut inner = Scope::new(func.locals.len());
                for (idx, arg) in args.iter().enumerate() {
                    let s = match scr_scope.as_deref_mut() {
                        Some(s) => s,
                        None => arm_scope,
                    };
                    let bind = self.bind_value(arg, s)?;
                    inner.set(LocalId(idx as u32), bind);
                }
                self.inlined += 1;
                let res =
                    self.emit_deforest_match(&func.body, Some(&mut inner), arms, arm_scope, dst);
                self.inlined -= 1;
                res
            }
            _ => unreachable!("checked by can_deforest_ctor"),
        }
    }

    fn call(&mut self, f: FnId, args: &[Expr], scope: &mut Scope) -> R<Reg> {
        let p = self.p;
        let func = &p.fns[f.index()];
        if func.name.starts_with("__rel_closure_") && args.len() == 1 {
            let rel = self.expr(&args[0], scope)?;
            return Ok(self.op1(Op1::RelClosure, rel));
        }
        if func.name.starts_with("__rel_reach_") && args.len() == 2 {
            let rel = self.expr(&args[0], scope)?;
            let roots = self.expr(&args[1], scope)?;
            return Ok(self.op2(Op2::RelReachable, rel, roots));
        }
        if func.recursive || self.inlined >= MAX_INLINED {
            let regs: Vec<Reg> = args.iter().map(|a| self.expr(a, scope)).collect::<R<_>>()?;
            let func = self.function_index(f);
            let start = self.code.args.len() as u32;
            self.code.args.extend(regs);
            let dst = self.reg();
            self.emit(Inst::CallFn { func, args: start, dst });
            return Ok(dst);
        }
        let mut inner = Scope::new(func.locals.len());
        for (i, arg) in args.iter().enumerate() {
            let bind = self.bind_value(arg, scope)?;
            inner.set(LocalId(i as u32), bind);
        }
        self.inlined += 1;
        let r = self.expr(&func.body, &mut inner);
        self.inlined -= 1;
        r
    }

    /// The index of a subroutine function's code, which is compiled after the entries.
    fn function_index(&mut self, f: FnId) -> u32 {
        if let Some(i) = self.fns.get(&f) {
            return *i;
        }
        let at = self.label();
        self.code.functions.push(FnCode {
            at,
            params: Vec::new(),
            regs: (0, 0),
            iters: (0, 0),
            builders: (0, 0),
        });
        let i = self.code.functions.len() as u32 - 1;
        self.fns.insert(f, i);
        self.pending.push(f);
        i
    }

    /// Whether `action(args)` has a successor: the action's code, stopping at its first yield.
    fn enabled(&mut self, action: ActionId, args: &[Expr], scope: &mut Scope) -> R<Reg> {
        let p = self.p;
        let a = &p.actions[action.index()];
        if self.actions.iter().any(|f| f.action == action) {
            return Err(Error::new(format!("the action {} calls itself", a.name)).at(a.span));
        }
        let mut inner = Scope::new(a.locals.len());
        for (i, arg) in args.iter().enumerate() {
            let bind = self.bind_value(arg, scope)?;
            inner.set(LocalId(i as u32), bind);
        }
        let reg = self.fresh(Word::FALSE);
        let mark = self.reg();
        let done = self.label();
        self.emit(Inst::StackMark { dst: mark });
        self.actions.push(Frame { action, args: Vec::new(), names: false });
        let body = self.body(action);
        self.step(&body, &mut inner, Yield::Flag { reg, mark, done })?;
        self.actions.pop();
        self.place(done);
        Ok(reg)
    }

    /// `base` with the value at `path` replaced by `value`.
    fn update_path(
        &mut self,
        base: Reg,
        ty: Ty,
        path: &[PathStep],
        value: &Expr,
        scope: &mut Scope,
    ) -> R<Reg> {
        let p = self.p;
        let Some((step, rest)) = path.split_first() else {
            return self.expr(value, scope);
        };
        let dst = self.reg();
        match step {
            PathStep::Field(i) | PathStep::Component(i) => {
                let new = if rest.is_empty() {
                    self.expr(value, scope)?
                } else {
                    let inner = self.reg();
                    self.emit(Inst::Field { dst: inner, src: base, index: *i });
                    let inner_ty = self.component_ty(ty, *i)?;
                    self.update_path(inner, inner_ty, rest, value, scope)?
                };
                self.emit(Inst::SetField { dst, src: base, index: *i, value: new });
            }
            PathStep::Index(key) => {
                let k = self.expr(key, scope)?;
                let (get, put, inner_ty) = match p.ty(ty) {
                    Type::Map(_, v) => (Op2::Get, Op3::Put, *v),
                    Type::Seq(t) => (Op2::Index, Op3::SetIndex, *t),
                    _ => {
                        return Err(self.error(
                            "an update that indexes a value that isn't a map or a sequence",
                        ));
                    }
                };
                let new = if rest.is_empty() {
                    self.expr(value, scope)?
                } else {
                    let inner = self.op2(get, base, k);
                    self.update_path(inner, inner_ty, rest, value, scope)?
                };
                self.emit(Inst::Op3 { op: put, dst, a: base, b: k, c: new });
            }
        }
        Ok(dst)
    }

    /// The type of field or component `i` of a struct or tuple type.
    fn component_ty(&self, ty: Ty, i: u32) -> R<Ty> {
        let p = self.p;
        match p.ty(ty) {
            Type::Def(id) => match &p.def(*id).kind {
                TypeDefKind::Struct(fields) => Ok(fields[i as usize].ty),
                _ => Err(self.error("a field of a type that isn't a struct")),
            },
            Type::Tuple(tys) => Ok(tys[i as usize]),
            _ => Err(self.error("a field of a value that isn't a struct or a tuple")),
        }
    }

    // Domains and patterns.

    /// A loop over a domain's elements, in order, with `body` compiled once inside it.
    fn each(
        &mut self,
        domain: &Domain,
        scope: &mut Scope,
        body: impl FnOnce(&mut Self, &mut Scope, Reg) -> R<()>,
    ) -> R<()> {
        self.each_bind(domain, scope, None, false, |c, scope, bind| match bind {
            Bind::Reg(elem) => body(c, scope, elem),
            _ => unreachable!("non-deferred each binds a register"),
        })
    }

    /// Like [`Compiler::each`], placing `Split` before lazy element materialization
    /// (`MapAt` / `SubsetAt`) when `init` is split across workers so skipped iterations never
    /// construct maps or subsets. When `defer_map` is true, a `maps(K, V)` loop binds
    /// `Bind::MapAt` so slotted state fields can be written directly via `StoreMapAt`.
    fn each_bind(
        &mut self,
        domain: &Domain,
        scope: &mut Scope,
        split: Option<(u32, bool)>,
        defer_map: bool,
        body: impl FnOnce(&mut Self, &mut Scope, Bind) -> R<()>,
    ) -> R<()> {
        enum Lazy {
            Direct,
            Map { keys: Reg, vals: Reg },
            Subset { src: Reg },
        }
        let it = self.code.iters;
        self.code.iters += 1;
        let lazy = match domain {
            Domain::Set(set) => match &set.kind {
                ExprKind::Builtin(Builtin::RangeSet, args) => {
                    let (lo, hi) = (self.expr(&args[0], scope)?, self.expr(&args[1], scope)?);
                    self.emit(Inst::IterRange { it, lo, hi, inclusive: true });
                    Lazy::Direct
                }
                ExprKind::Builtin(Builtin::RangeSetExcl, args) => {
                    let (lo, hi) = (self.expr(&args[0], scope)?, self.expr(&args[1], scope)?);
                    self.emit(Inst::IterRange { it, lo, hi, inclusive: false });
                    Lazy::Direct
                }
                ExprKind::Builtin(Builtin::Maps, args) => {
                    let (keys, vals) = (self.expr(&args[0], scope)?, self.expr(&args[1], scope)?);
                    let outer = std::mem::replace(&mut self.span, set.span);
                    self.emit(Inst::IterMaps { it, keys, vals });
                    self.span = outer;
                    Lazy::Map { keys, vals }
                }
                ExprKind::Builtin(Builtin::Subsets, args) => {
                    let src = self.expr(&args[0], scope)?;
                    let outer = std::mem::replace(&mut self.span, set.span);
                    self.emit(Inst::IterSubsets { it, src });
                    self.span = outer;
                    Lazy::Subset { src }
                }
                _ => {
                    let src = self.expr(set, scope)?;
                    self.emit(Inst::IterStart { it, src });
                    Lazy::Direct
                }
            },
            Domain::Type(ty) => {
                let w = self.type_values(*ty)?;
                let src = self.konst(w);
                self.emit(Inst::IterStart { it, src });
                Lazy::Direct
            }
        };
        let (top, done) = (self.label(), self.label());
        let raw = self.reg();
        self.place(top);
        self.emit(Inst::IterNext { it, dst: raw, done });
        let skip = split.map(|(split_it, nested)| {
            let skip = self.label();
            self.emit(Inst::Split { it: split_it, nested, skip });
            skip
        });
        let bind = match lazy {
            Lazy::Direct => Bind::Reg(raw),
            Lazy::Map { keys, vals } if defer_map => Bind::MapAt { keys, vals, idx: raw },
            Lazy::Map { keys, vals } => {
                let elem = self.reg();
                self.emit(Inst::Op3 { op: Op3::MapAt, dst: elem, a: keys, b: vals, c: raw });
                Bind::Reg(elem)
            }
            Lazy::Subset { src } => {
                let elem = self.reg();
                self.emit(Inst::Op2 { op: Op2::SubsetAt, dst: elem, a: src, b: raw });
                Bind::Reg(elem)
            }
        };
        body(self, scope, bind)?;
        if let Some(skip) = skip {
            self.emit(Inst::Unsplit);
            self.place(skip);
        }
        self.emit(Inst::Jump { to: top });
        self.place(done);
        Ok(())
    }

    /// Loops over every combination of the binders' domains, a later domain seeing the
    /// earlier binders, with `inner` compiled once inside them.
    fn nest(
        &mut self,
        binders: &[(LocalId, Domain)],
        scope: &mut Scope,
        inner: &mut dyn FnMut(&mut Self, &mut Scope) -> R<()>,
    ) -> R<()> {
        match binders.split_first() {
            None => inner(self, scope),
            Some(((local, domain), rest)) => self.each(domain, scope, |c, scope, elem| {
                scope.set(*local, Bind::Reg(elem));
                c.nest(rest, scope, inner)
            }),
        }
    }

    /// Code that jumps to `fail` unless `v`, of type `ty`, matches `pattern`, and binds the
    /// pattern's locals if it does.
    fn pattern(
        &mut self,
        pattern: &Pattern,
        v: Reg,
        ty: Ty,
        scope: &mut Scope,
        fail: Label,
    ) -> R<()> {
        let p = self.p;
        match pattern {
            Pattern::Wild => {}
            Pattern::Bind(local) => {
                // Alternatives of an `or` bind a local in the same register.
                let r = match scope.locals[local.index()] {
                    Some(Bind::Reg(r)) => r,
                    _ => {
                        let r = self.reg();
                        scope.set(*local, Bind::Reg(r));
                        r
                    }
                };
                self.emit(Inst::Move { dst: r, src: v });
            }
            Pattern::Bool(b) => self.test_eq(v, Word::bool(*b), fail),
            Pattern::Int(n) => {
                let w = self.heap.int(*n);
                self.test_eq(v, w, fail);
            }
            Pattern::BitVec(n) => {
                let w = self.heap.bitvec(*n);
                self.test_eq(v, w, fail);
            }
            Pattern::Float(f) => {
                let w = self.heap.float(*f);
                self.test_eq(v, w, fail);
            }
            Pattern::Rational(r) => {
                let w = self.heap.rational(*r);
                self.test_eq(v, w, fail);
            }
            Pattern::Char(c) => {
                self.test_eq(v, Word::char(*c), fail);
            }
            Pattern::Str(s) => {
                let w = self.heap.string(s);
                self.test_eq(v, w, fail);
            }
            Pattern::Atom(t, i) => self.test_eq(v, Word::atom(t.0, *i), fail),
            Pattern::Ctor(t, i, fields) => {
                let ctor = self.op1(Op1::CtorOf, v);
                self.test_eq(ctor, Word::ctor(t.0, *i), fail);
                let TypeDefKind::Variant(ctors) = &p.def(*t).kind else {
                    return Err(self.error("a constructor pattern on a type that isn't a variant"));
                };
                let decl = &ctors[*i as usize];
                for (j, sub) in fields.iter().enumerate() {
                    if matches!(sub, Pattern::Wild) {
                        continue;
                    }
                    let r = self.reg();
                    self.emit(Inst::Payload { dst: r, src: v, index: j as u32 });
                    self.pattern(sub, r, decl.fields[j].ty, scope, fail)?;
                }
            }
            Pattern::Struct(id, items) => {
                let TypeDefKind::Struct(fields) = &p.def(*id).kind else {
                    return Err(self.error("a struct pattern on a non-struct type"));
                };
                for (j, sub) in items.iter().enumerate() {
                    if matches!(sub, Pattern::Wild) {
                        continue;
                    }
                    let r = self.reg();
                    self.emit(Inst::Field { dst: r, src: v, index: j as u32 });
                    self.pattern(sub, r, fields[j].ty, scope, fail)?;
                }
            }
            Pattern::Tuple(items) => {
                let Type::Tuple(tys) = p.ty(ty) else {
                    return Err(self.error("a tuple pattern on a value that isn't a tuple"));
                };
                for (j, sub) in items.iter().enumerate() {
                    if matches!(sub, Pattern::Wild) {
                        continue;
                    }
                    let r = self.reg();
                    self.emit(Inst::Field { dst: r, src: v, index: j as u32 });
                    self.pattern(sub, r, tys[j], scope, fail)?;
                }
            }
            Pattern::Or(alternatives) => {
                let matched = self.label();
                for (k, alt) in alternatives.iter().enumerate() {
                    if k + 1 == alternatives.len() {
                        self.pattern(alt, v, ty, scope, fail)?;
                    } else {
                        let next = self.label();
                        self.pattern(alt, v, ty, scope, next)?;
                        self.emit(Inst::Jump { to: matched });
                        self.place(next);
                    }
                }
                self.place(matched);
            }
        }
        Ok(())
    }

    fn test_eq(&mut self, v: Reg, w: Word, fail: Label) {
        let k = self.konst(w);
        let t = self.op2(Op2::Eq, v, k);
        self.emit(Inst::Test { cond: t, when: false, to: fail });
    }

    // Finite types.

    /// The set of every value of a finite type, built once.
    fn type_values(&mut self, ty: Ty) -> R<Word> {
        if let Some(w) = self.type_values.get(&ty) {
            return Ok(*w);
        }
        let mut values = self.values_of(ty)?;
        let w = self.heap.set(&mut values);
        self.type_values.insert(ty, w);
        Ok(w)
    }

    /// Every value of a finite type, sorted.
    fn values_of(&mut self, ty: Ty) -> R<Vec<Word>> {
        let p = self.p;
        let mut values = match p.ty(ty) {
            Type::Bool => vec![Word::FALSE, Word::TRUE],
            Type::BitVec(_) | Type::Float(_) | Type::Rational | Type::Char | Type::String => {
                return Err(
                    self.error(format!("{} can't be enumerated; use an explicit set", p.show(ty)))
                );
            }
            Type::Int | Type::Nat | Type::Seq(_) => {
                return Err(self.error(format!(
                    "{} has infinitely many values, so it can't be enumerated",
                    p.show(ty)
                )));
            }
            Type::Range { lo, hi } => {
                let (lo, hi) = (self.consts[lo.index()], self.consts[hi.index()]);
                let set = self.heap.range(lo, hi).map_err(|e| e.at(self.span))?;
                self.heap.store.words(set).to_vec()
            }
            Type::Def(id) => match &p.def(*id).kind {
                TypeDefKind::Atoms(atoms) => {
                    (0..atoms.len()).map(|i| Word::atom(id.0, i as u32)).collect()
                }
                TypeDefKind::Abstract => {
                    return Err(Error::new(format!(
                        "abstract type {} can't be enumerated",
                        p.def(*id).name
                    ))
                    .at(self.span));
                }
                TypeDefKind::Variant(ctors) => {
                    let mut out = Vec::new();
                    for (i, ctor) in ctors.iter().enumerate() {
                        let c = Word::ctor(id.0, i as u32);
                        if ctor.fields.is_empty() {
                            out.push(c);
                            continue;
                        }
                        let lists: Vec<Vec<Word>> =
                            ctor.fields.iter().map(|f| self.values_of(f.ty)).collect::<R<_>>()?;
                        for combination in self.product(&lists, ty)? {
                            out.push(self.heap.data(c, &combination));
                        }
                    }
                    out
                }
                TypeDefKind::Struct(fields) => {
                    let lists: Vec<Vec<Word>> =
                        fields.iter().map(|f| self.values_of(f.ty)).collect::<R<_>>()?;
                    let combinations = self.product(&lists, ty)?;
                    combinations.iter().map(|c| self.heap.tuple(c)).collect()
                }
            },
            Type::Tuple(tys) => {
                let lists: Vec<Vec<Word>> =
                    tys.iter().map(|t| self.values_of(*t)).collect::<R<_>>()?;
                let combinations = self.product(&lists, ty)?;
                combinations.iter().map(|c| self.heap.tuple(c)).collect()
            }
            Type::Set(t) => {
                let elements = self.values_of(*t)?;
                if elements.len() > MAX_SET_ELEMENTS {
                    return Err(self.error(format!(
                        "{} has 2^{} values, more than spock enumerates",
                        p.show(ty),
                        elements.len()
                    )));
                }
                let set = self.heap.set_sorted(&elements);
                let subsets = self.heap.subsets(set).map_err(|e| e.at(self.span))?;
                self.heap.store.words(subsets).to_vec()
            }
            Type::Map(k, v) => {
                let (keys, values) = (self.values_of(*k)?, self.values_of(*v)?);
                let count = ((values.len() + 1) as f64).powi(keys.len() as i32);
                if count > MAX_ELEMENTS as f64 {
                    return Err(
                        self.error(format!("{} has more values than spock enumerates", p.show(ty)))
                    );
                }
                // Each key is absent, or mapped to one of the values.
                let choices: Vec<Vec<Option<Word>>> = keys
                    .iter()
                    .map(|_| {
                        std::iter::once(None).chain(values.iter().copied().map(Some)).collect()
                    })
                    .collect();
                let mut out = Vec::new();
                let mut digits = vec![0usize; keys.len()];
                let mut words = Vec::new();
                loop {
                    words.clear();
                    for ((key, choice), d) in keys.iter().zip(&choices).zip(&digits) {
                        if let Some(v) = choice[*d] {
                            words.extend([*key, v]);
                        }
                    }
                    out.push(self.heap.map_sorted(&words));
                    let mut i = keys.len();
                    loop {
                        if i == 0 {
                            break;
                        }
                        i -= 1;
                        digits[i] += 1;
                        if digits[i] < choices[i].len() {
                            break;
                        }
                        digits[i] = 0;
                    }
                    if digits.iter().all(|d| *d == 0) {
                        break;
                    }
                }
                out
            }
        };
        let heap = &*self.heap;
        values.sort_unstable_by(|a, b| heap.cmp(*a, *b));
        Ok(values)
    }

    /// Every combination of one element from each list, in lexicographic order.
    fn product(&self, lists: &[Vec<Word>], ty: Ty) -> R<Vec<Vec<Word>>> {
        let count = lists.iter().map(|l| l.len() as f64).product::<f64>();
        if count > MAX_ELEMENTS as f64 {
            return Err(
                self.error(format!("{} has more values than spock enumerates", self.p.show(ty)))
            );
        }
        let mut out = vec![Vec::new()];
        for list in lists {
            out = out
                .into_iter()
                .flat_map(|prefix| {
                    list.iter().map(move |w| {
                        let mut c = prefix.clone();
                        c.push(*w);
                        c
                    })
                })
                .collect();
        }
        Ok(out)
    }
}

fn expr_mentions(e: &Expr, local: LocalId) -> bool {
    let mut found = false;
    e.visit(&mut |sub| {
        if matches!(sub.kind, ExprKind::Local(l) if l == local) {
            found = true;
        }
    });
    found
}

fn domain_mentions(d: &Domain, local: LocalId) -> bool {
    match d {
        Domain::Set(e) => expr_mentions(e, local),
        Domain::Type(_) => false,
    }
}

fn pattern_binds(p: &Pattern, local: LocalId) -> bool {
    match p {
        Pattern::Bind(l) => *l == local,
        Pattern::Struct(_, ps) | Pattern::Tuple(ps) | Pattern::Ctor(_, _, ps) | Pattern::Or(ps) => {
            ps.iter().any(|p| pattern_binds(p, local))
        }
        Pattern::Wild
        | Pattern::Bool(_)
        | Pattern::Int(_)
        | Pattern::BitVec(_)
        | Pattern::Float(_)
        | Pattern::Rational(_)
        | Pattern::Char(_)
        | Pattern::Str(_)
        | Pattern::Atom(..) => false,
    }
}

/// Whether every reference to `local` in `step` writes it directly into a slotted map field of
/// a yielded state, so `local` never needs to be interned into `Store` as a `Kind::Map`.
/// Iterative so deep `let`/`if` chains stay in a small stack (RFD0011).
fn only_stored_in_slotted_fields(step: &Step, local: LocalId, layout: &Layout) -> bool {
    let mut todo = vec![step];
    while let Some(step) = todo.pop() {
        match step {
            Step::Stop => {}
            Step::Yield(e) => match &e.kind {
                ExprKind::Struct(_, fields) => {
                    for (i, f) in fields.iter().enumerate() {
                        if matches!(f.kind, ExprKind::Local(l) if l == local) {
                            if layout.fields[i].keys.is_none() {
                                return false;
                            }
                        } else if expr_mentions(f, local) {
                            return false;
                        }
                    }
                }
                ExprKind::Update { base, updates } => {
                    if expr_mentions(base, local) {
                        return false;
                    }
                    for (path, value) in updates {
                        for p in path {
                            if let PathStep::Index(k) = p
                                && expr_mentions(k, local)
                            {
                                return false;
                            }
                        }
                        if matches!(value.kind, ExprKind::Local(l) if l == local) {
                            if !matches!(
                                path.as_slice(),
                                [PathStep::Field(i)] if layout.fields[*i as usize].keys.is_some()
                            ) {
                                return false;
                            }
                        } else if expr_mentions(value, local) {
                            return false;
                        }
                    }
                }
                _ => {
                    if expr_mentions(e, local) {
                        return false;
                    }
                }
            },
            Step::Let { local: l, value, then } => {
                if expr_mentions(value, local) {
                    return false;
                }
                if *l != local {
                    todo.push(then);
                }
            }
            Step::OneOf { local: l, domain, then } => {
                if domain_mentions(domain, local) {
                    return false;
                }
                if *l != local {
                    todo.push(then);
                }
            }
            Step::Random { domain, outcome, .. } => {
                if domain_mentions(domain, local) || expr_mentions(outcome, local) {
                    return false;
                }
            }
            Step::Any(bs) => todo.extend(bs),
            Step::If { cond, then, otherwise } => {
                if expr_mentions(cond, local) {
                    return false;
                }
                todo.extend([&**then, &**otherwise]);
            }
            Step::Match { scrutinee, arms } => {
                if expr_mentions(scrutinee, local) {
                    return false;
                }
                for (p, arm) in arms {
                    if !pattern_binds(p, local) {
                        todo.push(arm);
                    }
                }
            }
            Step::Bind { local: l, args, then, .. } => {
                if args.iter().any(|a| expr_mentions(a, local)) {
                    return false;
                }
                if *l != local {
                    todo.push(then);
                }
            }
        }
    }
    true
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::store::Store;

    /// Whether the code for a step setting `s` to `value` builds a value while checking.
    fn builds(value: &str) -> bool {
        let source = format!(
            "type Color = | Red | Green | Blue
            const N: Int;
            struct State {{ z: Int, s: Set<Int>, t: (Int, Seq<Int>), b: Bool }}
            impl State {{
                action init() -> State {{ State {{ z: 0, s: {{}}, t: (0, []), b: false }} }}
                action next(self) -> State {{ Self {{ ..self, {value} }} }}
            }}
            model m {{ const N = 3; init = State::init; next = State::next; }}"
        );
        let program = spock_types::load("test.spock", &source, Some("m")).expect("the spec loads");
        let store = Store::new(12, 1);
        let mut heap = Heap::new(store.writer(0));
        let compiled =
            compile(&program, &[], &[], &mut heap, Backend::default()).expect("the spec compiles");
        compiled.code.insts.iter().any(|inst| {
            matches!(
                inst,
                Inst::BuildFinish { .. } | Inst::Op2 { op: Op2::Range | Op2::RangeExcl, .. }
            )
        })
    }

    #[test]
    fn literal_values_are_built_when_compiling() {
        assert!(!builds("z: 1"));
        assert!(!builds("s: {3, 1, N}"));
        assert!(!builds("s: 1..=N"));
        assert!(!builds("s: (0..N) - {1}"));
        assert!(!builds("t: (N, [2, 1])"));
        assert!(!builds("b: Blue in {Red, Blue}"));
        assert!(!builds("z: (0..=4095).len()"));
    }

    #[test]
    fn a_range_is_counted_without_being_built() {
        // Its bounds say how many elements it has, whenever they are known.
        assert!(!builds("z: (self.z..=self.z + 5).len()"));
        assert!(!builds("z: (self.z..self.z + 5).len()"));
        assert!(!builds("z: (0..=99999999).len()"));
        // As a value, or as an operand, it is a set.
        assert!(builds("s: self.z..=self.z + 5"));
        assert!(builds("z: ((self.z..=self.z + 5) | {0}).len()"));
    }

    #[test]
    fn long_chains_compile_in_a_small_stack() {
        // `a || b || ..` and `a + b + ..` nest down their left side as deep as they are long.
        // In wasm the compiler runs on the JavaScript engine's stack, which in Safari's Workers
        // ran out in chains of 230 terms (RFD0011). They compile in a loop, so a stack the
        // recursion would need many times over holds chains of 3,000 terms.
        let chain = |term: &str, op: &str| vec![term; 3000].join(op);
        let source = format!(
            "struct State {{ x: 0..=1 }}
            impl State {{
                action init() -> State {{ State {{ x: 0 }} }}
                action next(self) -> State {{ Self {{ x: 1 - self.x }} }}
                fn one_holds(self) -> Bool {{ {} }}
                fn all_hold(self) -> Bool {{ {} }}
                fn sum_fits(self) -> Bool {{ {} >= 0 }}
            }}
            model m {{
                init = State::init;
                next = State::next;
                invariants = [State::one_holds, State::all_hold, State::sum_fits];
            }}",
            chain("self.x == 0", " || "),
            chain("self.x <= 1", " && "),
            chain("self.x", " + "),
        );
        let program = spock_types::load("test.spock", &source, Some("m")).expect("the spec loads");
        let compiles = || {
            let store = Store::new(12, 1);
            let mut heap = Heap::new(store.writer(0));
            compile(&program, &[], &[], &mut heap, Backend::default()).is_ok()
        };
        let small = std::thread::Builder::new().stack_size(256 * 1024);
        let compiled = std::thread::scope(|s| small.spawn_scoped(s, compiles).map(|t| t.join()));
        assert!(matches!(compiled, Ok(Ok(true))), "the spec compiles");
    }

    #[test]
    fn long_lets_and_else_ifs_compile_in_a_small_stack() {
        // A block's lets nest each in the last, as an `if`'s `else if`s and an action's
        // `require`s do, as deep as a spec writes them. The compiler goes down them in a loop,
        // as do its copies of the actions' bodies, hoisted and dropped, and the naming of a
        // trace's steps, so a stack the recursion would need many times over holds chains of
        // 3,000 (RFD0011).
        let n = 3000;
        let lets: String = (1..n).map(|i| format!("let v{i} = v{} + 1; ", i - 1)).collect();
        let else_ifs: String =
            (0..n).map(|i| format!("if self.x == {i} {{ {i} }} else ")).collect();
        let statements = |v: &str| -> String {
            (1..n).map(|i| format!("let {v}{i} = {v}{}; require {v}{i} <= 1; ", i - 1)).collect()
        };
        let else_steps: String = (0..n)
            .map(|i| format!("if self.x == {i} {{ Self {{ x: {} }} }} else ", (i + 1) % 2))
            .collect();
        let source = format!(
            "struct State {{ x: 0..=1 }}
            impl State {{
                action init() -> State {{ let i0 = one_of(0..=1); {init}State {{ x: i{last} }} }}
                action flip(self) -> State {{ let s0 = self.x; {flip}Self {{ x: 1 - s{last} }} }}
                action pick(self) -> State {{ let k = one_of(0..=1); {pick}{{ Self {{ x: k }} }} }}
                action next(self) -> State {{ any {{ self.flip(), self.pick() }} }}
                fn lets(self) -> Int {{ let v0 = self.x; {lets}v{last} - {last} }}
                fn else_ifs(self) -> Int {{ {else_ifs}{{ 7 }} }}
                fn fits(self) -> Bool {{ self.lets() == self.x && self.else_ifs() <= 1 }}
            }}
            model m {{ init = State::init; next = State::next; invariants = [State::fits]; }}",
            init = statements("i"),
            flip = statements("s"),
            pick = else_steps,
            last = n - 1,
        );
        let program = spock_types::load("test.spock", &source, Some("m")).expect("the spec loads");
        let compiles = || {
            let store = Store::new(12, 1);
            let mut heap = Heap::new(store.writer(0));
            // The VM's loop, as in wasm: machine code would take seconds in cranelift.
            let compiled = compile(&program, &[], &[], &mut heap, Backend::Vm).is_ok();
            compiled && crate::trace::step_actions(&program) == ["State::flip", "State::pick"]
        };
        let small = std::thread::Builder::new().stack_size(256 * 1024);
        let compiled = std::thread::scope(|s| small.spawn_scoped(s, compiles).map(|t| t.join()));
        assert!(matches!(compiled, Ok(Ok(true))), "the spec compiles");
    }

    #[test]
    fn values_that_read_the_state_are_built_when_checking() {
        assert!(builds("s: {3, self.z}"));
        assert!(builds("s: 1..=self.z"));
        assert!(builds("t: (N, [2, self.z])"));
        assert!(builds("b: Blue in {Red, if self.b { Blue } else { Green }}"));
        // Longer ranges, which may never be evaluated, aren't built when compiling.
        assert!(builds("s: 0..=4096"));
        assert!(builds("z: ((0..=4096) - {1}).len()"));
    }
}
