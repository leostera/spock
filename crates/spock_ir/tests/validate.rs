//! A hand-built program, the lost update, and what `validate` rejects.
//!
//! ```spock
//! type Proc;
//! type Pc = | Read | Write | Done
//!
//! struct State { x: Int, pc: Map<Proc, Pc>, reg: Map<Proc, Int> }
//!
//! impl State {
//!     action init() -> State {
//!         State { x: 0, pc: { p -> Read for p: Proc }, reg: { p -> 0 for p: Proc } }
//!     }
//!     action read(self, p: Proc) -> State {
//!         require self.pc[p] == Read;
//!         Self { ..self, pc: self.pc.update(p, Write), reg: self.reg.update(p, self.x) }
//!     }
//!     action write(self, p: Proc) -> State {
//!         require self.pc[p] == Write;
//!         Self { ..self, x: self.reg[p] + 1, pc: self.pc.update(p, Done) }
//!     }
//!     action next(self) -> State {
//!         any p: Proc { any { self.read(p), self.write(p) } }
//!     }
//!     fn no_lost_update(self) -> Bool {
//!         all p: Proc { self.pc[p] == Done } ==> self.x == 2
//!     }
//! }
//!
//! model two_procs {
//!     type Proc = {a, b};
//!     init = State::init;
//!     next = State::next;
//!     invariants = [State::no_lost_update];
//! }
//! ```

use spock_ir::*;

struct Builder {
    program: Program,
}

impl Builder {
    fn ty(&mut self, ty: Type) -> Ty {
        self.program.intern(ty)
    }

    fn expr(&mut self, ty: Type, kind: ExprKind) -> Expr {
        Expr { kind, ty: self.ty(ty), span: Span::default() }
    }

    fn local(&mut self, name: &str, ty: Type) -> Local {
        Local { name: name.into(), ty: self.ty(ty), span: Span::default() }
    }
}

const PROC: TypeId = TypeId(0);
const PC: TypeId = TypeId(1);
const STATE: TypeId = TypeId(2);
const READ: u32 = 0;
const WRITE: u32 = 1;
const DONE: u32 = 2;

fn lost_update() -> Program {
    let mut b = Builder { program: Program::default() };
    let proc = b.ty(Type::Def(PROC));
    let pc = b.ty(Type::Def(PC));
    let int = b.ty(Type::Int);
    let pcs = b.ty(Type::Map(proc, pc));
    let regs = b.ty(Type::Map(proc, int));
    let field = |name: &str, ty| Field { name: name.into(), ty, span: Span::default() };
    let ctor = |name: &str| Ctor { name: name.into(), fields: vec![], span: Span::default() };
    b.program.types = vec![
        TypeDef {
            name: "Proc".into(),
            kind: TypeDefKind::Atoms(vec!["a".into(), "b".into()]),
            span: Span::default(),
        },
        TypeDef {
            name: "Pc".into(),
            kind: TypeDefKind::Variant(vec![ctor("Read"), ctor("Write"), ctor("Done")]),
            span: Span::default(),
        },
        TypeDef {
            name: "State".into(),
            kind: TypeDefKind::Struct(vec![field("x", int), field("pc", pcs), field("reg", regs)]),
            span: Span::default(),
        },
    ];
    b.program.state = STATE;
    let state = Type::Def(STATE);
    let (x, pc_field, reg) = (0, 1, 2);

    let this = |b: &mut Builder| b.expr(state.clone(), ExprKind::Local(LocalId(0)));
    let p = |b: &mut Builder| b.expr(Type::Def(PROC), ExprKind::Local(LocalId(1)));
    let get = |b: &mut Builder, field: u32, ty: Type| {
        let s = this(b);
        b.expr(ty, ExprKind::Field(Box::new(s), field))
    };
    let pc_of_p = |b: &mut Builder| {
        let map = get(b, pc_field, Type::Map(proc, pc));
        let key = p(b);
        b.expr(Type::Def(PC), ExprKind::Index(Box::new(map), Box::new(key)))
    };
    let is = |b: &mut Builder, lhs: Expr, ctor: u32| {
        let rhs = b.expr(Type::Def(PC), ExprKind::Ctor(PC, ctor, vec![]));
        b.expr(Type::Bool, ExprKind::Binary(BinOp::Eq, Box::new(lhs), Box::new(rhs)))
    };
    let guarded = |cond: Expr, state: Expr| Step::If {
        cond,
        then: Box::new(Step::Yield(state)),
        otherwise: Box::new(Step::Stop),
    };

    // init
    let every_proc = |b: &mut Builder, value: Expr, ty: Type| {
        let domain = Domain::Type(b.ty(Type::Def(PROC)));
        b.expr(
            ty,
            ExprKind::MapOf { local: LocalId(0), domain: Box::new(domain), value: Box::new(value) },
        )
    };
    let zero = b.expr(Type::Int, ExprKind::Int(0));
    let read = b.expr(Type::Def(PC), ExprKind::Ctor(PC, READ, vec![]));
    let pcs0 = every_proc(&mut b, read, Type::Map(proc, pc));
    let zero2 = b.expr(Type::Int, ExprKind::Int(0));
    let regs0 = every_proc(&mut b, zero2, Type::Map(proc, int));
    let init_state = b.expr(state.clone(), ExprKind::Struct(STATE, vec![zero, pcs0, regs0]));
    let p_local = b.local("p", Type::Def(PROC));
    let self_local = b.local("self", state.clone());
    let s_local = b.local("s", state.clone());
    let init = Action {
        name: "init".into(),
        params: 0,
        locals: vec![p_local.clone()],
        body: Step::Yield(init_state),
        span: Span::default(),
    };

    // read and write
    let cur = pc_of_p(&mut b);
    let cond = is(&mut b, cur, READ);
    let base = this(&mut b);
    let key = p(&mut b);
    let write = b.expr(Type::Def(PC), ExprKind::Ctor(PC, WRITE, vec![]));
    let key2 = p(&mut b);
    let xv = get(&mut b, x, Type::Int);
    let read_state = b.expr(
        state.clone(),
        ExprKind::Update {
            base: Box::new(base),
            updates: vec![
                (vec![PathStep::Field(pc_field), PathStep::Index(key)], write),
                (vec![PathStep::Field(reg), PathStep::Index(key2)], xv),
            ],
        },
    );
    let read_action = Action {
        name: "read".into(),
        params: 2,
        locals: vec![self_local.clone(), p_local.clone()],
        body: guarded(cond, read_state),
        span: Span::default(),
    };
    let cur = pc_of_p(&mut b);
    let cond = is(&mut b, cur, WRITE);
    let base = this(&mut b);
    let regs = get(&mut b, reg, Type::Map(proc, int));
    let key = p(&mut b);
    let r = b.expr(Type::Int, ExprKind::Index(Box::new(regs), Box::new(key)));
    let one = b.expr(Type::Int, ExprKind::Int(1));
    let plus = b.expr(Type::Int, ExprKind::Binary(BinOp::Add, Box::new(r), Box::new(one)));
    let key = p(&mut b);
    let done = b.expr(Type::Def(PC), ExprKind::Ctor(PC, DONE, vec![]));
    let write_state = b.expr(
        state.clone(),
        ExprKind::Update {
            base: Box::new(base),
            updates: vec![
                (vec![PathStep::Field(x)], plus),
                (vec![PathStep::Field(pc_field), PathStep::Index(key)], done),
            ],
        },
    );
    let write_action = Action {
        name: "write".into(),
        params: 2,
        locals: vec![self_local.clone(), p_local.clone()],
        body: guarded(cond, write_state),
        span: Span::default(),
    };

    // next
    let call = |b: &mut Builder, action: u32| {
        let s = this(b);
        let p = p(b);
        let yielded = b.expr(state.clone(), ExprKind::Local(LocalId(2)));
        Step::Bind {
            local: LocalId(2),
            action: ActionId(action),
            args: vec![s, p],
            then: Box::new(Step::Yield(yielded)),
        }
    };
    let branches = vec![call(&mut b, 1), call(&mut b, 2)];
    let proc_ty = b.ty(Type::Def(PROC));
    let next = Action {
        name: "next".into(),
        params: 1,
        locals: vec![self_local.clone(), p_local.clone(), s_local],
        body: Step::OneOf {
            local: LocalId(1),
            domain: Domain::Type(proc_ty),
            then: Box::new(Step::Any(branches)),
        },
        span: Span::default(),
    };

    // no_lost_update
    let cur = pc_of_p(&mut b);
    let all_done_body = is(&mut b, cur, DONE);
    let all_done = b.expr(
        Type::Bool,
        ExprKind::Quant {
            exists: false,
            binders: vec![(LocalId(1), Domain::Type(proc_ty))],
            body: Box::new(all_done_body),
        },
    );
    let xv = get(&mut b, x, Type::Int);
    let two = b.expr(Type::Int, ExprKind::Int(2));
    let x_is_2 = b.expr(Type::Bool, ExprKind::Binary(BinOp::Eq, Box::new(xv), Box::new(two)));
    let body =
        b.expr(Type::Bool, ExprKind::Binary(BinOp::Implies, Box::new(all_done), Box::new(x_is_2)));
    let bool_ty = b.ty(Type::Bool);
    b.program.fns = vec![Function {
        name: "no_lost_update".into(),
        params: 1,
        locals: vec![self_local, p_local],
        ret: bool_ty,
        body,
        recursive: false,
        span: Span::default(),
    }];
    b.program.actions = vec![init, read_action, write_action, next];
    b.program.model = Model {
        name: "two_procs".into(),
        init: ActionId(0),
        next: ActionId(3),
        invariants: vec![FnId(0)],
        deadlock: true,
        ..Model::default()
    };
    b.program
}

#[test]
fn the_lost_update_is_valid() {
    let program = lost_update();
    assert_eq!(program.validate(), Ok(()));
    assert_eq!(program.state_fields().len(), 3);
    assert_eq!(program.show(program.state_fields()[1].ty), "Map<Proc, Pc>");
}

/// The step predicate `with_property` adds, `moves(self, next)`.
const MOVES: FnId = FnId(1);

/// The lost update with the step predicate [`MOVES`] and the property `p`, `formula`, whose
/// one local is `q: Proc`.
fn with_property(formula: Temporal) -> Program {
    let mut program = lost_update();
    let state = program.intern(Type::Def(STATE));
    let bool_ty = program.intern(Type::Bool);
    let local = |name: &str| Local { name: name.into(), ty: state, span: Span::default() };
    assert_eq!(program.fns.len(), MOVES.index());
    program.fns.push(Function {
        name: "moves".into(),
        params: 2,
        locals: vec![local("self"), local("next")],
        ret: bool_ty,
        body: Expr { kind: ExprKind::Bool(true), ty: bool_ty, span: Span::default() },
        recursive: false,
        span: Span::default(),
    });
    let proc_ty = program.intern(Type::Def(PROC));
    let locals = vec![Local { name: "q".into(), ty: proc_ty, span: Span::default() }];
    let span = Span::default();
    program.model.properties.push(Property { name: "p".into(), locals, formula, span });
    program
}

#[test]
fn probability_validates_the_draw_and_its_target_before_execution() {
    let question = || Temporal::Probability(ProbabilityOp::AlmostSurely, FnId(0));
    let mut p = with_property(question());
    assert!(p.probability_model().unwrap_err().contains("explicit random draw"));
    let state = p.intern(Type::Def(STATE));
    let boolean = p.intern(Type::Bool);
    let set = p.intern(Type::Set(boolean));
    let expr = |ty, kind| Expr { ty, kind, span: Span::default() };
    let next = p.model.next.index();
    let action = &mut p.actions[next];
    let draw = LocalId(action.locals.len() as u32);
    action.locals.push(Local { name: "draw".into(), ty: boolean, span: Span::default() });
    action.body = Step::Random {
        local: draw,
        domain: Domain::Set(expr(set, ExprKind::Set(vec![expr(boolean, ExprKind::Bool(true))]))),
        outcome: expr(state, ExprKind::Local(LocalId(0))),
    };
    assert_eq!(p.validate(), Ok(()));
    for target in [MOVES, FnId(u32::MAX)] {
        p.model.properties[0].formula = Temporal::Probability(ProbabilityOp::AlmostSurely, target);
        assert!(p.probability_model().unwrap_err().contains("fn(State) -> Bool"));
    }
    p.model.properties[0].formula = Temporal::Always(Box::new(question()));
    assert!(p.probability_model().unwrap_err().contains("whole property"));
    p.model.properties[0].formula = question();
    let Step::Random { local, .. } = &mut p.actions[next].body else { unreachable!() };
    *local = LocalId(0); // A draw may not overwrite the state parameter.
    assert!(p.validate().unwrap_err().message.contains("binder"));
}

#[test]
fn a_step_predicate_needs_always_or_eventually_around_it() {
    use Temporal::*;
    let moves = || Step(MOVES, vec![]);
    let no_lost_update = || State(FnId(0), vec![]);
    let proc_ty = lost_update().intern(Type::Def(PROC));
    let every_proc = |body| All(LocalId(0), Domain::Type(proc_ty), Box::new(body));
    let message = "a step predicate in p needs `always` or `eventually` around it, as TLA+'s \
                   `[][A]_v` and `<><<A>>_v`";
    let outside = [
        ("moves", moves()),
        ("!moves", Not(Box::new(moves()))),
        (
            "moves ==> always(moves)",
            Implies(Box::new(moves()), Box::new(Always(Box::new(moves())))),
        ),
        (
            "eventually(no_lost_update) && moves",
            And(vec![Eventually(Box::new(no_lost_update())), moves()]),
        ),
        ("no_lost_update ==> moves", Implies(Box::new(no_lost_update()), Box::new(moves()))),
        ("all q: Proc { moves }", every_proc(moves())),
    ];
    for (name, formula) in outside {
        let invalid = with_property(formula).validate().unwrap_err();
        assert_eq!(invalid.message, message, "{name}");
    }
    let inside = [
        ("always(moves)", Always(Box::new(moves()))),
        ("!eventually(moves)", Not(Box::new(Eventually(Box::new(moves()))))),
        ("always(!moves)", Always(Box::new(Not(Box::new(moves()))))),
        ("always(all q: Proc { moves })", Always(Box::new(every_proc(moves())))),
        ("leads_to(moves, no_lost_update)", LeadsTo(Box::new(moves()), Box::new(no_lost_update()))),
        ("leads_to(no_lost_update, moves)", LeadsTo(Box::new(no_lost_update()), Box::new(moves()))),
    ];
    for (name, formula) in inside {
        assert_eq!(with_property(formula).validate(), Ok(()), "{name}");
    }
}

#[test]
fn a_branch_check_validates_the_entire_tree_and_is_not_a_path_formula() {
    use BranchFormula as B;
    let branch =
        |f| Temporal::Branch(Box::new(B::Paths(BranchOp::Possibly(None), Box::new(B::State(f)))));
    assert!(with_property(branch(FnId(0))).validate().is_ok());
    for f in [MOVES, FnId(99)] {
        assert!(with_property(branch(f)).validate().is_err());
    }
    assert!(with_property(Temporal::Always(Box::new(branch(FnId(0))))).validate().is_err());

    let mut deep = B::State(FnId(0));
    for _ in 0..10_000 {
        deep = B::Not(Box::new(deep));
    }
    // Validate *and drop* the malformed tree without using the thread stack.
    let invalid = with_property(Temporal::Branch(Box::new(deep))).validate().unwrap_err();
    assert!(invalid.message.contains("nested too deeply"));
}

#[test]
fn checked_history_reads_one_state_and_only_occurs_in_always_safety() {
    use PastFormula as H;
    let history = |f| Temporal::Past(Box::new(H::WeakPreviously(Box::new(H::State(f)))));
    let always = |p| Temporal::Always(Box::new(p));
    assert!(with_property(always(history(FnId(0)))).validate().is_ok());
    for formula in [
        history(FnId(0)),
        always(always(history(FnId(0)))),
        always(history(MOVES)),
        always(history(FnId(99))),
    ] {
        assert!(with_property(formula).validate().is_err());
    }
}

#[test]
fn an_assumption_is_a_function_of_no_state_to_bool() {
    let mut program = lost_update();
    let bool_ty = program.intern(Type::Bool);
    let int = program.intern(Type::Int);
    let function = |name: &str, kind, ty| Function {
        name: name.into(),
        params: 0,
        locals: vec![],
        ret: ty,
        body: Expr { kind, ty, span: Span::default() },
        recursive: false,
        span: Span::default(),
    };
    let (holds, counts) = (FnId(program.fns.len() as u32), FnId(program.fns.len() as u32 + 1));
    program.fns.push(function("holds", ExprKind::Bool(true), bool_ty));
    program.fns.push(function("counts", ExprKind::Int(2), int));
    let assuming = |ids: Vec<FnId>| {
        let mut program = program.clone();
        program.model.assumptions = ids;
        program.validate().map_err(|e| e.message)
    };
    assert_eq!(assuming(vec![holds]), Ok(()));
    let wrong = |name: &str| Err(format!("assumption {name} must be fn() -> Bool"));
    // `no_lost_update(self)` reads a state.
    assert_eq!(assuming(vec![holds, FnId(0)]), wrong("no_lost_update"));
    assert_eq!(assuming(vec![counts]), wrong("counts"));
    assert!(assuming(vec![FnId(9)]).unwrap_err().contains("function 9"));
}

#[test]
fn validate_rejects_wrong_shapes() {
    let mut next_with_param = lost_update();
    next_with_param.model.next = ActionId(1);
    assert!(next_with_param.validate().unwrap_err().message.contains("must take only self"));

    let mut bad_ctor = lost_update();
    if let Step::Yield(state) = &mut bad_ctor.actions[0].body
        && let ExprKind::Struct(_, fields) = &mut state.kind
        && let ExprKind::MapOf { value, .. } = &mut fields[1].kind
    {
        value.kind = ExprKind::Ctor(PC, 7, vec![]);
    }
    assert!(bad_ctor.validate().unwrap_err().message.contains("constructor 7 of Pc"));

    let mut bad_local = lost_update();
    bad_local.actions[1].locals.truncate(1);
    bad_local.actions[1].params = 1;
    assert!(bad_local.validate().unwrap_err().message.contains("local 1 is out of range in read"));

    // A hidden action is a step of the state, not the model's init or next.
    let mut hidden = lost_update();
    hidden.model.hidden = vec![ActionId(1)];
    assert_eq!(hidden.validate(), Ok(()));
    hidden.model.hidden = vec![ActionId(0)];
    assert!(hidden.validate().unwrap_err().message.contains("hidden action init must take self"));
    hidden.model.hidden = vec![ActionId(3)];
    assert!(hidden.validate().unwrap_err().message.contains("not be init or next"));

    let mut not_a_predicate = lost_update();
    not_a_predicate.model.invariants.push(FnId(9));
    assert!(not_a_predicate.validate().unwrap_err().message.contains("function 9"));

    let mut inductive = lost_update();
    inductive.model.inductive.push(FnId(0));
    assert_eq!(inductive.validate(), Ok(()));
    inductive.model.inductive.push(FnId(9));
    assert!(inductive.validate().unwrap_err().message.contains("function 9"));

    let mut terminal = lost_update();
    terminal.model.terminal = Some(FnId(0));
    assert_eq!(terminal.validate(), Ok(()));
    terminal.model.deadlock = false;
    assert!(terminal.validate().unwrap_err().message.contains("deadlock = false"));
    terminal.model.deadlock = true;
    terminal.model.terminal = Some(FnId(9));
    assert!(terminal.validate().unwrap_err().message.contains("function 9"));

    // The engine lists a type's values, so a binder's type must have finitely many.
    let mut infinite = lost_update();
    let int = infinite.intern(Type::Int);
    if let Step::OneOf { domain, .. } = &mut infinite.actions[3].body {
        *domain = Domain::Type(int);
    }
    let message = infinite.validate().unwrap_err().message;
    assert_eq!(message, "next ranges over Int, which has infinitely many values");

    // The engine inlines actions, so none may take a step of itself.
    let mut recursive = lost_update();
    let state = recursive.actions[3].locals[0].ty;
    let this = Expr { kind: ExprKind::Local(LocalId(0)), ty: state, span: Span::default() };
    recursive.actions[3].body = Step::Bind {
        local: LocalId(2),
        action: ActionId(3),
        args: vec![this],
        then: Box::new(Step::Stop),
    };
    assert!(recursive.validate().unwrap_err().message.starts_with("action next reaches itself"));
    assert_eq!(recursive.recursive_action(), Some(ActionId(3)));
    assert_eq!(lost_update().recursive_action(), None);

    // A constant that lists a range's values comes after the range's bounds.
    let mut early = lost_update();
    let int = early.intern(Type::Int);
    let bound = |name: &str, value: i64| Const {
        name: name.into(),
        ty: int,
        locals: vec![],
        value: Some(Expr { kind: ExprKind::Int(value), ty: int, span: Span::default() }),
        span: Span::default(),
    };
    let node = early.intern(Type::Range { lo: ConstId(1), hi: ConstId(2) });
    let nodes = early.intern(Type::Set(node));
    let n = Expr { kind: ExprKind::Local(LocalId(0)), ty: node, span: Span::default() };
    let all_nodes = ExprKind::SetOf {
        binders: vec![(LocalId(0), Domain::Type(node))],
        filter: None,
        value: Box::new(n),
    };
    early.consts = vec![
        Const {
            name: "NODES".into(),
            ty: nodes,
            locals: vec![Local { name: "n".into(), ty: node, span: Span::default() }],
            value: Some(Expr { kind: all_nodes, ty: nodes, span: Span::default() }),
            span: Span::default(),
        },
        bound("0", 0),
        bound("2", 2),
    ];
    let message = early.validate().unwrap_err().message;
    assert_eq!(message, "constant NODES uses 0, which isn't before it");
    early.consts.rotate_left(1);
    if let Type::Range { lo, hi } = &mut early.tys[node.index()] {
        (*lo, *hi) = (ConstId(0), ConstId(1));
    }
    assert_eq!(early.validate(), Ok(()));

    // A constant that calls a function comes after the constants the function uses, through
    // any number of calls.
    let mut called = lost_update();
    let int = called.intern(Type::Int);
    let int_expr = |kind| Expr { kind, ty: int, span: Span::default() };
    let function = |name: &str, body| Function {
        name: name.into(),
        params: 0,
        locals: vec![],
        ret: int,
        body,
        recursive: false,
        span: Span::default(),
    };
    let (outer, inner) = (FnId(called.fns.len() as u32), FnId(called.fns.len() as u32 + 1));
    called.fns.push(function("outer", int_expr(ExprKind::Call(inner, vec![]))));
    called.fns.push(function("inner", int_expr(ExprKind::Const(ConstId(1)))));
    let konst = |name: &str, value| Const {
        name: name.into(),
        ty: int,
        locals: vec![],
        value: Some(value),
        span: Span::default(),
    };
    called.consts = vec![
        konst("A", int_expr(ExprKind::Call(outer, vec![]))),
        konst("B", int_expr(ExprKind::Int(1))),
    ];
    let message = called.validate().unwrap_err().message;
    assert_eq!(message, "constant A uses B, which isn't before it, through the function outer");
    called.consts.swap(0, 1);
    called.fns[inner.index()].body = int_expr(ExprKind::Const(ConstId(0)));
    assert_eq!(called.validate(), Ok(()));

    // Abstract types and unbound constants validate cleanly; unbound constants have no locals.
    let mut abs = lost_update();
    let int = abs.intern(Type::Int);
    abs.types[0].kind = TypeDefKind::Abstract;
    abs.consts.push(Const {
        name: "N".into(),
        ty: int,
        locals: vec![],
        value: None,
        span: Span::default(),
    });
    assert_eq!(abs.validate(), Ok(()));
    assert_eq!(spock_ir::Value::Atom(TypeId(0), 2).show(&abs), "p2");
    abs.consts[0].locals.push(Local { name: "x".into(), ty: int, span: Span::default() });
    assert!(abs.validate().unwrap_err().message.contains("abstract constant"));
}

#[test]
fn guarantees_exists_var_and_forall_var_validation_rules() {
    use Temporal::*;
    let mut base = lost_update();
    let bool_ty = base.intern(Type::Bool);
    let int_ty = base.intern(Type::Int);
    let set_bool_ty = base.intern(Type::Set(bool_ty));
    let state_ty = base.intern(Type::Def(base.state));

    // Add a state predicate `fn(self: State, x: Bool) -> Bool` and a step predicate
    // `fn(self: State, next: State, x: Bool, x': Bool) -> Bool`.
    let state_pred = FnId(base.fns.len() as u32);
    base.fns.push(Function {
        name: "state_pred".into(),
        params: 2,
        locals: vec![
            Local { name: "self".into(), ty: state_ty, span: Span::default() },
            Local { name: "x".into(), ty: bool_ty, span: Span::default() },
        ],
        ret: bool_ty,
        body: Expr { kind: ExprKind::Local(LocalId(1)), ty: bool_ty, span: Span::default() },
        recursive: false,
        span: Span::default(),
    });
    let step_pred = FnId(base.fns.len() as u32);
    base.fns.push(Function {
        name: "step_pred".into(),
        params: 4,
        locals: vec![
            Local { name: "self".into(), ty: state_ty, span: Span::default() },
            Local { name: "next".into(), ty: state_ty, span: Span::default() },
            Local { name: "x".into(), ty: bool_ty, span: Span::default() },
            Local { name: "x'".into(), ty: bool_ty, span: Span::default() },
        ],
        ret: bool_ty,
        body: Expr {
            kind: ExprKind::Binary(
                spock_ir::BinOp::Eq,
                Box::new(Expr {
                    kind: ExprKind::Local(LocalId(2)),
                    ty: bool_ty,
                    span: Span::default(),
                }),
                Box::new(Expr {
                    kind: ExprKind::Local(LocalId(3)),
                    ty: bool_ty,
                    span: Span::default(),
                }),
            ),
            ty: bool_ty,
            span: Span::default(),
        },
        recursive: false,
        span: Span::default(),
    });
    let view_fn = FnId(base.fns.len() as u32);
    base.fns.push(Function {
        name: "view_fn".into(),
        params: 1,
        locals: vec![Local { name: "self".into(), ty: state_ty, span: Span::default() }],
        ret: bool_ty,
        body: Expr { kind: ExprKind::Bool(true), ty: bool_ty, span: Span::default() },
        recursive: false,
        span: Span::default(),
    });

    let local_expr =
        |id: LocalId, ty: Ty| Expr { kind: ExprKind::Local(id), ty, span: Span::default() };
    let make_prog = |locals: Vec<Local>, formula: Temporal| {
        let mut p = base.clone();
        p.model.properties =
            vec![Property { name: "p".into(), locals, formula, span: Span::default() }];
        p
    };
    let two_bools = || {
        vec![
            Local { name: "x".into(), ty: bool_ty, span: Span::default() },
            Local { name: "x'".into(), ty: bool_ty, span: Span::default() },
        ]
    };

    // Valid Guarantees.
    let valid_guarantees = Guarantees(
        Box::new(And(vec![State(FnId(0), vec![]), Always(Box::new(Step(MOVES, vec![])))])),
        Box::new(Always(Box::new(State(FnId(0), vec![])))),
    );
    assert_eq!(make_prog(vec![], valid_guarantees.clone()).validate(), Ok(()));

    // Guarantees resets `timed = false` even inside `Always`.
    let untimed_in_guarantees = Always(Box::new(Guarantees(
        Box::new(Step(MOVES, vec![])),
        Box::new(State(FnId(0), vec![])),
    )));
    assert!(
        make_prog(vec![], untimed_in_guarantees)
            .validate()
            .unwrap_err()
            .message
            .contains("needs `always` or `eventually`")
    );

    // Valid ExistsVar and ForallVar using `pre` in State and both `pre`/`post` in Always(Step).
    let valid_body = || {
        And(vec![
            State(state_pred, vec![local_expr(LocalId(0), bool_ty)]),
            Always(Box::new(Step(
                step_pred,
                vec![local_expr(LocalId(0), bool_ty), local_expr(LocalId(1), bool_ty)],
            ))),
        ])
    };
    let valid_exists = ExistsVar {
        pre: LocalId(0),
        post: LocalId(1),
        domain: Domain::Type(bool_ty),
        body: Box::new(valid_body()),
    };
    let valid_forall = ForallVar {
        pre: LocalId(0),
        post: LocalId(1),
        domain: Domain::Type(bool_ty),
        body: Box::new(valid_body()),
    };
    assert_eq!(make_prog(two_bools(), valid_exists.clone()).validate(), Ok(()));
    assert_eq!(make_prog(two_bools(), valid_forall.clone()).validate(), Ok(()));

    // pre == post is rejected.
    let same_pre_post = ExistsVar {
        pre: LocalId(0),
        post: LocalId(0),
        domain: Domain::Type(bool_ty),
        body: Box::new(State(FnId(0), vec![])),
    };
    assert!(
        make_prog(two_bools(), same_pre_post).validate().unwrap_err().message.contains("distinct")
    );

    // Type mismatch between pre and post is rejected.
    let mismatch = vec![
        Local { name: "x".into(), ty: bool_ty, span: Span::default() },
        Local { name: "x'".into(), ty: int_ty, span: Span::default() },
    ];
    assert!(
        make_prog(mismatch, valid_exists.clone())
            .validate()
            .unwrap_err()
            .message
            .contains("same type")
    );

    // Infinite domain is rejected.
    let inf_domain = ExistsVar {
        pre: LocalId(0),
        post: LocalId(1),
        domain: Domain::Type(int_ty),
        body: Box::new(State(FnId(0), vec![])),
    };
    let two_ints = vec![
        Local { name: "x".into(), ty: int_ty, span: Span::default() },
        Local { name: "x'".into(), ty: int_ty, span: Span::default() },
    ];
    assert!(
        make_prog(two_ints, inf_domain).validate().unwrap_err().message.contains("infinitely many")
    );

    // `post` in Temporal::State is rejected.
    let post_in_state = ExistsVar {
        pre: LocalId(0),
        post: LocalId(1),
        domain: Domain::Type(bool_ty),
        body: Box::new(State(state_pred, vec![local_expr(LocalId(1), bool_ty)])),
    };
    assert!(
        make_prog(two_bools(), post_in_state)
            .validate()
            .unwrap_err()
            .message
            .contains("step predicate")
    );

    // `post` in a nested rigid quantifier's Domain::Set is rejected.
    let post_in_domain = ExistsVar {
        pre: LocalId(0),
        post: LocalId(1),
        domain: Domain::Type(bool_ty),
        body: Box::new(All(
            LocalId(2),
            Domain::Set(Expr {
                kind: ExprKind::Set(vec![local_expr(LocalId(1), bool_ty)]),
                ty: set_bool_ty,
                span: Span::default(),
            }),
            Box::new(State(FnId(0), vec![])),
        )),
    };
    let mut three_bools = two_bools();
    three_bools.push(Local { name: "y".into(), ty: bool_ty, span: Span::default() });
    assert!(
        make_prog(three_bools.clone(), post_in_domain)
            .validate()
            .unwrap_err()
            .message
            .contains("cannot depend on a temporal variable")
    );

    // `pre` in a nested temporal quantifier's Domain::Set is rejected.
    let pre_in_nested_domain = ExistsVar {
        pre: LocalId(0),
        post: LocalId(1),
        domain: Domain::Type(bool_ty),
        body: Box::new(ExistsVar {
            pre: LocalId(2),
            post: LocalId(3),
            domain: Domain::Set(Expr {
                kind: ExprKind::Set(vec![local_expr(LocalId(0), bool_ty)]),
                ty: set_bool_ty,
                span: Span::default(),
            }),
            body: Box::new(State(FnId(0), vec![])),
        }),
    };
    let mut four_bools = three_bools;
    four_bools.push(Local { name: "y'".into(), ty: bool_ty, span: Span::default() });
    assert!(
        make_prog(four_bools, pre_in_nested_domain)
            .validate()
            .unwrap_err()
            .message
            .contains("must be constant")
    );

    // Shadowing an already-in-scope local in ExistsVar is rejected.
    let shadow = ExistsVar {
        pre: LocalId(0),
        post: LocalId(1),
        domain: Domain::Type(bool_ty),
        body: Box::new(ExistsVar {
            pre: LocalId(0),
            post: LocalId(1),
            domain: Domain::Type(bool_ty),
            body: Box::new(State(FnId(0), vec![])),
        }),
    };
    assert!(make_prog(two_bools(), shadow).validate().unwrap_err().message.contains("shadows"));

    // Untimed Step inside ExistsVar is rejected.
    let untimed_step = ExistsVar {
        pre: LocalId(0),
        post: LocalId(1),
        domain: Domain::Type(bool_ty),
        body: Box::new(Step(
            step_pred,
            vec![local_expr(LocalId(0), bool_ty), local_expr(LocalId(1), bool_ty)],
        )),
    };
    assert!(
        make_prog(two_bools(), untimed_step)
            .validate()
            .unwrap_err()
            .message
            .contains("needs `always` or `eventually`")
    );

    // Branch/Past/Probability rejected inside Guarantees/ExistsVar.
    let branch_in_g = Guarantees(
        Box::new(Branch(Box::new(BranchFormula::State(FnId(0))))),
        Box::new(State(FnId(0), vec![])),
    );
    assert!(make_prog(vec![], branch_in_g).validate().is_err());

    let past_in_e = ExistsVar {
        pre: LocalId(0),
        post: LocalId(1),
        domain: Domain::Type(bool_ty),
        body: Box::new(Always(Box::new(Past(Box::new(PastFormula::State(FnId(0))))))),
    };
    assert!(make_prog(two_bools(), past_in_e).validate().is_err());

    // Symmetry and view are refused on models with Guarantees/ExistsVar/ForallVar.
    for (locals, formula) in
        [(vec![], valid_guarantees), (two_bools(), valid_exists), (two_bools(), valid_forall)]
    {
        let mut with_sym = make_prog(locals.clone(), formula.clone());
        with_sym.model.symmetry.push(PROC);
        assert!(with_sym.validate().unwrap_err().message.contains("symmetry"));

        let mut with_view = make_prog(locals, formula);
        with_view.model.view = Some(view_fn);
        assert!(with_view.validate().unwrap_err().message.contains("state views"));
    }

    // Deep nesting is rejected cleanly and dropped without overflowing stack.
    let mut deep = State(FnId(0), vec![]);
    for _ in 0..200 {
        deep = Guarantees(Box::new(State(FnId(0), vec![])), Box::new(deep));
    }
    assert!(make_prog(vec![], deep).validate().unwrap_err().message.contains("nested too deeply"));
}

#[test]
fn match_arms_must_be_non_empty_and_exhaustive() {
    let mut p = lost_update();
    let bool_ty = p.intern(Type::Bool);
    let span = Span::default();
    let b = |v| Expr { kind: ExprKind::Bool(v), ty: bool_ty, span };
    let expr_match = |arms| Expr {
        kind: ExprKind::Match { scrutinee: Box::new(b(true)), arms },
        ty: bool_ty,
        span,
    };

    p.fns[0].body = expr_match(vec![(Pattern::Bool(true), b(true))]);
    assert!(
        p.validate().unwrap_err().message.contains("doesn't cover every value"),
        "non-exhaustive expression match must be rejected"
    );

    p.fns[0].body =
        expr_match(vec![(Pattern::Bool(true), b(true)), (Pattern::Bool(false), b(false))]);
    assert_eq!(p.validate(), Ok(()));

    p.fns[0].body = expr_match(Vec::new());
    assert!(
        p.validate().unwrap_err().message.contains("needs an arm"),
        "empty expression match must be rejected"
    );

    p.fns[0].body =
        expr_match(vec![(Pattern::Bool(true), b(true)), (Pattern::Bool(false), b(false))]);
    p.actions[0].body =
        Step::Match { scrutinee: b(true), arms: vec![(Pattern::Bool(true), Step::Stop)] };
    assert!(
        p.validate().unwrap_err().message.contains("doesn't cover every value"),
        "non-exhaustive step match must be rejected"
    );
}
