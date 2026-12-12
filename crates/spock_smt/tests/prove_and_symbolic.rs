//! Integration tests for `spock_smt`: automatic inductive proofs (`prove`) and bounded
//! symbolic checking (`check_symbolic`) cross-checked against `spock_engine`.

use spock_engine::{Options as EngineOptions, Outcome as EngineOutcome, check as engine_check};
use spock_ir::Program;
use spock_smt::{
    ObligationKind, ProveOptions, ProveOutcome, SymbolicOptions, SymbolicOutcome, check_symbolic,
    prove,
};

fn load_inline(source: &str, model: Option<&str>) -> Program {
    spock_types::load_all("test.spock", source, model).expect("valid spec")
}

fn load_inline_abstract(source: &str, model: Option<&str>) -> Program {
    spock_types::load_abstract("test.spock", source, model).expect("valid abstract spec")
}

fn load_spec(file: &str, model: Option<&str>) -> Program {
    let path = format!("{}/../../specs/{file}", env!("CARGO_MANIFEST_DIR"));
    let source = std::fs::read_to_string(&path).expect("read spec");
    spock_types::load_all(&path, &source, model).expect("load spec")
}

#[test]
fn proves_tcommit_directly() {
    let program = load_spec("tcommit.spock", Some("three_rms"));
    let report = prove(&program, &ProveOptions::default());
    assert_eq!(report.outcome, ProveOutcome::Proved, "{report:#?}");
    assert!(report.obligations > 0);
    assert_eq!(report.proved, report.obligations);
    assert!(report.proved_total_maps.contains(&"rm_state".to_owned()), "{report:?}");
}

#[test]
fn proves_simple_allocator_without_proof_script() {
    let program = load_spec("simple_allocator.spock", None);
    let report = prove(&program, &ProveOptions::default());
    assert_eq!(report.outcome, ProveOutcome::Proved, "{report:#?}");
    assert_eq!(report.proved, report.obligations);
}

#[test]
fn proves_ewd840_safety_and_refinement() {
    let program = load_spec("ewd840.spock", Some("ring_of_3"));
    let report = prove(&program, &ProveOptions::default());
    assert_eq!(report.outcome, ProveOutcome::Proved, "{report:#?}");
    assert_eq!(report.proved, report.obligations);
    assert!(report.proved_total_maps.contains(&"active".to_owned()));
    assert!(report.proved_total_maps.contains(&"color".to_owned()));
}

#[test]
fn proves_two_phase_inductive_invariant_and_catches_weakened_invariant_with_cti() {
    let spec = r#"
type RM;

type RMState =
    | Working
    | Prepared
    | Committed
    | Aborted

type TMState =
    | Init
    | Done { committed: Bool }

type Message =
    | PreparedMsg { rm: RM }
    | Commit
    | Abort

struct State {
    rm_state: Map<RM, RMState>,
    tm_state: TMState,
    tm_prepared: Set<RM>,
    msgs: Set<Message>,
}

impl State {
    action init() -> State {
        State { rm_state: {rm -> Working for rm: RM}, tm_state: Init, tm_prepared: {}, msgs: {}, }
    }

    action tm_rcv_prepared(self, rm: RM) -> State {
        require self.tm_state == Init && PreparedMsg { rm } in self.msgs;
        Self {
            ..self,
            tm_prepared: self.tm_prepared | {rm},
        }
    }

    action tm_commit(self) -> State {
        require self.tm_state == Init
        && all rm: RM {
            rm in self.tm_prepared
        };
        Self {
            ..self,
            tm_state: Done { committed: true },
            msgs: self.msgs | {Commit},
        }
    }

    action tm_abort(self) -> State {
        require self.tm_state == Init;
        Self {
            ..self,
            tm_state: Done { committed: false },
            msgs: self.msgs | {Abort},
        }
    }

    action rm_prepare(self, rm: RM) -> State {
        require self.rm_state[rm] == Working;
        Self {
            ..self,
            rm_state: self.rm_state.update(rm, Prepared),
            msgs: self.msgs | {PreparedMsg { rm }},
        }
    }

    action rm_choose_to_abort(self, rm: RM) -> State {
        require self.rm_state[rm] == Working;
        Self {
            ..self,
            rm_state: self.rm_state.update(rm, Aborted),
        }
    }

    action rm_rcv_commit(self, rm: RM) -> State {
        require Commit in self.msgs;
        Self {
            ..self,
            rm_state: self.rm_state.update(rm, Committed),
        }
    }

    action rm_rcv_abort(self, rm: RM) -> State {
        require Abort in self.msgs;
        Self {
            ..self,
            rm_state: self.rm_state.update(rm, Aborted),
        }
    }

    action next(self) -> State {
        any {
            self.tm_commit(),
            self.tm_abort(),
            any rm: RM {
                self.tm_rcv_prepared(rm),
                self.rm_prepare(rm),
                self.rm_choose_to_abort(rm),
                self.rm_rcv_commit(rm),
                self.rm_rcv_abort(rm),
            },
        }
    }

    fn consistent(self) -> Bool {
        all rm1: RM,
        rm2: RM {
            !(self.rm_state[rm1] == Aborted && self.rm_state[rm2] == Committed)
        }
    }

    fn ind_inv(self) -> Bool {
        !(Commit in self.msgs && Abort in self.msgs)
        && (self.tm_state == Init ==> !(Commit in self.msgs) && !(Abort in self.msgs))
        && (self.tm_state == Done { committed: true } ==> Commit in self.msgs)
        && (self.tm_state == Done { committed: false } ==> Abort in self.msgs)
        && all rm: RM {
            rm in self.tm_prepared ==> PreparedMsg { rm } in self.msgs
        }
        && all rm: RM {
            PreparedMsg { rm } in self.msgs ==> self.rm_state[rm] != Working
        }
        && all rm: RM {
            self.rm_state[rm] == Committed ==> Commit in self.msgs
        }
        && (
            Commit in self.msgs
            ==> all rm: RM {
                PreparedMsg { rm } in self.msgs
            }
        )
        && all rm: RM {
            self.rm_state[rm] == Aborted
            ==> (Abort in self.msgs || !(PreparedMsg { rm } in self.msgs))
        }
    }
}

model full {
    type RM = {r1, r2, r3};
    init = State::init;
    next = State::next;
    invariants = [State::consistent];
    inductive = [State::ind_inv];
}

model weak {
    type RM = {r1, r2, r3};
    init = State::init;
    next = State::next;
    invariants = [State::consistent];
}
"#;
    let full = load_inline(spec, Some("full"));
    let ok = prove(&full, &ProveOptions::default());
    assert_eq!(ok.outcome, ProveOutcome::Proved, "{ok:#?}");

    // Without the inductive strengthening, `consistent` alone is not inductive: Z3 returns a CTI.
    let weak = load_inline(spec, Some("weak"));
    let bad = prove(&weak, &ProveOptions::default());
    assert_eq!(bad.outcome.exit_code(), 12);
    let ProveOutcome::Failed { failures } = bad.outcome else {
        panic!("expected Failed, got {:?}", bad.outcome);
    };
    assert!(!failures.is_empty());
    assert!(failures[0].cti.pre.is_some());
    assert!(failures[0].cti.post.is_some());
}

#[test]
fn catches_contradictory_assumptions_as_vacuous() {
    let spec = r#"
const N: Int;
fn bad_assume() -> Bool { N > 5 && N < 3 }
struct State { x: Int }
impl State {
    action init() -> State { State { x: 0 } }
    action next(self) -> State { self }
    fn impossible(self) -> Bool { self.x == 999 }
}
model m {
    const N = 4;
    init = State::init;
    next = State::next;
    assumptions = [bad_assume];
    invariants = [State::impossible];
}
"#;
    let program = load_inline(spec, None);
    let report = prove(&program, &ProveOptions::default());
    assert_eq!(report.outcome.exit_code(), 10);
    let ProveOutcome::Failed { failures } = report.outcome else {
        panic!("expected vacuity failure, got {:?}", report.outcome);
    };
    assert_eq!(failures[0].kind, ObligationKind::Vacuity);
}

#[test]
fn proves_and_disproves_step_properties() {
    let spec = r#"
const ALLOW_DEC: Bool;
struct State { x: Int }
impl State {
    action init() -> State { State { x: 0 } }
    action inc(self) -> State { State { x: self.x + 1 } }
    action dec(self) -> State { require ALLOW_DEC; State { x: self.x - 1 } }
    action stay(self) -> State { self }
    action next(self) -> State { any { self.inc(), self.dec(), self.stay() } }
    fn monotone(self, next: State) -> Bool { next.x > self.x }
}
model ok {
    const ALLOW_DEC = false;
    init = State::init;
    next = State::next;
    step_properties = [State::monotone];
}
model bad {
    ..ok;
    const ALLOW_DEC = true;
}
"#;
    // `stay` is a stutter so it satisfies `[][monotone]_vars`; `inc` increases `x`.
    let r = prove(&load_inline(spec, Some("ok")), &ProveOptions::default());
    assert_eq!(r.outcome, ProveOutcome::Proved, "{r:#?}");

    // `dec` violates `monotone` (exit 13).
    let r = prove(&load_inline(spec, Some("bad")), &ProveOptions::default());
    assert_eq!(r.outcome.exit_code(), 13, "{r:#?}");
    let ProveOutcome::Failed { failures } = r.outcome else {
        panic!("expected Failed, got {:?}", r.outcome);
    };
    assert_eq!(failures[0].kind, ObligationKind::StepProperty);
}

#[test]
fn symbolic_checking_matches_explicit_engine_shortest_counterexample_depths() {
    for (file, model) in [
        ("lost_update.spock", Some("two_procs")),
        ("die_hard.spock", Some("die_hard")),
        ("hanoi.spock", Some("three_disks")),
    ] {
        let program = load_spec(file, model);
        let explicit = engine_check(
            &program,
            &EngineOptions {
                workers: 2,
                progress: false,
                max_distinct: Some(100_000),
                ..EngineOptions::default()
            },
        );
        let EngineOutcome::InvariantViolated { name: exp_name, trace: exp_trace } =
            explicit.outcome
        else {
            panic!("{file}: expected InvariantViolated from explicit engine");
        };
        let steps = exp_trace.len() - 1;

        // At depth `steps - 1`, no violation can exist.
        let before = check_symbolic(
            &program,
            &SymbolicOptions { depth: steps - 1, ..SymbolicOptions::default() },
        );
        assert_eq!(before.outcome, SymbolicOutcome::Ok, "{file} at depth {}", steps - 1);

        // At exact depth `steps`, symbolic checking must find the same invariant violation.
        let exact = check_symbolic(
            &program,
            &SymbolicOptions { depth: steps, ..SymbolicOptions::default() },
        );
        let SymbolicOutcome::InvariantViolated { name, trace } = exact.outcome else {
            panic!("{file} at depth {steps}: expected InvariantViolated, got {:?}", exact.outcome);
        };
        assert_eq!(name, exp_name, "{file}");
        assert_eq!(trace.len(), exp_trace.len(), "{file}");
    }
}

#[test]
fn symbolic_checking_handles_unbounded_integers() {
    let spec = r#"
struct State { x: Int }
impl State {
    action init() -> State { State { x: 0 } }
    action jump(self) -> State { State { x: self.x + 1000000 } }
    action next(self) -> State { self.jump() }
    fn small(self) -> Bool { self.x < 5000000 }
}
model m {
    init = State::init;
    next = State::next;
    invariants = [State::small];
}
"#;
    let program = load_inline(spec, None);
    let r = check_symbolic(&program, &SymbolicOptions { depth: 6, ..SymbolicOptions::default() });
    let SymbolicOutcome::InvariantViolated { name, trace } = r.outcome else {
        panic!("expected InvariantViolated, got {:?}", r.outcome);
    };
    assert_eq!(name, "State::small");
    assert_eq!(trace.len(), 6);
    assert_eq!(trace.last().unwrap().fields, vec![spock_ir::Value::Int(5_000_000)]);
}

#[test]
fn rejects_out_of_range_intermediate_expressions_in_prove() {
    let spec = r#"
struct State { s: Set<0..=3>, m: Map<0..=3, Int> }
impl State {
    action init() -> State { State { s: {0}, m: {0 -> 0} } }
    action next(self) -> State { self }
    fn len_union(self) -> Bool { (self.s | {7}).len() == self.s.len() }
    fn eq_union(self) -> Bool { (self.s | {7}) == self.s }
    fn len_update(self) -> Bool { self.m.update(9, 1).len() == self.m.len() }
    fn max_union(self) -> Bool { (self.s | {7}).max() <= 3 }
    fn sub_union(self) -> Bool { (self.s | {7}) <= {0, 1, 2, 3} }
}
model len_union { init = State::init; next = State::next; invariants = [State::len_union]; }
model eq_union { ..len_union; invariants = [State::eq_union]; }
model len_update { ..len_union; invariants = [State::len_update]; }
model max_union { ..len_union; invariants = [State::max_union]; }
model sub_union { ..len_union; invariants = [State::sub_union]; }
"#;
    for model in ["len_union", "eq_union", "len_update", "max_union", "sub_union"] {
        let program = load_inline(spec, Some(model));
        let r = prove(&program, &ProveOptions::default());
        assert!(
            matches!(r.outcome, ProveOutcome::Failed { .. }),
            "model {model} must fail, got {r:#?}"
        );
    }
}

#[test]
fn subsets_fast_path_is_sound_on_range_types() {
    let spec = r#"
type Node = 0..=3;
const NODES: Set<Node> = { n for n: Node };
struct State { s: Set<Node> }
impl State {
    action init() -> State { State { s: {0, 1} } }
    action init_any() -> State { any c in NODES.subsets() { require c.len() == 2; State { s: c } } }
    action next(self) -> State { self }
    fn has_seven(self) -> Bool { exists c in self.s.subsets() { 7 in c } }
    fn ok(self) -> Bool { true }
}
model m { init = State::init; next = State::next; invariants = [State::has_seven]; }
model sym { init = State::init_any; next = State::next; invariants = [State::ok]; }
"#;
    let r = prove(&load_inline(spec, Some("m")), &ProveOptions::default());
    assert!(matches!(r.outcome, ProveOutcome::Failed { .. }), "m must fail, got {r:#?}");

    let r = check_symbolic(
        &load_inline(spec, Some("sym")),
        &SymbolicOptions { depth: 2, ..SymbolicOptions::default() },
    );
    assert_eq!(r.outcome, SymbolicOutcome::Ok, "sym must not emit spurious type violation");

    let bcast = load_spec("bcast_byz.spock", Some("four"));
    let r = check_symbolic(&bcast, &SymbolicOptions { depth: 2, ..SymbolicOptions::default() });
    assert_eq!(r.outcome, SymbolicOutcome::Ok, "bcast_byz::four must not fail spuriously");
}

#[test]
fn deterministic_choose_matches_engine_in_enabled_and_symbolic() {
    let enabled_spec = r#"
type Node;
const FIRST: Node;
struct State { s: Set<Node>, flag: Bool }
impl State {
    action init() -> State { State { s: { n for n: Node }, flag: false } }
    action act(self) -> State {
        let n = choose x in self.s { true };
        require n != FIRST;
        Self { ..self, flag: true }
    }
    action next(self) -> State { any { self.act(), Self { ..self, flag: !self.flag } } }
    fn can_act(self) -> Bool { enabled(self.act()) }
}
model m {
    type Node = {n1, n2};
    const FIRST = n1;
    init = State::init;
    next = State::next;
    invariants = [State::can_act];
}
"#;
    let r = prove(&load_inline(enabled_spec, None), &ProveOptions::default());
    assert!(
        matches!(r.outcome, ProveOutcome::Failed { .. }),
        "enabled(act) must evaluate deterministic choose, got {r:#?}"
    );

    let sym_spec = r#"
type Node;

const FIRST: Node;

struct State {
    s: Set<Node>,
    last: Option<Node>,
}

impl State {
    action init() -> State {
        State { s: {n for n: Node}, last: None }
    }

    action pick(self) -> State {
        Self {
            ..self,
            last:
                Some(
                    choose x in self.s {
                        true
                    }
                ),
        }
    }

    fn picks_least(self) -> Bool {
        self.last == None || self.last == Some(FIRST)
    }
}

model m {
    type Node = {n1, n2};
    const FIRST = n1;
    init = State::init;
    next = State::pick;
    invariants = [State::picks_least];
}
"#;
    let r = check_symbolic(
        &load_inline(sym_spec, None),
        &SymbolicOptions { depth: 3, ..SymbolicOptions::default() },
    );
    assert_eq!(r.outcome, SymbolicOutcome::Ok);
}

#[test]
fn symbolic_enforces_state_and_step_constraints() {
    let spec = r#"
struct State { x: Int }
impl State {
    action init() -> State { State { x: 0 } }
    action next(self) -> State { Self { x: self.x + 1 } }
    fn lt5(self) -> Bool { self.x < 5 }
    fn lt6(self) -> Bool { self.x < 6 }
    fn small_step(self, next: State) -> Bool { next.x < 5 }
}
model c5 { init = State::init; next = State::next; constraints = [State::lt5]; invariants = [State::lt5]; }
model c6 { ..c5; invariants = [State::lt6]; }
model sc5 { init = State::init; next = State::next; step_constraints = [State::small_step]; invariants = [State::lt5]; }
"#;
    let r6 = check_symbolic(
        &load_inline(spec, Some("c6")),
        &SymbolicOptions { depth: 8, ..SymbolicOptions::default() },
    );
    assert_eq!(r6.outcome, SymbolicOutcome::Ok);

    for model in ["c5", "sc5"] {
        let r = check_symbolic(
            &load_inline(spec, Some(model)),
            &SymbolicOptions { depth: 8, ..SymbolicOptions::default() },
        );
        let SymbolicOutcome::InvariantViolated { name, trace } = r.outcome else {
            panic!("{model}: expected InvariantViolated, got {:?}", r.outcome);
        };
        assert_eq!(name, "State::lt5");
        assert_eq!(trace.len(), 6);
    }
}

#[test]
fn skolems_inside_helpers_lets_quantifiers_and_comprehensions_prove_cleanly() {
    let helpers = r#"
fn least(s: Set<Int>) -> Int { s.min() }
fn pick(s: Set<Int>) -> Int { choose v in s { v > 0 } }
struct State { s: Set<Int> }
impl State {
    action init() -> State { State { s: {1, 2} } }
    action next(self) -> State { self }
    fn a(self) -> Bool { !self.s.is_empty() && least(self.s) >= 1 }
    fn b(self) -> Bool { pick(self.s) >= 1 }
}
model a { init = State::init; next = State::next; invariants = [State::a]; }
model b { ..a; invariants = [State::b]; }
"#;
    for model in ["a", "b"] {
        let r = prove(&load_inline(helpers, Some(model)), &ProveOptions::default());
        assert_eq!(r.outcome, ProveOutcome::Proved, "helper model {model}: {r:#?}");
    }

    let binders = r#"
struct State { s: Set<Int> }
impl State {
    action init() -> State { State { s: {1, 2, 3} } }
    action next(self) -> State { self }
    fn in_quant(self) -> Bool { all x in self.s { (choose y in self.s { y >= x }) >= x } }
    fn in_let(self) -> Bool { let k = 2; (choose y in self.s { y >= k }) >= k }
    fn in_set(self) -> Bool { { (choose y in self.s { y >= x }) for x in self.s } == self.s }
}
model q { init = State::init; next = State::next; invariants = [State::in_quant]; }
model l { init = State::init; next = State::next; invariants = [State::in_let]; }
model c { init = State::init; next = State::next; invariants = [State::in_set]; }
"#;
    for model in ["q", "l", "c"] {
        let r = prove(&load_inline(binders, Some(model)), &ProveOptions::default());
        assert_eq!(r.outcome, ProveOutcome::Proved, "binder model {model}: {r:#?}");
    }
}

#[test]
fn erased_range_sorts_avoid_tuple_and_option_sort_mismatches() {
    let spec = r#"
struct State { t: (Bool, 0..=1), m: Map<Bool, 0..=3> }
impl State {
    action init() -> State { State { t: (true, 0), m: { true -> 1, false -> 2 } } }
    action next(self) -> State { Self { t: (!self.t.0, 1 - self.t.1), m: self.m.update(true, 3) } }
    fn ok(self) -> Bool { self.t.1 <= 1 }
}
model m { init = State::init; next = State::next; invariants = [State::ok]; }
"#;
    let r = prove(&load_inline(spec, None), &ProveOptions::default());
    assert_eq!(r.outcome, ProveOutcome::Proved, "{r:#?}");

    for (file, model) in [("alternating_bit.spock", "two_data"), ("paxos.spock", "one_acceptor")] {
        let r = check_symbolic(
            &load_spec(file, Some(model)),
            &SymbolicOptions { depth: 2, ..SymbolicOptions::default() },
        );
        assert_eq!(r.outcome, SymbolicOutcome::Ok, "{file} ({model})");
    }
}

#[test]
fn decodes_lambda_arrays_and_sorts_sets_and_maps_deterministically() {
    use spock_ir::Value;

    let spec = r#"
struct State { s: Set<Int>, m: Map<Int, Int>, n: Int }
impl State {
    action init() -> State { State { s: 0..=5, m: { k -> k * 2 for k in 0..=3 }, n: 0 } }
    action next(self) -> State { self }
    fn never(self) -> Bool { self.n == 1 }
}
model m { init = State::init; next = State::next; invariants = [State::never]; deadlock = false; }
"#;
    let r = prove(&load_inline(spec, None), &ProveOptions::default());
    let ProveOutcome::Failed { failures } = r.outcome else {
        panic!("expected Failed, got {r:#?}");
    };
    let post = failures[0].cti.post.as_ref().expect("decoded initial state");
    assert_eq!(
        post.fields[0],
        Value::Set((0..=5).map(Value::Int).collect()),
        "lambda Set<Int> must decode non-empty and sorted"
    );
    assert_eq!(
        post.fields[1],
        Value::Map((0..=3).map(|k| (Value::Int(k), Value::Int(k * 2))).collect()),
        "lambda Map<Int, Int> must decode non-empty and sorted"
    );
}

#[test]
fn not_eventually_state_property_is_disproved() {
    let spec = r#"
struct State {
    x: Int,
}

impl State {
    action init() -> State {
        State { x: 0 }
    }

    action next(self) -> State {
        require self.x < 3;
        Self { x: self.x + 1 }
    }

    fn never_two() -> Temporal {
        !eventually(fn(s: State) { s.x == 2 })
    }
}

model m {
    init = State::init;
    next = State::next;
    deadlock = false;
    properties = [State::never_two];
}
"#;
    let program = load_inline(spec, None);
    let r = prove(&program, &ProveOptions::default());
    assert!(matches!(r.outcome, ProveOutcome::Failed { .. }), "prove must fail: {r:#?}");

    let r = check_symbolic(&program, &SymbolicOptions { depth: 4, ..SymbolicOptions::default() });
    assert!(
        matches!(r.outcome, SymbolicOutcome::InvariantViolated { .. }),
        "symbolic must find violation: {r:#?}"
    );
}

#[test]
fn epr_never_falsely_proves_underbounded_or_forall_exists_specs() {
    let h1 = r#"
type Node;
const A: Node;
const B: Node;
struct State { r: Set<(Node, Node)> }
impl State {
    action init() -> State {
        any y: Node { require y != A && y != B; State { r: {(A, y)} } }
    }
    action del(self) -> State { Self { r: {} } }
    fn irreflexive(self) -> Bool { all p in self.r { p.0 != p.1 } }
    fn a_has_successor(self) -> Bool { A in { p.0 for p in self.r } }
    fn nothing_into_b(self) -> Bool { all p in self.r { p.1 != B } }
}
fn distinct() -> Bool { A != B }
model every {
    assumptions = [distinct];
    init = State::init;
    next = State::del;
    deadlock = false;
    invariants = [State::irreflexive, State::a_has_successor, State::nothing_into_b];
}
"#;
    let r = prove(&load_inline_abstract(h1, Some("every")), &ProveOptions::default());
    assert_ne!(r.outcome, ProveOutcome::Proved, "h1 must never be proved: {r:#?}");

    let h2 = r#"
type Node;
struct State { r: Set<(Node, Node)>, on: Bool }
impl State {
    action init() -> State {
        any x: Node { any y: Node { any z: Node {
            require x != y && y != z && x != z;
            State { r: {(x, y), (y, z), (z, x)}, on: false }
        } } }
    }
    action turn_on(self) -> State {
        require self.total() && self.irreflexive() && self.asymmetric();
        Self { ..self, on: true }
    }
    fn total(self) -> Bool {
        { x for x: Node if exists y: Node { (x, y) in self.r } } == { n for n: Node }
    }
    fn irreflexive(self) -> Bool { all p in self.r { p.0 != p.1 } }
    fn asymmetric(self) -> Bool { all p in self.r { !((p.1, p.0) in self.r) } }
    fn off(self) -> Bool { !self.on }
}
model every { init = State::init; next = State::turn_on; deadlock = false; invariants = [State::off]; }
"#;
    let h3 = r#"
type Node;
struct State { r: Set<(Node, Node)>, on: Bool }
impl State {
    action init() -> State {
        any x: Node { any y: Node { any z: Node {
            require x != y && y != z && x != z;
            State { r: {(x, y), (y, z), (z, x)}, on: false }
        } } }
    }
    action turn_on(self) -> State {
        require self.total() && self.irreflexive() && self.asymmetric();
        Self { ..self, on: true }
    }
    fn total(self) -> Bool {
        let succ = { x for x: Node if exists y: Node { (x, y) in self.r } };
        all n: Node { n in succ }
    }
    fn irreflexive(self) -> Bool { all p in self.r { p.0 != p.1 } }
    fn asymmetric(self) -> Bool { all p in self.r { !((p.1, p.0) in self.r) } }
    fn off(self) -> Bool { !self.on }
}
model every { init = State::init; next = State::turn_on; deadlock = false; invariants = [State::off]; }
"#;
    let h4 = r#"
type Node;
struct State { r: Set<(Node, Node)>, on: Bool }
fn covers(s: Set<Node>) -> Bool { all n: Node { n in s } }
impl State {
    action init() -> State {
        any x: Node { any y: Node { any z: Node {
            require x != y && y != z && x != z;
            State { r: {(x, y), (y, z), (z, x)}, on: false }
        } } }
    }
    action turn_on(self) -> State {
        require covers({ x for x: Node if exists y: Node { (x, y) in self.r } });
        require all p in self.r { p.0 != p.1 && !((p.1, p.0) in self.r) };
        Self { ..self, on: true }
    }
    fn off(self) -> Bool { !self.on }
}
model every { init = State::init; next = State::turn_on; deadlock = false; invariants = [State::off]; }
"#;
    let h5_quant_domain = r#"
type Node;
struct State { r: Set<(Node, Node)>, on: Bool }
impl State {
    action init() -> State {
        any x: Node { any y: Node { any z: Node {
            require x != y && y != z && x != z;
            State { r: {(x, y), (y, z), (z, x)}, on: false }
        } } }
    }
    action turn_on(self) -> State {
        require all x in { a for a: Node if !(exists y: Node { (a, y) in self.r }) } { false };
        require all p in self.r { p.0 != p.1 && !((p.1, p.0) in self.r) };
        Self { ..self, on: true }
    }
    fn off(self) -> Bool { !self.on }
}
model every { init = State::init; next = State::turn_on; deadlock = false; invariants = [State::off]; }
"#;
    for (label, src) in [
        ("h2_set_equality", h2),
        ("h3_let", h3),
        ("h4_call", h4),
        ("h5_quant_domain", h5_quant_domain),
    ] {
        let r = prove(&load_inline_abstract(src, Some("every")), &ProveOptions::default());
        assert_ne!(
            r.outcome,
            ProveOutcome::Proved,
            "{label} has a 3-node counterexample and must NEVER be proved: {r:#?}"
        );
    }
}

#[test]
fn differential_epr_soundness_against_explicit_engine_sizes_1_to_4() {
    // Systematic grid of relational specs (including subtle combinations of `SetOf`, `==`, `<=`,
    // `let`, helpers, and quantifiers). Whenever `prove` returns `Proved`, `spock_engine::check`
    // MUST pass on every finite instantiation of size 1, 2, 3, and 4.
    let templates = [
        // 1. Safe: monotone subset preservation.
        (
            "State { a: Set<Node>, b: Set<Node> }",
            "State { a: {}, b: {} }",
            "any x: Node { Self { a: self.a | {x}, b: self.b | {x} } }",
            "self.a <= self.b",
            true,
        ),
        // 2. Buggy: removes from `b` without removing from `a`.
        (
            "State { a: Set<Node>, b: Set<Node> }",
            "any x: Node { State { a: {x}, b: {x} } }",
            "any x: Node { Self { ..self, b: self.b - {x} } }",
            "self.a <= self.b",
            false,
        ),
        // 3. Buggy: 3-node distinctness needed in comprehension over relation.
        (
            "State { r: Set<(Node, Node)>, bad: Bool }",
            "any x: Node { any y: Node { any z: Node { require x != y && y != z && x != z; State { r: {(x, y), (y, z)}, bad: false } } } }",
            "require exists a: Node { exists b: Node { (a, b) in self.r && b in { p.0 for p in self.r } && a != b } }; Self { ..self, bad: true }",
            "!self.bad",
            false,
        ),
        // 4. Safe: map tracks membership of set.
        (
            "State { s: Set<Node>, m: Map<Node, Bool> }",
            "State { s: {}, m: { n -> false for n: Node } }",
            "any x: Node { Self { s: self.s | {x}, m: self.m.update(x, true) } }",
            "all n: Node { (n in self.s) == self.m[n] }",
            true,
        ),
        // 5. Buggy: comprehension equality hides 2-node witness.
        (
            "State { s: Set<Node>, bad: Bool }",
            "any x: Node { any y: Node { require x != y; State { s: {x}, bad: false } } }",
            "require self.s != { n for n: Node } && self.s != {}; Self { ..self, bad: true }",
            "!self.bad",
            false,
        ),
        // 6. Buggy: `let`-bound comprehension over `self.r`.
        (
            "State { r: Set<(Node, Node)>, bad: Bool }",
            "any x: Node { any y: Node { require x != y; State { r: {(x, y)}, bad: false } } }",
            "let dom = { p.0 for p in self.r }; let cod = { p.1 for p in self.r }; require dom != cod; Self { ..self, bad: true }",
            "!self.bad",
            false,
        ),
    ];

    let atoms_for =
        |n: usize| -> String { (1..=n).map(|i| format!("n{i}")).collect::<Vec<_>>().join(", ") };

    for (idx, (fields, init, next, inv, expect_proved)) in templates.iter().enumerate() {
        let mut src = format!(
            "type Node;\n\
             struct {fields}\n\
             impl State {{\n\
                 action init() -> State {{ {init} }}\n\
                 action next(self) -> State {{ {next} }}\n\
                 fn inv(self) -> Bool {{ {inv} }}\n\
             }}\n\
             model every {{ init = State::init; next = State::next; deadlock = false; invariants = [State::inv]; }}\n"
        );
        for n in 1..=4 {
            src.push_str(&format!(
                "model m{n} {{ type Node = {{{}}}; init = State::init; next = State::next; deadlock = false; invariants = [State::inv]; }}\n",
                atoms_for(n)
            ));
        }

        let proved_res =
            prove(&load_inline_abstract(&src, Some("every")), &ProveOptions::default());
        if *expect_proved {
            assert_eq!(proved_res.outcome, ProveOutcome::Proved, "case {idx} should prove");
        }
        if proved_res.outcome == ProveOutcome::Proved {
            for n in 1..=4 {
                let prog = load_inline(&src, Some(&format!("m{n}")));
                let chk = engine_check(
                    &prog,
                    &EngineOptions {
                        workers: 2,
                        progress: false,
                        max_distinct: Some(50_000),
                        ..EngineOptions::default()
                    },
                );
                assert_eq!(
                    chk.outcome,
                    EngineOutcome::Ok,
                    "SOUNDNESS VIOLATION on case {idx} at size {n}: prove said Proved but engine found {:?}",
                    chk.outcome
                );
            }
        }
    }
}

#[test]
fn non_incremental_reset_avoids_z3_push_unsat_bug() {
    // Regression for Z3 5.4.1 returning `unsat` inside `(push 1)` for a satisfiable 1-element
    // model on a datatype holding `(Array U Bool)` + `Option<U>`.
    let spec = r#"
type Node;
const A: Node;
struct State { s: Set<Node>, o: Option<Node> }
impl State {
    action init() -> State { State { s: { n for n: Node }, o: Some(A) } }
    action next(self) -> State { self }
    fn two(self) -> Bool { exists v in self.s { self.s != {v} } }
}
model every { init = State::init; next = State::next; deadlock = false; invariants = [State::two]; }
"#;
    let prog = load_inline_abstract(spec, Some("every"));
    let pr = prove(&prog, &ProveOptions::default());
    assert!(
        matches!(pr.outcome, ProveOutcome::Failed { .. }),
        "prove must find 1-node CTI, got {pr:#?}"
    );
    let sr = check_symbolic(&prog, &SymbolicOptions { depth: 0, ..SymbolicOptions::default() });
    assert!(
        matches!(sr.outcome, SymbolicOutcome::InvariantViolated { .. }),
        "symbolic depth 0 must find 1-node violation, got {sr:#?}"
    );
}

#[test]
fn audit6_p0_h_state_typed_let_and_helper_never_trust_typeok() {
    let spec = r#"
struct State { s: Set<0..=3> }
impl State {
    action init() -> State { State { s: {0} } }
    action next(self) -> State { self }
    fn same_len(self) -> Bool { let t = Self { s: self.s | {7} }; t.s.len() == self.s.len() }
    fn same_set(self) -> Bool { let t = Self { s: self.s | {7} }; t.s == self.s }
    fn small_max(self) -> Bool { let t = Self { s: self.s | {7} }; t.s.max() <= 3 }
}
fn count(t: State) -> Int { t.s.len() }
impl State {
    fn via_helper(self) -> Bool { count(Self { s: self.s | {7} }) == self.s.len() }
}
model len { init = State::init; next = State::next; invariants = [State::same_len]; }
model eq { init = State::init; next = State::next; invariants = [State::same_set]; }
model max { init = State::init; next = State::next; invariants = [State::small_max]; }
model helper { init = State::init; next = State::next; invariants = [State::via_helper]; }
"#;
    for model in ["len", "eq", "max", "helper"] {
        let prog = load_inline(spec, Some(model));
        let pr = prove(&prog, &ProveOptions::default());
        assert_ne!(pr.outcome, ProveOutcome::Proved, "model {model}: must not falsely prove");
        let sr = check_symbolic(&prog, &SymbolicOptions { depth: 1, ..SymbolicOptions::default() });
        assert_ne!(sr.outcome, SymbolicOutcome::Ok, "model {model}: symbolic must not say ok");
    }
}

#[test]
fn audit6_p0_i_and_p1_g_exact_len_in_enabled_and_guards() {
    let en_spec = r#"
struct State { s: Set<0..=3>, n: 0..=1 }
impl State {
    action init() -> State { State { s: {0}, n: 0 } }
    action act_set(self) -> State { require (self.s | {7}).len() > 10; Self { ..self, n: 1 } }
    action act_map(self) -> State { require (self.m2()).len() > 10; Self { ..self, n: 1 } }
    fn m2(self) -> Map<0..=3, Bool> { { k -> true for k in self.s | {7} } }
    action grow(self) -> State { any v: 0..=3 { Self { ..self, s: self.s | {v} } } }
    action next(self) -> State { any { self.act_set(), self.act_map(), self.grow() } }
    fn can_set(self) -> Bool { enabled(self.act_set()) }
    fn can_map(self) -> Bool { enabled(self.act_map()) }
    fn stays_zero(self) -> Bool { self.n == 0 }
    fn small_len(self) -> Bool { (self.s | {7}).len() <= 5 }
}
model bad_set { init = State::init; next = State::next; deadlock = false; invariants = [State::can_set]; }
model bad_map { init = State::init; next = State::next; deadlock = false; invariants = [State::can_map]; }
model ok_zero { init = State::init; next = State::next; deadlock = false; invariants = [State::stays_zero]; }
model ok_small { init = State::init; next = State::next; deadlock = false; invariants = [State::small_len]; }
"#;
    for bad in ["bad_set", "bad_map"] {
        let prog = load_inline(en_spec, Some(bad));
        let pr = prove(&prog, &ProveOptions::default());
        assert!(matches!(pr.outcome, ProveOutcome::Failed { .. }), "{bad}: {pr:#?}");
        let sr = check_symbolic(&prog, &SymbolicOptions { depth: 1, ..SymbolicOptions::default() });
        assert!(matches!(sr.outcome, SymbolicOutcome::InvariantViolated { .. }), "{bad}: {sr:#?}");
    }
    for ok in ["ok_zero", "ok_small"] {
        let prog = load_inline(en_spec, Some(ok));
        let pr = prove(&prog, &ProveOptions::default());
        assert_eq!(pr.outcome, ProveOutcome::Proved, "{ok}: {pr:#?}");
        let sr = check_symbolic(&prog, &SymbolicOptions { depth: 3, ..SymbolicOptions::default() });
        assert_eq!(sr.outcome, SymbolicOutcome::Ok, "{ok}: {sr:#?}");
    }
}

#[test]
fn audit6_p0_j_abstract_sort_decide_all_caught_in_bmc_and_prove() {
    // Regression for Z3 5.4.1 wrong-unsat on disjunctive constructor equalities over abstract
    // sorts with no `(push)`/`(pop)`.
    let spec = r#"
type Node;
struct State { heard: Set<Node>, decided: Bool }
impl State {
    action init() -> State { State { heard: {}, decided: false } }
    action hear(self) -> State { any n: Node { Self { ..self, heard: self.heard | {n} } } }
    action decide(self) -> State { require self.heard == { n for n: Node }; Self { ..self, decided: true } }
    action next(self) -> State { any { self.hear(), self.decide() } }
    fn undecided(self) -> Bool { !self.decided }
}
model every { init = State::init; next = State::next; deadlock = false; invariants = [State::undecided]; }
"#;
    let prog = load_inline_abstract(spec, Some("every"));
    let pr = prove(&prog, &ProveOptions::default());
    assert!(matches!(pr.outcome, ProveOutcome::Failed { .. }), "prove: {pr:#?}");
    let sr = check_symbolic(&prog, &SymbolicOptions { depth: 2, ..SymbolicOptions::default() });
    assert!(
        matches!(sr.outcome, SymbolicOutcome::InvariantViolated { ref trace, .. } if trace.len() == 3),
        "symbolic depth 2 must catch 1-node 2-step decide violation, got {sr:#?}"
    );
}

#[test]
fn audit6_p1_f_and_p2_g_deterministic_choose_order_and_empty_witness() {
    let spec = r#"
struct State {
    last: (Bool, Int),
    s: Set<(0..=1, Bool)>,
    t: Set<Option<0..=2>>,
}

impl State {
    action init() -> State {
        State {
            last:
                choose x in {(true, 0), (false, 2)} {
                    true
                },
            s: {(1, false), (0, true)},
            t: {Some(2), None},
        }
    }

    action next(self) -> State {
        self
    }

    fn checks(self) -> Bool {
        self.last == (false, 2)
        && (
            choose x in self.s {
                true
            }
        ) == (0, true)
        && (
            choose x in self.t {
                true
            }
        ) == None
        && (
            choose u: Set<0..=2> {
                2 in u || (0 in u && 1 in u)
            }
        ) == {2}
        && (
            choose u: Set<0..=2> {
                u.len() == 2 && 2 in u
            }
        ) == {0, 2}
        && (
            choose m: Map<0..=1, Bool> {
                m.len() >= 1
            }
        ) == {0 -> false}
        && (
            choose o: Option<Set<0..=1>> {
                o != None
            }
        ) == Some({})
    }
}

model ok {
    init = State::init;
    next = State::next;
    deadlock = false;
    invariants = [State::checks];
}
"#;
    let prog = load_inline(spec, Some("ok"));
    assert_eq!(prove(&prog, &ProveOptions::default()).outcome, ProveOutcome::Proved);
    assert_eq!(
        check_symbolic(&prog, &SymbolicOptions { depth: 1, ..SymbolicOptions::default() }).outcome,
        SymbolicOutcome::Ok
    );

    let no_witness = r#"
struct State { x: 0..=3 }
impl State {
    action init() -> State { State { x: choose v: 0..=3 { v > 5 } } }
    action next(self) -> State { self }
    fn three(self) -> Bool { self.x == 3 }
}
model m { init = State::init; next = State::next; deadlock = false; invariants = [State::three]; }
"#;
    let prog_nw = load_inline(no_witness, Some("m"));
    assert!(matches!(
        prove(&prog_nw, &ProveOptions::default()).outcome,
        ProveOutcome::Failed { .. }
    ));
    assert!(matches!(
        check_symbolic(&prog_nw, &SymbolicOptions { depth: 1, ..SymbolicOptions::default() })
            .outcome,
        SymbolicOutcome::Error { .. }
    ));
}

#[test]
fn audit6_p2_and_p3_decode_big_is_empty_and_nested_types() {
    // P2: CTI decoding probes program/model integers outside `-8..=32`.
    let big = r#"
struct State { s: Set<Int>, m: Map<Int, Int>, n: Int }
impl State {
    action init() -> State { State { s: { x for x in -3..=200 }, m: { k -> k * 2 for k in 150..=152 }, n: 0 } }
    action next(self) -> State { self }
    fn no150(self) -> Bool { !(150 in self.s) }
}
model m { init = State::init; next = State::next; deadlock = false; invariants = [State::no150]; }
"#;
    let prog_big = load_inline(big, Some("m"));
    let sr = check_symbolic(&prog_big, &SymbolicOptions { depth: 1, ..SymbolicOptions::default() });
    let SymbolicOutcome::InvariantViolated { trace, .. } = sr.outcome else {
        panic!("expected violation on decode_big, got {sr:#?}");
    };
    let spock_ir::Value::Set(ref s_vals) = trace[0].fields[0] else { panic!("expected set") };
    assert!(s_vals.contains(&spock_ir::Value::Int(150)), "s must include 150: {s_vals:?}");
    let spock_ir::Value::Map(ref m_vals) = trace[0].fields[1] else { panic!("expected map") };
    assert_eq!(
        m_vals,
        &vec![
            (spock_ir::Value::Int(150), spock_ir::Value::Int(300)),
            (spock_ir::Value::Int(151), spock_ir::Value::Int(302)),
            (spock_ir::Value::Int(152), spock_ir::Value::Int(304)),
        ]
    );

    // P3: `.is_empty()` works on unbounded `Set<Int>`.
    let is_empty = r#"
struct State { s: Set<Int> }
impl State {
    action init() -> State { State { s: {1} } }
    action next(self) -> State { self }
    fn nonempty(self) -> Bool { !self.s.is_empty() }
}
model m { init = State::init; next = State::next; deadlock = false; invariants = [State::nonempty]; }
"#;
    let prog_ie = load_inline(is_empty, Some("m"));
    assert_eq!(prove(&prog_ie, &ProveOptions::default()).outcome, ProveOutcome::Proved);

    // P3: nested Range types fail fast in `prove` instead of timing out.
    let nested = r#"
type V = | A { x: 0..=1 } | B
struct State { p: (0..=1, Bool), o: Option<0..=2>, m: Map<0..=1, 0..=2>, v: V, s: Set<(0..=1, Bool)>, q: Seq<0..=2>, n: 0..=9 }
impl State {
    action init() -> State { State { p: (0, true), o: None, m: { k -> 0 for k: 0..=1 }, v: V::B, s: {}, q: [], n: 0 } }
    action bad_p(self) -> State { Self { ..self, p: (self.n + 2, true) } }
    action bad_m(self) -> State { Self { ..self, m: self.m.update(0, self.n + 3) } }
    fn ok(self) -> Bool { true }
}
model p { init = State::init; next = State::bad_p; deadlock = false; invariants = [State::ok]; }
model m { init = State::init; next = State::bad_m; deadlock = false; invariants = [State::ok]; }
"#;
    for model in ["p", "m"] {
        let prog_n = load_inline(nested, Some(model));
        let pr = prove(&prog_n, &ProveOptions::default());
        assert!(matches!(pr.outcome, ProveOutcome::Failed { .. }), "nested {model}: {pr:#?}");
    }
}

#[test]
fn audit6_p1_h_eta_and_const_range_avoid_z3_wrong_sat() {
    let spec = r#"
struct State { a: Int, b: Int, c: Int, s: Set<Int>, t: Set<Int>, q: Seq<Int>, r: Seq<Int>, m: Map<Int, Int> }
impl State {
    action init() -> State { State { a: 10, b: 100, c: 2, s: (0..0), t: (0..0), q: [(-1), 6], r: [4, 1], m: {4 -> 0} } }
    action next(self) -> State { self }
    fn e(self) -> Bool { ((exists v27 in ({ 100 for v26 in {(-1), 5, 6} }) { ({ v29 for v29 in self.s } != (if (v27 == self.c) { self.s } else { { self.b for v30 in self.t } })) })) == false }
}
model t { init = State::init; next = State::next; deadlock = false; invariants = [State::e]; }
"#;
    let prog = load_inline(spec, Some("t"));
    assert_eq!(prove(&prog, &ProveOptions::default()).outcome, ProveOutcome::Proved);
    assert_eq!(
        check_symbolic(&prog, &SymbolicOptions { depth: 1, ..SymbolicOptions::default() }).outcome,
        SymbolicOutcome::Ok
    );
}

#[test]
fn audit7_p0_k_abstract_crosscheck_catches_size_three_violation() {
    let spec = r#"
type Node;
const A: Node;
const B: Node;
const C: Node;
struct State { heard: Set<Node>, decided: Bool }
impl State {
    action init() -> State { State { heard: {}, decided: false } }
    action hear(self) -> State {
        any n: Node {
            require !(n in self.heard);
            Self { ..self, heard: self.heard | {n} }
        }
    }
    action decide(self) -> State {
        require self.heard == { n for n: Node };
        Self { ..self, decided: true }
    }
    action next(self) -> State { any { self.hear(), self.decide() } }
    fn safe(self) -> Bool { !(self.decided && A != B && B != C && A != C) }
}
model every { init = State::init; next = State::next; deadlock = false; invariants = [State::safe]; }
"#;
    let prog = load_inline_abstract(spec, Some("every"));
    let sym = check_symbolic(&prog, &SymbolicOptions { depth: 4, ..SymbolicOptions::default() });
    let SymbolicOutcome::InvariantViolated { name, trace } = sym.outcome else {
        panic!("expected State::safe violation at depth 4, got {sym:#?}");
    };
    assert_eq!(name, "State::safe");
    assert_eq!(trace.len(), 5);
    let pr = prove(&prog, &ProveOptions::default());
    assert!(matches!(pr.outcome, ProveOutcome::Failed { .. }), "prove must fail: {pr:#?}");
}

#[test]
fn audit7_p1_i_symbolic_assumptions_on_abstract_models_are_hypotheses() {
    let spec = r#"
type Node;
const A: Node;
const B: Node;
const C: Node;
fn distinct() -> Bool { A != B && B != C && A != C }
fn impossible() -> Bool { A != A }
struct State { heard: Set<Node>, decided: Bool }
impl State {
    action init() -> State { State { heard: {}, decided: false } }
    action hear(self) -> State {
        any n: Node {
            require !(n in self.heard);
            Self { ..self, heard: self.heard | {n} }
        }
    }
    action decide(self) -> State {
        require self.heard == { n for n: Node };
        Self { ..self, decided: true }
    }
    action next(self) -> State { any { self.hear(), self.decide() } }
    fn undecided(self) -> Bool { !self.decided }
}
model every { assumptions = [distinct]; init = State::init; next = State::next; deadlock = false; invariants = [State::undecided]; }
model vacuous { assumptions = [impossible]; init = State::init; next = State::next; deadlock = false; invariants = [State::undecided]; }
"#;
    let prog = load_inline_abstract(spec, Some("every"));
    let sym = check_symbolic(&prog, &SymbolicOptions { depth: 4, ..SymbolicOptions::default() });
    assert!(
        matches!(sym.outcome, SymbolicOutcome::InvariantViolated { ref name, .. } if name == "State::undecided"),
        "expected State::undecided violation (not AssumptionViolated), got {sym:#?}"
    );
    let vac = load_inline_abstract(spec, Some("vacuous"));
    let sym_vac = check_symbolic(&vac, &SymbolicOptions { depth: 1, ..SymbolicOptions::default() });
    assert!(
        matches!(sym_vac.outcome, SymbolicOutcome::AssumptionViolated { ref name } if name == "impossible"),
        "contradictory abstract assumption must still fail as AssumptionViolated, got {sym_vac:#?}"
    );
}

#[test]
fn audit7_p1_j_choose_under_comprehension_binders_and_filters() {
    let spec = r#"
struct State { s: Set<Int>, big: Set<Int> }
impl State {
    action init() -> State { State { s: {1, 2, 3}, big: {1, 2, 3, 10} } }
    action next(self) -> State { self }
    fn set_ok(self) -> Bool {
        { (choose y in self.s { y >= x }) for x in self.s } == self.s
    }
    fn map_ok(self) -> Bool {
        let m = { x -> (choose y in self.s { y >= x }) for x in self.s };
        all x in self.s { m[x] == x }
    }
    fn filter_ok(self) -> Bool {
        { (choose y in self.s { y == x }) for x in self.big if x in self.s } == self.s
    }
}
model set { init = State::init; next = State::next; deadlock = false; invariants = [State::set_ok]; }
model map { init = State::init; next = State::next; deadlock = false; invariants = [State::map_ok]; }
model filter { init = State::init; next = State::next; deadlock = false; invariants = [State::filter_ok]; }
"#;
    for model in ["set", "map", "filter"] {
        let prog = load_inline(spec, Some(model));
        let sym =
            check_symbolic(&prog, &SymbolicOptions { depth: 2, ..SymbolicOptions::default() });
        assert_eq!(sym.outcome, SymbolicOutcome::Ok, "model {model}: {sym:#?}");
    }
}

#[test]
fn audit7_p2_h_and_cti_probe_window_decode_universal_and_wide_sets() {
    // 1. Universal abstract set `{ n for n: Node }` must not decode as `{}`.
    let univ = r#"
type Node;
struct State { s: Set<Node>, m: Map<Node, Bool> }
impl State {
    action init() -> State { State { s: { n for n: Node }, m: { n -> true for n: Node } } }
    action next(self) -> State { self }
    fn nothing(self) -> Bool { self.s == {} }
}
model every { init = State::init; next = State::next; deadlock = false; invariants = [State::nothing]; }
"#;
    let prog = load_inline_abstract(univ, Some("every"));
    let sym = check_symbolic(&prog, &SymbolicOptions { depth: 0, ..SymbolicOptions::default() });
    let SymbolicOutcome::InvariantViolated { trace, .. } = sym.outcome else {
        panic!("expected violation, got {sym:#?}");
    };
    let spock_ir::Value::Set(ref elems) = trace[0].fields[0] else {
        panic!("expected Set, got {:?}", trace[0].fields[0]);
    };
    assert!(!elems.is_empty(), "universal Set<Node> must not decode as empty: {:?}", trace[0]);
    let spock_ir::Value::Map(ref pairs) = trace[0].fields[1] else {
        panic!("expected Map, got {:?}", trace[0].fields[1]);
    };
    assert!(
        !pairs.is_empty(),
        "universal Map<Node, Bool> must not decode as empty: {:?}",
        trace[0]
    );

    // 2. Wide integer interval `-3..=200` must decode all 204 elements without gaps.
    let wide = r#"
struct State { s: Set<Int> }
impl State {
    action init() -> State { State { s: -3..=200 } }
    action next(self) -> State { self }
    fn no150(self) -> Bool { !(150 in self.s) }
}
model m { init = State::init; next = State::next; deadlock = false; invariants = [State::no150]; }
"#;
    let prog_w = load_inline(wide, Some("m"));
    let sym_w =
        check_symbolic(&prog_w, &SymbolicOptions { depth: 0, ..SymbolicOptions::default() });
    let SymbolicOutcome::InvariantViolated { trace: tw, .. } = sym_w.outcome else {
        panic!("expected violation, got {sym_w:#?}");
    };
    let spock_ir::Value::Set(ref wide_elems) = tw[0].fields[0] else {
        panic!("expected Set, got {:?}", tw[0].fields[0]);
    };
    assert_eq!(wide_elems.len(), 204, "expected all 204 ints in -3..=200");
}

#[test]
fn audit7_p2_prove_preserves_unknown_count_and_list_on_failure() {
    let spec = r#"
struct State {
    x: Int,
    y: Int,
    z: Int,
}

impl State {
    action init() -> State {
        State { x: 1, y: 1, z: 1 }
    }

    action next(self) -> State {
        Self { x: self.x + 1, y: self.y + 2, z: self.z + 1 }
    }

    fn small(self) -> Bool {
        self.x <= 20
    }

    fn wrong(self) -> Bool {
        self.x == 1
    }

    fn fermat(self) -> Bool {
        self.x * self.x * self.x + self.y * self.y * self.y != self.z * self.z * self.z
        || self.x * self.y * self.z == 0
    }
}

model both {
    init = State::init;
    next = State::next;
    deadlock = false;
    constraints = [State::small];
    invariants = [
        State::wrong,
        State::fermat,
    ];
}
"#;
    let prog = load_inline(spec, Some("both"));
    let report = prove(
        &prog,
        &ProveOptions { timeout: std::time::Duration::from_secs(1), ..ProveOptions::default() },
    );
    assert!(matches!(report.outcome, ProveOutcome::Failed { .. }), "expected Failed: {report:#?}");
    assert!(report.failed >= 1, "expected failed >= 1: {report:#?}");
    assert!(report.unknown >= 1, "expected unknown >= 1 alongside failure: {report:#?}");
    assert_eq!(report.unknown, report.unknowns.len());
}

#[test]
fn audit7_p3_inductive_checked_by_engine_and_symbolic() {
    let spec = r#"
struct State { x: 0..=10 }
impl State {
    action init() -> State { State { x: 0 } }
    action next(self) -> State { require self.x < 10; Self { x: self.x + 1 } }
    fn tiny(self) -> Bool { self.x < 5 }
}
model lemma_only { init = State::init; next = State::next; deadlock = false; inductive = [State::tiny]; }
"#;
    let prog = load_inline(spec, Some("lemma_only"));
    let eng = engine_check(&prog, &EngineOptions::default());
    assert!(
        matches!(eng.outcome, EngineOutcome::InvariantViolated { ref name, .. } if name == "State::tiny"),
        "spock_engine must check inductive predicates: {eng:#?}"
    );
    let sym = check_symbolic(&prog, &SymbolicOptions { depth: 6, ..SymbolicOptions::default() });
    assert!(
        matches!(sym.outcome, SymbolicOutcome::InvariantViolated { ref name, ref trace } if name == "State::tiny" && trace.len() == 6),
        "spock_smt::check_symbolic must check inductive predicates: {sym:#?}"
    );
}

#[test]
fn audit7_p3_range_set_len_proves_and_checks_symbolically() {
    let spec = r#"
struct State { lo: Int, hi: Int }
impl State {
    action init() -> State { State { lo: 0, hi: 9 } }
    action next(self) -> State { self }
    fn ok(self) -> Bool {
        (0..=9).len() == 10
            && (0..10).len() == 10
            && (5..=3).len() == 0
            && (5..5).len() == 0
            && (self.lo..=self.hi).len() == 10
            && (self.lo..self.hi).len() == 9
    }
}
model m { init = State::init; next = State::next; deadlock = false; invariants = [State::ok]; }
"#;
    let prog = load_inline(spec, Some("m"));
    assert_eq!(prove(&prog, &ProveOptions::default()).outcome, ProveOutcome::Proved);
    assert_eq!(
        check_symbolic(&prog, &SymbolicOptions { depth: 1, ..SymbolicOptions::default() }).outcome,
        SymbolicOutcome::Ok
    );
}

#[test]
fn audit8_p0_l_tuple_witness_never_falsely_reports_ok() {
    let spec = r#"
type Node;
struct State { pairs: Set<(Node, Node)>, heard: Set<Node>, rounds: Int, decided: Bool }
impl State {
    action init() -> State { State { pairs: { (a, b) for a: Node, b: Node if a != b }, heard: {}, rounds: 0, decided: false } }
    action hear2(self) -> State {
        any p in self.pairs {
            require !(p.0 in self.heard) && !(p.1 in self.heard);
            Self { ..self, heard: self.heard | {p.0, p.1}, rounds: self.rounds + 1 }
        }
    }
    action decide(self) -> State { require self.heard == { n for n: Node }; Self { ..self, decided: true } }
    action next(self) -> State { any { self.hear2(), self.decide() } }
    fn safe(self) -> Bool { !(self.decided && self.rounds >= 2) }
}
model every { init = State::init; next = State::next; deadlock = false; invariants = [State::safe]; }
"#;
    let prog = load_inline_abstract(spec, Some("every"));
    let sym = check_symbolic(&prog, &SymbolicOptions { depth: 3, ..SymbolicOptions::default() });
    assert!(
        matches!(
            sym.outcome,
            SymbolicOutcome::InvariantViolated { .. } | SymbolicOutcome::Unknown { .. }
        ),
        "P0-L: depth 3 violation requiring 4 nodes must never report Ok, got {sym:#?}"
    );
}

#[test]
fn audit8_p2_h_minimal_abstract_universe_decodes_two_atoms() {
    let spec = r#"
type Node;
const A: Node;
struct State { s: Set<Node>, t: Set<Node>, m: Map<Node, Int>, r: Set<(Node, Node)>, k: Int }
impl State {
    action init() -> State { State { s: { n for n: Node }, t: { n for n: Node } - {A}, m: { n -> 0 for n: Node }, r: { (a, b) for a: Node, b: Node }, k: 0 } }
    action next(self) -> State { Self { ..self, k: 1 - self.k } }
    fn one_s(self) -> Bool { all a in self.s { all b in self.s { a == b } } }
    fn empty_t(self) -> Bool { self.t == {} }
    fn one_key(self) -> Bool { all a in self.m.keys() { all b in self.m.keys() { a == b } } }
    fn one_pair(self) -> Bool { all p in self.r { p.0 == p.1 } }
}
model every { init = State::init; next = State::next; deadlock = false; invariants = [State::one_s]; }
model t_every { init = State::init; next = State::next; deadlock = false; invariants = [State::empty_t]; }
model m_every { init = State::init; next = State::next; deadlock = false; invariants = [State::one_key]; }
model r_every { init = State::init; next = State::next; deadlock = false; invariants = [State::one_pair]; }
"#;
    for model in ["every", "t_every", "m_every", "r_every"] {
        let prog = load_inline_abstract(spec, Some(model));
        let sym =
            check_symbolic(&prog, &SymbolicOptions { depth: 0, ..SymbolicOptions::default() });
        let SymbolicOutcome::InvariantViolated { trace, .. } = sym.outcome else {
            panic!("{model}: expected violation, got {sym:#?}");
        };
        assert_eq!(trace.len(), 1, "{model}");
        let st = &trace[0];
        let spock_ir::Value::Set(s) = &st.fields[0] else { panic!("expected Set for s") };
        let spock_ir::Value::Set(t) = &st.fields[1] else { panic!("expected Set for t") };
        let spock_ir::Value::Map(m) = &st.fields[2] else { panic!("expected Map for m") };
        let spock_ir::Value::Set(r) = &st.fields[3] else { panic!("expected Set for r") };
        assert_eq!(s.len(), 2, "{model}: s={s:?}");
        assert_eq!(t.len(), 1, "{model}: t={t:?}");
        assert_eq!(m.len(), 2, "{model}: m={m:?}");
        assert_eq!(r.len(), 4, "{model}: r={r:?}");

        let pr = prove(&prog, &ProveOptions::default());
        let ProveOutcome::Failed { failures } = pr.outcome else {
            panic!("{model}: expected prove failure, got {pr:#?}");
        };
        let post = failures[0].cti.post.as_ref().expect("init CTI has post state");
        let spock_ir::Value::Set(ps) = &post.fields[0] else { panic!("expected Set for s") };
        assert_eq!(ps.len(), 2, "{model} prove CTI: s={ps:?}");
    }
}

#[test]
fn audit8_p2_int_set_shapes_complete_or_refused() {
    let spec = r#"
struct State { s: Set<Int> }
impl State {
    action init_hole() -> State { State { s: (0..=600) - {300} } }
    action init_evens() -> State { State { s: { x * 2 for x in 0..=300 } } }
    action init_big() -> State { State { s: -100000..=100000 } }
    action next(self) -> State { self }
    fn no5(self) -> Bool { !(5 in self.s) && !(0 in self.s) }
}
model hole { init = State::init_hole; next = State::next; deadlock = false; invariants = [State::no5]; }
model evens { init = State::init_evens; next = State::next; deadlock = false; invariants = [State::no5]; }
model big { init = State::init_big; next = State::next; deadlock = false; invariants = [State::no5]; }
"#;
    for (model, expected_len) in [("hole", Some(600usize)), ("evens", Some(301)), ("big", None)] {
        let prog = load_inline(spec, Some(model));
        let sym =
            check_symbolic(&prog, &SymbolicOptions { depth: 0, ..SymbolicOptions::default() });
        let SymbolicOutcome::InvariantViolated { trace, .. } = sym.outcome else {
            panic!("{model}: expected violation, got {sym:#?}");
        };
        match expected_len {
            Some(n) => {
                assert_eq!(trace.len(), 1, "{model}");
                let spock_ir::Value::Set(s) = &trace[0].fields[0] else { panic!("expected Set") };
                assert_eq!(s.len(), n, "{model}: expected {n} elements");
            }
            None => {
                assert!(
                    trace.is_empty(),
                    "{model}: oversized set must not print a silently truncated trace"
                );
            }
        }
    }
}

#[test]
fn audit9_p3_tuple_comprehension_len_proves_and_checks_symbolically() {
    let spec = r#"
struct State { x: Int }
impl State {
    action init() -> State { State { x: 0 } }
    action next(self) -> State { self }
    fn ok(self) -> Bool {
        { (a, b) for a: 0..=2, b: 0..=2 if a < b }.len() == 3
    }
}
model m { init = State::init; next = State::next; deadlock = false; invariants = [State::ok]; }
"#;
    let prog = load_inline(spec, Some("m"));
    assert_eq!(prove(&prog, &ProveOptions::default()).outcome, ProveOutcome::Proved);
    assert_eq!(
        check_symbolic(&prog, &SymbolicOptions { depth: 1, ..SymbolicOptions::default() }).outcome,
        SymbolicOutcome::Ok
    );
}

#[test]
fn audit10_p0_m_typeok_narrowing_across_all_constructs() {
    let spec = r#"
struct P { a: 0..=2, b: 0..=2 }
struct Q { s: Set<0..=2> }
type Boxed = S(Set<0..=2>) | Empty;
struct State { k: Int, s: Set<Int>, small: Set<0..=2>, mid: Set<0..=5> }
fn hlen(t: Set<0..=2>) -> Int { t.len() }
fn hmax(t: Set<0..=2>) -> Int { t.max() }
fn hchoose(t: Set<0..=2>) -> Int { choose y in t { true } }
fn narrow_ret(t: Set<Int>) -> Set<0..=2> { t }
impl State {
    action init() -> State { State { k: 5, s: {5}, small: {}, mid: {5} } }
    action next(self) -> State { self }
    fn field_max(self) -> Bool { let q = Q { s: self.s }; q.s.max() <= 2 }
    fn call_len(self) -> Bool { hlen(self.s) == 0 }
    fn call_max(self) -> Bool { hmax(self.s) <= 2 }
    fn call_choose(self) -> Bool { hchoose(self.s) <= 2 }
    fn set_len(self) -> Bool { { P { a: x, b: self.k } for x: 0..=2 }.len() != 3 }
    fn set_max(self) -> Bool { { p.b for p in { P { a: x, b: self.k } for x: 0..=2 } }.max() <= 2 }
    fn set_choose(self) -> Bool { (choose y in { p.b for p in { P { a: x, b: self.k } for x: 0..=2 } } { true }) <= 2 }
    fn ctor_max(self) -> Bool {
        match Boxed::S(self.s) {
            Boxed::S(xs) => xs.max() <= 2,
            Boxed::Empty => true,
        }
    }
    fn ret_max(self) -> Bool { narrow_ret(self.s).max() <= 2 }
    fn update_max(self) -> Bool {
        let q = Q { s: {} };
        let q2 = Q { ..q, s: self.s };
        q2.s.max() <= 2
    }
    fn cross_eq(self) -> Bool { self.small == self.s }
    fn range_narrow_max(self) -> Bool { hmax(self.mid) <= 2 }
}
model field { init = State::init; next = State::next; deadlock = false; invariants = [State::field_max]; }
model call_len { init = State::init; next = State::next; deadlock = false; invariants = [State::call_len]; }
model call_max { init = State::init; next = State::next; deadlock = false; invariants = [State::call_max]; }
model call_choose { init = State::init; next = State::next; deadlock = false; invariants = [State::call_choose]; }
model set_len { init = State::init; next = State::next; deadlock = false; invariants = [State::set_len]; }
model set_max { init = State::init; next = State::next; deadlock = false; invariants = [State::set_max]; }
model set_choose { init = State::init; next = State::next; deadlock = false; invariants = [State::set_choose]; }
model ctor_max { init = State::init; next = State::next; deadlock = false; invariants = [State::ctor_max]; }
model ret_max { init = State::init; next = State::next; deadlock = false; invariants = [State::ret_max]; }
model update_max { init = State::init; next = State::next; deadlock = false; invariants = [State::update_max]; }
model cross_eq { init = State::init; next = State::next; deadlock = false; invariants = [State::cross_eq]; }
model range_narrow_max { init = State::init; next = State::next; deadlock = false; invariants = [State::range_narrow_max]; }
"#;
    for model in [
        "field",
        "call_len",
        "call_max",
        "call_choose",
        "set_len",
        "set_max",
        "set_choose",
        "ctor_max",
        "ret_max",
        "update_max",
        "cross_eq",
        "range_narrow_max",
    ] {
        let prog = load_inline(spec, Some(model));
        let eng = engine_check(&prog, &EngineOptions::default());
        assert!(
            matches!(eng.outcome, EngineOutcome::InvariantViolated { .. }),
            "{model}: engine must catch violation: {eng:#?}"
        );
        let pr = prove(&prog, &ProveOptions::default());
        assert!(
            !matches!(pr.outcome, ProveOutcome::Proved),
            "{model}: prove MUST NOT say Proved on violated narrowing spec: {pr:#?}"
        );
        let sym =
            check_symbolic(&prog, &SymbolicOptions { depth: 1, ..SymbolicOptions::default() });
        assert!(
            !matches!(sym.outcome, SymbolicOutcome::Ok),
            "{model}: symbolic MUST NOT say Ok on violated narrowing spec: {sym:#?}"
        );
    }
}

#[test]
fn audit10_p2_i_constant_outside_type_refused() {
    let spec = r#"
const N: 0..=2;
struct State { x: Int }
impl State {
    action init() -> State { State { x: 0 } }
    action next(self) -> State { self }
    fn ok(self) -> Bool { self.x == 0 }
}
model outside { const N = 5; init = State::init; next = State::next; deadlock = false; invariants = [State::ok]; }
model inside { const N = 1; init = State::init; next = State::next; deadlock = false; invariants = [State::ok]; }
"#;
    let out_prog = load_inline(spec, Some("outside"));
    let pr = prove(&out_prog, &ProveOptions::default());
    assert!(
        matches!(&pr.outcome, ProveOutcome::Error { message, .. } if message.contains("outside its type")),
        "prove must reject out-of-range constant with exit 150: {pr:#?}"
    );
    assert_eq!(pr.outcome.exit_code(), 150);
    let sym =
        check_symbolic(&out_prog, &SymbolicOptions { depth: 1, ..SymbolicOptions::default() });
    assert!(
        matches!(&sym.outcome, SymbolicOutcome::Error { message, .. } if message.contains("outside its type")),
        "symbolic must reject out-of-range constant with exit 150: {sym:#?}"
    );

    let in_prog = load_inline(spec, Some("inside"));
    assert_eq!(prove(&in_prog, &ProveOptions::default()).outcome, ProveOutcome::Proved);
    assert_eq!(
        check_symbolic(&in_prog, &SymbolicOptions { depth: 1, ..SymbolicOptions::default() })
            .outcome,
        SymbolicOutcome::Ok
    );

    // Derived set constant outside its range, even with a subsequent `choose` constant.
    let derived = r#"
const C: Set<0..=2> = {5};
const D: Int = choose x in C { true };
struct State { x: Int }
impl State {
    action init() -> State { State { x: 0 } }
    action next(self) -> State { self }
    fn ok(self) -> Bool { C.max() <= 2 && D <= 2 }
}
model m { init = State::init; next = State::next; deadlock = false; invariants = [State::ok]; }
"#;
    let d_prog = load_inline(derived, Some("m"));
    let pr = prove(&d_prog, &ProveOptions::default());
    assert!(
        matches!(&pr.outcome, ProveOutcome::Error { message, .. } if message.contains("outside its type")),
        "prove must reject derived out-of-range constant: {pr:#?}"
    );
    let sym = check_symbolic(&d_prog, &SymbolicOptions { depth: 1, ..SymbolicOptions::default() });
    assert!(
        matches!(&sym.outcome, SymbolicOutcome::Error { message, .. } if message.contains("outside its type")),
        "symbolic must reject derived out-of-range constant: {sym:#?}"
    );
}

#[test]
fn unbounded_set_len_small_cardinality_comparisons_prove_and_disprove() {
    let spec = r#"
type Client;
struct State { checking: Map<Client, Bool>, nums: Set<Int> }
impl State {
    action init() -> State {
        State { checking: { c -> false for c: Client }, nums: {42} }
    }
    action start_safe(self) -> State {
        require { c for c: Client if self.checking[c] }.len() == 0;
        any c: Client {
            Self { ..self, checking: self.checking.update(c, true) }
        }
    }
    action start_buggy(self) -> State {
        any c: Client {
            Self { ..self, checking: self.checking.update(c, true) }
        }
    }
    action finish(self) -> State {
        any c: Client {
            require self.checking[c];
            Self { ..self, checking: self.checking.update(c, false) }
        }
    }
    action next_safe(self) -> State { any { self.start_safe(), self.finish() } }
    action next_buggy(self) -> State { any { self.start_buggy(), self.finish() } }
    fn single_checker(self) -> Bool {
        { c for c: Client if self.checking[c] }.len() <= 1 && self.nums.len() == 1
    }
}
model safe { init = State::init; next = State::next_safe; deadlock = false; invariants = [State::single_checker]; }
model buggy { init = State::init; next = State::next_buggy; deadlock = false; invariants = [State::single_checker]; }
"#;
    let safe_prog = load_inline_abstract(spec, Some("safe"));
    assert_eq!(prove(&safe_prog, &ProveOptions::default()).outcome, ProveOutcome::Proved);
    assert_eq!(
        check_symbolic(&safe_prog, &SymbolicOptions { depth: 3, ..SymbolicOptions::default() })
            .outcome,
        SymbolicOutcome::Ok
    );

    let buggy_prog = load_inline_abstract(spec, Some("buggy"));
    assert!(matches!(
        prove(&buggy_prog, &ProveOptions::default()).outcome,
        ProveOutcome::Failed { .. }
    ));
    assert!(matches!(
        check_symbolic(&buggy_prog, &SymbolicOptions { depth: 3, ..SymbolicOptions::default() })
            .outcome,
        SymbolicOutcome::InvariantViolated { .. }
    ));
}

#[test]
fn audit11_p2_j_constant_evaluation_errors_refused() {
    let spec = r#"
const DZ: Int;
const CH: Int;
const OV: Int;
const KM: Int;
const MK: Map<Int, Int> = {1 -> 2};
const Q1: Int = 10 / DZ;
const Q2: Int = choose x: 0..=2 { x > CH };
const Q3: Int = 9223372036854775807 - OV;
const Q4: Int = MK[KM];
const GUARDED: Int = if DZ == 0 { 0 } else { 10 / DZ };
struct State { x: Int }
impl State {
    action init() -> State { State { x: 0 } }
    action next(self) -> State { self }
    fn ok(self) -> Bool { self.x == 0 }
}
model divzero { const DZ = 0; const CH = 0; const OV = 0; const KM = 1; init = State::init; next = State::next; deadlock = false; invariants = [State::ok]; }
model nochoose { const DZ = 1; const CH = 5; const OV = 0; const KM = 1; init = State::init; next = State::next; deadlock = false; invariants = [State::ok]; }
model overflow { const DZ = 1; const CH = 0; const OV = -1; const KM = 1; init = State::init; next = State::next; deadlock = false; invariants = [State::ok]; }
model keymiss { const DZ = 1; const CH = 0; const OV = 0; const KM = 3; init = State::init; next = State::next; deadlock = false; invariants = [State::ok]; }
model fine { const DZ = 1; const CH = 0; const OV = 0; const KM = 1; init = State::init; next = State::next; deadlock = false; invariants = [State::ok]; }
"#;
    for (model, expected) in [
        ("divzero", "division by zero"),
        ("nochoose", "choose found no element"),
        ("overflow", "integer overflow"),
        ("keymiss", "isn't in the map"),
    ] {
        let prog = load_inline(spec, Some(model));
        let pr = prove(&prog, &ProveOptions::default());
        assert!(
            matches!(&pr.outcome, ProveOutcome::Error { message, .. } if message.contains(expected)),
            "{model}: prove must report `{expected}` with exit 150, got {pr:#?}"
        );
        assert_eq!(pr.outcome.exit_code(), 150);
        let sym =
            check_symbolic(&prog, &SymbolicOptions { depth: 1, ..SymbolicOptions::default() });
        assert!(
            matches!(&sym.outcome, SymbolicOutcome::Error { message, .. } if message.contains(expected)),
            "{model}: symbolic must report `{expected}` with exit 150, got {sym:#?}"
        );
    }

    let fine = load_inline(spec, Some("fine"));
    assert_eq!(prove(&fine, &ProveOptions::default()).outcome, ProveOutcome::Proved);
    assert_eq!(
        check_symbolic(&fine, &SymbolicOptions { depth: 1, ..SymbolicOptions::default() }).outcome,
        SymbolicOutcome::Ok
    );
}

#[test]
fn audit12_const_errors_short_circuit_runtime_errors_and_seq_update() {
    // 1. P2-J rest: duplicate map key, MIN % -1 overflow, slice out of range.
    let p2j = r#"
const DUP: Int;
const RM: Int;
const SL: Int;
const Q5: Map<Int, Int> = {1 -> 2, DUP -> 3};
const Q6: Int = (-9223372036854775807 - 1) % RM;
const Q7: Seq<Int> = [1, 2].slice(1, SL);
struct State { x: Int }
impl State {
    action init() -> State { State { x: 0 } }
    action next(self) -> State { self }
    fn ok(self) -> Bool { self.x == 0 }
}
model dupkey { const DUP = 1; const RM = 1; const SL = 2; init = State::init; next = State::next; deadlock = false; invariants = [State::ok]; }
model modmin { const DUP = 2; const RM = -1; const SL = 2; init = State::init; next = State::next; deadlock = false; invariants = [State::ok]; }
model slice { const DUP = 2; const RM = 1; const SL = 5; init = State::init; next = State::next; deadlock = false; invariants = [State::ok]; }
model fine { const DUP = 2; const RM = 1; const SL = 2; init = State::init; next = State::next; deadlock = false; invariants = [State::ok]; }
"#;
    for (m, expected) in [("dupkey", "key twice"), ("modmin", "overflow"), ("slice", "slice")] {
        let p = load_inline(p2j, Some(m));
        let pr = prove(&p, &ProveOptions::default());
        assert!(
            matches!(&pr.outcome, ProveOutcome::Error { message, .. } if message.contains(expected)),
            "{m}: prove expected `{expected}`, got {pr:#?}"
        );
        let sym = check_symbolic(&p, &SymbolicOptions { depth: 1, ..SymbolicOptions::default() });
        assert!(
            matches!(&sym.outcome, SymbolicOutcome::Error { message, .. } if message.contains(expected)),
            "{m}: symbolic expected `{expected}`, got {sym:#?}"
        );
    }
    assert_eq!(
        prove(&load_inline(p2j, Some("fine")), &ProveOptions::default()).outcome,
        ProveOutcome::Proved
    );

    // 2. P2-M: `any`/`all` deterministic sorted-order short-circuiting in constants.
    let p2m = r#"
const AS: Int;
const AL: Int;
const K1: Bool = exists x in {0, 1} {
    x == 0 || 10 / (x - AS) > 0
};
const K2: Bool = all x in {0, 1} {
    x != 0 && 10 / (x - AL) > 0
};

struct State {
    x: Int,
}

impl State {
    action init() -> State {
        State { x: 0 }
    }

    action next(self) -> State {
        self
    }

    fn ok(self) -> Bool {
        self.x == 0
    }
}

model any_short {
    const AS = 1;
    const AL = 5;
    init = State::init;
    next = State::next;
    deadlock = false;
    invariants = [State::ok];
}

model all_short {
    const AS = 5;
    const AL = 1;
    init = State::init;
    next = State::next;
    deadlock = false;
    invariants = [State::ok];
}

model control {
    const AS = 5;
    const AL = 5;
    init = State::init;
    next = State::next;
    deadlock = false;
    invariants = [State::ok];
}
"#;
    for m in ["any_short", "all_short", "control"] {
        let p = load_inline(p2m, Some(m));
        assert_eq!(prove(&p, &ProveOptions::default()).outcome, ProveOutcome::Proved, "{m}");
        assert_eq!(
            check_symbolic(&p, &SymbolicOptions { depth: 1, ..SymbolicOptions::default() }).outcome,
            SymbolicOutcome::Ok,
            "{m}"
        );
    }

    // 3. P2-L: partial-op evaluation errors in invariants and actions must not be ignored.
    let p2l = r#"
struct State {
    x: Int,
    sq: Seq<Int>,
    m: Map<Int, Int>,
}

impl State {
    action init() -> State {
        State { x: 0, sq: [1, 2], m: {1 -> 2} }
    }

    action stay(self) -> State {
        self
    }

    action divguard(self) -> State {
        require 10 / self.x > 0;
        self
    }

    action dup(self) -> State {
        Self {
            ..self,
            m: {self.x -> 1, 0 -> 2},
        }
    }

    action slice(self) -> State {
        Self {
            ..self,
            sq: self.sq.slice(1, 5),
        }
    }

    action modmin(self) -> State {
        require (-9223372036854775807 - 1) % (self.x - 1) == 0;
        self
    }

    fn div_inv(self) -> Bool {
        10 / self.x > 0 || true
    }

    fn mod_inv(self) -> Bool {
        (-9223372036854775807 - 1) % (self.x - 1) == 0
    }

    fn ok(self) -> Bool {
        true
    }
}

model div_inv {
    init = State::init;
    next = State::stay;
    deadlock = false;
    invariants = [State::div_inv];
}

model mod_inv {
    init = State::init;
    next = State::stay;
    deadlock = false;
    invariants = [State::mod_inv];
}

model div_guard {
    init = State::init;
    next = State::divguard;
    deadlock = false;
    invariants = [State::ok];
}

model dup_action {
    init = State::init;
    next = State::dup;
    deadlock = false;
    invariants = [State::ok];
}

model slice_action {
    init = State::init;
    next = State::slice;
    deadlock = false;
    invariants = [State::ok];
}

model modmin_guard {
    init = State::init;
    next = State::modmin;
    deadlock = false;
    invariants = [State::ok];
}
"#;
    for m in ["div_inv", "mod_inv", "div_guard", "dup_action", "slice_action", "modmin_guard"] {
        let p = load_inline(p2l, Some(m));
        assert!(
            !matches!(prove(&p, &ProveOptions::default()).outcome, ProveOutcome::Proved),
            "{m}: prove must not ignore runtime error"
        );
        assert!(
            matches!(
                check_symbolic(&p, &SymbolicOptions { depth: 0, ..SymbolicOptions::default() })
                    .outcome,
                SymbolicOutcome::Error { .. }
            ),
            "{m}: symbolic must report runtime error"
        );
    }

    // 4. P2: Seq::update without Z3-missing `seq.update`, plus P3 abstract derived constant.
    let seq_spec = r#"
struct State { sq: Seq<Int> }
impl State {
    action init() -> State { State { sq: [1, 2] } }
    action bump(self) -> State { require self.sq[0] < 3; Self { sq: self.sq.update(0, self.sq[0] + 1) } }
    action next(self) -> State { self.bump() }
    fn small(self) -> Bool { self.sq.len() == 2 && self.sq[0] <= 3 }
    fn tiny(self) -> Bool { self.sq.len() == 2 && self.sq[0] <= 2 }
}
model small { init = State::init; next = State::next; deadlock = false; invariants = [State::small]; }
model tiny { init = State::init; next = State::next; deadlock = false; invariants = [State::tiny]; }
"#;
    let sp_small = load_inline(seq_spec, Some("small"));
    assert_eq!(prove(&sp_small, &ProveOptions::default()).outcome, ProveOutcome::Proved);
    assert_eq!(
        check_symbolic(&sp_small, &SymbolicOptions { depth: 3, ..SymbolicOptions::default() })
            .outcome,
        SymbolicOutcome::Ok
    );
    let sp_tiny = load_inline(seq_spec, Some("tiny"));
    assert!(matches!(
        check_symbolic(&sp_tiny, &SymbolicOptions { depth: 3, ..SymbolicOptions::default() })
            .outcome,
        SymbolicOutcome::InvariantViolated { .. }
    ));

    let abs_derived = r#"
const N: Int;
const LAST: Int = N - 1;
struct State { x: Int }
impl State {
    action init() -> State { State { x: LAST } }
    action next(self) -> State { self }
    fn ok(self) -> Bool { self.x == N - 1 }
}
model plain { init = State::init; next = State::next; deadlock = false; invariants = [State::ok]; }
"#;
    let ad = load_inline_abstract(abs_derived, Some("plain"));
    assert_eq!(prove(&ad, &ProveOptions::default()).outcome, ProveOutcome::Proved);
}

#[test]
fn audit13_p1_k_short_circuit_order_choose_and_symbolic_eval_error_trace() {
    // 1. P1-K: all 8 models of redteam/repros/smt/p1k_wd_short_circuit_order.spock.
    let p1k = std::fs::read_to_string(
        std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../redteam/repros/smt/p1k_wd_short_circuit_order.spock"),
    )
    .expect("read p1k_wd_short_circuit_order.spock");
    for m in ["tup", "tup2", "opt", "first_match", "ints", "bools", "atoms"] {
        let p = load_inline(&p1k, Some(m));
        let sym = check_symbolic(&p, &SymbolicOptions { depth: 2, ..SymbolicOptions::default() });
        assert_eq!(
            sym.outcome,
            SymbolicOutcome::Ok,
            "{m}: symbolic must not report false eval error: {sym:#?}"
        );
    }
    // `sets` quantifies over `Set<Int>`, which has no SMT iteration order -> must degrade to
    // `Unknown` ("evaluation order"), never a definite exit 150 evaluation error.
    let sets = load_inline(&p1k, Some("sets"));
    let sym_sets =
        check_symbolic(&sets, &SymbolicOptions { depth: 2, ..SymbolicOptions::default() });
    assert!(
        matches!(&sym_sets.outcome, SymbolicOutcome::Unknown { reason, .. } if reason.contains("evaluation order")),
        "sets: symbolic must degrade to unknown (evaluation order): {sym_sets:#?}"
    );
    let prv_sets = prove(&sets, &ProveOptions::default());
    assert!(
        matches!(&prv_sets.outcome, ProveOutcome::Unknown { .. })
            && prv_sets.unknowns.iter().any(|u| u.reason.contains("evaluation order")),
        "sets: prove must degrade to unknown (evaluation order): {prv_sets:#?}"
    );

    // 2. P1-K: inductive proof with Tuple / Struct / Option / choose short-circuit order.
    let ind_order = r#"
type Opt =
    None
    | Some(Int);

struct Pair {
    a: Int,
    b: Int,
}

struct State {
    t: Set<(Int, Int)>,
    p: Set<Pair>,
    o: Set<Opt>,
    s: Set<Int>,
}

impl State {
    action init() -> State {
        State {
            t: {(0, 0), (1, 0)},
            p: {Pair { a: 0, b: 0 }, Pair { a: 1, b: 0 }},
            o: {Opt::None, Opt::Some(0)},
            s: {0, 1},
        }
    }

    action next(self) -> State {
        self
    }

    fn fixed(self) -> Bool {
        self.t == {(0, 0), (1, 0)}
        && self.p == {Pair { a: 0, b: 0 }, Pair { a: 1, b: 0 }}
        && self.o == {Opt::None, Opt::Some(0)}
        && self.s == {0, 1}
    }

    fn sc_all(self) -> Bool {
        (
            exists x in self.t {
                x.0 == 0 || 10 / x.1 > 0
            }
        )
        && (
            exists x in self.p {
                x.a == 0 || 10 / x.b > 0
            }
        )
        && (
            exists x in self.o {
                match x {
                    Opt::None => true,
                    Opt::Some(v) => 10 / v > 0
                }
            }
        )
        && (
            choose x in self.s {
                x == 0 || 10 / (x - 1) > 0
            }
        ) == 0
    }
}

model m {
    init = State::init;
    next = State::next;
    deadlock = false;
    inductive = [State::fixed];
    invariants = [State::sc_all];
}
"#;
    let ind_p = load_inline(ind_order, Some("m"));
    assert_eq!(prove(&ind_p, &ProveOptions::default()).outcome, ProveOutcome::Proved);

    // 3. P3 #1: `--symbolic` evaluation error carries source span, predicate name, and trace.
    let late = r#"
struct State {
    d: Int,
}

impl State {
    action init() -> State {
        State { d: 2 }
    }

    action down(self) -> State {
        require self.d > 0;
        Self { d: self.d - 1 }
    }

    action next(self) -> State {
        self.down()
    }

    fn late(self) -> Bool {
        100 / self.d > 0 || true
    }
}

model late {
    init = State::init;
    next = State::next;
    deadlock = false;
    invariants = [State::late];
}
"#;
    let late_p = load_inline(late, Some("late"));
    let sym = check_symbolic(&late_p, &SymbolicOptions { depth: 2, ..SymbolicOptions::default() });
    match &sym.outcome {
        SymbolicOutcome::Error { message, span, trace } => {
            assert!(
                message.contains("State::late") && message.contains("division by zero"),
                "expected predicate name + reason, got: {message}"
            );
            assert!(span.is_some(), "expected source span on symbolic eval error");
            assert_eq!(trace.len(), 3, "expected 3-state trace (d=2,1,0), got: {trace:#?}");
        }
        other => panic!("expected SymbolicOutcome::Error with span+trace, got: {other:#?}"),
    }
}

#[test]
fn audit14_p1_l_m_n_inductive_wd_dependent_quant_and_huge_timeout() {
    // 1. P1-L: inductive well-definedness (all 6 models prove; unsafe init/step still caught).
    let p1l = r#"
struct State { d: Int, x: Int, sq: Seq<Int>, es: Set<Int> }
impl State {
    action init() -> State { State { d: 1, x: 0, sq: [7], es: {1} } }
    action init_zero() -> State { State { d: 0, x: 0, sq: [7], es: {1} } }
    action stay(self) -> State { self }
    action recompute(self) -> State { State { ..self, x: 10 / self.d } }
    action break_d(self) -> State { State { ..self, d: 0 } }
    fn div_inv(self) -> Bool { 10 / self.d > 0 }
    fn div_guarded(self) -> Bool { self.d != 0 && 10 / self.d > 0 }
    fn seq_inv(self) -> Bool { self.sq[0] == 7 }
    fn max_inv(self) -> Bool { self.es.max() >= 0 }
}
model div_stay { init = State::init; next = State::stay; deadlock = false; invariants = [State::div_inv]; }
model div_guarded { init = State::init; next = State::stay; deadlock = false; invariants = [State::div_guarded]; }
model seq_stay { init = State::init; next = State::stay; deadlock = false; invariants = [State::seq_inv]; }
model max_stay { init = State::init; next = State::stay; deadlock = false; invariants = [State::max_inv]; }
model div_action { init = State::init; next = State::recompute; deadlock = false; invariants = [State::div_inv]; }
model guarded_action { init = State::init; next = State::recompute; deadlock = false; invariants = [State::div_guarded]; }
model bad_init { init = State::init_zero; next = State::stay; deadlock = false; invariants = [State::div_inv]; }
model bad_step { init = State::init; next = State::break_d; deadlock = false; invariants = [State::div_inv]; }
"#;
    for m in ["div_stay", "div_guarded", "seq_stay", "max_stay", "div_action", "guarded_action"] {
        let p = load_inline(p1l, Some(m));
        assert_eq!(
            prove(&p, &ProveOptions::default()).outcome,
            ProveOutcome::Proved,
            "{m}: must prove inductively"
        );
    }
    for bad in ["bad_init", "bad_step"] {
        let p = load_inline(p1l, Some(bad));
        assert!(
            matches!(prove(&p, &ProveOptions::default()).outcome, ProveOutcome::Failed { .. }),
            "{bad}: unsafe wd must still fail prove"
        );
    }

    // 2. P1-M: multi-binder quantifiers with dependent domains match nested `nest()` semantics.
    let p1m = r#"
struct State {
    sq: Seq<Int>,
}

impl State {
    action init() -> State {
        State { sq: [7, 8] }
    }

    action stay(self) -> State {
        self
    }

    fn dep_ok(self) -> Bool {
        exists x in {0, 1},
        y in {x * 10} {
            y == 0 || 10 / (x - 1) > 0
        }
    }

    fn dep_dom_ok(self) -> Bool {
        exists x in {0, 1},
        y in {10 / (1 - x)} {
            true
        }
    }

    fn dep_dom_all(self) -> Bool {
        all x in {0, 1},
        y in {10 / (1 - x)} {
            false
        }
    }

    fn dep_miss(self) -> Bool {
        exists x in {0, 1},
        y in {x * 10} {
            (x == 0 && y == 10) || self.sq[2 * x + 1] < 0 || x == 1
        }
    }

    fn dep_miss_all(self) -> Bool {
        all x in {0, 1},
        y in {x * 10} {
            !(x == 0 && y == 10) && (self.sq[2 * x + 1] > 0 || x == 1)
        }
    }

    fn dep_kind(self) -> Bool {
        exists x in {0, 1},
        y in {x * 10} {
            (x == 0 && y == 10) || self.sq[2 * x + 1] < 0
        }
    }
}

model dep_ok {
    init = State::init;
    next = State::stay;
    deadlock = false;
    invariants = [State::dep_ok];
}

model dep_dom_ok {
    init = State::init;
    next = State::stay;
    deadlock = false;
    invariants = [State::dep_dom_ok];
}

model dep_dom_all {
    init = State::init;
    next = State::stay;
    deadlock = false;
    invariants = [State::dep_dom_all];
}

model dep_miss {
    init = State::init;
    next = State::stay;
    deadlock = false;
    invariants = [State::dep_miss];
}

model dep_miss_all {
    init = State::init;
    next = State::stay;
    deadlock = false;
    invariants = [State::dep_miss_all];
}

model dep_kind {
    init = State::init;
    next = State::stay;
    deadlock = false;
    invariants = [State::dep_kind];
}
"#;
    for ok_m in ["dep_ok", "dep_dom_ok"] {
        let p = load_inline(p1m, Some(ok_m));
        assert_eq!(prove(&p, &ProveOptions::default()).outcome, ProveOutcome::Proved, "{ok_m}");
        assert_eq!(
            check_symbolic(&p, &SymbolicOptions { depth: 1, ..SymbolicOptions::default() }).outcome,
            SymbolicOutcome::Ok,
            "{ok_m}"
        );
    }
    assert!(matches!(
        check_symbolic(
            &load_inline(p1m, Some("dep_dom_all")),
            &SymbolicOptions { depth: 1, ..SymbolicOptions::default() },
        )
        .outcome,
        SymbolicOutcome::InvariantViolated { .. }
    ));
    for err_m in ["dep_miss", "dep_miss_all", "dep_kind"] {
        let p = load_inline(p1m, Some(err_m));
        assert!(
            matches!(
                check_symbolic(&p, &SymbolicOptions { depth: 1, ..SymbolicOptions::default() })
                    .outcome,
                SymbolicOutcome::Error { .. }
            ),
            "{err_m}: symbolic must catch runtime error"
        );
    }

    // 3. P1-N: huge `--timeout` values never panic or trigger Z3 u32 parameter errors.
    let p = load_inline(p1l, Some("div_stay"));
    assert_eq!(
        prove(
            &p,
            &ProveOptions {
                timeout: std::time::Duration::from_secs(u64::MAX),
                ..ProveOptions::default()
            }
        )
        .outcome,
        ProveOutcome::Proved
    );
    assert_eq!(
        check_symbolic(
            &p,
            &SymbolicOptions {
                depth: 1,
                timeout: std::time::Duration::from_secs(u64::MAX),
                ..SymbolicOptions::default()
            },
        )
        .outcome,
        SymbolicOutcome::Ok
    );
}

#[test]
fn audit14_p2_n_and_p3_map_keys_constraints_assumptions_and_order() {
    // 1. P2-N: all 6 models of redteam/repros/smt/p2n_unchecked_eval_errors.spock.
    let p2n = std::fs::read_to_string(
        std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../redteam/repros/smt/p2n_unchecked_eval_errors.spock"),
    )
    .expect("read p2n_unchecked_eval_errors.spock");
    for m in ["key_eq", "key_or_true", "key_act", "key_plain", "cons_err", "assume_err"] {
        let p = load_inline(&p2n, Some(m));
        let pr = prove(&p, &ProveOptions::default());
        assert!(
            !matches!(pr.outcome, ProveOutcome::Proved),
            "{m}: prove must not prove erroneous spec: {pr:#?}"
        );
        let sym = check_symbolic(&p, &SymbolicOptions { depth: 2, ..SymbolicOptions::default() });
        assert!(
            matches!(sym.outcome, SymbolicOutcome::Error { .. }),
            "{m}: symbolic must catch runtime error at depth 2: {sym:#?}"
        );
    }

    // 2. P2-N + EPR soundness: an EPR-shaped partial map missing a key must not falsely prove.
    let epr_partial = r#"
type Node;
struct State { m: Map<Node, Bool> }
impl State {
    action init() -> State { State { m: {} } }
    action stay(self) -> State { self }
    fn bad(self) -> Bool { all n: Node { self.m[n] == self.m[n] } }
}
model m { type Node = {n1, n2}; init = State::init; next = State::stay; deadlock = false; invariants = [State::bad]; }
"#;
    let ep = load_inline(epr_partial, Some("m"));
    assert!(
        matches!(prove(&ep, &ProveOptions::default()).outcome, ProveOutcome::Failed { .. }),
        "EPR must not falsely prove partial map indexing"
    );

    // 3. P3 #2: decoded sets of sets sort shorter collections first (RFD0001 order).
    let set_order = r#"
struct State { ss: Set<Set<Int>> }
impl State {
    action init() -> State { State { ss: {{0, 1}, {1}} } }
    action stay(self) -> State { self }
    fn fail(self) -> Bool { false }
}
model m { init = State::init; next = State::stay; deadlock = false; invariants = [State::fail]; }
"#;
    let so = load_inline(set_order, Some("m"));
    let sym = check_symbolic(&so, &SymbolicOptions { depth: 0, ..SymbolicOptions::default() });
    let SymbolicOutcome::InvariantViolated { trace, .. } = sym.outcome else {
        panic!("expected violation");
    };
    let spock_ir::Value::Set(outer) = &trace[0].fields[0] else {
        panic!("expected Set<Set<Int>>");
    };
    assert_eq!(
        outer,
        &[
            spock_ir::Value::Set(vec![spock_ir::Value::Int(1)]),
            spock_ir::Value::Set(vec![spock_ir::Value::Int(0), spock_ir::Value::Int(1)]),
        ],
        "shorter sets must sort before longer sets"
    );
}

#[test]
fn audit15_p1_o_p2_o_p2_p_nested_update_out_of_range_key_and_epr_state_origin() {
    // 1. P1-O: nested map/seq updates inside helpers, lets, nested structs, and invariants
    //    must close `__u_N` let-binders in scope (never emit "unknown constant __u_N").
    let p1o = r#"
const K: Int = 5;
struct P { a: Int, b: Int }
struct Inner { pm: Map<0..=1, P> }
struct State { pm: Map<0..=1, P>, sq: Seq<P>, inner: Inner, x: 0..=1 }
fn bump(s: State) -> State { State { ..s, pm: s.pm.update(0, P { ..s.pm[0], a: 9 }), x: 1 } }
fn bump_seq(s: State) -> State { State { ..s, sq: s.sq.update(0, P { ..s.sq[0], a: 9 }), x: 1 } }
impl State {
    action init() -> State {
        State {
            pm: {0 -> P { a: 1, b: 2 }, 1 -> P { a: 1, b: 2 }},
            sq: [P { a: 1, b: 2 }],
            inner: Inner { pm: {0 -> P { a: 1, b: 2 }, 1 -> P { a: 1, b: 2 }} },
            x: 0,
        }
    }
    action direct(self) -> State { require self.x == 0; State { ..self, pm: self.pm.update(0, P { ..self.pm[0], a: 9 }), x: 1 } }
    action via_helper(self) -> State { require self.x == 0; bump(self) }
    action via_let(self) -> State { require self.x == 0; let t = State { ..self, pm: self.pm.update(0, P { ..self.pm[0], a: 9 }) }; State { ..t, x: 1 } }
    action via_seq_helper(self) -> State { require self.x == 0; bump_seq(self) }
    action deep(self) -> State { require self.x == 0; State { ..self, inner: Inner { ..self.inner, pm: self.inner.pm.update(0, P { ..self.inner.pm[0], a: 9 }) }, x: 1 } }
    action missing_in_let(self) -> State { let t = State { ..self, pm: self.pm.update(K, P { ..self.pm[K], a: 9 }) }; self }
    fn yes(self) -> Bool { true }
    fn inv_bumped(self) -> Bool { bump(self).pm[0].a == 9 }
}
model direct { init = State::init; next = State::direct; deadlock = false; invariants = [State::yes]; }
model via_helper { init = State::init; next = State::via_helper; deadlock = false; invariants = [State::yes]; }
model via_let { init = State::init; next = State::via_let; deadlock = false; invariants = [State::yes]; }
model via_seq_helper { init = State::init; next = State::via_seq_helper; deadlock = false; invariants = [State::yes]; }
model deep { init = State::init; next = State::deep; deadlock = false; invariants = [State::yes]; }
model inv_bumped { init = State::init; next = State::direct; deadlock = false; invariants = [State::inv_bumped]; }
model missing_in_let { init = State::init; next = State::missing_in_let; deadlock = false; invariants = [State::yes]; }
"#;
    for m in ["direct", "via_helper", "via_let", "inv_bumped"] {
        let p = load_inline(p1o, Some(m));
        assert!(
            matches!(prove(&p, &ProveOptions::default()).outcome, ProveOutcome::Proved),
            "{m}: expected Proved"
        );
        assert!(
            matches!(
                check_symbolic(&p, &SymbolicOptions { depth: 3, ..SymbolicOptions::default() })
                    .outcome,
                SymbolicOutcome::Ok
            ),
            "{m}: expected symbolic Ok"
        );
    }
    for m in ["via_seq_helper", "deep"] {
        let p = load_inline(p1o, Some(m));
        assert!(
            matches!(prove(&p, &ProveOptions::default()).outcome, ProveOutcome::Failed { .. }),
            "{m}: expected inductive CTI (not solver error)"
        );
        assert!(
            matches!(
                check_symbolic(&p, &SymbolicOptions { depth: 3, ..SymbolicOptions::default() })
                    .outcome,
                SymbolicOutcome::Ok
            ),
            "{m}: expected symbolic Ok"
        );
    }
    {
        let p = load_inline(p1o, Some("missing_in_let"));
        let pr = prove(&p, &ProveOptions::default());
        assert!(
            matches!(pr.outcome, ProveOutcome::Failed { .. }),
            "missing_in_let: expected Failed CTI, got {pr:#?}"
        );
        let sym = check_symbolic(&p, &SymbolicOptions { depth: 2, ..SymbolicOptions::default() });
        match &sym.outcome {
            SymbolicOutcome::Error { message, .. } => {
                assert!(
                    message.contains("the key isn't in the map"),
                    "missing_in_let: expected missing-key error, got {message}"
                );
            }
            other => panic!("missing_in_let: expected Error, got {other:#?}"),
        }
    }

    // 2. P2-O: proved-total maps must NOT discharge keys outside the declared key type.
    let p2o = r#"
const K: Int = 5;
struct State { m: Map<0..=1, Int>, x: 0..=1 }
fn narrow(s: State, k: 0..=1) -> Bool { s.m[k] == s.m[k] }
impl State {
    action init() -> State { State { m: {0 -> 1, 1 -> 2}, x: 0 } }
    action stay(self) -> State { self }
    fn lit_oob(self) -> Bool { self.m[5] == self.m[5] }
    fn const_oob(self) -> Bool { self.m[K] == self.m[K] }
    fn expr_oob(self) -> Bool { self.m[self.x + 2] == self.m[self.x + 2] }
    fn narrow_oob(self) -> Bool { narrow(self, 5) }
}
model lit_oob { init = State::init; next = State::stay; deadlock = false; invariants = [State::lit_oob]; }
model const_oob { init = State::init; next = State::stay; deadlock = false; invariants = [State::const_oob]; }
model expr_oob { init = State::init; next = State::stay; deadlock = false; invariants = [State::expr_oob]; }
model narrow_oob { init = State::init; next = State::stay; deadlock = false; invariants = [State::narrow_oob]; }
"#;
    for m in ["lit_oob", "const_oob", "expr_oob", "narrow_oob"] {
        let p = load_inline(p2o, Some(m));
        let pr = prove(&p, &ProveOptions::default());
        assert!(
            matches!(pr.outcome, ProveOutcome::Failed { .. }),
            "P2-O {m}: prove must not discharge out-of-range key on proved-total map: {pr:#?}"
        );
        let sym = check_symbolic(&p, &SymbolicOptions { depth: 1, ..SymbolicOptions::default() });
        assert!(
            matches!(sym.outcome, SymbolicOutcome::Error { .. }),
            "P2-O {m}: symbolic must catch out-of-range key error: {sym:#?}"
        );
    }

    // 3. P2-P: EPR must only treat map lookups on the verified `self` parameter as total,
    //    never on arbitrary `State`-typed values (`let t = State { ..self, m: {} }; t.m[n]`,
    //    helpers returning modified `State`, or `init`).
    let p2p = r#"
type Node;
struct State { m: Map<Node, Bool> }
fn wiped(s: State) -> State { State { ..s, m: {} } }
impl State {
    action init() -> State { State { m: { n -> true for n: Node } } }
    action stay(self) -> State { self }
    fn via_let(self) -> Bool {
        let t = State { ..self, m: {} };
        all n: Node { t.m[n] == t.m[n] }
    }
    fn via_helper(self) -> Bool {
        all n: Node { wiped(self).m[n] == wiped(self).m[n] }
    }
}
model via_let { type Node = {n1, n2}; init = State::init; next = State::stay; deadlock = false; invariants = [State::via_let]; }
model via_helper { type Node = {n1, n2}; init = State::init; next = State::stay; deadlock = false; invariants = [State::via_helper]; }
"#;
    for m in ["via_let", "via_helper"] {
        let p = load_inline(p2p, Some(m));
        let pr = prove(&p, &ProveOptions::default());
        assert!(
            matches!(pr.outcome, ProveOutcome::Failed { .. }),
            "P2-P {m}: EPR must not treat arbitrary State-typed map as proved total: {pr:#?}"
        );
    }

    // 4. Performance regression guards + 2D total-map soundness:
    //    - specs/lock_hs.spock --model two_procs and specs/crdt.spock --model mc must prove cleanly.
    //    - Out-of-range outer or inner key on a proved-total 2D map must NOT be discharged.
    let lock_hs = load_spec("lock_hs.spock", Some("two_procs"));
    let pr = prove(&lock_hs, &ProveOptions::default());
    assert!(
        matches!(pr.outcome, ProveOutcome::Proved),
        "lock_hs two_procs must prove cleanly and fast: {pr:#?}"
    );
    let crdt = load_spec("crdt.spock", Some("mc"));
    let pr = prove(&crdt, &ProveOptions::default());
    assert!(
        matches!(pr.outcome, ProveOutcome::Proved),
        "crdt mc must prove cleanly and fast via 2D total maps: {pr:#?}"
    );
    let map2d_oob = r#"
struct State { m: Map<0..=1, Map<0..=1, Int>> }
impl State {
    action init() -> State { State { m: { p -> { q -> 0 for q: 0..=1 } for p: 0..=1 } } }
    action stay(self) -> State { self }
    fn inner_oob(self) -> Bool { self.m[0][5] == self.m[0][5] }
    fn outer_oob(self) -> Bool { self.m[5][0] == self.m[5][0] }
    fn ok_2d(self) -> Bool { all p: 0..=1 { all q: 0..=1 { self.m[p][q] == 0 } } }
}
model inner_oob { init = State::init; next = State::stay; deadlock = false; invariants = [State::inner_oob]; }
model outer_oob { init = State::init; next = State::stay; deadlock = false; invariants = [State::outer_oob]; }
model ok_2d { init = State::init; next = State::stay; deadlock = false; invariants = [State::ok_2d]; }
"#;
    for m in ["inner_oob", "outer_oob"] {
        let p = load_inline(map2d_oob, Some(m));
        assert!(
            matches!(prove(&p, &ProveOptions::default()).outcome, ProveOutcome::Failed { .. }),
            "2D total map must not discharge out-of-range key in {m}"
        );
    }
    {
        let p = load_inline(map2d_oob, Some("ok_2d"));
        assert!(
            matches!(prove(&p, &ProveOptions::default()).outcome, ProveOutcome::Proved),
            "ok_2d must prove via dom2_f"
        );
    }
}

#[test]
fn audit15_part3_p2_q_p2_s_and_timeout_zero() {
    // 1. P2-Q: `{ k -> v for k in D }.len()` and `{ k -> v }.len()` must still check `v`
    //    and duplicate map keys.
    let p2q = r#"
struct State { sq: Seq<Int>, m: Map<Int, Int> }
impl State {
    action init() -> State { State { sq: [7, 8], m: {0 -> 1} } }
    action stay(self) -> State { self }
    fn len_seq(self) -> Bool { { x -> self.sq[x] for x in {0, 1, 2} }.len() >= 0 }
    fn len_div(self) -> Bool { { x -> 10 / (x - 1) for x in {0, 1} }.len() >= 0 }
    fn len_key(self) -> Bool { { x -> self.m[x] for x in {0, 1} }.len() == 2 }
    fn len_type(self) -> Bool { { b -> 10 / (if b { 1 } else { 0 }) for b: Bool }.len() == 2 }
    fn len_lit_val(self) -> Bool { { 0 -> 10 / 0 }.len() == 1 }
    fn len_lit_dup(self) -> Bool { { 0 -> 1, 0 -> 2 }.len() == 1 }
    fn ok(self) -> Bool { { x -> self.sq[x] for x in {0, 1} }.len() == 2 }
}
model len_seq { init = State::init; next = State::stay; deadlock = false; invariants = [State::len_seq]; }
model len_div { init = State::init; next = State::stay; deadlock = false; invariants = [State::len_div]; }
model len_key { init = State::init; next = State::stay; deadlock = false; invariants = [State::len_key]; }
model len_type { init = State::init; next = State::stay; deadlock = false; invariants = [State::len_type]; }
model len_lit_val { init = State::init; next = State::stay; deadlock = false; invariants = [State::len_lit_val]; }
model len_lit_dup { init = State::init; next = State::stay; deadlock = false; invariants = [State::len_lit_dup]; }
model ok { init = State::init; next = State::stay; deadlock = false; invariants = [State::ok]; }
"#;
    for m in ["len_seq", "len_div", "len_key", "len_type", "len_lit_val", "len_lit_dup"] {
        let p = load_inline(p2q, Some(m));
        assert!(
            matches!(prove(&p, &ProveOptions::default()).outcome, ProveOutcome::Failed { .. }),
            "P2-Q {m}: prove must not skip value/dup checks in Map::len"
        );
        assert!(
            matches!(
                check_symbolic(&p, &SymbolicOptions { depth: 1, ..SymbolicOptions::default() })
                    .outcome,
                SymbolicOutcome::Error { .. }
            ),
            "P2-Q {m}: symbolic must catch value/dup error in Map::len"
        );
    }
    {
        let p = load_inline(p2q, Some("ok"));
        assert!(matches!(prove(&p, &ProveOptions::default()).outcome, ProveOutcome::Proved));
    }

    // 2. P2-S: `prove` must check `choose` witnesses inside invariants, inductive invariants,
    //    and constraints (not only inside actions).
    let p2s = r#"
type Node =
    | N1
    | N2;

struct State {
    s: Set<Node>,
    t: Set<Int>,
    x: Int,
}

impl State {
    action init() -> State {
        State { s: {}, t: {}, x: 0 }
    }

    action stay(self) -> State {
        self
    }

    fn yes(self) -> Bool {
        true
    }

    fn b_or(self) -> Bool {
        (
            choose k in self.s {
                k == N1
            }
        ) == N1
        || true
    }

    fn d_int_or(self) -> Bool {
        (
            choose k in self.t {
                k == 1
            }
        ) == 1
        || true
    }

    fn f_eq_self(self) -> Bool {
        (
            choose k in self.s {
                true
            }
        ) == (
            choose k in self.s {
                true
            }
        )
    }

    fn g_int_all(self) -> Bool {
        all i in {1, 2} {
            (
                choose k in self.t {
                    k == i
                }
            ) == i
            || true
        }
    }

    fn cons(self) -> Bool {
        (
            choose k in self.t {
                true
            }
        ) * 0 == 0
    }
}

model b_or {
    init = State::init;
    next = State::stay;
    deadlock = false;
    invariants = [State::b_or];
}

model d_int_or {
    init = State::init;
    next = State::stay;
    deadlock = false;
    invariants = [State::d_int_or];
}

model f_eq_self {
    init = State::init;
    next = State::stay;
    deadlock = false;
    invariants = [State::f_eq_self];
}

model g_int_all {
    init = State::init;
    next = State::stay;
    deadlock = false;
    invariants = [State::g_int_all];
}

model ind_or {
    init = State::init;
    next = State::stay;
    deadlock = false;
    invariants = [State::yes];
    inductive = [State::d_int_or];
}

model cons {
    init = State::init;
    next = State::stay;
    deadlock = false;
    invariants = [State::yes];
    constraints = [State::cons];
}
"#;
    for m in ["b_or", "d_int_or", "f_eq_self", "g_int_all", "ind_or", "cons"] {
        let p = load_inline(p2s, Some(m));
        assert!(
            matches!(prove(&p, &ProveOptions::default()).outcome, ProveOutcome::Failed { .. }),
            "P2-S {m}: prove must check choose witness in predicates"
        );
    }

    // 3. P3 #1: `timeout = Duration::ZERO` means no per-query limit consistently in `prove`
    //    (never clamped to 1 ms).
    let tc = load_spec("tcommit.spock", Some("three_rms"));
    let pr = prove(
        &tc,
        &ProveOptions {
            timeout: std::time::Duration::ZERO,
            dump_smt: true,
            ..ProveOptions::default()
        },
    );
    assert!(
        matches!(pr.outcome, ProveOutcome::Proved),
        "prove --timeout 0 must mean no limit, not 1 ms timeout: {pr:#?}"
    );
}

#[test]
fn audit15_part6_p1_p_filtered_comp_binders_and_p2_u_symbolic_step_choose() {
    // 1. P1-P: binders ranging over filtered comprehensions with evaluation checks in the
    //    filter must push `ScopeFrame::Bound` before calling `in_domain` (never emit free
    //    `__q_N` / `__mk_N` / `__el_N` constants).
    let p1p = std::fs::read_to_string(
        std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../redteam/repros/smt/p1p_filtered_comprehension_free_binder.spock"),
    )
    .expect("read p1p_filtered_comprehension_free_binder.spock");
    for m in [
        "g_div",
        "g_key",
        "node_key",
        "no_outer_filter",
        "plain_filter",
        "q_all_div",
        "q_any_div",
        "q_all_key",
        "q_map_div",
        "act_all",
    ] {
        let p = load_inline(&p1p, Some(m));
        let pr = prove(&p, &ProveOptions::default());
        assert!(
            !matches!(pr.outcome, ProveOutcome::Error { .. }),
            "P1-P {m}: prove must not emit free-binder solver error: {pr:#?}"
        );
        let sym = check_symbolic(&p, &SymbolicOptions { depth: 2, ..SymbolicOptions::default() });
        assert!(
            matches!(sym.outcome, SymbolicOutcome::Ok),
            "P1-P {m}: symbolic must succeed cleanly: {sym:#?}"
        );
    }

    // 2. P2-U: `--symbolic` must check `choose` witnesses in step properties and refinement.
    let p2u = std::fs::read_to_string(std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join(
        "../../redteam/repros/smt/p2u_symbolic_ignores_choose_witness_in_step_properties.spock",
    ))
    .expect("read p2u_symbolic_ignores_choose_witness_in_step_properties.spock");
    for m in ["sp_choose", "sp_choose_self", "sp_choose_type", "ref_late", "sp_div"] {
        let p = load_inline(&p2u, Some(m));
        let sym = check_symbolic(&p, &SymbolicOptions { depth: 2, ..SymbolicOptions::default() });
        assert!(
            matches!(sym.outcome, SymbolicOutcome::Error { .. }),
            "P2-U {m}: symbolic must catch missing choose witness / eval error in step property: {sym:#?}"
        );
    }
    {
        let p = load_inline(&p2u, Some("sp_ok"));
        let sym = check_symbolic(&p, &SymbolicOptions { depth: 2, ..SymbolicOptions::default() });
        assert!(matches!(sym.outcome, SymbolicOutcome::Ok), "P2-U sp_ok must pass: {sym:#?}");
    }

    // 3. P2-R + P3 #2: all evaluation / choose-witness failures carry `ObligationKind::WellDefined`
    //    and exit uniformly with code 12 (never 13 for step-property wd, never matched as an
    //    invariant violation by the graded suite, `spock check`).
    let p2r = std::fs::read_to_string(
        std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../redteam/repros/p2r_test_eval_error_as_violation.spock"),
    )
    .expect("read p2r_test_eval_error_as_violation.spock");
    for m in ["abstract_inv", "abstract_named"] {
        let p = load_inline_abstract(&p2r, Some(m));
        let pr = prove(&p, &ProveOptions::default());
        assert_eq!(pr.outcome.exit_code(), 12, "P2-R {m} must exit 12: {pr:#?}");
        match &pr.outcome {
            ProveOutcome::Failed { failures } => {
                assert!(
                    failures.iter().all(|f| f.kind == spock_smt::ObligationKind::WellDefined),
                    "P2-R {m} must classify div-by-zero as WellDefined: {failures:#?}"
                );
            }
            other => panic!("P2-R {m} expected Failed(WellDefined), got {other:#?}"),
        }
    }
    let sp_div = load_inline(&p2u, Some("sp_div"));
    let sp_div_pr = prove(&sp_div, &ProveOptions::default());
    assert_eq!(
        sp_div_pr.outcome.exit_code(),
        12,
        "P3 #2: step-property well-definedness failure must exit 12, not 13: {sp_div_pr:#?}"
    );
    match &sp_div_pr.outcome {
        ProveOutcome::Failed { failures } => {
            assert!(
                failures.iter().all(|f| f.kind == spock_smt::ObligationKind::WellDefined),
                "P3 #2: step-property div-by-zero must be WellDefined: {failures:#?}"
            );
        }
        other => panic!("P3 #2 expected Failed(WellDefined), got {other:#?}"),
    }

    // 4. P2-V: comprehension membership shortcuts must emit filter evaluation checks over the
    //    entire domain, not only at the tested element.
    let p2v =
        std::fs::read_to_string(std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join(
            "../../redteam/repros/smt/p2v_comprehension_membership_skips_other_elements.spock",
        ))
        .expect("read p2v_comprehension_membership_skips_other_elements.spock");
    for m in
        ["m_filter", "m_filter_not", "m_union", "m_tuple", "act_member", "m_value", "m_all_dom"]
    {
        let p = load_inline(&p2v, Some(m));
        let pr = prove(&p, &ProveOptions { no_cache: true, ..ProveOptions::default() });
        assert!(
            matches!(pr.outcome, ProveOutcome::Failed { .. }),
            "P2-V {m}: prove must catch filter eval error on other domain elements: {pr:#?}"
        );
        let sym = check_symbolic(&p, &SymbolicOptions { depth: 2, ..SymbolicOptions::default() });
        assert!(
            matches!(sym.outcome, SymbolicOutcome::Error { .. }),
            "P2-V {m}: symbolic must catch filter eval error on other domain elements: {sym:#?}"
        );
    }
    for m in ["ok_filter", "ok_tuple"] {
        let p = load_inline(&p2v, Some(m));
        let pr = prove(&p, &ProveOptions { no_cache: true, ..ProveOptions::default() });
        assert!(matches!(pr.outcome, ProveOutcome::Proved), "P2-V {m} must prove: {pr:#?}");
    }

    // 5. ProveOptions `no_cache` & `cache_dir` isolation.
    let tmp = std::env::temp_dir().join(format!("spock-smt-cache-opts-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    let lock = load_spec("lock_hs.spock", Some("two_procs"));
    let pr1 = prove(
        &lock,
        &ProveOptions { no_cache: true, cache_dir: Some(tmp.clone()), ..Default::default() },
    );
    assert!(matches!(pr1.outcome, ProveOutcome::Proved), "lock_hs no_cache must prove: {pr1:#?}");
    assert!(!tmp.join("smt").exists(), "no_cache must not create smt cache dir");
    let pr2 = prove(
        &lock,
        &ProveOptions { no_cache: false, cache_dir: Some(tmp.clone()), ..Default::default() },
    );
    assert!(matches!(pr2.outcome, ProveOutcome::Proved), "lock_hs cache_dir must prove: {pr2:#?}");
    assert!(tmp.join("smt/v1/store").is_file(), "cache_dir must populate smt/v1/store");
    let _ = std::fs::remove_dir_all(&tmp);
}

#[test]
fn audit_16_p2w_p2x_p3_regressions() {
    use spock_ir::Value;
    use spock_smt::Solver;

    // 1. P2-W: comprehension-lambda set membership must decode non-empty post-state sets
    //    (never silently drop elements when Z3 replies with an unevaluated `exists`).
    let p2w = r#"
type Person;
struct PS { dest: 1..=2, waiting: Bool }
struct State { ps: Map<Person, PS>, buttons: Set<1..=2>, n: 0..=1 }
impl State {
    action init() -> State {
        State { ps: { p -> PS { dest: 2, waiting: true } for p: Person }, buttons: {}, n: 0 }
    }
    action board(self) -> State {
        let g = { p for p: Person if self.ps[p].waiting };
        require !g.is_empty();
        State { ..self, buttons: self.buttons | { self.ps[p].dest for p in g }, n: 1 }
    }
    action board_direct(self) -> State {
        State { ..self, buttons: self.buttons | { self.ps[p].dest for p: Person if self.ps[p].waiting }, n: 1 }
    }
    fn none_pressed(self) -> Bool { self.buttons.is_empty() }
}
model board { type Person = {p1, p2}; init = State::init; next = State::board; deadlock = false; invariants = [State::none_pressed]; }
model board_direct { type Person = {p1, p2}; init = State::init; next = State::board_direct; deadlock = false; invariants = [State::none_pressed]; }
"#;
    for m in ["board", "board_direct"] {
        let p = load_inline(p2w, Some(m));
        let pr = prove(&p, &ProveOptions { no_cache: true, ..Default::default() });
        let ProveOutcome::Failed { failures } = &pr.outcome else {
            panic!("P2-W {m} prove must fail with CTI: {pr:#?}");
        };
        let post = failures[0].cti.post.as_ref().expect("post_state must decode");
        assert!(
            matches!(&post.fields[1], Value::Set(items) if !items.is_empty()),
            "P2-W {m} prove CTI must show non-empty buttons set: {post:#?}"
        );
        let sym = check_symbolic(&p, &SymbolicOptions { depth: 2, ..Default::default() });
        let SymbolicOutcome::InvariantViolated { trace, .. } = &sym.outcome else {
            panic!("P2-W {m} symbolic must violate: {sym:#?}");
        };
        let last = trace.last().expect("non-empty trace");
        assert!(
            matches!(&last.fields[1], Value::Set(items) if !items.is_empty()),
            "P2-W {m} symbolic trace must show non-empty buttons set: {last:#?}"
        );
    }

    // 2. P2-X: cvc5 theory-limitation errors surface cleanly as Unknown (never raw exit 150)
    //    with cvc5's message preserved in both single-worker and pooled multi-worker modes.
    if std::process::Command::new("cvc5").arg("--version").output().is_ok() {
        let lock = load_spec("lock_hs.spock", Some("two_procs"));
        let res = prove(
            &lock,
            &ProveOptions { solver: Solver::Cvc5, no_cache: true, ..Default::default() },
        );
        let ProveOutcome::Unknown { unknowns } = &res.outcome else {
            panic!("P2-X lock_hs cvc5 must report Unknown (not Error): {res:#?}");
        };
        assert!(
            unknowns.iter().all(|u| u.reason.contains("cvc5:")),
            "P2-X lock_hs cvc5 must preserve cvc5 reason: {unknowns:#?}"
        );
    }

    // 3. P3: recursive-function refusal does not advertise non-existent Lean export.
    let rec = r#"
fn fact(n: Int) -> Int { if n <= 0 { 1 } else { n * fact(n - 1) } }
struct State { x: Int }
impl State {
    action init() -> State { State { x: 0 } }
    action next(self) -> State { self }
    fn ok(self) -> Bool { fact(self.x) >= 1 }
}
model m { init = State::init; next = State::next; deadlock = false; invariants = [State::ok]; }
"#;
    let rec_prog = load_inline(rec, Some("m"));
    let pr = prove(&rec_prog, &ProveOptions { no_cache: true, ..Default::default() });
    let ProveOutcome::Error { message, .. } = &pr.outcome else {
        panic!("recursive fn must error: {pr:#?}");
    };
    assert!(!message.contains("Lean"), "P3 refusal must not mention Lean export: {message}");
}

#[test]
fn cti_reachability_triage_distinguishes_real_bugs_from_weak_invariants() {
    use spock_smt::{CtiReachability, TriageOptions, triage_cti_reachability, triage_failure_ctis};

    // 1. Real protocol bug (abstract model): tcommit missing `not_committed()` on abort,
    //    with `committed_implies_can_commit` ruling out unreachable `(Working, Committed)` pre-states.
    //    Now every CTI pre-state (`Prepared`, `Committed`) IS genuinely reachable from `init`!
    let buggy_tcommit = r#"
type RM;

type RMState =
    | Working
    | Prepared
    | Committed
    | Aborted

struct State {
    rm_state: Map<RM, RMState>,
}

impl State {
    action init() -> State {
        State { rm_state: {rm -> Working for rm: RM} }
    }

    fn can_commit(self) -> Bool {
        all rm: RM {
            self.rm_state[rm] == Prepared || self.rm_state[rm] == Committed
        }
    }

    action prepare(self, rm: RM) -> State {
        require self.rm_state[rm] == Working;
        Self {
            ..self,
            rm_state: self.rm_state.update(rm, Prepared),
        }
    }

    action decide(self, rm: RM) -> State {
        any {
            {
                require self.rm_state[rm] == Prepared && self.can_commit();
                Self {
                    ..self,
                    rm_state: self.rm_state.update(rm, Committed),
                }
            },
            {
                require self.rm_state[rm] in {Working, Prepared};
                Self {
                    ..self,
                    rm_state: self.rm_state.update(rm, Aborted),
                }
            },
        }
    }

    action next(self) -> State {
        any rm: RM { self.prepare(rm), self.decide(rm) }
    }

    fn consistent(self) -> Bool {
        all r1: RM,
        r2: RM {
            !(self.rm_state[r1] == Aborted && self.rm_state[r2] == Committed)
        }
    }

    fn committed_implies_can_commit(self) -> Bool {
        all r: RM {
            self.rm_state[r] == Committed ==> self.can_commit()
        }
    }
}

model unbounded {
    init = State::init;
    next = State::next;
    deadlock = false;
    invariants = [State::consistent];
    inductive = [
        State::consistent,
        State::committed_implies_can_commit,
    ];
}
"#;
    let bug_prog = load_inline_abstract(buggy_tcommit, Some("unbounded"));
    let bug_report = prove(&bug_prog, &ProveOptions { no_cache: true, ..Default::default() });
    let ProveOutcome::Failed { failures } = &bug_report.outcome else {
        panic!("buggy tcommit must fail prove: {bug_report:#?}");
    };
    let triaged = triage_failure_ctis(&bug_prog, &bug_report, &TriageOptions::default());
    assert_eq!(triaged.len(), failures.len());
    let Some(CtiReachability::Reachable { witness }) = &triaged[0] else {
        panic!("buggy tcommit CTI pre-state must be classified Reachable: {triaged:#?}");
    };
    let pre = failures[0].cti.pre.as_ref().expect("pre-state decoded");
    assert_eq!(
        witness.last().unwrap().fields,
        pre.fields,
        "witness trace must end at the exact CTI pre-state"
    );

    // 2. Safe spec with a non-inductive invariant: `x >= 0 && y == 2 * x` always holds on
    //    reachable states, so `y >= 0` is true everywhere, yet not inductive without `x >= 0`
    //    or `y == 2 * x`. Its CTI pre-state (`x < 0`) is UNREACHABLE!
    let weak_inv = r#"
struct State { x: Int, y: Int }
impl State {
    action init() -> State { State { x: 0, y: 0 } }
    action step(self) -> State { Self { x: self.x + 1, y: self.y + self.x } }
    fn nonneg_y(self) -> Bool { self.y >= 0 }
}
model m { init = State::init; next = State::step; deadlock = false; invariants = [State::nonneg_y]; }
"#;
    let weak_prog = load_inline(weak_inv, Some("m"));
    let weak_report = prove(&weak_prog, &ProveOptions { no_cache: true, ..Default::default() });
    let ProveOutcome::Failed { failures: weak_fails } = &weak_report.outcome else {
        panic!("weak invariant must fail prove with CTI: {weak_report:#?}");
    };
    let weak_pre = weak_fails[0].cti.pre.as_ref().expect("pre-state decoded");
    let weak_triage = triage_cti_reachability(&weak_prog, weak_pre, &TriageOptions::default());
    assert_eq!(
        weak_triage,
        Some(CtiReachability::Unreachable { depth: 6 }),
        "unreachable CTI pre-state must be classified Unreachable: {weak_triage:#?}"
    );
}

#[test]
fn audit_16_part2_p1r_p2y_p3_regressions() {
    use spock_ir::{TypeDefKind, Value};
    use spock_smt::{CtiReachability, TriageOptions, triage_failure_ctis};

    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");

    // P1-R: none of the three correct models may have a CTI triaged as `Reachable`.
    for (rel, model) in [
        ("redteam/repros/smt/p1r_triage_false_real_bug.spock", Some("every")),
        ("redteam/repros/smt/p1r_triage_false_real_bug_const.spock", Some("every")),
        ("redteam/repros/smt/p1r_triage_false_real_bug_constraint.spock", Some("m")),
    ] {
        let path = root.join(rel);
        let src = std::fs::read_to_string(&path).unwrap();
        let prog = load_inline_abstract(&src, model);
        let rep = prove(&prog, &ProveOptions { no_cache: true, ..Default::default() });
        let triaged = triage_failure_ctis(&prog, &rep, &TriageOptions::default());
        assert!(
            triaged.iter().all(|r| !matches!(r, Some(CtiReachability::Reachable { .. }))),
            "{rel} ({model:?}) must NEVER triage as Reachable: {triaged:?}"
        );
    }

    // P2-Y: computed Int sets/maps outside probe window decode completely (never `{}`).
    let p2y_src = std::fs::read_to_string(
        root.join("redteam/repros/smt/p2y_int_set_decode_fails_open.spock"),
    )
    .unwrap();
    for (model, field, expected_val) in [
        ("set_proj", "s", Value::Set(vec![Value::Int(126), Value::Int(140)])),
        (
            "map_proj",
            "m",
            Value::Map(vec![
                (Value::Int(126), Value::Int(126)),
                (Value::Int(140), Value::Int(140)),
            ]),
        ),
    ] {
        let prog = spock_types::load_all("p2y.spock", &p2y_src, Some(model)).unwrap();
        let rep =
            check_symbolic(&prog, &SymbolicOptions { depth: 2, ..SymbolicOptions::default() });
        let SymbolicOutcome::InvariantViolated { trace, .. } = rep.outcome else {
            panic!("p2y {model} expected InvariantViolated, got {:?}", rep.outcome);
        };
        let last = trace.last().unwrap();
        let TypeDefKind::Struct(fields) = &prog.types[prog.state.index()].kind else {
            unreachable!();
        };
        let fi = fields.iter().position(|f| f.name == field).unwrap();
        assert_eq!(last.fields[fi], expected_val, "p2y {model}.{field} wrong decode");
    }

    // P3: variant payload selector path (`T_1_c2_f0`, not `T_1_c2_0`) decodes `Many({n1, n2})`.
    let p3_src = std::fs::read_to_string(
        root.join("redteam/repros/smt/p3_variant_payload_selector_path.spock"),
    )
    .unwrap();
    let p3_prog = spock_types::load_all("p3.spock", &p3_src, Some("main")).unwrap();
    let p3_rep =
        check_symbolic(&p3_prog, &SymbolicOptions { depth: 2, ..SymbolicOptions::default() });
    let SymbolicOutcome::InvariantViolated { trace, .. } = p3_rep.outcome else {
        panic!("p3 expected InvariantViolated, got {:?}", p3_rep.outcome);
    };
    assert_eq!(trace.len(), 3, "p3 trace must decode all 3 states cleanly");

    // P2-AA: a real bug whose final step fails a `step_constraint` is still reachable & checked
    // per RFD0001 (TLC ACTION_CONSTRAINT), so triage must classify it `Reachable`, not `Unreachable`.
    let p2aa_src = r#"
struct State { x: 0..=3 }
impl State {
    action init() -> State { State { x: 0 } }
    action inc(self) -> State { require self.x < 3; State { x: self.x + 1 } }
    fn safe(self) -> Bool { self.x <= 1 }
    fn small_step(_self: State, next: State) -> Bool { next.x <= 1 }
}
model m {
    init = State::init;
    next = State::inc;
    invariants = [State::safe];
    step_constraints = [State::small_step];
    deadlock = false;
}
"#;
    let p2aa_prog = load_inline(p2aa_src, Some("m"));
    let p2aa_rep = prove(&p2aa_prog, &ProveOptions { no_cache: true, ..Default::default() });
    let p2aa_triaged = triage_failure_ctis(&p2aa_prog, &p2aa_rep, &TriageOptions::default());
    assert!(
        p2aa_triaged.iter().any(
            |r| matches!(r, Some(CtiReachability::Reachable { witness }) if witness.len() == 2)
        ),
        "P2-AA real bug failing final step_constraint must triage Reachable in 1 step: {p2aa_triaged:?}"
    );

    // P2-AB: SafetyInvariant CTIs (`post == None`) check `s_d` directly even when `s_d` fails a
    // `state_constraint` or the step into `s_d` fails a `step_constraint`, whereas `inc preserves
    // le2` (`post == Some`) still requires `s_d` to be explored.
    let p2ab_src = std::fs::read_to_string(
        std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../redteam/repros/smt/p2ab_triage_safety_target_constrained.spock"),
    )
    .expect("read p2ab repro");
    for (model_name, expected_len) in
        [("state_constraint", 3usize), ("step_constraint", 3usize), ("initial", 1usize)]
    {
        let p2ab_prog = load_inline(&p2ab_src, Some(model_name));
        let p2ab_rep = prove(&p2ab_prog, &ProveOptions { no_cache: true, ..Default::default() });
        let p2ab_triaged = triage_failure_ctis(&p2ab_prog, &p2ab_rep, &TriageOptions::default());
        assert!(
            p2ab_triaged.iter().any(|r| {
                matches!(r, Some(CtiReachability::Reachable { witness }) if witness.len() == expected_len)
            }),
            "P2-AB {model_name}: SafetyInvariant CTI must triage Reachable with {expected_len} states: {p2ab_triaged:?}"
        );
        assert!(
            p2ab_triaged.iter().any(|r| matches!(r, Some(CtiReachability::Unreachable { .. }))),
            "P2-AB {model_name}: constrained step CTI must triage Unreachable: {p2ab_triaged:?}"
        );
    }
}

#[test]
fn audit_p2al_map_key_outside_range_type_preserved() {
    let spec = r#"
struct State { m: Map<0..=1, 0..=3>, t: 0..=1 }
impl State {
    action init() -> State { State { m: {0 -> 0, 1 -> 0}, t: 0 } }
    action comp(self) -> State { require self.t == 0; Self { m: { k -> 1 for k in 0..=2 }, t: 1 } }
    action upd(self) -> State { require self.t == 0; Self { m: self.m.update(2, 1), t: 1 } }
    action lit(self) -> State { require self.t == 0; Self { m: {0 -> 1, 1 -> 2, 5 -> 3}, t: 1 } }
    action computed(self) -> State { require self.t == 0; Self { m: self.m.update(self.t + 3, 2), t: 1 } }
}
model comp { init = State::init; next = State::comp; deadlock = false; }
model upd { init = State::init; next = State::upd; deadlock = false; }
model lit { init = State::init; next = State::lit; deadlock = false; }
model computed { init = State::init; next = State::computed; deadlock = false; }
"#;
    for (mname, bad_key) in [("comp", 2i64), ("upd", 2), ("lit", 5), ("computed", 3)] {
        let prog = load_inline(spec, Some(mname));
        let sym =
            check_symbolic(&prog, &SymbolicOptions { depth: 2, ..SymbolicOptions::default() });
        let SymbolicOutcome::InvariantViolated { trace, .. } = &sym.outcome else {
            panic!("P2-AL {mname}: expected InvariantViolated, got {sym:#?}");
        };
        let last = trace.last().expect("non-empty trace");
        let spock_ir::Value::Map(entries) = &last.fields[0] else {
            panic!("P2-AL {mname}: expected Map in fields[0], got {:?}", last.fields[0]);
        };
        assert!(
            entries.iter().any(|(k, _)| *k == spock_ir::Value::Int(bad_key)),
            "P2-AL {mname}: decoded map dropped out-of-range key {bad_key}: {entries:?}"
        );
    }

    // P2-AL residual: composite key types (Tuple, Option, Struct) and nested Map in both
    // `check_symbolic` and `prove` CTIs must preserve the out-of-type entry!
    let comp_spec = r#"
struct P { a: 0..=1, b: Bool }
struct State {
    mt: Map<(0..=1, Bool), 0..=3>,
    mo: Map<Option<0..=1>, 0..=3>,
    mp: Map<P, 0..=3>,
    mn: Map<0..=1, Map<0..=1, 0..=3>>,
    st: Set<(0..=1, Bool)>,
    t: 0..=1,
}
impl State {
    action init() -> State {
        State {
            mt: { k -> 0 for k: (0..=1, Bool) },
            mo: { k -> 0 for k: Option<0..=1> },
            mp: { k -> 0 for k: P },
            mn: { k -> { j -> 0 for j in 0..=1 } for k in 0..=1 },
            st: {},
            t: 0,
        }
    }
    action tup(self) -> State { require self.t == 0; Self { ..self, mt: self.mt.update((2, true), 1), t: 1 } }
    action opt(self) -> State { require self.t == 0; Self { ..self, mo: self.mo.update(Some(2), 1), t: 1 } }
    action strct(self) -> State { require self.t == 0; Self { ..self, mp: self.mp.update(P { a: 2, b: false }, 1), t: 1 } }
    action nested(self) -> State { require self.t == 0; Self { ..self, mn: self.mn.update(1, self.mn[1].update(2, 3)), t: 1 } }
    action set_tup(self) -> State { require self.t == 0; Self { ..self, st: self.st | {(2, false)}, t: 1 } }
}
model tup { init = State::init; next = State::tup; deadlock = false; }
model opt { init = State::init; next = State::opt; deadlock = false; }
model strct { init = State::init; next = State::strct; deadlock = false; }
model nested { init = State::init; next = State::nested; deadlock = false; }
model set_tup { init = State::init; next = State::set_tup; deadlock = false; }
"#;
    let check_has_2 = |val: &spock_ir::Value| -> bool {
        fn has_int2(v: &spock_ir::Value) -> bool {
            match v {
                spock_ir::Value::Int(2) => true,
                spock_ir::Value::Tuple(vs)
                | spock_ir::Value::Struct(_, vs)
                | spock_ir::Value::Ctor(_, _, vs)
                | spock_ir::Value::Set(vs)
                | spock_ir::Value::Seq(vs) => vs.iter().any(has_int2),
                spock_ir::Value::Map(es) => es.iter().any(|(k, v)| has_int2(k) || has_int2(v)),
                _ => false,
            }
        }
        has_int2(val)
    };
    for (mname, field_idx) in [("tup", 0), ("opt", 1), ("strct", 2), ("nested", 3), ("set_tup", 4)]
    {
        let prog = load_inline(comp_spec, Some(mname));
        // 1. Symbolic checking trace must preserve the out-of-type entry
        let sym =
            check_symbolic(&prog, &SymbolicOptions { depth: 2, ..SymbolicOptions::default() });
        match &sym.outcome {
            SymbolicOutcome::InvariantViolated { trace, .. } => {
                let last = trace.last().expect("non-empty trace");
                assert!(
                    check_has_2(&last.fields[field_idx]),
                    "P2-AL composite symbolic {mname}: field[{field_idx}] dropped out-of-type entry: {:?}",
                    last.fields[field_idx]
                );
            }
            SymbolicOutcome::Unknown { .. } if mname == "nested" => {}
            other => {
                panic!(
                    "P2-AL composite symbolic {mname}: expected InvariantViolated, got {other:#?}"
                );
            }
        }
        // 2. Prove CTI post-state must also preserve the out-of-type entry
        let rep = prove(&prog, &ProveOptions { no_cache: true, ..Default::default() });
        let ProveOutcome::Failed { failures } = rep.outcome else {
            panic!("P2-AL composite prove {mname}: expected Failed, got {:?}", rep.outcome);
        };
        let mut saw_cti = false;
        for fail in &failures {
            if let Some(post) = fail.cti.post.as_ref() {
                saw_cti = true;
                assert!(
                    check_has_2(&post.fields[field_idx]),
                    "P2-AL composite prove {mname}: CTI post field[{field_idx}] dropped out-of-type entry: {:?}",
                    post.fields[field_idx]
                );
            }
        }
        assert!(
            saw_cti,
            "P2-AL composite prove {mname}: expected at least one failed obligation with post-state CTI"
        );
    }
}
