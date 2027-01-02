//! Heavy multi-oracle verification tests for `spock_smt`.
//!
//! Cross-checks `spock_smt` across four independent oracles:
//! 1. `spock_engine::check` (compiled Cranelift explicit-state checker): soundness oracle for
//!    `prove` (Proved => Ok on every concrete size) and exact shortest-depth oracle for
//!    `check_symbolic`.
//! 2. `spock_engine::validate` (`spock trace`): replays every symbolic counterexample trace
//!    (actions, arguments, and full states) to verify zero spurious traces and exact decoding.
//! 3. Non-incremental `z3` (bypassing EPR via `dump_smt = true`): verifies EPR never contradicts
//!    Z3.
//! 4. `cvc5` (when installed on `PATH`): second independent SMT solver cross-checked against Z3,
//!    EPR, and `spock_engine`.

use std::process::Command;

use spock_engine::{
    Options as EngineOptions, Outcome as EngineOutcome, check as engine_check,
    trace::{Options as TraceOptions, Outcome as TraceOutcome},
    validate as engine_validate,
};
use spock_ir::{Event, Program, Seen, Trace};
use spock_smt::{
    CtiReachability, DecodedState, ProveOptions, ProveOutcome, Solver, SymbolicOptions,
    SymbolicOutcome, TriageOptions, check_symbolic, prove, triage_failure_ctis,
};

fn load_spec(file: &str, model: Option<&str>) -> Program {
    let path = format!("{}/../../specs/{file}", env!("CARGO_MANIFEST_DIR"));
    let source = std::fs::read_to_string(&path).expect("read spec");
    spock_types::load_all(&path, &source, model).expect("load spec")
}

fn load_inline(source: &str, model: Option<&str>) -> Program {
    spock_types::load_all("oracle.spock", source, model).expect("valid spec")
}

fn load_inline_abstract(source: &str, model: Option<&str>) -> Program {
    spock_types::load_abstract("oracle.spock", source, model).expect("valid abstract spec")
}

fn has_binary(name: &str) -> bool {
    Command::new(name).arg("--version").output().is_ok_and(|o| o.status.success())
}

/// Replays a decoded symbolic counterexample trace through `spock_engine::validate` (`spock trace`)
/// and asserts that it is a real reachable behavior violating `expected_violation` on its last
/// state.
fn replay_and_assert_violation(
    program: &Program,
    states: &[DecodedState],
    expected_violation: &str,
    context: &str,
) {
    assert!(!states.is_empty(), "{context}: empty counterexample trace");
    let events: Vec<Event> = states
        .iter()
        .enumerate()
        .map(|(i, s)| Event {
            action: s.action.map(|aid| (aid, s.args.iter().map(|v| Seen::Is(v.clone())).collect())),
            state: Seen::Fields(s.fields.iter().map(|v| Seen::Is(v.clone())).collect()),
            line: (i + 1) as u32,
        })
        .collect();
    let report = engine_validate(program, &Trace { events }, &TraceOptions::default());
    match report.outcome {
        TraceOutcome::InvariantViolated { at, name, .. }
        | TraceOutcome::PropertyViolated { at, name, .. } => {
            assert_eq!(
                at + 1,
                states.len(),
                "{context}: trace replay violated on state {}, expected final state {}",
                at + 1,
                states.len()
            );
            assert_eq!(
                name, expected_violation,
                "{context}: replayed violation `{name}` != symbolic `{expected_violation}`"
            );
        }
        other => {
            panic!(
                "{context}: symbolic counterexample trace failed spock_engine::validate replay \
                 (spurious trace or decoding bug!): {other:#?}\ntrace: {states:#?}"
            );
        }
    }
}

#[test]
fn corpus_symbolic_matches_explicit_engine_and_replays_every_trace() {
    // Models where `spock_engine` finds an invariant violation at a small shortest depth:
    // verify `check_symbolic` agrees on the exact shortest depth AND every decoded trace replays
    // cleanly through `spock_engine::validate`.
    let violating_corpus: &[(&str, Option<&str>)] = &[
        ("lost_update.spock", Some("two_procs")),
        ("die_hard.spock", Some("die_hard")),
        ("die_harder.spock", Some("three_and_five")),
        ("hanoi.spock", Some("three_disks")),
        ("increment_racy.spock", Some("two_threads")),
    ];
    for &(file, model) in violating_corpus {
        let program = load_spec(file, model);
        let explicit = engine_check(
            &program,
            &EngineOptions {
                workers: 2,
                progress: false,
                max_distinct: Some(200_000),
                ..EngineOptions::default()
            },
        );
        let (exp_name, exp_trace, is_prop) = match explicit.outcome {
            EngineOutcome::InvariantViolated { name, trace } => (name, trace, false),
            EngineOutcome::PropertyViolated { name, trace } => (name, trace, true),
            other => panic!(
                "{file} ({model:?}): expected Invariant/Property violation from explicit engine, got {other:?}"
            ),
        };
        let depth = exp_trace.len() - 1;

        if depth > 0 {
            let before = check_symbolic(
                &program,
                &SymbolicOptions { depth: depth - 1, ..SymbolicOptions::default() },
            );
            assert!(
                matches!(before.outcome, SymbolicOutcome::Ok | SymbolicOutcome::Unknown { .. }),
                "{file} ({model:?}) at depth {}: spurious early violation {:?}",
                depth - 1,
                before.outcome
            );
        }

        let exact =
            check_symbolic(&program, &SymbolicOptions { depth, ..SymbolicOptions::default() });
        match exact.outcome {
            SymbolicOutcome::InvariantViolated { name, trace } if !is_prop => {
                assert_eq!(name, exp_name, "{file} ({model:?})");
                assert_eq!(trace.len(), exp_trace.len(), "{file} ({model:?})");
                replay_and_assert_violation(
                    &program,
                    &trace,
                    &name,
                    &format!("{file} ({model:?})"),
                );
            }
            SymbolicOutcome::PropertyViolated { name, trace } if is_prop => {
                assert_eq!(name, exp_name, "{file} ({model:?})");
                assert_eq!(trace.len(), exp_trace.len(), "{file} ({model:?})");
                replay_and_assert_violation(
                    &program,
                    &trace,
                    &name,
                    &format!("{file} ({model:?})"),
                );
            }
            SymbolicOutcome::Ok => {
                panic!(
                    "{file} ({model:?}) at depth {depth}: symbolic missed violation `{exp_name}`!"
                );
            }
            other => {
                panic!(
                    "{file} ({model:?}) at depth {depth}: unexpected symbolic outcome {other:?}"
                );
            }
        }
    }

    // Safe models across the corpus: `check_symbolic` must NEVER report a spurious violation.
    let safe_corpus: &[(&str, Option<&str>, usize)] = &[
        ("tcommit.spock", Some("three_rms"), 3),
        ("simple_allocator.spock", Some("three_clients"), 2),
        ("two_phase.spock", Some("three_rms"), 3),
        ("ewd840.spock", Some("ring_of_3"), 3),
        ("alternating_bit.spock", Some("two_data"), 3),
        ("bcast_byz.spock", Some("four"), 2),
        ("paxos.spock", Some("one_acceptor"), 3),
        ("prisoner.spock", Some("three"), 2),
        ("simple.spock", Some("five"), 3),
        ("simple_regular.spock", Some("eight"), 3),
        ("slush.spock", Some("small"), 2),
        ("hour_clock.spock", Some("hc"), 4),
        ("voting.spock", Some("three_acceptors"), 3),
    ];
    for &(file, model, depth) in safe_corpus {
        let program = load_spec(file, model);
        let sym =
            check_symbolic(&program, &SymbolicOptions { depth, ..SymbolicOptions::default() });
        assert!(
            matches!(sym.outcome, SymbolicOutcome::Ok | SymbolicOutcome::Unknown { .. }),
            "{file} ({model:?}) safe model got spurious violation/error at depth {depth}: {:?}",
            sym.outcome
        );
    }
}

#[test]
fn multi_solver_oracle_epr_z3_cvc5_and_explicit_engine() {
    let has_cvc5 = has_binary("cvc5");

    // 1. Inductive proofs: cross-check default (EPR + Z3), forced Z3 (`dump_smt = true`),
    //    `cvc5` (when installed), and `spock_engine::check`.
    let prove_cases: &[(&str, Option<&str>, bool)] = &[
        ("tcommit.spock", Some("three_rms"), true),
        ("simple_allocator.spock", Some("three_clients"), true),
        ("ewd840.spock", Some("ring_of_3"), true),
    ];
    for &(file, model, cvc5_compatible) in prove_cases {
        let program = load_spec(file, model);

        let default_res = prove(&program, &ProveOptions::default());
        assert_eq!(default_res.outcome, ProveOutcome::Proved, "{file}: default prove");

        let z3_fresh = prove(&program, &ProveOptions { dump_smt: true, ..ProveOptions::default() });
        assert_eq!(z3_fresh.outcome, ProveOutcome::Proved, "{file}: fresh non-incremental Z3");

        if has_cvc5 && cvc5_compatible {
            let cvc5_res = prove(
                &program,
                &ProveOptions { solver: Solver::Cvc5, dump_smt: true, ..ProveOptions::default() },
            );
            assert_eq!(cvc5_res.outcome, ProveOutcome::Proved, "{file}: cvc5 oracle");
        }

        let explicit = engine_check(
            &program,
            &EngineOptions {
                workers: 2,
                progress: false,
                max_distinct: Some(200_000),
                ..EngineOptions::default()
            },
        );
        assert_eq!(explicit.outcome, EngineOutcome::Ok, "{file}: explicit engine oracle");
    }

    // 2. Bounded symbolic checking: cross-check Z3 vs cvc5 vs `spock_engine` + trace replay.
    if has_cvc5 {
        for &(file, model, depth) in &[
            ("lost_update.spock", Some("two_procs"), 4usize),
            ("die_hard.spock", Some("die_hard"), 6usize),
        ] {
            let program = load_spec(file, model);
            let z3 = check_symbolic(
                &program,
                &SymbolicOptions { solver: Solver::Z3, depth, ..SymbolicOptions::default() },
            );
            let cvc5 = check_symbolic(
                &program,
                &SymbolicOptions { solver: Solver::Cvc5, depth, ..SymbolicOptions::default() },
            );
            let SymbolicOutcome::InvariantViolated { name: z_name, trace: z_trace } = z3.outcome
            else {
                panic!("{file}: expected Z3 violation, got {:?}", z3.outcome);
            };
            let SymbolicOutcome::InvariantViolated { name: c_name, trace: c_trace } = cvc5.outcome
            else {
                panic!("{file}: expected cvc5 violation, got {:?}", cvc5.outcome);
            };
            assert_eq!(z_name, c_name, "{file}: Z3 vs cvc5 violation name");
            assert_eq!(z_trace.len(), c_trace.len(), "{file}: Z3 vs cvc5 shortest length");
            replay_and_assert_violation(&program, &z_trace, &z_name, &format!("{file} z3"));
            replay_and_assert_violation(&program, &c_trace, &c_name, &format!("{file} cvc5"));
        }

        // 3. Non-literal set union/intersect/diff and comprehension lambdas prove identically
        //    under both Z3 and standard SMT-LIB2 (`cvc5`), with no `(_ map ...)` parse errors.
        let set_ops_spec = r#"
type Item;
struct State { pending: Set<Item>, inflight: Set<Item>, done: Set<Item> }
impl State {
    action init() -> State {
        State { pending: { x for x: Item }, inflight: {}, done: {} }
    }
    action dispatch(self) -> State {
        let avail = self.pending - self.done;
        any x in avail {
            Self { ..self, pending: self.pending - {x}, inflight: self.inflight | {x} }
        }
    }
    action finish(self) -> State {
        let ready = self.inflight & { x for x: Item if !(x in self.done) };
        any x in ready {
            Self { ..self, inflight: self.inflight - {x}, done: self.done | {x} }
        }
    }
    action next(self) -> State { any { self.dispatch(), self.finish() } }
    fn disjoint(self) -> Bool {
        (self.pending & self.inflight) == {}
            && (self.pending & self.done) == {}
            && (self.inflight & self.done) == {}
            && (self.pending | self.inflight | self.done) == { x for x: Item }
    }
}
model m {
    type Item = {a, b, c};
    init = State::init;
    next = State::next;
    deadlock = false;
    invariants = [State::disjoint];
}
"#;
        let set_prog = load_inline(set_ops_spec, Some("m"));
        let z3_set = prove(&set_prog, &ProveOptions { dump_smt: true, ..ProveOptions::default() });
        let cvc5_set = prove(
            &set_prog,
            &ProveOptions { solver: Solver::Cvc5, dump_smt: true, ..ProveOptions::default() },
        );
        assert_eq!(z3_set.outcome, ProveOutcome::Proved, "set ops: Z3");
        assert_eq!(cvc5_set.outcome, ProveOutcome::Proved, "set ops: cvc5");

        // 4. Int-quantified cursor invariant + let-bound ite set union (`--pre-skolem-quant=on`
        //    + `:pattern ((select ...))`) and finite-range Set/Map `typeok` (no cvc5 constant-
        //    array write-chain collision).
        let cvc5_quant_spec = r#"
struct State { cursor: Int, delivered: Set<Int>, pending: Set<0..=1>, retries: Map<0..=1, 0..=3> }
impl State {
    action init() -> State {
        State { cursor: 0, delivered: {}, pending: {0, 1}, retries: { k -> 0 for k: 0..=1 } }
    }
    action finish(self) -> State {
        let added = if self.cursor == 0 { {1, 2} } else if self.cursor == 1 { {2} } else { {} };
        Self { ..self, cursor: 2, delivered: self.delivered | added }
    }
    action next(self) -> State { self.finish() }
    fn cursor_ok(self) -> Bool {
        self.cursor >= 0 && self.cursor <= 2
            && all i in 1..(self.cursor + 1) { i in self.delivered }
    }
}
model m { init = State::init; next = State::next; deadlock = false; invariants = [State::cursor_ok]; }
"#;
        let cq_prog = load_inline(cvc5_quant_spec, Some("m"));
        for solver in [Solver::Z3, Solver::Cvc5] {
            let r = prove(&cq_prog, &ProveOptions { solver, ..ProveOptions::default() });
            assert_eq!(r.outcome, ProveOutcome::Proved, "cvc5 quant/typeok ({solver:?}): {r:#?}");
        }

        // The EWD840 oracle needs a witness for maps over integer keys.
        // A quantified map with no admissible initial value must still fail.
        let no_map = load_inline(
            r#"
struct State { flags: Map<0..3, Bool> }
impl State {
    action init() -> State {
        let flags = one_of(maps(0..3, {false}));
        require flags[0];
        State { flags }
    }
    action next(self) -> State { self }
    fn ok(self) -> Bool { self.flags[0] }
}
model m { init = State::init; next = State::next; invariants = [State::ok]; }
"#,
            Some("m"),
        );
        for solver in [Solver::Z3, Solver::Cvc5] {
            let report =
                prove(&no_map, &ProveOptions { solver, dump_smt: true, ..Default::default() });
            let ProveOutcome::Failed { failures } = report.outcome else {
                panic!("expected vacuity for {solver:?}, got {report:?}");
            };
            assert_eq!(failures.len(), 1);
            assert_eq!(failures[0].kind, spock_smt::ObligationKind::Vacuity);
            assert_eq!(failures[0].target, "init");
        }
    }
}

/// Simple deterministic xorshift64 PRNG for reproducible fuzzing.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }

    fn pick<'a, T>(&mut self, items: &'a [T]) -> &'a T {
        &items[(self.next() as usize) % items.len()]
    }
}

#[test]
fn seeded_differential_fuzzer_epr_z3_symbolic_and_engine() {
    let mut rng = Rng(0x5B0C_0009_2026_1202);

    // Part A: 36 randomized relational protocols with unbound `type Node;` cross-checked across
    // EPR, fresh non-incremental Z3, `check_symbolic`, `spock_engine::check` (sizes 1..=3), and
    // `spock_engine::validate` trace replay.
    let init_s = ["{}", "{A}", "{ n for n: Node }", "{ n for n: Node if n != A }"];
    let init_o = ["None", "Some(A)"];
    let next_actions = [
        "Self { ..self }",
        "any x: Node { Self { ..self, s: self.s | {x} } }",
        "any x: Node { Self { ..self, s: self.s - {x}, o: Some(x) } }",
        "any x: Node { require x in self.s; Self { ..self, r: self.r | {(x, A)}, flag: true } }",
        "any x: Node { any y: Node { require x != y; Self { ..self, r: self.r | {(x, y)}, s: self.s | {x} } } }",
        "let dom = { p.0 for p in self.r }; any x: Node { require x in dom; Self { ..self, flag: true } }",
        "require self.s != {}; Self { ..self, o: Some(choose x in self.s { true }) }",
        "require all x in self.s { (x, x) in self.r }; Self { ..self, flag: true }",
    ];
    let inv_exprs = [
        "A in self.s",
        "!self.flag",
        "exists v in self.s { self.s != {v} }",
        "all p in self.r { p.0 != p.1 }",
        "self.s <= { n for n: Node }",
        "self.o == None || self.o == Some(A)",
        "A in { p.0 for p in self.r } ==> self.flag",
        "{ p.0 for p in self.r } <= self.s",
        "let t = { x for x: Node if x in self.s }; t == self.s",
        "!self.flag || self.s != {}",
    ];

    for case in 0..36 {
        let is = *rng.pick(&init_s);
        let io = *rng.pick(&init_o);
        let na1 = *rng.pick(&next_actions);
        let na2 = *rng.pick(&next_actions);
        let inv = *rng.pick(&inv_exprs);

        let src = format!(
            "type Node;\n\
             const A: Node;\n\
             struct State {{ s: Set<Node>, r: Set<(Node, Node)>, o: Option<Node>, flag: Bool }}\n\
             impl State {{\n\
                 action init() -> State {{ State {{ s: {is}, r: {{}}, o: {io}, flag: false }} }}\n\
                 action step1(self) -> State {{ {na1} }}\n\
                 action step2(self) -> State {{ {na2} }}\n\
                 action next(self) -> State {{ any {{ self.step1(), self.step2() }} }}\n\
                 fn inv(self) -> Bool {{ {inv} }}\n\
             }}\n\
             model every {{ init = State::init; next = State::next; deadlock = false; invariants = [State::inv]; }}\n\
             model m1 {{ type Node = {{n1}}; const A = n1; init = State::init; next = State::next; deadlock = false; invariants = [State::inv]; }}\n\
             model m2 {{ type Node = {{n1, n2}}; const A = n1; init = State::init; next = State::next; deadlock = false; invariants = [State::inv]; }}\n\
             model m3 {{ type Node = {{n1, n2, n3}}; const A = n1; init = State::init; next = State::next; deadlock = false; invariants = [State::inv]; }}\n"
        );

        let prog_every = load_inline_abstract(&src, Some("every"));
        let proved_default = prove(&prog_every, &ProveOptions::default());

        // Check every concrete size 1..=3 with `spock_engine`.
        let mut engine_results = Vec::new();
        for m in ["m1", "m2", "m3"] {
            let p = load_inline(&src, Some(m));
            let chk = engine_check(
                &p,
                &EngineOptions {
                    workers: 2,
                    progress: false,
                    max_distinct: Some(20_000),
                    ..EngineOptions::default()
                },
            );
            engine_results.push((m, p, chk.outcome));
        }

        // ORACLE 1: `prove == Proved` MUST imply `spock_engine == Ok` for EVERY size 1..=3!
        if proved_default.outcome == ProveOutcome::Proved {
            for (m, _, out) in &engine_results {
                assert_eq!(
                    *out,
                    EngineOutcome::Ok,
                    "FUZZ SOUNDNESS BUG (case {case}, model {m}): prove(every) said Proved, \
                     but spock_engine found {out:?}\nspec:\n{src}"
                );
            }
            // ORACLE 2: fresh non-incremental Z3 must never say `Failed` when EPR/default said Proved.
            let z3_fresh =
                prove(&prog_every, &ProveOptions { dump_smt: true, ..ProveOptions::default() });
            assert!(
                !matches!(z3_fresh.outcome, ProveOutcome::Failed { .. }),
                "FUZZ EPR-VS-Z3 BUG (case {case}): default prove said Proved, \
                 but fresh Z3 found Failed: {z3_fresh:#?}\nspec:\n{src}"
            );
        }

        // ORACLE 3 & 4: cross-check `check_symbolic(depth = 2)` on `m2` against `spock_engine`
        // and replay any symbolic trace through `spock_engine::validate`.
        let (_, p2, out2) = &engine_results[1];
        let sym2 = check_symbolic(p2, &SymbolicOptions { depth: 2, ..SymbolicOptions::default() });
        match (&sym2.outcome, out2) {
            (SymbolicOutcome::InvariantViolated { name, trace }, EngineOutcome::Ok) => {
                panic!(
                    "FUZZ SPURIOUS SYMBOLIC VIOLATION (case {case}): symbolic found `{name}`, \
                     but spock_engine said Ok!\ntrace: {trace:#?}\nspec:\n{src}"
                );
            }
            (SymbolicOutcome::InvariantViolated { name, trace }, _) => {
                replay_and_assert_violation(
                    p2,
                    trace,
                    name,
                    &format!("fuzz relational case {case}"),
                );
            }
            (SymbolicOutcome::Ok, EngineOutcome::InvariantViolated { name, trace })
                if trace.len() - 1 <= 2 =>
            {
                panic!(
                    "FUZZ MISSED VIOLATION (case {case}): spock_engine violated `{name}` at depth {}, \
                     but symbolic depth 2 said Ok!\nspec:\n{src}",
                    trace.len() - 1
                );
            }
            _ => {}
        }
    }

    // Part B: 24 randomized `Range` + `Int` + `Tuple` + `Map` + `constraints` specs targeting
    // range-enumeration, `.len()`, `.min()`, `.max()`, `.subsets()`, and constraint soundness.
    let int_inits = [
        "State { x: 0, s: {0}, m: {0 -> 0}, t: (false, 0) }",
        "State { x: 1, s: {1, 2}, m: {1 -> 1}, t: (true, 1) }",
        "any c in (0..=2).subsets() { State { x: c.len(), s: c, m: {0 -> 0}, t: (false, 0) } }",
    ];
    let int_steps = [
        "Self { ..self }",
        "require self.x < 3; Self { ..self, x: self.x + 1, s: self.s | {self.x} }",
        "require self.s != {}; Self { ..self, x: self.s.max(), t: (!self.t.0, 1) }",
        "Self { ..self, m: self.m.update(1, self.x), x: self.x + 1 }",
    ];
    let int_invs = [
        "self.x <= 3",
        "(self.s | {7}).len() == self.s.len()",
        "(self.s | {7}) == self.s",
        "self.m.update(9, 1).len() == self.m.len()",
        "(self.s | {7}).max() <= 3",
        "self.s.is_empty() || self.s.min() <= self.s.max()",
        "self.t.1 <= 1",
        "self.x < 2",
    ];
    let constraints = ["", "constraints = [State::c_lt2];"];

    for case in 0..24 {
        let init = *rng.pick(&int_inits);
        let step = *rng.pick(&int_steps);
        let inv = *rng.pick(&int_invs);
        let con = *rng.pick(&constraints);

        let src = format!(
            "struct State {{ x: Int, s: Set<0..=3>, m: Map<0..=3, Int>, t: (Bool, 0..=1) }}\n\
             impl State {{\n\
                 action init() -> State {{ {init} }}\n\
                 action next(self) -> State {{ {step} }}\n\
                 fn c_lt2(self) -> Bool {{ self.x < 2 }}\n\
                 fn inv(self) -> Bool {{ {inv} }}\n\
             }}\n\
             model m {{ init = State::init; next = State::next; {con} deadlock = false; invariants = [State::inv]; }}\n"
        );

        let p = load_inline(&src, Some("m"));
        let chk = engine_check(
            &p,
            &EngineOptions {
                workers: 2,
                progress: false,
                max_distinct: Some(20_000),
                ..EngineOptions::default()
            },
        );

        // If no constraints (since `prove` over-approximates by ignoring constraints), check `prove`.
        if con.is_empty() {
            let pr = prove(&p, &ProveOptions::default());
            if pr.outcome == ProveOutcome::Proved {
                assert!(
                    !matches!(
                        chk.outcome,
                        EngineOutcome::InvariantViolated { .. }
                            | EngineOutcome::PropertyViolated { .. }
                    ),
                    "INT FUZZ SOUNDNESS BUG (case {case}): prove said Proved, engine found {:?}\nspec:\n{src}",
                    chk.outcome
                );
            }
        }

        // Check `check_symbolic(depth = 2)` against `spock_engine` + trace replay.
        let sym = check_symbolic(&p, &SymbolicOptions { depth: 2, ..SymbolicOptions::default() });
        match (&sym.outcome, &chk.outcome) {
            (SymbolicOutcome::InvariantViolated { name, trace }, EngineOutcome::Ok) => {
                panic!(
                    "INT FUZZ SPURIOUS VIOLATION (case {case}): symbolic found `{name}`, \
                     engine said Ok!\ntrace: {trace:#?}\nspec:\n{src}"
                );
            }
            (SymbolicOutcome::InvariantViolated { name, trace }, _) => {
                replay_and_assert_violation(&p, trace, name, &format!("fuzz int case {case}"));
            }
            (SymbolicOutcome::Ok, EngineOutcome::InvariantViolated { name, trace })
                if trace.len() - 1 <= 2 =>
            {
                panic!(
                    "INT FUZZ MISSED VIOLATION (case {case}): engine violated `{name}` at depth {}, \
                     symbolic depth 2 said Ok!\nspec:\n{src}",
                    trace.len() - 1
                );
            }
            _ => {}
        }
    }
}

#[test]
fn corpus_native_vs_z3_prove_symbolic_and_triage_parity() {
    if !has_binary("z3") {
        return;
    }

    // 1. Inductive proof + CTI reachability triage parity across real specs.
    let prove_corpus: &[(&str, Option<&str>)] = &[
        ("two_phase.spock", Some("three_rms")),
        ("ewd840.spock", Some("ring_of_3")),
        ("die_harder.spock", Some("three_and_five")),
        ("hanoi.spock", Some("three_disks")),
        ("lost_update.spock", Some("two_procs")),
        ("sync_termination_detection.spock", Some("seven")),
    ];
    for &(file, model) in prove_corpus {
        let program = load_spec(file, model);
        let nat = prove(
            &program,
            &ProveOptions { solver: Solver::Native, no_cache: true, ..ProveOptions::default() },
        );
        let z3 = prove(
            &program,
            &ProveOptions { solver: Solver::Z3, no_cache: true, ..ProveOptions::default() },
        );
        let tag = |o: &ProveOutcome| match o {
            ProveOutcome::Proved => "Proved",
            ProveOutcome::Failed { .. } => "Failed",
            ProveOutcome::Unknown { .. } => "Unknown",
            ProveOutcome::Aborted { .. } => "Aborted",
            ProveOutcome::Error { .. } => "Error",
        };
        assert_eq!(
            tag(&nat.outcome),
            tag(&z3.outcome),
            "prove parity mismatch on {file} ({model:?}): native={:?} vs z3={:?}",
            nat.outcome,
            z3.outcome
        );
        if matches!(nat.outcome, ProveOutcome::Failed { .. }) {
            let nat_tri = triage_failure_ctis(
                &program,
                &nat,
                &TriageOptions { solver: Solver::Native, max_depth: 6, ..TriageOptions::default() },
            );
            let z3_tri = triage_failure_ctis(
                &program,
                &nat,
                &TriageOptions { solver: Solver::Z3, max_depth: 6, ..TriageOptions::default() },
            );
            assert_eq!(
                nat_tri.len(),
                z3_tri.len(),
                "triage failure count mismatch on {file} ({model:?})"
            );
            for (i, (nt, zt)) in nat_tri.iter().zip(z3_tri.iter()).enumerate() {
                match (nt, zt) {
                    (
                        Some(CtiReachability::Unreachable { depth: nd }),
                        Some(CtiReachability::Unreachable { depth: zd }),
                    ) => assert_eq!(nd, zd, "{file} triage #{i} unreachable depth mismatch"),
                    (
                        Some(CtiReachability::Reachable { witness: nw }),
                        Some(CtiReachability::Reachable { witness: zw }),
                    ) => assert_eq!(
                        nw.len(),
                        zw.len(),
                        "{file} triage #{i} reachable witness length mismatch"
                    ),
                    (None, _) | (_, None) => {}
                    _ => panic!(
                        "triage verdict contradiction on {file} ({model:?}) #{i}: native={nt:?} vs z3={zt:?}"
                    ),
                }
            }
        }
    }

    // 2. Bounded symbolic model checking parity across safe and buggy models, with trace replay.
    let sym_corpus: &[(&str, Option<&str>, usize)] = &[
        ("die_harder.spock", Some("three_and_five"), 7),
        ("hanoi.spock", Some("three_disks"), 7),
        ("two_phase.spock", Some("three_rms"), 4),
        ("bcast_byz.spock", Some("four"), 2),
        ("ewd840.spock", Some("ring_of_3"), 4),
        ("lost_update.spock", Some("two_procs"), 4),
    ];
    for &(file, model, depth) in sym_corpus {
        let program = load_spec(file, model);
        let nat = check_symbolic(
            &program,
            &SymbolicOptions { solver: Solver::Native, depth, ..SymbolicOptions::default() },
        );
        let z3 = check_symbolic(
            &program,
            &SymbolicOptions { solver: Solver::Z3, depth, ..SymbolicOptions::default() },
        );
        match (&nat.outcome, &z3.outcome) {
            (SymbolicOutcome::Ok, SymbolicOutcome::Ok) => {}
            (
                SymbolicOutcome::InvariantViolated { name: nn, trace: nt },
                SymbolicOutcome::InvariantViolated { name: zn, trace: zt },
            ) => {
                assert_eq!(nn, zn, "{file} ({model:?}) violation name mismatch");
                assert_eq!(nt.len(), zt.len(), "{file} ({model:?}) shortest depth mismatch");
                replay_and_assert_violation(
                    &program,
                    nt,
                    nn,
                    &format!("native parity {file} ({model:?})"),
                );
            }
            (
                SymbolicOutcome::PropertyViolated { name: nn, trace: nt },
                SymbolicOutcome::PropertyViolated { name: zn, trace: zt },
            ) => {
                assert_eq!(nn, zn, "{file} ({model:?}) property name mismatch");
                assert_eq!(nt.len(), zt.len(), "{file} ({model:?}) shortest depth mismatch");
                replay_and_assert_violation(
                    &program,
                    nt,
                    nn,
                    &format!("native parity {file} ({model:?})"),
                );
            }
            _ => panic!(
                "symbolic parity mismatch on {file} ({model:?}) d={depth}: native={:?} vs z3={:?}",
                nat.outcome, z3.outcome
            ),
        }
    }
}
