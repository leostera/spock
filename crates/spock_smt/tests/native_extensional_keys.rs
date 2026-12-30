//! Equal values must be interchangeable as map keys and as arguments to functions.

use std::time::Duration;

use spock_smt::{ProveOptions, ProveOutcome, Solver, prove, run_smt2_check_sat};

fn expect(script: &str, expected: &str) {
    let results = run_smt2_check_sat(Solver::Native, script, Duration::from_secs(5)).unwrap();
    assert_eq!(results, [expected], "{script}");
}

#[test]
fn extensionally_equal_sets_cannot_have_conflicting_reads() {
    expect(
        "(declare-const box (Array (Array Int Bool) Bool))
(declare-const x (Array Int Bool))
(declare-const y (Array Int Bool))
(assert (select box x))
(assert (not (select box y)))
(assert (forall ((k Int)) (= (select x k) (select y k))))
(check-sat)",
        "unsat",
    );
}

#[test]
fn extensionally_equal_sets_cannot_have_conflicting_applications() {
    expect(
        "(declare-fun f ((Array Int Bool) Int) Bool)
         (declare-const x (Array Int Bool))
         (declare-const y (Array Int Bool))
         (assert (f x 0))
         (assert (not (f y 0)))
         (assert (forall ((k Int)) (= (select x k) (select y k))))
         (check-sat)",
        "unsat",
    );
}

#[test]
fn datatype_keys_with_the_same_tag_and_set_cannot_have_conflicting_reads() {
    expect(
        "(declare-datatypes ((M 0)) (((mk (tag Bool) (ids (Array Int Bool))))))
(declare-const box (Array M Bool))
(declare-const x M)
(declare-const y M)
(assert (or (select box x) (forall ((j Int)) (= j 0))))
(assert (or (not (select box y)) (forall ((j Int)) (= j 0))))
(assert (= (tag x) (tag y)))
(assert (forall ((k Int)) (=> (select (ids x) k) (select (ids y) k))))
(assert (forall ((k Int)) (=> (select (ids y) k) (select (ids x) k))))
(check-sat)",
        "unsat",
    );
}

#[test]
fn equal_sets_are_interchangeable_in_an_inductive_invariant() {
    let source = r#"
struct State {
    box: Set<Set<Int>>,
    x: Set<Int>,
    y: Set<Int>,
    flag: Bool,
}

impl State {
    action init() -> State {
        State { box: { {} }, x: {}, y: {}, flag: false }
    }

    action next(self) -> State {
        Self { ..self, flag: true }
    }

    fn same(self) -> Bool {
        (all k in self.x { k in self.y }) && (all k in self.y { k in self.x })
    }

    fn has_x(self) -> Bool {
        self.x in self.box || (exists k in self.x { !(k in self.y) })
    }

    fn has_y(self) -> Bool {
        self.flag ==> self.y in self.box
    }
}

model equal {
    init = State::init;
    next = State::next;
    inductive = [State::same, State::has_x, State::has_y];
    invariants = [State::has_y];
    deadlock = false;
}
"#;
    let program = spock_types::load_all("Equal.spock", source, Some("equal")).unwrap();
    let report = prove(
        &program,
        &ProveOptions { no_cache: true, solver: Solver::Native, ..Default::default() },
    );
    assert_eq!(report.outcome, ProveOutcome::Proved);
}

#[test]
fn an_observed_different_key_or_extra_argument_can_distinguish_results() {
    expect(
        "(declare-const box (Array (Array Int Bool) Bool))
         (declare-const x (Array Int Bool))
         (declare-const y (Array Int Bool))
         (assert (select box x))
         (assert (not (select box y)))
         (check-sat)",
        "sat",
    );
    expect(
        "(declare-fun f (Int (Array Int Bool)) Bool)
         (declare-const x (Array Int Bool))
         (declare-const y (Array Int Bool))
         (assert (f 1 x))
         (assert (not (f 0 y)))
         (assert (forall ((k Int)) (= (select x k) (select y k))))
         (check-sat)",
        "sat",
    );
}

#[test]
fn key_decisions_are_conditional_across_scopes() {
    let script = "(declare-const box (Array (Array Int Bool) Bool))
                  (declare-const x (Array Int Bool))
                  (declare-const y (Array Int Bool))
                  (assert (select box x))
                  (assert (not (select box y)))
                  (push 1)
                  (assert (forall ((k Int)) (= (select x k) (select y k))))
                  (check-sat)
                  (pop 1)
                  (check-sat)";
    let results = run_smt2_check_sat(Solver::Native, script, Duration::from_secs(5)).unwrap();
    assert_eq!(results, ["unsat", "sat"]);
}

#[test]
fn distinct_scalar_fields_separate_many_struct_keys() {
    use std::fmt::Write;
    let mut script = String::from(
        "(declare-datatypes ((M 0)) (((mk (tag Int) (ids (Array Int Bool))))))
         (declare-const box (Array M Bool))\n",
    );
    for i in 0..32 {
        writeln!(script, "(declare-const m{i} M)").unwrap();
        writeln!(script, "(assert (= (tag m{i}) {i}))").unwrap();
        writeln!(script, "(assert (= (select box m{i}) {}))", i % 2 == 0).unwrap();
    }
    script.push_str("(check-sat)");
    expect(&script, "sat");
}
