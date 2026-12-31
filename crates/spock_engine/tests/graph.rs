//! Golden baseline tests for `spock_engine::explore_graph`.
//!
//! Pins down exact BFS discovery numbering, sorted deduplicated successor lists, caps
//! (`max_states`, `max_depth`), explicit `symmetry` / `view` reductions, constraints,
//! assumptions, property violation recording, post-violation runtime stops, and exact
//! parity between Cranelift native execution and the Tier-0 VM.

mod common;

use common::load;
use spock_engine::{Backend, ExploredGraph, GraphOptions, Value, explore_graph};
use spock_ir::{FnId, Program};

fn explore(program: &Program, options: &GraphOptions) -> ExploredGraph {
    explore_graph(program, options).expect("explore_graph should succeed")
}

fn default_opts() -> GraphOptions {
    GraphOptions::default()
}

fn int_val(v: &Value) -> i64 {
    match v {
        Value::Int(n) => *n,
        other => panic!("expected Value::Int, got {other:?}"),
    }
}

fn assert_graph_invariants(program: &Program, g: &ExploredGraph) {
    let n = g.state_count();
    let field_count = program.state_fields().len();

    assert_eq!(g.is_empty(), n == 0);
    assert!(g.initial_count <= n, "initial_count {} > state_count {n}", g.initial_count);
    assert_eq!(g.depth, if n == 0 { 0 } else { g.depth_of(n - 1) });
    assert!(g.complete_depth <= g.depth);
    if !g.truncated {
        assert_eq!(g.complete_depth, g.depth);
        assert!(g.truncation_reason.is_none());
        assert!(g.stopped_reason.is_none());
    }
    if g.stopped_reason.is_some() {
        assert!(g.truncated);
        assert_eq!(g.truncation_reason, g.stopped_reason);
    }

    let mut edge_sum = 0usize;
    for u in 0..n {
        let d = g.depth_of(u);
        if u < g.initial_count {
            assert_eq!(d, 1, "initial state {u} must have depth 1");
            assert_eq!(g.parent_state(u), None, "initial state {u} must have no parent");
        } else {
            assert!(d >= 2, "non-initial state {u} must have depth >= 2");
            let p = g.parent_state(u).expect("non-initial state must have a parent");
            assert!((p as usize) < u, "BFS parent {p} must precede child {u}");
            assert_eq!(g.depth_of(p as usize) + 1, d);
            // When `stopped_reason` stops a parent mid-expansion on a runtime error, earlier
            // branches of that parent may have inserted states before the parent's successor row
            // was dropped (`successors(p)` stays empty).
            if g.stopped_reason.is_none() || !g.successors(p as usize).is_empty() {
                assert!(
                    g.successors(p as usize).contains(&(u as u32)),
                    "parent {p} must list child {u} as a successor"
                );
            }
        }
        if u > 0 {
            assert!(g.depth_of(u - 1) <= d, "BFS depths must be non-decreasing at state {u}");
        }

        let succs = g.successors(u);
        edge_sum += succs.len();
        for pair in succs.windows(2) {
            assert!(pair[0] < pair[1], "successors of {u} must be strictly sorted: {succs:?}");
        }
        for &v in succs {
            let v_usize = v as usize;
            assert!(v_usize < n, "edge {u} -> {v} out of range (state_count = {n})");
            assert!(
                g.depth_of(v_usize) <= d + 1,
                "BFS edge {u} (depth {d}) -> {v} (depth {}) skips a level",
                g.depth_of(v_usize)
            );
        }

        let decoded = g.decode_state(u);
        assert_eq!(decoded.len(), field_count);
        for (f, val) in decoded.iter().enumerate() {
            assert_eq!(g.decode_field(u, f).as_ref(), Some(val));
        }
        assert_eq!(g.decode_field(u, field_count), None);
    }

    assert_eq!(g.decode_field(n, 0), None);
    assert_eq!(edge_sum, g.edge_count());
    assert_eq!(g.deadlock_states.len() as u64, g.deadlocks);
    for &d in &g.deadlock_states {
        let idx = d as usize;
        assert!(idx < n, "deadlock state {d} out of range");
        assert!(g.successors(idx).is_empty(), "deadlock state {d} must have no successors");
    }
}

fn assert_graphs_equal(a: &ExploredGraph, b: &ExploredGraph) {
    assert_eq!(a.state_count(), b.state_count());
    assert_eq!(a.is_empty(), b.is_empty());
    assert_eq!(a.word_width(), b.word_width());
    assert_eq!(a.field_names(), b.field_names());
    assert_eq!(a.initial_count, b.initial_count);
    assert_eq!(a.depth, b.depth);
    assert_eq!(a.complete_depth, b.complete_depth);
    assert_eq!(a.edge_count(), b.edge_count());
    assert_eq!(a.generated, b.generated);
    assert_eq!(a.deadlocks, b.deadlocks);
    assert_eq!(a.deadlock_states, b.deadlock_states);
    assert_eq!(a.truncated, b.truncated);
    assert_eq!(a.truncation_reason, b.truncation_reason);
    assert_eq!(a.stopped_reason, b.stopped_reason);
    assert_eq!(a.assumptions_failed, b.assumptions_failed);
    assert_eq!(a.invariant_violations, b.invariant_violations);
    assert_eq!(a.type_violations, b.type_violations);
    assert_eq!(a.step_property_violations, b.step_property_violations);
    assert_eq!(a.state_depth, b.state_depth);
    assert_eq!(a.parent, b.parent);
    for u in 0..a.state_count() {
        assert_eq!(a.decode_state(u), b.decode_state(u), "state {u} values differ");
        assert_eq!(a.depth_of(u), b.depth_of(u), "state {u} depth differs");
        assert_eq!(a.parent_state(u), b.parent_state(u), "state {u} parent differs");
        assert_eq!(a.successors(u), b.successors(u), "state {u} successors differ");
    }
}

fn assert_workers_parity(
    prog: &Program,
    base_opts: &GraphOptions,
) -> Result<ExploredGraph, String> {
    let seq_opts = GraphOptions { workers: 1, ..base_opts.clone() };
    let seq = explore_graph(prog, &seq_opts);
    if let Ok(g) = &seq {
        assert_graph_invariants(prog, g);
    }
    for workers in [2usize, 4, 8] {
        let par_opts = GraphOptions { workers, ..base_opts.clone() };
        let par = explore_graph(prog, &par_opts);
        match (&seq, &par) {
            (Ok(sg), Ok(pg)) => {
                assert_graph_invariants(prog, pg);
                assert_graphs_equal(sg, pg);
            }
            (Err(se), Err(pe)) => {
                assert_eq!(
                    se, pe,
                    "error message mismatch for workers={workers}: seq={se:?} vs par={pe:?}"
                );
            }
            (Ok(_), Err(pe)) => {
                panic!("workers=1 succeeded, but workers={workers} errored: {pe}");
            }
            (Err(se), Ok(_)) => {
                panic!("workers=1 errored ({se}), but workers={workers} succeeded");
            }
        }
    }
    seq
}

#[test]
fn empty_initial_states_produces_empty_graph() {
    let source = r#"
struct State { x: Int }
impl State {
    action init() -> State {
        require false;
        State { x: 0 }
    }
    action next(self) -> State { self }
}
model m { init = State::init; next = State::next; }
"#;
    let prog = load(source, "m");
    let g = explore(&prog, &default_opts());
    assert_graph_invariants(&prog, &g);
    assert!(g.is_empty());
    assert_eq!(g.state_count(), 0);
    assert_eq!(g.initial_count, 0);
    assert_eq!(g.depth, 0);
    assert_eq!(g.complete_depth, 0);
    assert_eq!(g.edge_count(), 0);
    assert_eq!(g.deadlocks, 0);
    assert!(!g.truncated);
}

#[test]
fn bfs_discovery_numbering_diamond_dag_and_deadlocks() {
    let source = r#"
struct State { x: Int, y: Int }
impl State {
    action init() -> State { State { x: 0, y: 0 } }
    action inc_x(self) -> State {
        require self.x == 0;
        State { x: 1, y: self.y }
    }
    action inc_y(self) -> State {
        require self.y == 0;
        State { x: self.x, y: 1 }
    }
    action next(self) -> State {
        any { self.inc_x(), self.inc_y() }
    }
}
model m { init = State::init; next = State::next; }
"#;
    let prog = load(source, "m");
    let g = explore(&prog, &default_opts());
    assert_graph_invariants(&prog, &g);

    assert_eq!(g.state_count(), 4);
    assert_eq!(g.initial_count, 1);
    assert_eq!(g.depth, 3);
    assert_eq!(g.complete_depth, 3);
    assert_eq!(g.edge_count(), 4);
    assert_eq!(g.generated, 5);
    assert_eq!(g.deadlocks, 1);
    assert_eq!(g.deadlock_states, vec![3]);

    // Discovery order: (0,0) -> (1,0), (0,1) -> (1,1).
    let expected = [(0, 0), (1, 0), (0, 1), (1, 1)];
    for (id, (ex, ey)) in expected.into_iter().enumerate() {
        assert_eq!(g.decode_state(id), vec![Value::Int(ex), Value::Int(ey)]);
        assert_eq!(g.decode_field(id, 0), Some(Value::Int(ex)));
        assert_eq!(g.decode_field(id, 1), Some(Value::Int(ey)));
        assert_eq!(g.decode_field(id, 2), None);
    }

    assert_eq!(g.depth_of(0), 1);
    assert_eq!(g.depth_of(1), 2);
    assert_eq!(g.depth_of(2), 2);
    assert_eq!(g.depth_of(3), 3);

    assert_eq!(g.parent_state(0), None);
    assert_eq!(g.parent_state(1), Some(0));
    assert_eq!(g.parent_state(2), Some(0));
    assert_eq!(g.parent_state(3), Some(1));

    assert_eq!(g.successors(0), &[1, 2]);
    assert_eq!(g.successors(1), &[3]);
    assert_eq!(g.successors(2), &[3]);
    assert!(g.successors(3).is_empty());
}

#[test]
fn multi_init_self_loops_and_duplicate_successor_deduplication() {
    let source = r#"
struct State { x: Int }
impl State {
    action init() -> State {
        any {
            State { x: 10 },
            State { x: 20 },
            State { x: 10 },
        }
    }
    action next(self) -> State {
        any {
            {
                require self.x == 10;
                any {
                    State { x: 10 },
                    State { x: 30 },
                    State { x: 20 },
                    State { x: 10 },
                    State { x: 30 },
                }
            },
            {
                require self.x == 20;
                any {
                    State { x: 40 },
                    State { x: 10 },
                }
            },
        }
    }
}
model m { init = State::init; next = State::next; }
"#;
    let prog = load(source, "m");
    let g = explore(&prog, &default_opts());
    assert_graph_invariants(&prog, &g);

    assert_eq!(g.initial_count, 2);
    assert_eq!(g.state_count(), 4);
    assert_eq!(g.depth, 2);
    assert_eq!(g.complete_depth, 2);
    assert_eq!(g.generated, 10);
    assert_eq!(g.edge_count(), 5);
    assert_eq!(g.deadlocks, 2);
    assert_eq!(g.deadlock_states, vec![2, 3]);

    let vals: Vec<i64> = (0..g.state_count()).map(|u| int_val(&g.decode_state(u)[0])).collect();
    assert_eq!(vals, vec![10, 20, 30, 40]);

    // Sorted, deduplicated successor lists including self-loop on state 0.
    assert_eq!(g.successors(0), &[0, 1, 2]);
    assert_eq!(g.successors(1), &[0, 3]);
    assert!(g.successors(2).is_empty());
    assert!(g.successors(3).is_empty());
}

#[test]
fn terminal_predicate_excludes_finished_states_from_deadlocks() {
    let source = r#"
struct State { x: Int }
impl State {
    action init() -> State { State { x: 0 } }
    action next(self) -> State {
        any {
            {
                require self.x < 2;
                State { x: self.x + 1 }
            },
            {
                require self.x == 1;
                State { x: 99 }
            },
        }
    }
    fn is_done(self) -> Bool { self.x == 2 }
}
model m {
    init = State::init;
    next = State::next;
    terminal = State::is_done;
}
"#;
    let prog = load(source, "m");
    let g = explore(&prog, &default_opts());
    assert_graph_invariants(&prog, &g);

    assert_eq!(g.state_count(), 4);
    assert_eq!(g.deadlocks, 1);
    let stuck_idx = g.deadlock_states[0] as usize;
    assert_eq!(g.decode_field(stuck_idx, 0), Some(Value::Int(99)));
}

#[test]
fn max_states_cap_at_zero_init_and_mid_bfs() {
    let multi_init = r#"
struct State { x: Int }
impl State {
    action init() -> State {
        any { State { x: 0 }, State { x: 1 }, State { x: 2 } }
    }
    action next(self) -> State { self }
}
model m { init = State::init; next = State::next; }
"#;
    let p_init = load(multi_init, "m");

    let g0 = explore(&p_init, &GraphOptions { max_states: 0, ..Default::default() });
    assert_graph_invariants(&p_init, &g0);
    assert!(g0.is_empty());
    assert!(g0.truncated);
    assert_eq!(g0.truncation_reason.as_deref(), Some("max_states (0)"));
    assert_eq!(g0.stopped_reason, None);
    assert_eq!(g0.depth, 0);
    assert_eq!(g0.complete_depth, 0);

    let g2 = explore(&p_init, &GraphOptions { max_states: 2, ..Default::default() });
    assert_graph_invariants(&p_init, &g2);
    assert_eq!(g2.state_count(), 2);
    assert_eq!(g2.initial_count, 2);
    assert!(g2.truncated);
    assert_eq!(g2.truncation_reason.as_deref(), Some("max_states (2)"));
    assert_eq!(g2.stopped_reason, None);
    assert_eq!(g2.depth, 1);
    assert_eq!(g2.complete_depth, 0);
    assert_eq!(g2.deadlocks, 0);

    let chain = r#"
struct State { x: Int }
impl State {
    action init() -> State { State { x: 0 } }
    action next(self) -> State {
        require self.x < 5;
        State { x: self.x + 1 }
    }
}
model m { init = State::init; next = State::next; }
"#;
    let p_chain = load(chain, "m");
    let g3 = explore(&p_chain, &GraphOptions { max_states: 3, ..Default::default() });
    assert_graph_invariants(&p_chain, &g3);
    assert_eq!(g3.state_count(), 3);
    assert_eq!(g3.depth, 3);
    assert_eq!(g3.complete_depth, 2);
    assert!(g3.truncated);
    assert_eq!(g3.truncation_reason.as_deref(), Some("max_states (3)"));
    assert_eq!(g3.stopped_reason, None);
    assert_eq!(g3.deadlocks, 0);
    assert_eq!(g3.successors(0), &[1]);
    assert_eq!(g3.successors(1), &[2]);
    assert!(g3.successors(2).is_empty());
}

#[test]
fn max_depth_cap_zero_one_two_and_unbounded() {
    let source = r#"
struct State { x: Int }
impl State {
    action init() -> State { State { x: 0 } }
    action next(self) -> State {
        any {
            {
                require self.x == 0;
                State { x: 0 }
            },
            {
                require self.x < 3;
                State { x: self.x + 1 }
            },
        }
    }
}
model m { init = State::init; next = State::next; }
"#;
    let prog = load(source, "m");

    let g0 = explore(&prog, &GraphOptions { max_depth: Some(0), ..Default::default() });
    assert_graph_invariants(&prog, &g0);
    assert!(g0.is_empty());
    assert!(g0.truncated);
    assert_eq!(g0.truncation_reason.as_deref(), Some("max_depth (0)"));
    assert_eq!(g0.stopped_reason, None);

    let g1 = explore(&prog, &GraphOptions { max_depth: Some(1), ..Default::default() });
    assert_graph_invariants(&prog, &g1);
    assert_eq!(g1.state_count(), 1);
    assert_eq!(g1.depth, 1);
    assert_eq!(g1.complete_depth, 0);
    assert!(g1.truncated);
    assert_eq!(g1.truncation_reason.as_deref(), Some("max_depth (1)"));
    assert_eq!(g1.stopped_reason, None);
    assert_eq!(g1.successors(0), &[0]);

    let g2 = explore(&prog, &GraphOptions { max_depth: Some(2), ..Default::default() });
    assert_graph_invariants(&prog, &g2);
    assert_eq!(g2.state_count(), 2);
    assert_eq!(g2.depth, 2);
    assert_eq!(g2.complete_depth, 1);
    assert!(g2.truncated);
    assert_eq!(g2.truncation_reason.as_deref(), Some("max_depth (2)"));
    assert_eq!(g2.successors(0), &[0, 1]);
    assert!(g2.successors(1).is_empty());

    let g10 = explore(&prog, &GraphOptions { max_depth: Some(10), ..Default::default() });
    assert_graph_invariants(&prog, &g10);
    assert_eq!(g10.state_count(), 4);
    assert_eq!(g10.depth, 4);
    assert_eq!(g10.complete_depth, 4);
    assert!(!g10.truncated);
    assert_eq!(g10.truncation_reason, None);
}

#[test]
fn explicit_symmetry_reduces_graph_and_auto_symmetry_stays_disabled() {
    let body = r#"
type Proc;
type Pc = | Idle | Waiting | Critical
struct State { pc: Map<Proc, Pc> }
impl State {
    action init() -> State { State { pc: { p -> Idle for p: Proc } } }
    action wait(self, p: Proc) -> State {
        require self.pc[p] == Idle;
        Self { ..self, pc: self.pc.update(p, Waiting) }
    }
    action enter(self, p: Proc) -> State {
        require self.pc[p] == Waiting && all q: Proc { self.pc[q] != Critical };
        Self { ..self, pc: self.pc.update(p, Critical) }
    }
    action leave(self, p: Proc) -> State {
        require self.pc[p] == Critical;
        Self { ..self, pc: self.pc.update(p, Idle) }
    }
    action next(self) -> State {
        any p: Proc { any { self.wait(p), self.enter(p), self.leave(p) } }
    }
}
model exact {
    type Proc = {a, b, c};
    init = State::init;
    next = State::next;
}
model sym {
    ..exact;
    symmetry = [Proc];
}
"#;
    let exact_prog = load(body, "exact");
    let exact = explore(&exact_prog, &default_opts());
    assert_graph_invariants(&exact_prog, &exact);
    assert_eq!(exact.state_count(), 20);
    assert_eq!(exact.depth, 5);
    assert_eq!(exact.deadlocks, 0);

    let sym_prog = load(body, "sym");
    let sym = explore(&sym_prog, &default_opts());
    assert_graph_invariants(&sym_prog, &sym);
    assert_eq!(sym.state_count(), 7);
    assert_eq!(sym.depth, 5);
    assert_eq!(sym.deadlocks, 0);
}

#[test]
fn explicit_view_and_symmetry_plus_view_reductions() {
    let view_src = r#"
struct State { x: Int, clock: Int }
impl State {
    action init() -> State { State { x: 0, clock: 0 } }
    action next(self) -> State {
        State { x: (self.x + 1) % 3, clock: self.clock + 1 }
    }
    fn v(self) -> Int { self.x }
}
model m { init = State::init; next = State::next; view = State::v; }
"#;
    let vp = load(view_src, "m");
    let vg = explore(&vp, &default_opts());
    assert_graph_invariants(&vp, &vg);
    assert_eq!(vg.state_count(), 3);
    assert_eq!(vg.depth, 3);
    assert_eq!(vg.edge_count(), 3);
    assert!(!vg.truncated);
    assert_eq!(vg.successors(0), &[1]);
    assert_eq!(vg.successors(1), &[2]);
    assert_eq!(vg.successors(2), &[0]);

    let sym_view_src = r#"
type P;
struct State { who: P, clk: Int }
impl State {
    action init() -> State { any p: P { State { who: p, clk: 0 } } }
    action next(self) -> State { any p: P { State { who: p, clk: self.clk + 1 } } }
    fn v(self) -> P { self.who }
}
model m {
    type P = {a, b};
    init = State::init;
    next = State::next;
    symmetry = [P];
    view = State::v;
}
"#;
    let svp = load(sym_view_src, "m");
    let svg = explore(&svp, &default_opts());
    assert_graph_invariants(&svp, &svg);
    assert_eq!(svg.state_count(), 1);
    assert_eq!(svg.depth, 1);
    assert_eq!(svg.edge_count(), 1);
    assert_eq!(svg.successors(0), &[0]);
    assert!(!svg.truncated);
}

#[test]
fn state_and_step_constraints_filter_without_false_deadlocks() {
    let source = r#"
struct State { x: Int }
impl State {
    action init() -> State {
        any { State { x: 0 }, State { x: 5 } }
    }
    action next(self) -> State { State { x: self.x + 1 } }
    fn small(self) -> Bool { self.x < 3 }
    fn step_small(self, next: State) -> Bool { next.x < 3 }
}
model state_c {
    init = State::init;
    next = State::next;
    constraints = [State::small];
}
model step_c {
    init = State::init;
    next = State::next;
    constraints = [State::small];
    step_constraints = [State::step_small];
}
"#;
    for model in ["state_c", "step_c"] {
        let prog = load(source, model);
        let g = explore(&prog, &default_opts());
        assert_graph_invariants(&prog, &g);
        assert_eq!(g.initial_count, 1);
        assert_eq!(g.state_count(), 3);
        assert_eq!(g.depth, 3);
        assert_eq!(g.deadlocks, 0);
        assert_eq!(g.successors(0), &[1]);
        assert_eq!(g.successors(1), &[2]);
        assert!(g.successors(2).is_empty());
        assert_eq!(g.generated, 5);
    }
}

#[test]
fn assumptions_record_all_failures_and_propagate_runtime_errors() {
    let source = r#"
const N: Int;
struct State { x: Int }
impl State {
    action init() -> State { State { x: 0 } }
    action next(self) -> State {
        require self.x < 1;
        State { x: 1 }
    }
}
fn positive() -> Bool { N > 0 }
fn even() -> Bool { N % 2 == 0 }
fn big() -> Bool { N > 10 }
fn div_zero() -> Bool { N / (N - 3) > 0 }

model three {
    const N = 3;
    init = State::init;
    next = State::next;
}
"#;
    let with_assumes = |names: &[&str]| -> Program {
        let mut prog = load(source, "three");
        prog.model.assumptions = names
            .iter()
            .map(|name| {
                let idx = prog
                    .fns
                    .iter()
                    .position(|f| f.name == *name)
                    .expect("assumption function exists");
                FnId(idx as u32)
            })
            .collect();
        prog
    };

    let ok_prog = with_assumes(&["positive"]);
    let ok_g = explore(&ok_prog, &default_opts());
    assert_graph_invariants(&ok_prog, &ok_g);
    assert!(ok_g.assumptions_failed.is_empty());
    assert_eq!(ok_g.state_count(), 2);

    // Unlike `spock check`, `explore_graph` evaluates all assumptions and continues exploring.
    let fail_prog = with_assumes(&["positive", "even", "big"]);
    let fail_g = explore(&fail_prog, &default_opts());
    assert_graph_invariants(&fail_prog, &fail_g);
    assert_eq!(fail_g.assumptions_failed, vec!["even".to_owned(), "big".to_owned()]);
    assert_eq!(fail_g.state_count(), 2);
    assert!(!fail_g.truncated);

    // A runtime error while evaluating an assumption still returns Err.
    let err_prog = with_assumes(&["positive", "div_zero"]);
    let err = explore_graph(&err_prog, &default_opts())
        .expect_err("runtime error in assumption must fail");
    assert!(err.contains("div_zero"), "unexpected error: {err}");
}

#[test]
fn violations_record_first_occurrence_and_continue_full_exploration() {
    let source = r#"
struct State { x: Int, y: 0..=1 }
impl State {
    action init() -> State { State { x: 0, y: 0 } }
    action next(self) -> State {
        any {
            {
                require self.x == 0;
                State { x: 0, y: 0 }
            },
            {
                require self.x == 0;
                State { x: 1, y: 0 }
            },
            {
                require self.x == 1;
                State { x: 2, y: 1 }
            },
            {
                require self.x == 2;
                State { x: 4, y: 2 }
            },
            {
                require self.x == 4;
                State { x: 5, y: 2 }
            },
        }
    }
    fn x_small(self) -> Bool { self.x < 2 }
    fn step_by_one(self, next: State) -> Bool { next.x == self.x + 1 }
}
model m {
    init = State::init;
    next = State::next;
    invariants = [State::x_small];
    step_properties = [State::step_by_one];
}
"#;
    let prog = load(source, "m");
    let g = explore(&prog, &default_opts());
    assert_graph_invariants(&prog, &g);

    // Exploration does not stop early on violations: all 5 states are reached.
    assert_eq!(g.state_count(), 5);
    assert!(!g.truncated);
    assert_eq!(g.stopped_reason, None);
    assert_eq!(g.deadlocks, 1);
    assert_eq!(g.deadlock_states, vec![4]);

    // First invariant violation at state 2 (x == 2), not later states 3 or 4.
    assert_eq!(g.invariant_violations.get("State::x_small"), Some(&2));
    // First type/range violation at state 3 (y == 2 outside 0..=1), not state 4.
    assert_eq!(g.type_violations.get("State.y: 0..=1"), Some(&3));
    // Stuttering self-loop 0 -> 0 is ignored; first non-stuttering violation is edge (2, 3).
    assert_eq!(g.step_property_violations.get("State::step_by_one"), Some(&(2, 3)));
}

#[test]
fn post_violation_runtime_errors_stop_cleanly_while_unpreceded_errors_fail() {
    let init_err = r#"
struct State { x: Int }
impl State {
    action init() -> State {
        let bad = choose v in {0} { v > 10 };
        State { x: bad }
    }
    action next(self) -> State { self }
}
model m { init = State::init; next = State::next; }
"#;
    assert!(explore_graph(&load(init_err, "m"), &default_opts()).is_err());

    let unpreceded_err = r#"
struct State { x: Int }
impl State {
    action init() -> State { State { x: 0 } }
    action next(self) -> State {
        let bad = choose v in {0} { v > 10 };
        State { x: bad }
    }
}
model m { init = State::init; next = State::next; }
"#;
    assert!(explore_graph(&load(unpreceded_err, "m"), &default_opts()).is_err());

    // After an invariant violation, a runtime error sets `stopped_reason` and returns partial graph.
    let post_inv = r#"
struct State { x: Int }
impl State {
    action init() -> State { State { x: 0 } }
    action next(self) -> State {
        if self.x == 0 {
            State { x: 1 }
        } else {
            let bad = choose v in {0} { v > 10 };
            State { x: bad }
        }
    }
    fn small(self) -> Bool { self.x < 1 }
}
model m { init = State::init; next = State::next; invariants = [State::small]; }
"#;
    let p_inv = load(post_inv, "m");
    let g_inv = explore(&p_inv, &default_opts());
    assert_graph_invariants(&p_inv, &g_inv);
    assert!(g_inv.truncated);
    assert_eq!(g_inv.state_count(), 2);
    assert_eq!(g_inv.invariant_violations.get("State::small"), Some(&1));
    let reason = g_inv.stopped_reason.as_deref().expect("stopped_reason must be set");
    assert!(reason.contains("invariant `State::small`"), "unexpected stopped_reason: {reason}");
    assert!(reason.contains("choose"), "unexpected stopped_reason: {reason}");

    // After a deadlock: stops cleanly when deadlock checking is on, stays Err when off.
    let post_deadlock = r#"
struct State { x: Int }
impl State {
    action init() -> State { any { State { x: 0 }, State { x: 1 } } }
    action next(self) -> State {
        require self.x != 0;
        let bad = choose v in {0} { v > 10 };
        State { x: bad }
    }
}
model dl_on { init = State::init; next = State::next; deadlock = true; }
model dl_off { init = State::init; next = State::next; deadlock = false; }
"#;
    let p_dl_on = load(post_deadlock, "dl_on");
    let g_dl_on = explore(&p_dl_on, &default_opts());
    assert_graph_invariants(&p_dl_on, &g_dl_on);
    assert!(g_dl_on.truncated);
    assert_eq!(g_dl_on.deadlocks, 1);
    let dl_reason = g_dl_on.stopped_reason.as_deref().expect("stopped_reason after deadlock");
    assert!(dl_reason.contains("deadlock"), "unexpected stopped_reason: {dl_reason}");

    assert!(explore_graph(&load(post_deadlock, "dl_off"), &default_opts()).is_err());

    // Runtime error in `terminal` predicate after a prior invariant violation stops cleanly too.
    let post_inv_term = r#"
struct State { x: Int }
impl State {
    action init() -> State { State { x: 0 } }
    action next(self) -> State {
        require self.x == 0;
        State { x: 1 }
    }
    fn zero(self) -> Bool { self.x == 0 }
    fn bad_term(self) -> Bool { 1 / (self.x - 1) == 0 }
}
model m {
    init = State::init;
    next = State::next;
    invariants = [State::zero];
    terminal = State::bad_term;
}
"#;
    let p_term = load(post_inv_term, "m");
    let g_term = explore(&p_term, &default_opts());
    assert_graph_invariants(&p_term, &g_term);
    assert!(g_term.truncated);
    let term_reason = g_term.stopped_reason.as_deref().expect("stopped_reason in terminal");
    assert!(term_reason.contains("terminal"), "unexpected stopped_reason: {term_reason}");
}

#[test]
fn decode_state_and_decode_field_cover_rich_and_slotted_map_types() {
    let source = r#"
type Proc;
const FIRST: Proc;
const SECOND: Proc;
struct Meta { tag: String, flag: Bool }
struct State {
    flag: Bool,
    scores: Map<Proc, Int>,
    seen: Set<Int>,
    log: Seq<Int>,
    owner: Option<Proc>,
    pair: (Int, Proc),
    meta: Meta,
}
impl State {
    action init() -> State {
        State {
            flag: false,
            scores: { p -> 0 for p: Proc },
            seen: {},
            log: [],
            owner: None,
            pair: (0, FIRST),
            meta: Meta { tag: "start", flag: false },
        }
    }
    action next(self) -> State {
        require !self.flag;
        State {
            flag: true,
            scores: self.scores.update(SECOND, 7),
            seen: {1, 2},
            log: [3, 4],
            owner: Some(SECOND),
            pair: (9, SECOND),
            meta: Meta { tag: "done", flag: true },
        }
    }
}
model m {
    type Proc = {a, b};
    const FIRST = a;
    const SECOND = b;
    init = State::init;
    next = State::next;
}
"#;
    let prog = load(source, "m");
    let jit = explore(&prog, &GraphOptions { backend: Backend::MachineCode, ..Default::default() });
    let vm = explore(&prog, &GraphOptions { backend: Backend::Vm, ..Default::default() });

    assert_graph_invariants(&prog, &jit);
    assert_graphs_equal(&jit, &vm);
    assert_eq!(jit.state_count(), 2);

    // State 0 and state 1 values across scalar, slotted-map, set, seq, variant, tuple, struct.
    let s0 = jit.decode_state(0);
    let s1 = jit.decode_state(1);
    assert_eq!(s0[0], Value::Bool(false));
    assert_eq!(s1[0], Value::Bool(true));
    assert_eq!(jit.decode_field(1, 0), Some(Value::Bool(true)));

    // Verify slotted Map<Proc, Int> decoded accurately both via decode_state and decode_field.
    let map1 = jit.decode_field(1, 1).expect("scores map field exists");
    assert_eq!(map1, s1[1]);
    let map1_shown = map1.show(&prog);
    assert!(map1_shown.contains("a -> 0") && map1_shown.contains("b -> 7"), "{map1_shown}");

    // Verify Set, Seq, Option<Proc>, Tuple, and nested Struct with String.
    assert_eq!(jit.decode_field(1, 2).expect("seen").show(&prog), "{1, 2}");
    assert_eq!(jit.decode_field(1, 3).expect("log").show(&prog), "[3, 4]");
    assert_eq!(jit.decode_field(1, 4).expect("owner").show(&prog), "Some(b)");
    assert_eq!(jit.decode_field(1, 5).expect("pair").show(&prog), "(9, b)");
    let meta1 = jit.decode_field(1, 6).expect("meta").show(&prog);
    assert!(meta1.contains("done") && meta1.contains("true"), "{meta1}");
    assert_eq!(jit.decode_field(1, 7), None);
}

#[test]
fn native_jit_and_vm_agree_across_jit_promotion_threshold() {
    // 20 * 16 = 320 states crosses the 256-state Cranelift native promotion threshold in graph.rs.
    let source = r#"
struct State { x: Int, y: Int }
impl State {
    action init() -> State { State { x: 0, y: 0 } }
    action next(self) -> State {
        any {
            {
                require self.x < 19;
                State { x: self.x + 1, y: self.y }
            },
            {
                require self.y < 15;
                State { x: self.x, y: self.y + 1 }
            },
            {
                require self.x == 10 && self.y == 8;
                State { x: self.x, y: self.y }
            },
        }
    }
    fn bounded(self) -> Bool { self.x + self.y < 30 }
}
model m {
    init = State::init;
    next = State::next;
    invariants = [State::bounded];
}
"#;
    let prog = load(source, "m");
    let jit = explore(&prog, &GraphOptions { backend: Backend::MachineCode, ..Default::default() });
    let vm = explore(&prog, &GraphOptions { backend: Backend::Vm, ..Default::default() });
    let replay =
        explore(&prog, &GraphOptions { backend: Backend::MachineCode, ..Default::default() });

    assert_graph_invariants(&prog, &jit);
    assert_eq!(jit.state_count(), 320);
    assert_eq!(jit.deadlocks, 1);
    assert!(jit.invariant_violations.contains_key("State::bounded"));
    assert_graphs_equal(&jit, &vm);
    assert_graphs_equal(&jit, &replay);
}

struct Rng(u64);

impl Rng {
    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }

    fn range(&mut self, bound: usize) -> usize {
        (self.next_u64() as usize) % bound
    }
}

fn generate_random_spec(rng: &mut Rng) -> String {
    let nodes = 3 + rng.range(6);
    let init_count = 1 + rng.range(3);
    let mut inits = Vec::with_capacity(init_count);
    for _ in 0..init_count {
        inits.push(format!("State {{ x: {} }}", rng.range(nodes)));
    }

    let mut arms = Vec::new();
    for u in 0..nodes {
        let deg = rng.range(4);
        for _ in 0..deg {
            let v = rng.range(nodes);
            arms.push(format!("{{ require self.x == {u}; State {{ x: {v} }} }}"));
        }
    }
    if arms.is_empty() {
        arms.push("State { x: 0 }".to_owned());
    }

    let inv_bound = 1 + rng.range(nodes);
    let use_constraint = rng.range(3) == 0;
    let constraint_clause = if use_constraint { "constraints = [State::in_bound];" } else { "" };

    format!(
        "struct State {{ x: Int }}\n\
         impl State {{\n\
             action init() -> State {{ any {{ {} }} }}\n\
             action next(self) -> State {{ any {{ {} }} }}\n\
             fn inv(self) -> Bool {{ self.x < {inv_bound} }}\n\
             fn step_ok(self, next: State) -> Bool {{ next.x <= self.x + 2 }}\n\
             fn in_bound(self) -> Bool {{ self.x < {} }}\n\
         }}\n\
         model m {{\n\
             init = State::init;\n\
             next = State::next;\n\
             invariants = [State::inv];\n\
             step_properties = [State::step_ok];\n\
             {constraint_clause}\n\
         }}\n",
        inits.join(", "),
        arms.join(", "),
        nodes - 1
    )
}

#[test]
fn randomized_small_specs_satisfy_invariants_determinism_and_backend_parity() {
    let mut rng = Rng(0x5EED_CAFE_1234_5678);
    for case in 0..24 {
        let src = generate_random_spec(&mut rng);
        let prog = load(&src, "m");
        let max_states = match case % 4 {
            1 => 2,
            2 => 4,
            _ => 1_000,
        };
        let max_depth = match case % 5 {
            1 => Some(1),
            2 => Some(2),
            _ => None,
        };

        let base = GraphOptions { max_states, max_depth, ..Default::default() };
        let jit_opts = GraphOptions { backend: Backend::MachineCode, ..base.clone() };
        let vm_opts = GraphOptions { backend: Backend::Vm, ..base };

        let jit = explore(&prog, &jit_opts);
        let vm = explore(&prog, &vm_opts);
        let replay = explore(&prog, &jit_opts);

        assert_graph_invariants(&prog, &jit);
        assert_graphs_equal(&jit, &vm);
        assert_graphs_equal(&jit, &replay);
    }
}

#[test]
fn parallel_max_states_mid_level_partial_row_boundary_sweep() {
    // 180 initial states (> INLINE_FRONTIER_MAX=128) so depth 1 expands across parallel workers.
    // Each initial state branches into 3 successors (2 distinct new states + 1 cross-parent
    // duplicate + 1 self-loop), exercising partial-row cutoff replay at every boundary.
    let source = r#"
struct State { x: Int, phase: Int }
impl State {
    action init() -> State {
        any x in 0..=179 {
            State { x: x, phase: 0 }
        }
    }
    action next(self) -> State {
        if self.phase == 0 {
            any {
                State { x: self.x, phase: 0 },
                State { x: self.x * 2, phase: 1 },
                State { x: (self.x + 1) % 180, phase: 1 },
                State { x: self.x * 2 + 1, phase: 1 },
            }
        } else {
            require self.x < 100;
            State { x: self.x, phase: 2 }
        }
    }
    fn inv_even_cap(self) -> Bool { self.phase < 2 || self.x < 40 }
}
model m {
    init = State::init;
    next = State::next;
    invariants = [State::inv_even_cap];
}
"#;
    let prog = load(source, "m");
    for max_states in [180u64, 181, 182, 183, 184, 185, 220, 310, 450, 539, 540, 541, 600, 1_000] {
        let g = assert_workers_parity(&prog, &GraphOptions { max_states, ..Default::default() })
            .expect("boundary sweep should succeed");
        assert!(g.state_count() as u64 <= max_states);
    }
}

#[test]
fn parallel_max_depth_cutoff_preserves_existing_edges_and_deadlocks() {
    // 160 initial states with cross-edges, self-loops, and selective deadlocks across depths 1..4.
    let source = r#"
struct State { x: Int, d: Int }
impl State {
    action init() -> State {
        any x in 0..=159 {
            State { x: x, d: 0 }
        }
    }
    action next(self) -> State {
        require self.x % 17 != 0;
        any {
            {
                require self.x % 5 == 0;
                State { x: self.x, d: self.d }
            },
            {
                require self.d < 3;
                State { x: (self.x + 7) % 160, d: self.d + 1 }
            },
            {
                require self.d > 0 && self.x % 3 == 0;
                State { x: self.x, d: self.d - 1 }
            },
        }
    }
}
model m {
    init = State::init;
    next = State::next;
}
"#;
    let prog = load(source, "m");
    for max_depth in [Some(1), Some(2), Some(3), Some(4), None] {
        let g = assert_workers_parity(&prog, &GraphOptions { max_depth, ..Default::default() })
            .expect("max_depth parity should succeed");
        assert!(g.state_count() >= 160);
    }
}

#[test]
fn parallel_same_level_view_and_symmetry_collisions_pin_min_representative() {
    // 200 initial states all emit colliding view keys `bucket = (self.p + k) % 24` carrying
    // distinct non-view `tag = self.p`. Higher parents race with lower parents to insert each
    // bucket key; workers=2/4/8 MUST pin the exact minimum `(parent_idx, succ_idx)` tag.
    let view_src = r#"
struct State { bucket: Int, tag: Int, stage: Int }
impl State {
    action init() -> State {
        any p in 0..=199 {
            State { bucket: p, tag: p, stage: 0 }
        }
    }
    action next(self) -> State {
        if self.stage == 0 {
            any k in 0..=3 {
                State {
                    bucket: (self.bucket + k * 7) % 24,
                    tag: self.tag,
                    stage: 1,
                }
            }
        } else {
            require self.bucket < 20;
            State { bucket: self.bucket + 1, tag: self.tag + 1000, stage: 2 }
        }
    }
    fn proj(self) -> (Int, Int) { (self.stage, self.bucket) }
    fn tag_check(self) -> Bool { self.stage == 0 || self.tag < 50 }
}
model m {
    init = State::init;
    next = State::next;
    view = State::proj;
    invariants = [State::tag_check];
}
"#;
    let view_prog = load(view_src, "m");
    for max_states in [205u64, 212, 224, 500] {
        let g =
            assert_workers_parity(&view_prog, &GraphOptions { max_states, ..Default::default() })
                .expect("view collision parity should succeed");
        assert!(g.state_count() >= 200);
    }

    // Explicit `symmetry = [Proc]` + `symmetry + view` on >160 frontier states so workers race
    // on canonical renamings across multiple levels.
    let sym_src = r#"
type Proc;
type Pc = | Idle | Wait | Crit
struct State { pc: Map<Proc, Pc>, round: Int }
impl State {
    action init() -> State {
        any r in 0..=39 {
            any p: Proc {
                State { pc: { q -> if q == p { Wait } else { Idle } for q: Proc }, round: r }
            }
        }
    }
    action step(self, p: Proc) -> State {
        any {
            {
                require self.pc[p] == Idle;
                State { pc: self.pc.update(p, Wait), round: (self.round + 1) % 40 }
            },
            {
                require self.pc[p] == Wait && all q: Proc { self.pc[q] != Crit };
                State { pc: self.pc.update(p, Crit), round: (self.round + 1) % 40 }
            },
            {
                require self.pc[p] == Crit;
                State { pc: self.pc.update(p, Idle), round: (self.round + 1) % 40 }
            },
        }
    }
    action next(self) -> State {
        any p: Proc { self.step(p) }
    }
    fn v(self) -> (Map<Proc, Pc>, Int) { (self.pc, self.round % 5) }
}
model sym {
    type Proc = {a, b, c, d};
    init = State::init;
    next = State::next;
    symmetry = [Proc];
}
model sym_view {
    ..sym;
    view = State::v;
}
"#;
    for model in ["sym", "sym_view"] {
        let prog = load(sym_src, model);
        for max_states in [180u64, 250, 2_000] {
            let _ =
                assert_workers_parity(&prog, &GraphOptions { max_states, ..Default::default() })
                    .expect("symmetry parity should succeed");
        }
    }
}

#[test]
fn parallel_inv_min_stop_runtime_errors_and_violation_precedence() {
    // Subcase A: Hard errors (no prior violation) on parents 80 (div-by-zero) and 150 (choose).
    // Even if parent 150 executes first on another worker, parent 80's error MUST win.
    let hard_err_src = r#"
struct State { x: Int, step: Int }
impl State {
    action init() -> State {
        any x in 0..=199 {
            State { x: x, step: 0 }
        }
    }
    action next(self) -> State {
        require self.step == 0;
        if self.x == 80 {
            State { x: 1 / (self.x - 80), step: 1 }
        } else if self.x == 150 {
            let bad = choose v in {0} { v > 10 };
            State { x: bad, step: 1 }
        } else {
            State { x: self.x, step: 1 }
        }
    }
}
model m { init = State::init; next = State::next; }
"#;
    let hard_prog = load(hard_err_src, "m");
    for _ in 0..4 {
        let err = assert_workers_parity(&hard_prog, &default_opts())
            .expect_err("unpreceded hard error must return Err");
        assert!(
            err.contains("division") || err.contains("zero"),
            "expected parent 80 division-by-zero error to beat parent 150 choose error, got: {err}"
        );
    }

    // Subcase B: Post-violation errors on parents 80 and 150 after parent 40 violates invariant.
    // Must degrade cleanly to `stopped_reason` at parent 80 with exact partial state count.
    let post_viol_err_src = r#"
struct State { x: Int, step: Int }
impl State {
    action init() -> State {
        any x in 0..=199 {
            State { x: x, step: 0 }
        }
    }
    action next(self) -> State {
        require self.step == 0;
        if self.x == 80 {
            any {
                State { x: 500, step: 1 },
                State { x: 1 / (self.x - 80), step: 1 },
            }
        } else if self.x == 150 {
            let bad = choose v in {0} { v > 10 };
            State { x: bad, step: 1 }
        } else {
            State { x: self.x, step: 1 }
        }
    }
    fn small_x(self) -> Bool { self.step == 0 || self.x < 40 }
}
model m {
    init = State::init;
    next = State::next;
    invariants = [State::small_x];
}
"#;
    let post_prog = load(post_viol_err_src, "m");
    for _ in 0..4 {
        let g = assert_workers_parity(&post_prog, &default_opts())
            .expect("post-violation error should stop cleanly");
        assert!(g.truncated);
        let reason = g.stopped_reason.as_deref().expect("stopped_reason must be set");
        assert!(reason.contains("State::small_x"), "unexpected reason: {reason}");
        assert!(
            reason.contains("division") || reason.contains("zero"),
            "parent 80 error must win over parent 150 choose error: {reason}"
        );
    }

    // Subcase C: Phantom invariant error skipped when an earlier parent in the SAME level
    // falsifies that invariant! Parent 10 falsifies `inv_crash`, while parent 180 would crash
    // `inv_crash` with division by zero if evaluated. Workers=1 skips `inv_crash` after parent 10,
    // so exploration MUST complete with zero errors under workers=2/4/8 too.
    let phantom_inv_err_src = r#"
struct State { x: Int, step: Int }
impl State {
    action init() -> State {
        any x in 0..=199 {
            State { x: x, step: 0 }
        }
    }
    action next(self) -> State {
        require self.step == 0;
        State { x: self.x, step: 1 }
    }
    fn inv_crash(self) -> Bool {
        if self.step == 0 {
            true
        } else if self.x == 10 {
            false
        } else if self.x == 180 {
            1 / (self.x - 180) == 0
        } else {
            true
        }
    }
    fn inv_second(self) -> Bool {
        self.step == 0 || self.x != 180
    }
}
model m {
    init = State::init;
    next = State::next;
    invariants = [State::inv_crash, State::inv_second];
}
"#;
    let phantom_prog = load(phantom_inv_err_src, "m");
    let phantom_g = assert_workers_parity(&phantom_prog, &default_opts())
        .expect("phantom same-level invariant error must be skipped just like workers=1");
    assert!(!phantom_g.truncated);
    assert_eq!(phantom_g.state_count(), 400);
    assert_eq!(phantom_g.invariant_violations.get("State::inv_crash"), Some(&210));
    assert_eq!(phantom_g.invariant_violations.get("State::inv_second"), Some(&380));

    // Subcase D: Real invariant error on parent 60 vs hard `next` error on parent 180 ->
    // parent 60's invariant error MUST win even when parent 180 fails earlier in wall time.
    let real_inv_err_src = r#"
struct State { x: Int, step: Int }
impl State {
    action init() -> State {
        any x in 0..=199 {
            State { x: x, step: 0 }
        }
    }
    action next(self) -> State {
        require self.step == 0;
        if self.x == 180 {
            let bad = choose v in {0} { v > 10 };
            State { x: bad, step: 1 }
        } else {
            State { x: self.x, step: 1 }
        }
    }
    fn inv_boom(self) -> Bool {
        if self.step == 1 && self.x == 60 {
            1 / (self.x - 60) == 0
        } else {
            true
        }
    }
}
model m {
    init = State::init;
    next = State::next;
    invariants = [State::inv_boom];
}
"#;
    let real_inv_prog = load(real_inv_err_src, "m");
    for _ in 0..4 {
        let err = assert_workers_parity(&real_inv_prog, &default_opts())
            .expect_err("real invariant error on parent 60 must fail");
        assert!(
            err.contains("inv_boom"),
            "expected parent 60 inv_boom error to beat parent 180 choose error, got: {err}"
        );
    }

    // Subcase E: Same-level deadlock on parent 20 precedes `terminal` runtime error on parent 140
    // -> degrades to `stopped_reason` when parent 20 is a deadlock (`dl_on`), stays `Err` when
    // parent 20 satisfies `terminal` so no prior violation exists (`no_prior_dl`).
    let term_err_src = r#"
struct State { x: Int }
impl State {
    action init() -> State {
        any x in 0..=179 {
            State { x: x }
        }
    }
    action next(self) -> State {
        require self.x != 20 && self.x != 140;
        State { x: self.x }
    }
    fn term_false(self) -> Bool {
        if self.x == 140 {
            1 / (self.x - 140) == 0
        } else {
            false
        }
    }
    fn term_twenty(self) -> Bool {
        if self.x == 140 {
            1 / (self.x - 140) == 0
        } else {
            self.x == 20
        }
    }
}
model dl_on { init = State::init; next = State::next; terminal = State::term_false; }
model no_prior_dl { init = State::init; next = State::next; terminal = State::term_twenty; }
"#;
    let dl_on_g = assert_workers_parity(&load(term_err_src, "dl_on"), &default_opts())
        .expect("dl_on should degrade cleanly after parent 20 deadlock");
    assert!(dl_on_g.truncated);
    assert_eq!(dl_on_g.deadlocks, 1);
    assert_eq!(dl_on_g.deadlock_states, vec![20]);
    assert!(
        dl_on_g.stopped_reason.as_deref().is_some_and(|r| r.contains("deadlock")),
        "unexpected stopped_reason: {:?}",
        dl_on_g.stopped_reason
    );
    let no_prior_err = assert_workers_parity(&load(term_err_src, "no_prior_dl"), &default_opts())
        .expect_err("no_prior_dl must keep terminal error as Err");
    assert!(no_prior_err.contains("term_twenty"), "unexpected err: {no_prior_err}");
}

#[test]
fn parallel_post_violation_continuation_never_skips_unchanged_field_invariants() {
    // Regression guard against porting `search.rs`'s `changed`-field invariant skip into
    // `explore_graph`. Here `a` starts bad (violating `inv_a`) or transitions to bad on a
    // violating parent, and later transitions leave `a` UNCHANGED while mutating `b` and
    // triggering `inv_b`, `type_violations`, and `step_property_violations` across >160 states.
    let source = r#"
struct State { a: 0..=2, b: Int }
impl State {
    action init() -> State {
        any b in 0..=159 {
            State { a: if b == 50 { 3 } else { 0 }, b: b }
        }
    }
    action next(self) -> State {
        any {
            {
                require self.b < 160;
                State { a: self.a, b: self.b + 160 }
            },
            {
                require self.a == 0 && self.b == 100;
                State { a: 2, b: 100 }
            },
        }
    }
    fn inv_a(self) -> Bool { self.a < 2 }
    fn inv_b(self) -> Bool { self.b < 250 }
    fn step_small(self, next: State) -> Bool { next.b - self.b <= 100 }
}
model m {
    init = State::init;
    next = State::next;
    invariants = [State::inv_a, State::inv_b];
    step_properties = [State::step_small];
}
"#;
    let prog = load(source, "m");
    let g = assert_workers_parity(&prog, &default_opts())
        .expect("post-violation continuation should succeed");
    assert!(!g.truncated);
    assert_eq!(g.state_count(), 322);
    assert!(g.type_violations.contains_key("State.a: 0..=2"));
    assert!(g.invariant_violations.contains_key("State::inv_a"));
    assert!(g.invariant_violations.contains_key("State::inv_b"));
    assert!(g.step_property_violations.contains_key("State::step_small"));
}

#[test]
fn parallel_compound_values_store_growth_and_reclamation_parity() {
    // Wide frontier (>160 states) interning nested maps, sets, sequences, and strings across
    // parallel workers so `Store` multi-writer interning and quiescent reclamation are exercised.
    let source = r#"
type Node;
const FIRST: Node;
struct Entry { tag: String, n: Int }
struct State {
    owner: Node,
    id: Int,
    scores: Map<Node, Int>,
    bag: Set<Entry>,
    hist: Seq<Int>,
}
impl State {
    action init() -> State {
        any id in 0..=159 {
            State {
                owner: FIRST,
                id: id,
                scores: { n -> id % 5 for n: Node },
                bag: { Entry { tag: "init", n: id % 7 } },
                hist: [id % 11],
            }
        }
    }
    action next(self) -> State {
        require self.hist.len() < 3;
        any n: Node {
            State {
                owner: n,
                id: (self.id + 13) % 160,
                scores: self.scores.update(n, self.id + 1),
                bag: self.bag | { Entry { tag: "step", n: (self.id + 3) % 19 } },
                hist: self.hist.push(self.id % 17),
            }
        }
    }
    fn inv_hist(self) -> Bool { self.hist.len() <= 2 }
}
model m {
    type Node = {n1, n2};
    const FIRST = n1;
    init = State::init;
    next = State::next;
    invariants = [State::inv_hist];
}
"#;
    let prog = load(source, "m");
    let g = assert_workers_parity(&prog, &GraphOptions { max_states: 800, ..Default::default() })
        .expect("compound parallel exploration should succeed");
    assert_eq!(g.state_count(), 800);
    assert!(g.truncated);
}

fn generate_wide_parallel_spec(rng: &mut Rng, case: usize) -> String {
    // Every generated spec has 140..=179 initial states (> INLINE_FRONTIER_MAX=128) so parallel
    // worker execution is genuinely triggered on every single PBT case.
    let init_n = 140 + rng.range(40);
    let modulus = 120 + rng.range(80);
    let s1 = 1 + rng.range(19);
    let s2 = 1 + rng.range(23);
    let dead_mod = 13 + rng.range(17);
    let use_view = case % 6 == 1;
    let use_constraint = case % 5 == 2;
    let use_step_constraint = case % 7 == 3;
    let use_post_err = case % 9 == 4;
    let use_hard_err = case % 12 == 5;
    let use_sym = case % 8 == 6;

    if use_sym {
        let r_cap = 36 + rng.range(12); // 4 procs * r_cap >= 144 > 128 frontier states
        let view_clause = if case % 16 == 6 { "view = State::v;" } else { "" };
        return format!(
            "type Proc;\n\
             struct State {{ who: Proc, r: Int, depth: Int }}\n\
             impl State {{\n\
                 action init() -> State {{\n\
                     any r in 0..={r_max} {{\n\
                         any p: Proc {{ State {{ who: p, r: r, depth: 0 }} }}\n\
                     }}\n\
                 }}\n\
                 action next(self) -> State {{\n\
                     require self.depth < 2 && self.r % {dead_mod} != 0;\n\
                     any p: Proc {{\n\
                         any {{\n\
                             State {{ who: p, r: (self.r + {s1}) % {r_cap}, depth: self.depth + 1 }},\n\
                             State {{ who: self.who, r: (self.r + {s2}) % {r_cap}, depth: self.depth }},\n\
                         }}\n\
                     }}\n\
                 }}\n\
                 fn v(self) -> (Proc, Int) {{ (self.who, self.r % 17) }}\n\
                 fn inv(self) -> Bool {{ self.r < {inv_b} }}\n\
             }}\n\
             model m {{\n\
                 type Proc = {{a, b, c, d}};\n\
                 init = State::init;\n\
                 next = State::next;\n\
                 symmetry = [Proc];\n\
                 {view_clause}\n\
                 invariants = [State::inv];\n\
             }}\n",
            r_max = r_cap - 1,
            inv_b = r_cap / 2,
        );
    }

    let err_branch = if use_hard_err {
        let err_a = 40 + rng.range(40);
        let err_b = 100 + rng.range(35);
        format!(
            "if self.d == 0 && self.x == {err_a} {{\n\
                 State {{ x: 1 / (self.x - {err_a}), d: 1, tag: self.tag }}\n\
             }} else if self.d == 0 && self.x == {err_b} {{\n\
                 let bad = choose v in {{0}} {{ v > 10 }};\n\
                 State {{ x: bad, d: 1, tag: self.tag }}\n\
             }} else "
        )
    } else if use_post_err {
        let err_a = 60 + rng.range(30);
        let err_b = 110 + rng.range(25);
        format!(
            "if self.d == 0 && self.x == {err_a} {{\n\
                 State {{ x: 1 / (self.x - {err_a}), d: 1, tag: self.tag }}\n\
             }} else if self.d == 0 && self.x == {err_b} {{\n\
                 let bad = choose v in {{0}} {{ v > 10 }};\n\
                 State {{ x: bad, d: 1, tag: self.tag }}\n\
             }} else "
        )
    } else {
        String::new()
    };

    let view_clause = if use_view { "view = State::proj;" } else { "" };
    let constraint_clause = if use_constraint { "constraints = [State::c_ok];" } else { "" };
    let step_constraint_clause =
        if use_step_constraint { "step_constraints = [State::sc_ok];" } else { "" };
    let inv_clause = if use_hard_err { "" } else { "invariants = [State::inv];" };
    let inv_bound = if use_post_err { 25 } else { 40 + rng.range(80) };
    let c_bound = init_n + 40;

    let body = if err_branch.is_empty() {
        format!(
            "any {{\n\
                 State {{ x: self.x, d: self.d, tag: self.tag }},\n\
                 State {{ x: (self.x + {s1}) % {modulus}, d: self.d + 1, tag: self.tag }},\n\
                 State {{ x: (self.x + {s2}) % {modulus}, d: self.d + 1, tag: self.tag + 1 }},\n\
             }}"
        )
    } else {
        format!(
            "{err_branch}{{\n\
                 any {{\n\
                     State {{ x: self.x, d: self.d, tag: self.tag }},\n\
                     State {{ x: (self.x + {s1}) % {modulus}, d: self.d + 1, tag: self.tag }},\n\
                     State {{ x: (self.x + {s2}) % {modulus}, d: self.d + 1, tag: self.tag + 1 }},\n\
                 }}\n\
             }}"
        )
    };

    format!(
        "struct State {{ x: Int, d: 0..=2, tag: Int }}\n\
         impl State {{\n\
             action init() -> State {{\n\
                 any x in 0..={init_max} {{\n\
                     State {{ x: x, d: 0, tag: x }}\n\
                 }}\n\
             }}\n\
             action next(self) -> State {{\n\
                 require self.d < 2 && self.x % {dead_mod} != 0;\n\
                 {body}\n\
             }}\n\
             fn proj(self) -> (Int, Int) {{ (self.d, self.x % 43) }}\n\
             fn c_ok(self) -> Bool {{ self.x < {c_bound} }}\n\
             fn sc_ok(self, next: State) -> Bool {{ next.x != (self.x + 5) % {modulus} }}\n\
             fn inv(self) -> Bool {{ self.d == 0 || self.x < {inv_bound} }}\n\
             fn step_ok(self, next: State) -> Bool {{ next.x <= self.x + 25 }}\n\
         }}\n\
         model m {{\n\
             init = State::init;\n\
             next = State::next;\n\
             {view_clause}\n\
             {constraint_clause}\n\
             {step_constraint_clause}\n\
             {inv_clause}\n\
             step_properties = [State::step_ok];\n\
         }}\n",
        init_max = init_n - 1,
    )
}

#[test]
fn parallel_randomized_differential_pbt_36_specs() {
    let mut rng = Rng(0xD1FF_9A11_B5F7_2026);
    for case in 0..36 {
        let src = generate_wide_parallel_spec(&mut rng, case);
        let prog = load(&src, "m");
        let max_states = match case % 5 {
            1 => 165,
            2 => 220,
            3 => 340,
            _ => 2_500,
        };
        let max_depth = match case % 6 {
            2 => Some(1),
            4 => Some(2),
            _ => None,
        };
        let opts = GraphOptions { max_states, max_depth, ..Default::default() };
        let res = assert_workers_parity(&prog, &opts);
        // Also cross-check Backend::Vm vs Backend::MachineCode on every 4th case.
        if case % 4 == 0 {
            let vm_opts = GraphOptions { backend: Backend::Vm, ..opts };
            let vm_res = assert_workers_parity(&prog, &vm_opts);
            match (res, vm_res) {
                (Ok(a), Ok(b)) => assert_graphs_equal(&a, &b),
                (Err(ea), Err(eb)) => assert_eq!(ea, eb),
                (a, b) => panic!("case {case}: backend mismatch: {a:?} vs {b:?}"),
            }
        }
    }
}
