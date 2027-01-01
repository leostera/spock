//! Replay evidence for a fresh, closed TraceKit binding, not arbitrary input IR.

use spock_engine::{ExploredGraph, GraphOptions, explore_graph};
use spock_ir::{Program, Value};
use spock_migrate::tracekit::recording::CompletedRecording;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Verdict {
    Accepted,
    Stalled,
    Violated,
    Incomplete,
}

/// The binding builder must authenticate the recording and config, preserve all safety
/// checks and prove that only a matching non-End Step advances the cursor. Both Step and
/// the fresh observation invariant `eof` read only StreamEvent(cursor), after the same GC
/// guard. That invariant is false exactly when the guarded read returns End.
pub(super) fn replay(
    program: &Program,
    cursor: &str,
    recording: &CompletedRecording,
    eof: &str,
) -> Result<Verdict, String> {
    let count = recording.len();
    let model = &program.model;
    if model.deadlock
        || model.view.is_some()
        || !model.symmetry.is_empty()
        || !model.constraints.is_empty()
        || !model.step_constraints.is_empty()
        || !model.properties.is_empty()
        || !model.fairness.is_empty()
        || !model.inductive.is_empty()
    {
        return Err("replay requires the unfiltered TraceKit safety model".into());
    }
    let mut checks = std::collections::HashSet::new();
    for id in &model.invariants {
        if !checks.insert(program.fns[id.index()].name.as_str()) {
            return Err("ambiguous replay invariant".into());
        }
    }
    if checks.len() < 2 || !checks.contains(eof) {
        return Err("missing replay observer or safety checks".into());
    }
    let end = count
        .checked_add(1)
        .filter(|&n| i32::try_from(n).is_ok())
        .ok_or("recording exceeds the TraceKit index range")?;
    let field = program
        .state_fields()
        .iter()
        .position(|f| f.name == cursor)
        .ok_or("missing replay cursor")?;
    // Do not propagate engine diagnostics: they may contain recording data.
    let options = GraphOptions { workers: 1, ..GraphOptions::default() };
    let graph = explore_graph(program, &options).map_err(|_| "exact replay failed")?;
    classify(&graph, field, end, eof)
}

fn classify(graph: &ExploredGraph, field: usize, end: usize, eof: &str) -> Result<Verdict, String> {
    if !graph.assumptions_failed.is_empty() {
        return Err("replay assumptions failed".into());
    }
    if !graph.type_violations.is_empty()
        || !graph.step_property_violations.is_empty()
        || graph.invariant_violations.keys().any(|name| name != eof)
    {
        return Ok(Verdict::Violated);
    }
    if graph.initial_count == 0
        || graph.truncated
        || graph.truncation_reason.is_some()
        || graph.stopped_reason.is_some()
        || graph.complete_depth != graph.depth
    {
        return Ok(Verdict::Incomplete);
    }

    let mut cursors = Vec::with_capacity(graph.state_count());
    for state in 0..graph.state_count() {
        let Some(Value::Int(i)) = graph.decode_field(state, field) else {
            return Err("expected an integer replay cursor".into());
        };
        if !(1..=end as i64).contains(&i) || (state < graph.initial_count && i != 1) {
            return Err("invalid replay cursor".into());
        }
        cursors.push(i as usize);
    }
    // All graph states are reachable. Checking *every* edge (not just BFS parents)
    // proves by induction that reaching i required exactly i-1 consecutive matches.
    for (state, &i) in cursors.iter().enumerate() {
        for &target in graph.successors(state) {
            let j = cursors[target as usize];
            if j != i && j != i + 1 {
                return Err("non-sequential replay transition".into());
            }
        }
    }
    if !within_window(&graph.state_depth, &cursors, end - 1) {
        return Ok(Verdict::Incomplete);
    }
    match graph.invariant_violations.get(eof) {
        Some(&state) if cursors[state as usize] == end => Ok(Verdict::Accepted),
        Some(_) => Err("premature End during replay".into()),
        None if cursors.contains(&end) => Ok(Verdict::Incomplete),
        None => Ok(Verdict::Stalled),
    }
}

/// TraceKit retains 4096 events; End itself is not enqueued. The binding proven by
/// `binding::instrument` guarantees:
///
/// * the only user `StreamEvent` occurrence is `StreamEvent(cursor)` inside the read
///   arm, and the observer invariant the builder installs reads that same argument
///   (behind the same guard as the read arm);
/// * the cursor starts at 1, a reading step advances it by exactly one, and the only
///   other arm leaves it unchanged and performs no read;
/// * no other definition, assumption or configured invariant reads `StreamEvent`.
///
/// So every model read is `StreamEvent(cursor)` for the state's own cursor, and the
/// immutable table returns the value the Java reader would return unless that read
/// asks for an index the FIFO already evicted. Single-worker breadth-first exploration
/// inserts and checks a state at depth d while expanding depth d-1, so while handling
/// depth d the highest index loaded is at most the largest cursor at depths <= d+1
/// (End is clamped to N since it is never enqueued). Requiring every cursor at depths
/// <= d to exceed that bound minus 4096 proves no read can be expired.
///
/// This bound is a conservative superset. It never accepts an expired read: a model
/// with a branching GC arm can delay a low cursor until after a high one loaded, and
/// the Java reader would reject that trace; the immutable table cannot reproduce the
/// exception, so such >4096 traces report Incomplete rather than Accepted.
fn within_window(depths: &[u32], cursors: &[usize], count: usize) -> bool {
    const KEEP: usize = 4096;
    if count <= KEEP {
        return true;
    }
    let mut remaining = cursors;
    let mut loaded = 0;
    let mut levels: Vec<(u32, usize, usize)> = Vec::new();
    for level in depths.chunk_by(|a, b| a == b) {
        let (current, rest) = remaining.split_at(level.len());
        remaining = rest;
        let mut low = usize::MAX;
        for &i in current {
            low = low.min(i);
            loaded = loaded.max(i.min(count));
        }
        levels.push((level[0], low, loaded));
    }
    for (index, &(_, low, _)) in levels.iter().enumerate() {
        // Expanding this depth reads its parents' cursors and checks the invariants
        // of the children it discovers, so the loaded high-water includes depth d+1.
        let bound = levels
            .get(index + 1)
            .map_or(loaded, |&(_, _, loaded)| loaded);
        if low <= bound.saturating_sub(KEEP) {
            return false;
        }
    }
    true
}

#[cfg(test)]
mod tests {
    use super::*;
    use Verdict::*;

    const EOF: &str = "State::not_end";
    const SOURCE: &str = r#"
struct Event { e: String }
fn stream_event(i: Int) -> Event {
    Event { e: if i <= 2 { "ok" } else { "End" } }
}
struct State { i: Int, gc: Bool }
impl State {
    action init() -> State { State { i: 1, gc: false } }
    action next(self) -> State {
        if self.gc {
            State { ..self, gc: false }
        } else {
            require stream_event(self.i).e == "ok";
            State { i: self.i + 1, gc: true }
        }
    }
    fn safe(self) -> Bool { self.i > 0 }
    fn not_end(self) -> Bool { self.gc || stream_event(self.i).e != "End" }
}
model m {
    init = State::init;
    next = State::next;
    invariants = [State::not_end, State::safe];
    deadlock = false;
}
"#;

    fn model(source: &str) -> Program {
        spock_types::load("fixture.spock", source, Some("m")).unwrap()
    }

    /// A private completed recording of `n` events with the sibling completion marker.
    fn recording(n: usize) -> CompletedRecording {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("stream.ndjson");
        let mut text = String::with_capacity(n * 12);
        for _ in 0..n {
            text.push_str("{\"e\":\"ok\"}\n");
        }
        std::fs::write(&path, text).unwrap();
        let mut marker = path.as_os_str().to_owned();
        marker.push(".eof");
        std::fs::write(std::path::Path::new(&marker), "").unwrap();
        CompletedRecording::read(&path).unwrap()
    }

    fn run(source: &str) -> Result<Verdict, String> {
        replay(&model(source), "i", &recording(2), EOF)
    }

    #[test]
    fn matches_in_order_with_gc_between_reads_and_before_end() {
        assert_eq!(run(SOURCE), Ok(Accepted));
        let empty = SOURCE.replace("i <= 2", "i <= 0");
        assert_eq!(replay(&model(&empty), "i", &recording(0), EOF), Ok(Accepted));
    }

    #[test]
    fn prefix_and_gc_loop_do_not_consume_the_next_record() {
        let blocked =
            SOURCE.replace("require stream_event", "require self.i == 1; require stream_event");
        assert_eq!(run(&blocked), Ok(Stalled));
        assert_eq!(run(&SOURCE.replace("State { ..self, gc: false }", "self")), Ok(Stalled));
    }

    #[test]
    fn requires_actual_guarded_end_at_expected_index() {
        let no_read = SOURCE.replace(
            "State { ..self, gc: false }",
            "require self.i < 3; State { ..self, gc: false }",
        );
        assert_eq!(run(&no_read), Ok(Incomplete));
        assert!(run(&SOURCE.replace("i <= 2", "i <= 1")).is_err());
        assert!(replay(&model(SOURCE), "i", &recording(1), EOF).is_err());
    }

    #[test]
    fn checks_all_initial_states_and_non_tree_edges() {
        let extra_start = SOURCE
            .replace("State { i: 1, gc: false }", "any k in 1..=2 { State { i: k, gc: false } }");
        assert!(run(&extra_start).is_err());
        assert!(run(&SOURCE.replace("self.i + 1", "3")).is_err());
        // This GC back edge is never a BFS tree edge; the normal path still reaches End.
        let back = SOURCE.replace(
            "State { ..self, gc: false }",
            "any { State { ..self, gc: false }, State { i: 1, gc: false } }",
        );
        assert!(run(&back).is_err());
    }

    #[test]
    fn safety_failure_outweighs_end() {
        assert_eq!(run(&SOURCE.replace("self.i > 0", "self.i != 3 || self.gc")), Ok(Violated));
        // One branch can read End immediately; the other fails a separate check.
        let branch = SOURCE.replace(
            "State { i: self.i + 1, gc: true }",
            "any b in {true, false} { State { i: self.i + 1, gc: b } }",
        );
        assert_eq!(run(&branch.replace("self.i > 0", "self.i != 3 || !self.gc")), Ok(Violated));
        let bad_step = SOURCE
            .replace("fn safe", "fn allowed(self, next: State) -> Bool { next.i < 3 } fn safe")
            .replace("deadlock = false;", "step_properties = [State::allowed]; deadlock = false;");
        assert_eq!(run(&bad_step), Ok(Violated));
    }

    #[test]
    fn end_before_truncation_or_engine_error_is_inconclusive() {
        let options = GraphOptions { max_depth: Some(5), ..Default::default() };
        let extra = SOURCE.replace("require stream_event", "require self.i <= 3 || stream_event");
        let graph = explore_graph(&model(&extra), &options).unwrap();
        assert!(graph.truncated && graph.invariant_violations.contains_key(EOF));
        assert_eq!(classify(&graph, 0, 3, EOF), Ok(Incomplete));
        let failing =
            SOURCE.replace("require stream_event", "require 1 / (3 - self.i) == 0 || stream_event");
        assert_eq!(run(&failing), Ok(Incomplete));
    }

    #[test]
    fn requires_safety_and_observer_and_nonempty_state_space() {
        assert!(run(&SOURCE.replace(", State::safe", "")).is_err());
        assert!(run(&SOURCE.replace("State::not_end, ", "")).is_err());
        assert!(run(&SOURCE.replace("State::safe]", "State::not_end]")).is_err());
        assert_eq!(
            run(&SOURCE.replace("State { i: 1", "require false; State { i: 1")),
            Ok(Incomplete)
        );
    }

    #[test]
    fn rejects_reductions_and_invalid_inputs_before_exploration() {
        let mut program = model(SOURCE);
        assert!(replay(&program, "missing", &recording(2), EOF).is_err());
        assert!(replay(&program, "gc", &recording(2), EOF).is_err());
        for option in ["view = State::safe;", "constraints = [State::safe];"] {
            assert!(
                run(&SOURCE.replace("deadlock = false;", &format!("deadlock = false; {option}")))
                    .is_err()
            );
        }
        program.model.deadlock = true;
        assert!(replay(&program, "i", &recording(2), EOF).is_err());
    }

    #[test]
    fn window_includes_earlier_levels_and_interleaved_child_observations() {
        assert!(within_window(&[1, 2], &[1, 4097], 4096));
        assert!(within_window(&[1, 2], &[1, 4096], 4097));
        assert!(!within_window(&[1, 2], &[1, 4097], 4097));
        assert!(!within_window(&[1, 2, 3], &[4097, 2, 1], 4097));
        // Under the binding invariant a cursor can advance by at most one per step.
        assert!(within_window(&[1, 2, 3], &[1, 2, 3], 4097));
        // A low cursor coexisting with a loaded index past the window is refused,
        // even though the conservative bound cannot tell whether it is read.
        assert!(!within_window(&[1, 2], &[1, 8193], 8192));
        let long = SOURCE.replace("i <= 2", "i <= 4808");
        assert_eq!(replay(&model(&long), "i", &recording(4808), EOF), Ok(Accepted));
    }
}
