//! Sound trace and property witness construction with independent verification.
//!
//! Soundness invariant: `spock diff` never emits `Verdict::Differs` without a verified witness
//! (a concrete trace reachable in one side and provably unreachable in the other, a named
//! property satisfied by one side and violated by the other, or an independently model-checked
//! distinguishing HML formula).

use std::collections::{BTreeMap, VecDeque};

use rustc_hash::FxHashSet;
use serde::{Deserialize, Serialize};
use spock_engine::{ExploredGraph, Options as EngineOptions, Outcome};
use spock_ir::Program;

use crate::diff::canonical::format_state;

const MAX_SUBSET_BFS_NODES: usize = 50_000;

/// Witness justifying `Verdict::Differs`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Witness {
    /// A concrete trace reachable in `side` and provably not reachable in the other side.
    Trace { side: String, trace: Vec<String> },
    /// A named property or HML modal formula satisfied by `side` and not by the other side.
    Property { formula: String, side: String },
}

/// Evaluation status of a single property on one side.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum PropertyStatus {
    Pass,
    Fail,
    Unknown,
    Absent,
}

/// One row of the per-property verdict comparison table (M2).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct PropertyVerdict {
    pub name: String,
    pub kind: String,
    pub a: PropertyStatus,
    pub b: PropertyStatus,
}

/// Evaluates all properties declared on `prog` (assumptions, invariants, type checks, step
/// properties, and temporal properties) using `graph` (plus exact temporal checking when
/// needed and `!graph.truncated`).
pub fn evaluate_properties(
    prog: &Program,
    graph: &ExploredGraph,
    max_states: u64,
) -> BTreeMap<String, (String, PropertyStatus)> {
    evaluate_properties_with_workers(prog, graph, max_states, 1)
}

/// Evaluates all properties declared on `prog` using `graph`, bounding each exact temporal
/// property recheck to `workers` engine threads (`>= 1`).
pub fn evaluate_properties_with_workers(
    prog: &Program,
    graph: &ExploredGraph,
    max_states: u64,
    workers: usize,
) -> BTreeMap<String, (String, PropertyStatus)> {
    let mut out: BTreeMap<String, (String, PropertyStatus)> = BTreeMap::new();
    let complete = !graph.truncated;
    let engine_workers = workers.max(1);

    // Assumptions are evaluated before init, so they are always decided even if truncated.
    let failed_assumes: FxHashSet<&str> =
        graph.assumptions_failed.iter().map(String::as_str).collect();
    for &fn_id in &prog.model.assumptions {
        let name = prog.fns[fn_id.index()].name.clone();
        let status = if failed_assumes.contains(name.as_str()) {
            PropertyStatus::Fail
        } else {
            PropertyStatus::Pass
        };
        out.insert(name, ("assumption".to_owned(), status));
    }

    // Invariants.
    for &fn_id in &prog.model.invariants {
        let name = prog.fns[fn_id.index()].name.clone();
        let status = if graph.invariant_violations.contains_key(&name) {
            PropertyStatus::Fail
        } else if complete {
            PropertyStatus::Pass
        } else {
            PropertyStatus::Unknown
        };
        out.insert(name, ("invariant".to_owned(), status));
    }

    // Type/range violations (only inserted when violated, since every field has an implicit TypeOK).
    for name in graph.type_violations.keys() {
        out.insert(format!("TypeOK({name})"), ("type".to_owned(), PropertyStatus::Fail));
    }

    // Step properties.
    for &fn_id in &prog.model.step_properties {
        let name = prog.fns[fn_id.index()].name.clone();
        let status = if graph.step_property_violations.contains_key(&name) {
            PropertyStatus::Fail
        } else if complete {
            PropertyStatus::Pass
        } else {
            PropertyStatus::Unknown
        };
        out.insert(name, ("step_property".to_owned(), status));
    }

    // Temporal properties (evaluated individually via exact engine check when graph is complete).
    if !prog.model.properties.is_empty() {
        for prop in &prog.model.properties {
            let status = if !complete {
                PropertyStatus::Unknown
            } else {
                let mut single = prog.clone();
                single.model.deadlock = false;
                single.model.assumptions.clear();
                single.model.invariants.clear();
                single.model.step_properties.clear();
                single.model.properties = vec![prop.clone()];
                let mut opts = EngineOptions::exact();
                opts.max_distinct = Some(max_states);
                opts.workers = engine_workers;
                let report = spock_engine::check(&single, &opts);
                match report.outcome {
                    Outcome::Ok => PropertyStatus::Pass,
                    Outcome::TemporalViolated { .. }
                    | Outcome::InvariantViolated { .. }
                    | Outcome::PropertyViolated { .. } => PropertyStatus::Fail,
                    Outcome::Deadlock { .. }
                    | Outcome::AssumptionViolated { .. }
                    | Outcome::ContractViolated { .. }
                    | Outcome::Error { .. } => PropertyStatus::Unknown,
                }
            };
            out.insert(prop.name.clone(), ("temporal".to_owned(), status));
        }
    }

    out
}

/// Builds the combined per-property comparison table across A and B, and returns a verified
/// property witness if any property present in BOTH sides passes on one side and fails on the
/// other.
pub fn compare_properties(
    props_a: &BTreeMap<String, (String, PropertyStatus)>,
    props_b: &BTreeMap<String, (String, PropertyStatus)>,
) -> (Vec<PropertyVerdict>, Option<Witness>) {
    let mut names: Vec<&String> = props_a.keys().chain(props_b.keys()).collect();
    names.sort();
    names.dedup();

    let mut table = Vec::with_capacity(names.len());
    let mut witness: Option<Witness> = None;

    for name in names {
        let (kind_a, st_a) = props_a
            .get(name)
            .map(|(k, s)| (k.as_str(), *s))
            .unwrap_or(("", PropertyStatus::Absent));
        let (kind_b, st_b) = props_b
            .get(name)
            .map(|(k, s)| (k.as_str(), *s))
            .unwrap_or(("", PropertyStatus::Absent));
        let kind = if !kind_a.is_empty() { kind_a } else { kind_b }.to_owned();

        if witness.is_none() {
            match (st_a, st_b) {
                (PropertyStatus::Pass, PropertyStatus::Fail) => {
                    witness =
                        Some(Witness::Property { formula: name.clone(), side: "a".to_owned() });
                }
                (PropertyStatus::Fail, PropertyStatus::Pass) => {
                    witness =
                        Some(Witness::Property { formula: name.clone(), side: "b".to_owned() });
                }
                _ => {}
            }
        }

        table.push(PropertyVerdict { name: name.clone(), kind, a: st_a, b: st_b });
    }

    (table, witness)
}

/// Maximum trace length (in number of states) for which `dst` is guaranteed to contain EVERY
/// valid trace of `dst`.
fn complete_trace_len_limit(dst: &ExploredGraph) -> usize {
    if !dst.truncated {
        return usize::MAX;
    }
    if dst.complete_depth == 0 {
        // Init itself was truncated (or max_depth == 0): we don't even know all initial states.
        return 0;
    }
    // Every state at depth 1..=complete_depth had all outgoing transitions explored, so every
    // trace of up to `complete_depth + 1` states (`complete_depth` transitions) is complete.
    (dst.complete_depth as usize).saturating_add(1)
}

/// Finds a shortest concrete observable trace reachable in `src` and provably NOT reachable in
/// `dst` (using common-field label sequences and subset-construction BFS on `dst`).
///
/// Independently verifies the trace on both `src` and `dst` before returning.
pub fn find_observable_trace_witness(
    src_prog: &Program,
    src: &ExploredGraph,
    src_labels: &[u32],
    dst: &ExploredGraph,
    dst_labels: &[u32],
    side: &'static str,
) -> Option<Witness> {
    let max_len = complete_trace_len_limit(dst);
    if max_len == 0 || src.initial_count == 0 {
        return None;
    }

    // BFS over `(s_idx_in_src, matching_dst_states)` tracking parent pointers to reconstruct
    // the shortest trace in `src`.
    struct Node {
        s: u32,
        dst_set: Vec<u32>,
        parent: Option<usize>,
        len: usize,
    }

    let mut nodes: Vec<Node> = Vec::new();
    let mut queue: VecDeque<usize> = VecDeque::new();
    let mut visited: FxHashSet<(u32, Vec<u32>)> = FxHashSet::default();

    // Seed with initial states of `src`.
    for s0 in 0..src.initial_count {
        let lbl = src_labels[s0];
        let mut q0: Vec<u32> = (0..dst.initial_count)
            .filter(|&t0| dst_labels[t0] == lbl)
            .map(|t0| t0 as u32)
            .collect();
        q0.sort_unstable();
        if q0.is_empty() {
            let path = vec![s0 as u32];
            if verify_observable_trace(src, src_labels, dst, dst_labels, &path, max_len) {
                return Some(Witness::Trace {
                    side: side.to_owned(),
                    trace: format_trace(src_prog, src, &path),
                });
            }
            continue;
        }
        let key = (s0 as u32, q0.clone());
        if visited.insert(key) {
            let id = nodes.len();
            nodes.push(Node { s: s0 as u32, dst_set: q0, parent: None, len: 1 });
            queue.push_back(id);
        }
    }

    while let Some(nid) = queue.pop_front() {
        let (s, len) = (nodes[nid].s, nodes[nid].len);
        if len >= max_len {
            continue;
        }
        let dst_set = nodes[nid].dst_set.clone();

        for &s_next in src.successors(s as usize) {
            let lbl = src_labels[s_next as usize];
            let mut q_next: Vec<u32> = Vec::new();
            for &t in &dst_set {
                for &t_next in dst.successors(t as usize) {
                    if dst_labels[t_next as usize] == lbl {
                        q_next.push(t_next);
                    }
                }
            }
            q_next.sort_unstable();
            q_next.dedup();

            if q_next.is_empty() {
                // Reconstruct trace `[s0, ..., s, s_next]`.
                let mut path = vec![s_next];
                let mut cur = Some(nid);
                while let Some(idx) = cur {
                    path.push(nodes[idx].s);
                    cur = nodes[idx].parent;
                }
                path.reverse();
                if verify_observable_trace(src, src_labels, dst, dst_labels, &path, max_len) {
                    return Some(Witness::Trace {
                        side: side.to_owned(),
                        trace: format_trace(src_prog, src, &path),
                    });
                }
                continue;
            }

            if nodes.len() >= MAX_SUBSET_BFS_NODES {
                return None;
            }
            let key = (s_next, q_next.clone());
            if visited.insert(key) {
                let next_id = nodes.len();
                nodes.push(Node { s: s_next, dst_set: q_next, parent: Some(nid), len: len + 1 });
                queue.push_back(next_id);
            }
        }
    }

    None
}

/// Independently verifies that `path` is a valid concrete trace in `src` whose observable label
/// sequence is NOT possible in `dst` (within `dst`'s complete trace depth `max_len`).
fn verify_observable_trace(
    src: &ExploredGraph,
    src_labels: &[u32],
    dst: &ExploredGraph,
    dst_labels: &[u32],
    path: &[u32],
    max_len: usize,
) -> bool {
    if path.is_empty() || path.len() > max_len {
        return false;
    }
    if (path[0] as usize) >= src.initial_count {
        return false;
    }
    for w in path.windows(2) {
        if !src.successors(w[0] as usize).contains(&w[1]) {
            return false;
        }
    }
    // Replay label sequence on `dst`.
    let mut active: Vec<u32> = (0..dst.initial_count)
        .filter(|&t0| dst_labels[t0] == src_labels[path[0] as usize])
        .map(|t0| t0 as u32)
        .collect();
    for &s in &path[1..] {
        let lbl = src_labels[s as usize];
        let mut next = Vec::new();
        for &t in &active {
            for &t_next in dst.successors(t as usize) {
                if dst_labels[t_next as usize] == lbl {
                    next.push(t_next);
                }
            }
        }
        next.sort_unstable();
        next.dedup();
        active = next;
    }
    active.is_empty()
}

/// Finds a renaming-invariant structural trace witness when both graphs are complete:
/// 1. Empty vs non-empty initial states.
/// 2. A trace of length `k` reaching a deadlock in one side when NO trace of length `k` in the
///    other side ends in a deadlock.
/// 3. A trace of length `k` in one side when the other side has NO trace of length `k` at all.
/// 4. A simple (all-distinct-state) path of length `L > |S_other|` (Pigeonhole Principle).
///
/// Every returned witness is valid even under arbitrary renaming of fields and values.
pub fn find_structural_trace_witness(
    prog_a: &Program,
    a: &ExploredGraph,
    prog_b: &Program,
    b: &ExploredGraph,
) -> Option<Witness> {
    if a.truncated || b.truncated {
        return None;
    }

    // 1. Empty vs non-empty initial states.
    if a.initial_count > 0 && b.initial_count == 0 {
        return Some(Witness::Trace { side: "a".to_owned(), trace: format_trace(prog_a, a, &[0]) });
    }
    if b.initial_count > 0 && a.initial_count == 0 {
        return Some(Witness::Trace { side: "b".to_owned(), trace: format_trace(prog_b, b, &[0]) });
    }

    // 2 & 3. Step-by-step exact reachability sets (bounded to max_steps = 256 for speed).
    let max_steps = a.depth.max(b.depth).min(256) as usize;
    let mut reach_a: Vec<u32> = (0..a.initial_count as u32).collect();
    let mut reach_b: Vec<u32> = (0..b.initial_count as u32).collect();
    // Track parent links per step so we can reconstruct exact step-k paths.
    let mut parents_a: Vec<BTreeMap<u32, u32>> = Vec::new();
    let mut parents_b: Vec<BTreeMap<u32, u32>> = Vec::new();

    for step in 0..=max_steps {
        if reach_a.is_empty() && reach_b.is_empty() {
            break;
        }
        // Trace length `step + 1` exists in one side and not the other.
        if !reach_a.is_empty() && reach_b.is_empty() {
            let path = reconstruct_step_path(reach_a[0], &parents_a);
            if verify_path_in(a, &path) {
                return Some(Witness::Trace {
                    side: "a".to_owned(),
                    trace: format_trace(prog_a, a, &path),
                });
            }
        }
        if !reach_b.is_empty() && reach_a.is_empty() {
            let path = reconstruct_step_path(reach_b[0], &parents_b);
            if verify_path_in(b, &path) {
                return Some(Witness::Trace {
                    side: "b".to_owned(),
                    trace: format_trace(prog_b, b, &path),
                });
            }
        }

        // Deadlock reachable at exact step `step` in one side and not the other.
        let dead_a = reach_a.iter().copied().find(|&u| a.successors(u as usize).is_empty());
        let dead_b = reach_b.iter().copied().find(|&u| b.successors(u as usize).is_empty());
        if let (Some(u), None) = (dead_a, dead_b) {
            let path = reconstruct_step_path(u, &parents_a);
            if verify_path_in(a, &path) && a.successors(u as usize).is_empty() {
                return Some(Witness::Trace {
                    side: "a".to_owned(),
                    trace: format_trace(prog_a, a, &path),
                });
            }
        }
        if let (None, Some(v)) = (dead_a, dead_b) {
            let path = reconstruct_step_path(v, &parents_b);
            if verify_path_in(b, &path) && b.successors(v as usize).is_empty() {
                return Some(Witness::Trace {
                    side: "b".to_owned(),
                    trace: format_trace(prog_b, b, &path),
                });
            }
        }

        if step == max_steps {
            break;
        }
        let (next_a, pa) = advance_step(a, &reach_a);
        let (next_b, pb) = advance_step(b, &reach_b);
        reach_a = next_a;
        reach_b = next_b;
        parents_a.push(pa);
        parents_b.push(pb);
    }

    // 4. Pigeonhole simple-path witness: shortest BFS path in the deeper graph visiting strictly
    //    more distinct states than exist in the entire smaller graph.
    if (a.depth as usize) > b.state_count()
        && let Some(u) = (0..a.state_count()).find(|&i| a.depth_of(i) == a.depth)
    {
        let path = reconstruct_bfs_path(a, u as u32);
        if verify_simple_path(a, &path) && path.len() > b.state_count() {
            return Some(Witness::Trace {
                side: "a".to_owned(),
                trace: format_trace(prog_a, a, &path),
            });
        }
    }
    if (b.depth as usize) > a.state_count()
        && let Some(v) = (0..b.state_count()).find(|&i| b.depth_of(i) == b.depth)
    {
        let path = reconstruct_bfs_path(b, v as u32);
        if verify_simple_path(b, &path) && path.len() > a.state_count() {
            return Some(Witness::Trace {
                side: "b".to_owned(),
                trace: format_trace(prog_b, b, &path),
            });
        }
    }

    None
}

fn advance_step(g: &ExploredGraph, cur: &[u32]) -> (Vec<u32>, BTreeMap<u32, u32>) {
    let mut parent = BTreeMap::new();
    let mut next = Vec::new();
    for &u in cur {
        for &v in g.successors(u as usize) {
            if let std::collections::btree_map::Entry::Vacant(e) = parent.entry(v) {
                e.insert(u);
                next.push(v);
            }
        }
    }
    (next, parent)
}

fn reconstruct_step_path(target: u32, parents: &[BTreeMap<u32, u32>]) -> Vec<u32> {
    let mut path = Vec::with_capacity(parents.len() + 1);
    let mut cur = target;
    path.push(cur);
    for map in parents.iter().rev() {
        cur = map[&cur];
        path.push(cur);
    }
    path.reverse();
    path
}

fn reconstruct_bfs_path(g: &ExploredGraph, target: u32) -> Vec<u32> {
    let mut path = Vec::new();
    let mut cur = target;
    path.push(cur);
    while let Some(p) = g.parent_state(cur as usize) {
        cur = p;
        path.push(cur);
    }
    path.reverse();
    path
}

fn verify_path_in(g: &ExploredGraph, path: &[u32]) -> bool {
    if path.is_empty() || (path[0] as usize) >= g.initial_count {
        return false;
    }
    path.windows(2).all(|w| g.successors(w[0] as usize).contains(&w[1]))
}

fn verify_simple_path(g: &ExploredGraph, path: &[u32]) -> bool {
    if !verify_path_in(g, path) {
        return false;
    }
    let uniq: FxHashSet<u32> = path.iter().copied().collect();
    uniq.len() == path.len()
}

/// Formats a sequence of state indices as human-readable strings for JSON trace output.
pub fn format_trace(prog: &Program, g: &ExploredGraph, path: &[u32]) -> Vec<String> {
    path.iter().map(|&idx| format_state(prog, &g.decode_state(idx as usize))).collect()
}
