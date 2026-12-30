//! Exact explicit transition-system exploration for `spock diff`.
//!
//! Unlike [`crate::check`], this runs with COI, POR, and automatic symmetry disabled, does not
//! stop early on invariant or deadlock violations, and returns the full explored state graph
//! (up to `max_states` / `max_depth`) along with per-property check outcomes.

use std::collections::BTreeMap;

use rustc_hash::FxHashMap;
use spock_ir::{ActionId, Program, Value};

use crate::{
    Backend,
    clock::Instant,
    code::{Code, Compiled, Fields},
    compile::compile_with_options,
    report::decode_fields,
    rt::{Error, Heap},
    search::{failing, failing_step},
    store::{FIRST_LOG2, Store},
    symmetry::{Renamer, Symmetry},
    threads,
    vm::Vm,
    word::Word,
};

/// Options controlling exact transition-system exploration.
#[derive(Clone, Debug)]
pub struct GraphOptions {
    /// Maximum distinct reachable states to explore before truncating.
    pub max_states: u64,
    /// Optional maximum BFS depth (1-indexed, matching TLC / `spock check`: depth 1 = initial
    /// states, depth 2 = 1 step from initial, etc.).
    pub max_depth: Option<u32>,
    /// Execution backend (defaults to [`Backend::default`]).
    pub backend: Backend,
}

impl Default for GraphOptions {
    fn default() -> Self {
        Self { max_states: 1_000_000, max_depth: None, backend: Backend::default() }
    }
}

/// The explored transition system and property observations of one model.
#[derive(Clone, Debug)]
pub struct ExploredGraph {
    /// Decoded state field values in BFS discovery order (`0..initial_count` are initial states).
    pub states: Vec<Vec<Value>>,
    /// Number of initial states (`0..initial_count`).
    pub initial_count: usize,
    /// BFS depth of each state (1-indexed, matching TLC / `spock check`).
    pub state_depth: Vec<u32>,
    /// Shortest-path parent `(parent_idx, action_id)` for each state (`None` for initial states).
    pub parent: Vec<Option<(u32, Option<ActionId>)>>,
    /// Outgoing transitions for each explored state (sorted, deduplicated, including self-loops).
    pub succs: Vec<Vec<u32>>,
    /// Maximum BFS depth reached (0 if no initial states, 1 if only initial states, etc.).
    pub depth: u32,
    /// Highest BFS depth whose states were ALL completely expanded (all outgoing transitions
    /// discovered and inserted). Useful for sound bounded-depth witness verification when
    /// `truncated` is true.
    pub complete_depth: u32,
    /// Total number of transitions emitted (including duplicates and constrained-out steps).
    pub generated: u64,
    /// Number of fully-expanded reachable states with no successors (excluding valid `terminal`
    /// states).
    pub deadlocks: u64,
    /// Indices of fully-expanded deadlock states.
    pub deadlock_states: Vec<u32>,
    /// Whether exploration stopped early due to `max_states`, `max_depth`, or a post-violation
    /// runtime evaluation error.
    pub truncated: bool,
    /// Human-readable reason for truncation, if any.
    pub truncation_reason: Option<String>,
    /// Set when transition exploration stopped due to a runtime evaluation error (e.g. an
    /// empty `choose`) encountered only *after* a prior model violation (deadlock, invariant,
    /// type, step-property, or assumption failure). Runtime errors during compilation,
    /// assumptions, initial states, or before any violation still return `Err`.
    pub stopped_reason: Option<String>,
    /// Names of `ASSUME` predicates that evaluated to `false`.
    pub assumptions_failed: Vec<String>,
    /// First violating state index per failed invariant name.
    pub invariant_violations: BTreeMap<String, u32>,
    /// First violating state index per failed range/type check name.
    pub type_violations: BTreeMap<String, u32>,
    /// First violating `(from_idx, to_idx)` edge per failed step property name.
    pub step_property_violations: BTreeMap<String, (u32, u32)>,
}

/// Computes the canonical deduplication key for `state` (respecting explicit model `symmetry`
/// and `view`, never `auto_symmetry`).
fn state_key<'s>(
    compiled: &Compiled,
    checks: &mut Vm<'_, 's>,
    heap: &mut Heap<'s>,
    renamer: &mut Renamer,
    state: &[Word],
) -> Result<Vec<Word>, Error> {
    if !compiled.keyed() {
        return Ok(state.to_vec());
    }
    let target = match &compiled.symmetry {
        Some(symmetry) => renamer.key(symmetry, heap, state, compiled.view.is_some()),
        None => state,
    };
    if let Some(view) = &compiled.view {
        let v = checks.eval(heap, &view.entry, target).map_err(|e| e.context(&view.name))?;
        Ok(vec![v])
    } else {
        Ok(target.to_vec())
    }
}

#[allow(clippy::too_many_arguments)]
fn check_state_props<'s>(
    compiled: &Compiled,
    idx: u32,
    words: &[Word],
    overflow: Option<&[Option<Word>]>,
    checks: &mut Vm<'_, 's>,
    heap: &mut Heap<'s>,
    type_violations: &mut BTreeMap<String, u32>,
    invariant_violations: &mut BTreeMap<String, u32>,
) -> Result<(), String> {
    let type_fail = match overflow {
        Some(ov) => compiled.types.overflowing(heap.store, words, ov),
        None => compiled.types.failing(heap.store, words, None),
    };
    if let Some(name) = type_fail {
        type_violations.entry(name.to_owned()).or_insert(idx);
    }
    for inv in &compiled.invariants {
        if invariant_violations.contains_key(&inv.name) {
            continue;
        }
        let held = checks
            .holds(heap, &inv.entry, words, None)
            .map_err(|e| format!("evaluating invariant {}: {}", inv.name, e.message))?;
        if !held {
            invariant_violations.insert(inv.name.clone(), idx);
        }
    }
    Ok(())
}

fn prior_violation_summary(
    compiled: &Compiled,
    assumptions_failed: &[String],
    invariant_violations: &BTreeMap<String, u32>,
    type_violations: &BTreeMap<String, u32>,
    step_property_violations: &BTreeMap<String, (u32, u32)>,
    deadlocks: u64,
) -> Option<String> {
    if let Some(name) = assumptions_failed.first() {
        return Some(format!("assumption `{name}` violated"));
    }
    if let Some(name) = invariant_violations.keys().next() {
        return Some(format!("invariant `{name}` violated"));
    }
    if let Some(name) = type_violations.keys().next() {
        return Some(format!("type/range `{name}` violated"));
    }
    if let Some(name) = step_property_violations.keys().next() {
        return Some(format!("step property `{name}` violated"));
    }
    if compiled.deadlock && deadlocks > 0 {
        return Some("deadlock reached".to_owned());
    }
    None
}

/// Promotes `code` to Cranelift native machine code once exploration crosses the same
/// bytecode-scaled frontier/wall-time thresholds as [`crate::search`] (or generated-transition
/// volume), so small-state heavy-action models do not stay on Tier-0 VM.
fn maybe_promote_native(
    code: &Code,
    store: &Store,
    distinct: usize,
    generated: u64,
    started: Instant,
) {
    if !code.wants_native || code.native.get().is_some() {
        return;
    }
    let insts = code.insts.len();
    let (min_states, min_ms) = if insts <= 1_500 {
        (256usize, 12u128)
    } else if insts <= 3_500 {
        (1_024, 30)
    } else {
        (2_500, 120)
    };
    let min_generated = (min_states as u64).saturating_mul(8);
    if distinct >= min_states
        || generated >= min_generated
        || started.elapsed().as_millis() >= min_ms
    {
        let _ = code.promote_native(store);
    }
}

/// Explores `program`'s exact transition system without COI, POR, or automatic symmetry.
///
/// Unlike [`crate::check`], exploration does not halt on invariant, type, step-property, or
/// deadlock violations so that the full transition system and exact deadlock counts are
/// available for semantic diffing.
pub fn explore_graph(program: &Program, options: &GraphOptions) -> Result<ExploredGraph, String> {
    threads::on_big_stack(|| explore_here(program, options))
        .unwrap_or_else(|_| Err("the engine panicked during graph exploration".to_owned()))
}

fn explore_here(program: &Program, options: &GraphOptions) -> Result<ExploredGraph, String> {
    let started = Instant::now();
    let store = Store::new(FIRST_LOG2, 1);
    let mut heap = Heap::new(store.writer(0));

    let mut compiled = compile_with_options(
        program,
        &[],
        &[],
        &mut heap,
        options.backend,
        false, // POR disabled (exact)
        false, // arm tracking disabled
        true,  // tiered VM -> Cranelift JIT when hot
    )
    .map_err(|e| e.message)?;

    let mut checks = Vm::new(&compiled.code, compiled.vars);
    let mut walk = Vm::new(&compiled.code, compiled.vars);

    // Evaluate every assumption independently.
    let mut assumptions_failed = Vec::new();
    for assumption in &compiled.assumptions {
        match checks.holds(&mut heap, &assumption.entry, &[], None) {
            Ok(true) => {}
            Ok(false) => assumptions_failed.push(assumption.name.clone()),
            Err(err) => {
                return Err(format!("evaluating assumption {}: {}", assumption.name, err.message));
            }
        }
    }

    compiled.symmetry =
        Symmetry::new(program, &compiled.code.layout, &mut heap, &compiled.consts, false)
            .map_err(|e| e.message)?;

    let mut renamer = Renamer::default();
    let mut seen: FxHashMap<Vec<Word>, u32> = FxHashMap::default();
    let mut state_words: Vec<Vec<Word>> = Vec::new();
    let mut state_depth: Vec<u32> = Vec::new();
    let mut parent: Vec<Option<(u32, Option<ActionId>)>> = Vec::new();
    let mut succs: Vec<Vec<u32>> = Vec::new();
    let mut invariant_violations: BTreeMap<String, u32> = BTreeMap::new();
    let mut type_violations: BTreeMap<String, u32> = BTreeMap::new();
    let mut step_property_violations: BTreeMap<String, (u32, u32)> = BTreeMap::new();
    let mut generated: u64 = 0;
    let mut truncated = false;
    let mut truncation_reason: Option<String> = None;
    let mut stopped_reason: Option<String> = None;

    // 1. Initial states (depth 1).
    if compiled.code.init_heavy
        && compiled.code.wants_native
        && compiled.code.native.get().is_none()
    {
        let _ = compiled.code.promote_native(&store);
    }
    let mut init_err: Option<String> = None;
    let init_res = walk.run(&mut heap, &compiled.init, &[], &mut |heap, state, emit| {
        generated += 1;
        if generated.is_multiple_of(256) {
            maybe_promote_native(&compiled.code, heap.store, state_words.len(), generated, started);
        }
        if let Some(0) = options.max_depth {
            truncated = true;
            truncation_reason = Some("max_depth (0)".to_owned());
            return Ok(false);
        }
        let in_model = if let Some(ov) = emit.overflow {
            checks
                .with_overflow(crate::code::Src::Cur, ov, |vm| {
                    failing(vm, heap, &compiled.constraints, state, None, Fields::ALL)
                })?
                .is_none()
        } else {
            failing(&mut checks, heap, &compiled.constraints, state, None, Fields::ALL)?.is_none()
        };
        if !in_model {
            return Ok(true);
        }
        let key = state_key(&compiled, &mut checks, heap, &mut renamer, state)?;
        if let std::collections::hash_map::Entry::Vacant(slot) = seen.entry(key) {
            if state_words.len() as u64 >= options.max_states {
                truncated = true;
                truncation_reason = Some(format!("max_states ({})", options.max_states));
                return Ok(false);
            }
            let idx = state_words.len() as u32;
            slot.insert(idx);
            state_words.push(state.to_vec());
            state_depth.push(1);
            parent.push(None);
            succs.push(Vec::new());
            if let Err(e) = check_state_props(
                &compiled,
                idx,
                state,
                emit.overflow,
                &mut checks,
                heap,
                &mut type_violations,
                &mut invariant_violations,
            ) {
                init_err = Some(e);
                return Ok(false);
            }
        }
        Ok(true)
    });
    if let Some(e) = init_err {
        return Err(e);
    }
    init_res.map_err(|e| format!("computing initial states: {}", e.message))?;

    let initial_count = state_words.len();
    let mut depth: u32 = u32::from(initial_count > 0);
    let mut complete_depth: u32 = 0;
    let mut deadlocks: u64 = 0;
    let mut deadlock_states: Vec<u32> = Vec::new();

    // 2. Level-by-level exact BFS.
    let mut level_start: usize = 0;
    let mut level_end: usize = initial_count;

    while !truncated && level_start < level_end {
        let cur_depth = state_depth[level_start];
        let depth_cap = options.max_depth.filter(|&cap| cur_depth >= cap);

        maybe_promote_native(&compiled.code, &store, state_words.len(), generated, started);

        let mut level_truncated = false;

        for u_usize in level_start..level_end {
            if u_usize > level_start {
                maybe_promote_native(&compiled.code, &store, state_words.len(), generated, started);
            }
            let u = u_usize as u32;
            let cur = state_words[u_usize].clone();
            let mut raw_succs: u64 = 0;
            let mut out: Vec<u32> = Vec::new();
            let mut step_err: Option<String> = None;

            let step_res = walk.run(&mut heap, &compiled.next, &cur, &mut |heap, succ, emit| {
                raw_succs += 1;
                generated += 1;

                let in_model = if let Some(ov) = emit.overflow {
                    checks
                        .with_overflow(crate::code::Src::Cur, ov, |vm| {
                            failing(vm, heap, &compiled.constraints, succ, None, Fields::ALL)
                        })?
                        .is_none()
                        && checks
                            .with_overflow(crate::code::Src::Next, ov, |vm| {
                                failing(
                                    vm,
                                    heap,
                                    &compiled.step_constraints,
                                    &cur,
                                    Some(succ),
                                    Fields::ALL,
                                )
                            })?
                            .is_none()
                } else {
                    failing(&mut checks, heap, &compiled.constraints, succ, None, Fields::ALL)?
                        .is_none()
                        && failing(
                            &mut checks,
                            heap,
                            &compiled.step_constraints,
                            &cur,
                            Some(succ),
                            Fields::ALL,
                        )?
                        .is_none()
                };
                if !in_model {
                    return Ok(true);
                }

                let key = state_key(&compiled, &mut checks, heap, &mut renamer, succ)?;
                let target_idx = if let Some(&existing) = seen.get(&key) {
                    existing
                } else {
                    if let Some(cap) = depth_cap {
                        truncated = true;
                        level_truncated = true;
                        truncation_reason = Some(format!("max_depth ({cap})"));
                        return Ok(true);
                    }
                    if state_words.len() as u64 >= options.max_states {
                        truncated = true;
                        level_truncated = true;
                        truncation_reason = Some(format!("max_states ({})", options.max_states));
                        return Ok(false);
                    }
                    let idx = state_words.len() as u32;
                    let action =
                        compiled.code.sites.get(emit.site as usize).map(|s| ActionId(s.action));
                    seen.insert(key, idx);
                    state_words.push(succ.to_vec());
                    state_depth.push(cur_depth + 1);
                    parent.push(Some((u, action)));
                    succs.push(Vec::new());
                    if let Err(e) = check_state_props(
                        &compiled,
                        idx,
                        succ,
                        emit.overflow,
                        &mut checks,
                        heap,
                        &mut type_violations,
                        &mut invariant_violations,
                    ) {
                        step_err = Some(e);
                        return Ok(false);
                    }
                    idx
                };

                out.push(target_idx);

                // Check step properties on non-stuttering transitions.
                if let Some(props) = &compiled.step_properties
                    && succ != cur.as_slice()
                {
                    match failing_step(&mut checks, heap, props, &cur, succ) {
                        Ok(Some(name)) => {
                            step_property_violations.entry(name).or_insert((u, target_idx));
                        }
                        Ok(None) => {}
                        Err(err) => {
                            step_err = Some(format!("evaluating step property: {}", err.message));
                            return Ok(false);
                        }
                    }
                }

                Ok(true)
            });

            let runtime_err: Option<String> = match (step_err, step_res) {
                (Some(e), _) => Some(e),
                (None, Err(e)) => Some(format!("exploring transitions: {}", e.message)),
                (None, Ok(_)) => None,
            };

            if let Some(err_msg) = runtime_err {
                if let Some(prior) = prior_violation_summary(
                    &compiled,
                    &assumptions_failed,
                    &invariant_violations,
                    &type_violations,
                    &step_property_violations,
                    deadlocks,
                ) {
                    let reason = format!(
                        "stopped during post-violation exploration (after {prior}): {err_msg}"
                    );
                    truncated = true;
                    level_truncated = true;
                    truncation_reason = Some(reason.clone());
                    stopped_reason = Some(reason);
                    break;
                }
                return Err(err_msg);
            }

            out.sort_unstable();
            out.dedup();
            succs[u_usize] = out;

            if level_truncated && depth_cap.is_none() {
                // Stopped mid-state due to max_states; do not classify this state as deadlock.
                break;
            }

            // Deadlock check: 0 raw successors from `next`, unless valid `terminal` holds.
            if raw_succs == 0 {
                let is_terminal = match &compiled.terminal {
                    Some(term) => match checks.holds(&mut heap, &term.entry, &cur, None) {
                        Ok(b) => b,
                        Err(e) => {
                            let err_msg =
                                format!("evaluating terminal {}: {}", term.name, e.message);
                            if let Some(prior) = prior_violation_summary(
                                &compiled,
                                &assumptions_failed,
                                &invariant_violations,
                                &type_violations,
                                &step_property_violations,
                                deadlocks,
                            ) {
                                let reason = format!(
                                    "stopped during post-violation exploration (after {prior}): {err_msg}"
                                );
                                truncated = true;
                                level_truncated = true;
                                truncation_reason = Some(reason.clone());
                                stopped_reason = Some(reason);
                                break;
                            }
                            return Err(err_msg);
                        }
                    },
                    None => false,
                };
                if !is_terminal {
                    deadlocks += 1;
                    deadlock_states.push(u);
                }
            }
        }

        if !level_truncated {
            complete_depth = cur_depth;
        }
        let next_end = state_words.len();
        if next_end > level_end {
            depth = cur_depth + 1;
        }
        level_start = level_end;
        level_end = next_end;
    }

    // Decode all explored states into `spock_ir::Value` vectors.
    let states: Vec<Vec<Value>> = state_words
        .iter()
        .map(|words| decode_fields(program, &compiled.code.layout, &store, words))
        .collect();

    Ok(ExploredGraph {
        states,
        initial_count,
        state_depth,
        parent,
        succs,
        depth,
        complete_depth,
        generated,
        deadlocks,
        deadlock_states,
        truncated,
        truncation_reason,
        stopped_reason,
        assumptions_failed,
        invariant_violations,
        type_violations,
        step_property_violations,
    })
}
