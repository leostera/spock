//! Observable bisimulation, completed simulation (refinement), and Hennessy-Milner Logic
//! (HML) distinguishing formula synthesis with independent model-checking verification.

use std::collections::BTreeSet;

use rustc_hash::{FxHashMap, FxHashSet};
use spock_engine::ExploredGraph;

const MAX_BISIM_STATES: usize = 200_000;
const MAX_SIM_PAIRS: usize = 500_000;

/// Result of an observable bisimulation check on common state labels.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BisimResult {
    /// Proven bisimilar (blocks independently verified).
    Bisimilar,
    /// Proven non-bisimilar, with an optional independently verified distinguishing HML formula.
    NotBisimilar { distinguishing: Option<HmlWitness> },
    /// Exceeded bisimulation computation budget.
    Unknown(String),
}

/// An independently verified Hennessy-Milner Logic distinguishing formula.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HmlWitness {
    /// Side (`"a"` or `"b"`) that has an initial state satisfying `formula`, while the other
    /// side has NO initial state satisfying `formula`.
    pub side: &'static str,
    pub formula: String,
}

/// A Hennessy-Milner Logic formula over observable state labels (or unlabeled transitions).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum HmlFormula {
    True,
    False,
    /// Observable state predicate (index into `label_predicates`).
    Label(u32),
    /// State has no outgoing transitions (`[] false`).
    Deadlock,
    Not(Box<HmlFormula>),
    And(Vec<HmlFormula>),
    /// `<> phi`: there exists a successor satisfying `phi`.
    Diamond(Box<HmlFormula>),
}

/// Observable state labels and lazy predicate renderer passed to [`check_bisimulation`].
pub struct BisimLabels<'a> {
    pub a_labels: &'a [u32],
    pub b_labels: &'a [u32],
    pub render_label: &'a (dyn Fn(u32) -> String + 'a),
}

impl HmlFormula {
    pub fn show(&self, label_predicates: &[String]) -> String {
        self.show_with(&|id| {
            label_predicates.get(id as usize).cloned().unwrap_or_else(|| format!("label#{id}"))
        })
    }

    pub fn show_with(&self, render_label: &dyn Fn(u32) -> String) -> String {
        match self {
            HmlFormula::True => "true".to_owned(),
            HmlFormula::False => "false".to_owned(),
            HmlFormula::Label(id) => render_label(*id),
            HmlFormula::Deadlock => "[] false".to_owned(),
            HmlFormula::Not(inner) => match inner.as_ref() {
                HmlFormula::Deadlock => "<> true".to_owned(),
                HmlFormula::Not(double) => double.show_with(render_label),
                other => format!("!({})", other.show_with(render_label)),
            },
            HmlFormula::And(items) => {
                if items.is_empty() {
                    return "true".to_owned();
                }
                if items.len() == 1 {
                    return items[0].show_with(render_label);
                }
                items
                    .iter()
                    .map(|f| format!("({})", f.show_with(render_label)))
                    .collect::<Vec<_>>()
                    .join(" && ")
            }
            HmlFormula::Diamond(inner) => match inner.as_ref() {
                HmlFormula::True => "<> true".to_owned(),
                HmlFormula::Deadlock => "<> ([] false)".to_owned(),
                other => format!("<> ({})", other.show_with(render_label)),
            },
        }
    }
}

/// Independently evaluates an HML formula on every state of `g`.
pub fn eval_hml(g: &ExploredGraph, labels: Option<&[u32]>, formula: &HmlFormula) -> Vec<bool> {
    let n = g.state_count();
    match formula {
        HmlFormula::True => vec![true; n],
        HmlFormula::False => vec![false; n],
        HmlFormula::Label(target) => match labels {
            Some(lbls) => lbls.iter().map(|&l| l == *target).collect(),
            None => vec![false; n],
        },
        HmlFormula::Deadlock => (0..n).map(|u| g.successors(u).is_empty()).collect(),
        HmlFormula::Not(inner) => eval_hml(g, labels, inner).into_iter().map(|b| !b).collect(),
        HmlFormula::And(items) => {
            let mut res = vec![true; n];
            for item in items {
                let sub = eval_hml(g, labels, item);
                for (r, s) in res.iter_mut().zip(sub) {
                    *r &= s;
                }
            }
            res
        }
        HmlFormula::Diamond(inner) => {
            let sub = eval_hml(g, labels, inner);
            (0..n).map(|u| g.successors(u).iter().any(|&v| sub[v as usize])).collect()
        }
    }
}

/// Independently verifies that `formula` distinguishes `a` and `b` at their initial states:
/// returns `Some("a")` if some initial state of `a` satisfies `formula` and NO initial state
/// of `b` does; `Some("b")` for the symmetric case; `None` if it does not distinguish them.
pub fn verify_hml_distinguisher(
    a: &ExploredGraph,
    b: &ExploredGraph,
    a_labels: Option<&[u32]>,
    b_labels: Option<&[u32]>,
    formula: &HmlFormula,
) -> Option<&'static str> {
    let sat_a = eval_hml(a, a_labels, formula);
    let sat_b = eval_hml(b, b_labels, formula);
    let a_init_sat = (0..a.initial_count).any(|i| sat_a[i]);
    let b_init_sat = (0..b.initial_count).any(|i| sat_b[i]);
    match (a_init_sat, b_init_sat) {
        (true, false) => Some("a"),
        (false, true) => Some("b"),
        _ => None,
    }
}

/// Partition refinement (coarsest bisimulation) on the disjoint union `S_A ⊔ S_B`,
/// parameterized by optional observable state labels (`Some(BisimLabels)` when common fields
/// exist, or `None` for unlabeled deadlock-sensitive HML).
pub fn check_bisimulation(
    a: &ExploredGraph,
    b: &ExploredGraph,
    labels: Option<BisimLabels<'_>>,
) -> BisimResult {
    let na = a.state_count();
    let nb = b.state_count();
    let total = na + nb;
    if total == 0 {
        return BisimResult::Bisimilar;
    }
    if total > MAX_BISIM_STATES {
        return BisimResult::Unknown(format!(
            "combined state space ({total} states) exceeds bisimulation limit ({MAX_BISIM_STATES})"
        ));
    }

    // Build combined successor lists over indices 0..na (side A) and na..na+nb (side B).
    let mut succs: Vec<Vec<u32>> = Vec::with_capacity(total);
    for u in 0..na {
        succs.push(a.successors(u).to_vec());
    }
    for u in 0..nb {
        succs.push(b.successors(u).iter().map(|&v| v + na as u32).collect());
    }

    // Initial partition by (observable label, is_deadlock).
    let mut block_of = vec![0u32; total];
    let mut init_map: FxHashMap<(Option<u32>, bool), u32> = FxHashMap::default();
    let mut block_formulas: Vec<HmlFormula> = Vec::new();

    for u in 0..total {
        let lbl = labels.as_ref().map(|l| if u < na { l.a_labels[u] } else { l.b_labels[u - na] });
        let is_dead = succs[u].is_empty();
        let bid = *init_map.entry((lbl, is_dead)).or_insert_with(|| {
            let id = block_formulas.len() as u32;
            let f = match (lbl, is_dead) {
                (Some(l), true) => {
                    HmlFormula::And(vec![HmlFormula::Label(l), HmlFormula::Deadlock])
                }
                (Some(l), false) => HmlFormula::And(vec![
                    HmlFormula::Label(l),
                    HmlFormula::Not(Box::new(HmlFormula::Deadlock)),
                ]),
                (None, true) => HmlFormula::Deadlock,
                (None, false) => HmlFormula::Not(Box::new(HmlFormula::Deadlock)),
            };
            block_formulas.push(f);
            id
        });
        block_of[u] = bid;
    }

    // Track splitting history so we can synthesize a compact HML formula if needed.
    // Each round refines every block by the set of successor block IDs reachable in 1 step.
    let mut round_history: Vec<Vec<u32>> = Vec::new();
    let mut num_blocks = block_formulas.len();

    // Limit rounds to prevent pathological blowup while remaining exact for finite graphs.
    for _round in 0..=total {
        let mut sig_map: FxHashMap<(u32, Vec<u32>), u32> = FxHashMap::default();
        let mut next_block = vec![0u32; total];
        let mut new_num: usize = 0;
        let mut succ_buf: Vec<u32> = Vec::new();

        for u in 0..total {
            succ_buf.clear();
            succ_buf.extend(succs[u].iter().map(|&v| block_of[v as usize]));
            succ_buf.sort_unstable();
            succ_buf.dedup();

            let key = (block_of[u], succ_buf.clone());
            let bid = *sig_map.entry(key).or_insert_with(|| {
                let id = new_num as u32;
                new_num += 1;
                id
            });
            next_block[u] = bid;
        }

        if new_num == num_blocks {
            break;
        }
        round_history.push(block_of);
        block_of = next_block;
        num_blocks = new_num;
    }

    // Check whether initial states of A and B occupy the exact same set of bisimulation blocks.
    let a_init_blocks: BTreeSet<u32> = (0..a.initial_count).map(|i| block_of[i]).collect();
    let b_init_blocks: BTreeSet<u32> = (0..b.initial_count).map(|i| block_of[na + i]).collect();

    if a_init_blocks == b_init_blocks {
        // Independently verify that `block_of` is a valid bisimulation on A and B.
        if verify_bisimulation(a, b, labels.as_ref().map(|l| (l.a_labels, l.b_labels)), &block_of) {
            return BisimResult::Bisimilar;
        }
        return BisimResult::Unknown(
            "internal bisimulation certificate verification failed".to_owned(),
        );
    }

    // Not bisimilar! Synthesize an independently verified HML distinguishing formula.
    let fallback_render = |id: u32| format!("label#{id}");
    let render_label: &dyn Fn(u32) -> String =
        labels.as_ref().map_or(&fallback_render, |l| l.render_label);
    let a_lbls = labels.as_ref().map(|l| l.a_labels);
    let b_lbls = labels.as_ref().map(|l| l.b_labels);

    let distinguishing = synthesize_hml_witness(
        a,
        b,
        a_lbls,
        b_lbls,
        render_label,
        &succs,
        &block_formulas,
        &round_history,
        &block_of,
    );

    BisimResult::NotBisimilar { distinguishing }
}

/// Independently verifies that `block_of` is a valid bisimulation between `a` and `b`.
fn verify_bisimulation(
    a: &ExploredGraph,
    b: &ExploredGraph,
    labels: Option<(&[u32], &[u32])>,
    block_of: &[u32],
) -> bool {
    let na = a.state_count();
    let nb = b.state_count();
    if block_of.len() != na + nb {
        return false;
    }

    // Initial state correspondence.
    let a_init: FxHashSet<u32> = (0..a.initial_count).map(|i| block_of[i]).collect();
    let b_init: FxHashSet<u32> = (0..b.initial_count).map(|i| block_of[na + i]).collect();
    if a_init != b_init {
        return false;
    }

    // Every state in the same block must have identical label, deadlock status, and exact same
    // set of successor block IDs.
    let mut block_sig: FxHashMap<u32, (Option<u32>, bool, Vec<u32>)> = FxHashMap::default();
    for u in 0..(na + nb) {
        let lbl = labels.map(|(al, bl)| if u < na { al[u] } else { bl[u - na] });
        let (is_dead, mut succ_blocks): (bool, Vec<u32>) = if u < na {
            let s = a.successors(u);
            (s.is_empty(), s.iter().map(|&v| block_of[v as usize]).collect())
        } else {
            let s = b.successors(u - na);
            (s.is_empty(), s.iter().map(|&v| block_of[na + v as usize]).collect())
        };
        succ_blocks.sort_unstable();
        succ_blocks.dedup();
        let sig = (lbl, is_dead, succ_blocks);
        let bid = block_of[u];
        if let Some(existing) = block_sig.get(&bid) {
            if *existing != sig {
                return false;
            }
        } else {
            block_sig.insert(bid, sig);
        }
    }
    true
}

/// Synthesizes a distinguishing HML formula from the partition refinement history and
/// independently verifies it on both `a` and `b`.
#[allow(clippy::too_many_arguments)]
fn synthesize_hml_witness(
    a: &ExploredGraph,
    b: &ExploredGraph,
    a_lbls: Option<&[u32]>,
    b_lbls: Option<&[u32]>,
    render_label: &dyn Fn(u32) -> String,
    succs: &[Vec<u32>],
    init_block_formulas: &[HmlFormula],
    round_history: &[Vec<u32>],
    final_blocks: &[u32],
) -> Option<HmlWitness> {
    let na = a.state_count();

    // Find a distinguishing initial state: either an initial state of A whose final block
    // contains no initial state of B, or symmetrically for B.
    let a_init_blocks: FxHashSet<u32> = (0..a.initial_count).map(|i| final_blocks[i]).collect();
    let b_init_blocks: FxHashSet<u32> =
        (0..b.initial_count).map(|i| final_blocks[na + i]).collect();

    let (target_u, opponent_inits): (usize, Vec<usize>) = if let Some(i) =
        (0..a.initial_count).find(|&i| !b_init_blocks.contains(&final_blocks[i]))
    {
        (i, (0..b.initial_count).map(|j| na + j).collect())
    } else {
        let j = (0..b.initial_count).find(|&j| !a_init_blocks.contains(&final_blocks[na + j]))?;
        (na + j, (0..a.initial_count).collect())
    };

    // Build a conjunction of pairwise distinguishers `dist(target_u, opp)` for each opponent
    // initial state `opp` (deduplicating by opponent's final block).
    let mut seen_opp_blocks = FxHashSet::default();
    let mut conjuncts: Vec<HmlFormula> = Vec::new();
    for opp in opponent_inits {
        let ob = final_blocks[opp];
        if !seen_opp_blocks.insert(ob) {
            continue;
        }
        let phi = distinguish_pair(
            target_u,
            opp,
            succs,
            init_block_formulas,
            round_history,
            final_blocks,
            0,
        )?;
        conjuncts.push(phi);
    }

    let formula = if conjuncts.is_empty() {
        HmlFormula::True
    } else if conjuncts.len() == 1 {
        conjuncts.remove(0)
    } else {
        HmlFormula::And(conjuncts)
    };

    // Independent model-checking verification on both graphs!
    let verified_side = verify_hml_distinguisher(a, b, a_lbls, b_lbls, &formula)?;
    Some(HmlWitness { side: verified_side, formula: formula.show_with(render_label) })
}

/// Recursive Cleaveland-style distinguisher for two states `u` and `v` in different blocks:
/// returns a formula `phi` satisfied by `u` and NOT satisfied by `v`.
fn distinguish_pair(
    u: usize,
    v: usize,
    succs: &[Vec<u32>],
    init_block_formulas: &[HmlFormula],
    round_history: &[Vec<u32>],
    final_blocks: &[u32],
    depth_guard: usize,
) -> Option<HmlFormula> {
    if depth_guard > 64 {
        return None;
    }

    // Round 0 blocks (initial label + deadlock partition).
    let init_blocks = round_history.first().map(Vec::as_slice).unwrap_or(final_blocks);
    if init_blocks[u] != init_blocks[v] {
        return Some(init_block_formulas[init_blocks[u] as usize].clone());
    }

    // Find the first round where `u` and `v` were placed in different blocks.
    let mut split_round = None;
    for r in 0..round_history.len() {
        let next_b = if r + 1 < round_history.len() {
            round_history[r + 1].as_slice()
        } else {
            final_blocks
        };
        if next_b[u] != next_b[v] {
            split_round = Some(r);
            break;
        }
    }
    let r = split_round?;
    let prev_b = &round_history[r];

    // `u` and `v` had different sets of successor blocks in `prev_b`.
    let u_succ_blocks: FxHashSet<u32> = succs[u].iter().map(|&w| prev_b[w as usize]).collect();
    let v_succ_blocks: FxHashSet<u32> = succs[v].iter().map(|&w| prev_b[w as usize]).collect();

    // Case 1: `u` has a successor `u_prime` whose `prev_b` block is NOT reachable from `v`.
    if let Some(&u_prime) = succs[u].iter().find(|&&w| !v_succ_blocks.contains(&prev_b[w as usize]))
    {
        let mut sub_conjuncts = Vec::new();
        let mut seen_vb = FxHashSet::default();
        for &v_prime in &succs[v] {
            let vb = prev_b[v_prime as usize];
            if !seen_vb.insert(vb) {
                continue;
            }
            let sub = distinguish_pair(
                u_prime as usize,
                v_prime as usize,
                succs,
                init_block_formulas,
                round_history,
                final_blocks,
                depth_guard + 1,
            )?;
            sub_conjuncts.push(sub);
        }
        let inner = if sub_conjuncts.is_empty() {
            HmlFormula::True
        } else if sub_conjuncts.len() == 1 {
            sub_conjuncts.remove(0)
        } else {
            HmlFormula::And(sub_conjuncts)
        };
        return Some(HmlFormula::Diamond(Box::new(inner)));
    }

    // Case 2: `v` has a successor `v_prime` whose `prev_b` block is NOT reachable from `u`.
    // Then `!(distinguish(v, u))` holds at `u` and fails at `v`!
    if let Some(&v_prime) = succs[v].iter().find(|&&w| !u_succ_blocks.contains(&prev_b[w as usize]))
    {
        let mut sub_conjuncts = Vec::new();
        let mut seen_ub = FxHashSet::default();
        for &u_prime in &succs[u] {
            let ub = prev_b[u_prime as usize];
            if !seen_ub.insert(ub) {
                continue;
            }
            let sub = distinguish_pair(
                v_prime as usize,
                u_prime as usize,
                succs,
                init_block_formulas,
                round_history,
                final_blocks,
                depth_guard + 1,
            )?;
            sub_conjuncts.push(sub);
        }
        let inner = if sub_conjuncts.is_empty() {
            HmlFormula::True
        } else if sub_conjuncts.len() == 1 {
            sub_conjuncts.remove(0)
        } else {
            HmlFormula::And(sub_conjuncts)
        };
        return Some(HmlFormula::Not(Box::new(HmlFormula::Diamond(Box::new(inner)))));
    }

    None
}

/// Checks whether `src` is completed-simulated by `dst` (`src` refines `dst`), preserving
/// observable labels (`src_labels` / `dst_labels`) and deadlocks.
///
/// When `allow_stutter` is `true` (used when `src` has extra internal fields not present in
/// `dst`), a transition `s -> s'` in `src` that leaves the observable label unchanged
/// (`src_labels[s'] == src_labels[s]`) may be matched by `dst` stuttering at `t` (`t' = t`).
///
/// Returns `Some(true)` if a verified simulation relation exists, `Some(false)` if proven no
/// such simulation exists, or `None` if the candidate pair table exceeds `MAX_SIM_PAIRS`.
pub fn check_completed_simulation(
    src: &ExploredGraph,
    dst: &ExploredGraph,
    src_labels: &[u32],
    dst_labels: &[u32],
    allow_stutter: bool,
) -> Option<bool> {
    let ns = src.state_count();
    if src.initial_count == 0 {
        return Some(true);
    }
    if dst.initial_count == 0 {
        return Some(false);
    }

    // Group `dst` states by observable label for fast candidate enumeration.
    let mut dst_by_label: FxHashMap<u32, Vec<u32>> = FxHashMap::default();
    for (t, &lbl) in dst_labels.iter().enumerate() {
        dst_by_label.entry(lbl).or_default().push(t as u32);
    }

    // Count candidate pairs `(s, t)` with matching label and deadlock preservation.
    let mut total_pairs = 0usize;
    let mut candidates: Vec<Vec<u32>> = Vec::with_capacity(ns);
    for (s, &src_lbl) in src_labels.iter().enumerate().take(ns) {
        let s_dead = src.successors(s).is_empty();
        let Some(ts) = dst_by_label.get(&src_lbl) else {
            // No matching state in `dst` for reachable state `s`.
            candidates.push(Vec::new());
            continue;
        };
        let matching: Vec<u32> = ts
            .iter()
            .copied()
            .filter(|&t| !s_dead || dst.successors(t as usize).is_empty())
            .collect();
        total_pairs += matching.len();
        if total_pairs > MAX_SIM_PAIRS {
            return None;
        }
        candidates.push(matching);
    }

    // Greatest fixpoint: retain `(s, t)` iff every transition `s -> s'` has a matching `t -> t'`
    // (or stutter `t` when `allow_stutter` and `src_labels[s'] == src_labels[s]`) with
    // `(s', t')` still in the relation.
    let mut rel: Vec<FxHashSet<u32>> =
        candidates.into_iter().map(|v| v.into_iter().collect()).collect();

    loop {
        let mut changed = false;
        for s in 0..ns {
            if rel[s].is_empty() {
                continue;
            }
            let s_succs = src.successors(s);
            let to_remove: Vec<u32> = rel[s]
                .iter()
                .copied()
                .filter(|&t| {
                    let t_succs = dst.successors(t as usize);
                    !s_succs.iter().all(|&s_next| {
                        let s_next_u = s_next as usize;
                        let matched_step =
                            t_succs.iter().any(|&t_next| rel[s_next_u].contains(&t_next));
                        if matched_step {
                            return true;
                        }
                        allow_stutter
                            && src_labels[s_next_u] == src_labels[s]
                            && rel[s_next_u].contains(&t)
                    })
                })
                .collect();
            if !to_remove.is_empty() {
                changed = true;
                for t in to_remove {
                    rel[s].remove(&t);
                }
            }
        }
        if !changed {
            break;
        }
    }

    // Initial state coverage: every initial state of `src` must be simulated by some initial
    // state of `dst`.
    let dst_init_max = dst.initial_count as u32;
    let init_ok = (0..src.initial_count).all(|s0| rel[s0].iter().any(|&t0| t0 < dst_init_max));
    if !init_ok {
        return Some(false);
    }

    // Independently verify the fixpoint simulation relation!
    // Never assert non-simulation (`Some(false)`) if internal verification fails.
    if verify_simulation(src, dst, src_labels, dst_labels, allow_stutter, &rel) {
        Some(true)
    } else {
        None
    }
}

fn verify_simulation(
    src: &ExploredGraph,
    dst: &ExploredGraph,
    src_labels: &[u32],
    dst_labels: &[u32],
    allow_stutter: bool,
    rel: &[FxHashSet<u32>],
) -> bool {
    let dst_init_max = dst.initial_count as u32;
    if !(0..src.initial_count).all(|s0| rel[s0].iter().any(|&t0| t0 < dst_init_max)) {
        return false;
    }
    for (s, ts) in rel.iter().enumerate() {
        let s_succs = src.successors(s);
        let s_dead = s_succs.is_empty();
        for &t in ts {
            let t_u = t as usize;
            let t_succs = dst.successors(t_u);
            if src_labels[s] != dst_labels[t_u] {
                return false;
            }
            if s_dead && !t_succs.is_empty() {
                return false;
            }
            for &s_next in s_succs {
                let s_next_u = s_next as usize;
                let step_ok = t_succs.iter().any(|&t_next| rel[s_next_u].contains(&t_next));
                let stutter_ok = allow_stutter
                    && src_labels[s_next_u] == src_labels[s]
                    && rel[s_next_u].contains(&t);
                if !step_ok && !stutter_ok {
                    return false;
                }
            }
        }
    }
    true
}
