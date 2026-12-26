//! Phase 1 (on-the-fly `BeliefSet` tracking with `StutterReach` closure + antichain subsumption)
//! and Phase 2 (NBA projection + Miyano–Hayashi weak & KV/Schewe rank-based Büchi complementation)
//! checkers for `Temporal::ExistsVar` (`\EE x: T . F`, RFD0027).

use std::collections::VecDeque;

use rustc_hash::FxHashMap;
use spock_ir::LocalId;

use crate::{
    live::{self, Automaton, Literal, Planner, Pred, STUTTER},
    rt::Error,
    word::Word,
};

use super::{
    BeliefSet, DomainProduct, EvalCtx, ExtEnding, ExtFailure, MAX_BELIEF_DOMAIN, StateView,
    TemporalBinder,
    automata::{self, FairSystem, Nba},
    lower::{ExistsLtl, ExistsSafety},
};

impl DomainProduct {
    /// Project the mixed-radix tuple before comparing an atom's endpoints.
    /// The enclosing state (including any outer forall_var) is already equal.
    fn same_in_scope(&self, mut x: usize, mut y: usize, scope: &[LocalId]) -> bool {
        if x == y || scope.len() == self.binders.len() {
            return x == y;
        }
        for (pre, _, elems) in self.binders.iter().rev() {
            let n = elems.len();
            if scope.contains(pre) && x % n != y % n {
                return false;
            }
            x /= n;
            y /= n;
        }
        true
    }
}

/// Phase 1: exact belief-set tracking for safety `exists_var x: T { Init && always(Inv) && always(Step) }`.
///
/// Directly implements `safety_existsVar_iff_belief_nonempty` and `beliefStep_stutter_idempotent`
/// from `TypedTLA/TemporalOps.lean`:
/// - `B_0 = close(s_0, { x | Init(s_0, x) && Inv(s_0, x) })`
/// - `B'  = close(s',  { x' | Inv(s', x') && exists x in B . Step(s, x, s', x') })`
/// - Exact antichain subsumption (`B_prev ⊆ B'` prunes `(s', B')` without losing shortest trace).
pub(crate) fn check_safety(
    view: &StateView<'_>,
    binders: &[TemporalBinder],
    spec: &ExistsSafety,
    args: &mut [Word],
    ctx: &mut EvalCtx<'_, '_, '_>,
) -> Result<Option<ExtFailure>, Error> {
    let dom = {
        let any = (ctx.words)(0);
        let mut env = ctx.env(any);
        DomainProduct::build(binders, args, &mut env, MAX_BELIEF_DOMAIN)?
    };
    let k = dom.len;
    // A finite failure is relevant exactly when the visible prefix can be
    // continued fairly. This also applies to an empty hidden domain.
    if k == 0 {
        if let Some(&u0) = view.initial.iter().find(|&&u| ctx.fair.admits_suffix(view, u)) {
            return Ok(Some(ExtFailure {
                states: vec![view.visible_state(u0)],
                ending: ExtEnding::Prefix,
            }));
        }
        return Ok(None);
    }

    let n = view.states();
    let limit = ctx.product_limit();
    let mut cache = SafetyCache::new(n, k, &dom, spec);

    // Antichain of minimal visited belief sets per state `u`.
    let mut seen: Vec<Vec<BeliefSet>> = vec![Vec::new(); n];
    let mut parents: Vec<(u32, Option<usize>)> = Vec::new();
    let mut queue: VecDeque<(usize, u32, BeliefSet)> = VecDeque::new();
    let mut total_states = 0u64;

    // Initial states: `B_0 = close(u0, { x | Init(u0, x) && Inv(u0, x) })`.
    for &u0 in view.initial {
        if !ctx.fair.admits_suffix(view, u0) {
            continue;
        }
        let b0_raw = cache.init_set(u0, view, args, ctx)?;
        let b0 = cache.close(u0, b0_raw, view, args, ctx)?;
        if b0.is_empty() {
            return Ok(Some(ExtFailure {
                states: vec![view.visible_state(u0)],
                ending: ExtEnding::Prefix,
            }));
        }
        if !seen[u0 as usize].iter().any(|prev| prev.is_subset_of(&b0)) {
            seen[u0 as usize].retain(|prev| !b0.is_subset_of(prev));
            seen[u0 as usize].push(b0.clone());
            let idx = parents.len();
            parents.push((u0, None));
            queue.push_back((idx, u0, b0));
            total_states += 1;
        }
    }

    // BFS over `(u, B)`: by `beliefStep_stutter_idempotent`, once `B` is closed under
    // `StutterReach` at `u`, visible stutters `u -> u` leave `B` unchanged (no stutter edges needed).
    while let Some((p_idx, u, b)) = queue.pop_front() {
        for v in view.successors(u) {
            if !ctx.fair.admits_suffix(view, v) {
                continue;
            }
            let b_next_raw = cache.step_raw(u, v, &b, view, args, ctx)?;
            let b_next = cache.close(v, b_next_raw, view, args, ctx)?;
            if b_next.is_empty() {
                let states = trace_from_parents(v, Some(p_idx), &parents, view);
                return Ok(Some(ExtFailure { states, ending: ExtEnding::Prefix }));
            }
            if seen[v as usize].iter().any(|prev| prev.is_subset_of(&b_next)) {
                continue;
            }
            if total_states >= limit {
                return Err(Error::new(format!(
                    "`exists_var` belief-set product exceeded {limit} states"
                )));
            }
            seen[v as usize].retain(|prev| !b_next.is_subset_of(prev));
            seen[v as usize].push(b_next.clone());
            let idx = parents.len();
            parents.push((v, Some(p_idx)));
            queue.push_back((idx, v, b_next));
            total_states += 1;
        }
    }

    Ok(None)
}

struct SafetyCache<'a> {
    k: usize,
    dom: &'a DomainProduct,
    spec: &'a ExistsSafety,
    state_ok: Vec<Option<BeliefSet>>,
    hidden_adj: FxHashMap<(u32, usize), BeliefSet>,
}

impl<'a> SafetyCache<'a> {
    fn new(n: usize, k: usize, dom: &'a DomainProduct, spec: &'a ExistsSafety) -> Self {
        Self { k, dom, spec, state_ok: vec![None; n], hidden_adj: FxHashMap::default() }
    }

    fn state_ok(
        &mut self,
        u: u32,
        view: &StateView<'_>,
        args: &mut [Word],
        ctx: &mut EvalCtx<'_, '_, '_>,
    ) -> Result<BeliefSet, Error> {
        if let Some(cached) = &self.state_ok[u as usize] {
            return Ok(cached.clone());
        }
        let mut set = BeliefSet::empty(self.k);
        if self.spec.state.inv.is_none() {
            for x in 0..self.k {
                set.insert(x);
            }
        } else {
            for x in 0..self.k {
                self.dom.write_pre(x, args);
                if ctx.eval_spec_inv(view, &self.spec.state, u, args)? {
                    set.insert(x);
                }
            }
        }
        self.state_ok[u as usize] = Some(set.clone());
        Ok(set)
    }

    fn init_set(
        &mut self,
        u0: u32,
        view: &StateView<'_>,
        args: &mut [Word],
        ctx: &mut EvalCtx<'_, '_, '_>,
    ) -> Result<BeliefSet, Error> {
        let ok = self.state_ok(u0, view, args, ctx)?;
        let Some(init_fn) = self.spec.state.init else {
            return Ok(ok);
        };
        let mut set = BeliefSet::empty(self.k);
        let vis_s = view.visible_state(u0);
        for x in ok.iter_ones() {
            view.fill_pre(u0, args);
            self.dom.write_pre(x, args);
            if ctx.eval_state_bool(init_fn, vis_s, args)? {
                set.insert(x);
            }
        }
        Ok(set)
    }

    fn eval_step_only(
        &self,
        from: (u32, usize),
        to: (u32, usize),
        view: &StateView<'_>,
        args: &mut [Word],
        ctx: &mut EvalCtx<'_, '_, '_>,
    ) -> Result<bool, Error> {
        let (u, x) = from;
        let (v, x_next) = to;
        view.fill_pre(u, args);
        view.fill_post(v, args);
        self.dom.write_pre(x, args);
        self.dom.write_post(x_next, args);
        for (f, scope) in &self.spec.steps {
            if u == v && self.dom.same_in_scope(x, x_next, scope) {
                continue;
            }
            if !ctx.eval_step_bool(*f, view.visible_state(u), view.visible_state(v), args)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn hidden_adj_of(
        &mut self,
        u: u32,
        x: usize,
        ok_u: &BeliefSet,
        view: &StateView<'_>,
        args: &mut [Word],
        ctx: &mut EvalCtx<'_, '_, '_>,
    ) -> Result<BeliefSet, Error> {
        if let Some(cached) = self.hidden_adj.get(&(u, x)) {
            return Ok(cached.clone());
        }
        let mut adj = BeliefSet::empty(self.k);
        for x_next in ok_u.iter_ones() {
            if x_next != x && self.eval_step_only((u, x), (u, x_next), view, args, ctx)? {
                adj.insert(x_next);
            }
        }
        self.hidden_adj.insert((u, x), adj.clone());
        Ok(adj)
    }

    /// Reflexive-transitive closure under hidden-only steps `(u, x) -> (u, x')` (`StutterReach`).
    fn close(
        &mut self,
        u: u32,
        mut b: BeliefSet,
        view: &StateView<'_>,
        args: &mut [Word],
        ctx: &mut EvalCtx<'_, '_, '_>,
    ) -> Result<BeliefSet, Error> {
        if b.is_empty() {
            return Ok(b);
        }
        let ok_u = self.state_ok(u, view, args, ctx)?;
        if self.spec.steps.is_empty() {
            return Ok(ok_u);
        }
        let mut frontier = b.clone();
        while !frontier.is_empty() {
            let mut next = BeliefSet::empty(self.k);
            for x in frontier.iter_ones() {
                let adj = self.hidden_adj_of(u, x, &ok_u, view, args, ctx)?;
                for x_next in adj.iter_ones() {
                    if !b.contains(x_next) {
                        next.insert(x_next);
                    }
                }
            }
            b.union_with(&next);
            frontier = next;
        }
        Ok(b)
    }

    /// Raw one-step image `{ x' in ok_v | exists x in b . Step(u, x, v, x') }` for `u != v`.
    fn step_raw(
        &mut self,
        u: u32,
        v: u32,
        b: &BeliefSet,
        view: &StateView<'_>,
        args: &mut [Word],
        ctx: &mut EvalCtx<'_, '_, '_>,
    ) -> Result<BeliefSet, Error> {
        let ok_v = self.state_ok(v, view, args, ctx)?;
        if self.spec.steps.is_empty() {
            return Ok(ok_v);
        }
        let mut out = BeliefSet::empty(self.k);
        for x_next in ok_v.iter_ones() {
            for x in b.iter_ones() {
                if self.eval_step_only((u, x), (v, x_next), view, args, ctx)? {
                    out.insert(x_next);
                    break;
                }
            }
        }
        Ok(out)
    }
}

fn trace_from_parents(
    last: u32,
    mut parent: Option<usize>,
    parents: &[(u32, Option<usize>)],
    view: &StateView<'_>,
) -> Vec<u32> {
    let mut rev = vec![view.visible_state(last)];
    while let Some(idx) = parent {
        let (u, prev) = parents[idx];
        rev.push(view.visible_state(u));
        parent = prev;
    }
    rev.reverse();
    rev
}

// ============================================================================================
// Phase 2: General LTL inside `exists_var` (NBA projection + weak/rank Büchi complementation)
// ============================================================================================

/// Phase 2: exact model checking for `exists_var x: T { F }` with arbitrary LTL `F`
/// (including `eventually`, `leads_to`, `always(eventually(..))`, and abstract fairness).
pub(crate) fn check_ltl(
    view: &StateView<'_>,
    name: &str,
    binders: &[TemporalBinder],
    body: &ExistsLtl,
    args: &mut Vec<Word>,
    ctx: &mut EvalCtx<'_, '_, '_>,
) -> Result<Option<ExtFailure>, Error> {
    let dom = {
        let any = (ctx.words)(0);
        let mut env = ctx.env(any);
        DomainProduct::build(binders, args, &mut env, MAX_BELIEF_DOMAIN)?
    };
    if dom.len == 0 {
        return check_any_fair_behavior(view, ctx);
    }

    let mut planner = Planner::for_formula(name.to_owned());
    let ltl_body = {
        let any = (ctx.words)(0);
        let mut env = ctx.env(any);
        live::negate(&body.formula, args, false, &mut env, &mut planner)?
    };
    let gba = Automaton::new(&ltl_body);
    let nba = Nba::from_gba(&gba);
    if nba.initial.is_empty() || nba.labels.is_empty() {
        return check_any_fair_behavior(view, ctx);
    }

    let limit = ctx.product_limit();
    let is_nba_weak = nba.is_weak();
    let mut proj = ProjAutomaton::new(view, &dom, &nba, &planner, body, ctx)?;
    let live = proj.prune_live_graph()?;
    if !live.any_initial_live {
        return check_any_fair_behavior(view, proj.ctx);
    }

    let lasso = if is_nba_weak || live.is_weak_live {
        let mut sys = MiyanoHayashiSys::new(proj, limit);
        automata::find_fair_lasso(&mut sys)?
    } else {
        let r_max = proj.compute_r_max()?;
        let mut sys = RankComplementSys::new(proj, r_max, limit);
        automata::find_fair_lasso(&mut sys)?
    };

    Ok(lasso.map(|(states, back_to)| ExtFailure { states, ending: ExtEnding::Lasso { back_to } }))
}

/// When `L(B_proj)` is empty (e.g. empty hidden domain or unsatisfiable body), any fair
/// behavior of `M` is a counterexample.
fn check_any_fair_behavior(
    view: &StateView<'_>,
    ctx: &EvalCtx<'_, '_, '_>,
) -> Result<Option<ExtFailure>, Error> {
    struct TrivialFairSys<'a, 'c, 's> {
        view: &'a StateView<'a>,
        ctx: &'a EvalCtx<'a, 'c, 's>,
        nodes: Vec<u32>,
        node_of: FxHashMap<u32, u32>,
        succs: Vec<Vec<(u32, u32)>>,
        expanded: Vec<bool>,
    }

    impl TrivialFairSys<'_, '_, '_> {
        fn intern(&mut self, u: u32) -> u32 {
            if let Some(&id) = self.node_of.get(&u) {
                return id;
            }
            let id = self.nodes.len() as u32;
            self.nodes.push(u);
            self.node_of.insert(u, id);
            self.succs.push(Vec::new());
            self.expanded.push(false);
            id
        }
    }

    impl FairSystem for TrivialFairSys<'_, '_, '_> {
        fn roots(&mut self) -> Result<Vec<u32>, Error> {
            Ok(self.view.initial.iter().map(|&u| self.intern(u)).collect())
        }

        fn expand(&mut self, n: u32) -> Result<&[(u32, u32)], Error> {
            if !self.expanded[n as usize] {
                let u = self.nodes[n as usize];
                let mut edges = Vec::new();
                for (v, _) in self.view.steps(u) {
                    let m = self.intern(v);
                    edges.push((m, v));
                }
                self.succs[n as usize] = edges;
                self.expanded[n as usize] = true;
            }
            Ok(&self.succs[n as usize])
        }

        fn successors(&self, n: u32) -> &[(u32, u32)] {
            &self.succs[n as usize]
        }

        fn num_accepting_sets(&self) -> usize {
            0
        }

        fn is_accepting(&self, _set: usize, _n: u32) -> bool {
            true
        }

        fn num_fair(&self) -> usize {
            self.ctx.fair.len()
        }

        fn fair_is_strong(&self, idx: usize) -> bool {
            self.ctx.fair.is_strong(idx)
        }

        fn fair_enabled(&self, idx: usize, n: u32) -> bool {
            self.ctx.fair.enabled(idx, self.view.visible_state(self.nodes[n as usize]))
        }

        fn fair_taken(&self, idx: usize, from: u32, edge_tag: u32) -> bool {
            let vis_s = self.view.visible_state(self.nodes[from as usize]);
            let vis_t = self.view.visible_state(edge_tag);
            self.ctx.fair.taken(idx, self.view.base_graph, vis_s, vis_t)
        }

        fn visible_state(&self, n: u32) -> u32 {
            self.view.visible_state(self.nodes[n as usize])
        }
    }

    let mut sys = TrivialFairSys {
        view,
        ctx,
        nodes: Vec::new(),
        node_of: FxHashMap::default(),
        succs: Vec::new(),
        expanded: Vec::new(),
    };
    let lasso = automata::find_fair_lasso(&mut sys)?;
    Ok(lasso.map(|(states, back_to)| ExtFailure { states, ending: ExtEnding::Lasso { back_to } }))
}

/// Result of model-restricted live-state analysis on `M x B_proj`.
struct LiveAnalysis {
    /// Whether at least one initial `(u0, p)` can reach an accepting cycle in `M x B_proj`.
    any_initial_live: bool,
    /// Whether every cyclic live SCC of `M x B_proj` is wholly accepting or wholly rejecting
    /// (allowing exact Miyano–Hayashi breakpoint complementation).
    is_weak_live: bool,
}

/// A projected SCC is live if it contains an accepting edge or can reach
/// a live successor SCC. Any SCC with mixed internal edges is itself live
/// and requires general complementation. Edges leaving it do not affect weakness.
fn live_projection(adj: &[Vec<u32>], accepting: &[Vec<bool>]) -> (Vec<bool>, bool) {
    let mut live = vec![false; adj.len()];
    let mut inside = vec![false; adj.len()];
    let mut weak = true;
    // Sink components come first, so a single pass suffices.
    for scc in automata::tarjan_static(adj.len(), adj) {
        for &x in &scc {
            inside[x as usize] = true;
        }
        let mut has_acc = false;
        let mut has_non_acc = false;
        let mut reaches_live = false;
        for &x in &scc {
            for (&y, &acc) in adj[x as usize].iter().zip(&accepting[x as usize]) {
                if inside[y as usize] {
                    has_acc |= acc;
                    has_non_acc |= !acc;
                } else {
                    reaches_live |= live[y as usize];
                }
            }
        }
        weak &= !(has_acc && has_non_acc);
        for x in scc {
            inside[x as usize] = false;
            live[x as usize] = has_acc || reaches_live;
        }
    }
    (live, weak)
}

/// Lazily evaluates the stuttering-closed projected transition-based Büchi automaton `B_proj`
/// over control states `p = q * K + x` (`0..Q_B * K`).
struct ProjAutomaton<'p, 'v, 'a, 'c, 's> {
    view: &'p StateView<'v>,
    dom: &'p DomainProduct,
    nba: &'p Nba,
    state_preds: &'p [(Pred, String)],
    step_preds: &'p [(Pred, String)],
    step_scopes: Vec<Option<&'p [LocalId]>>,
    ctx: &'p mut EvalCtx<'a, 'c, 's>,
    k: usize,
    n: usize,
    state_val_cache: FxHashMap<(u32, usize), bool>,
    step_val_cache: FxHashMap<(u32, u32, usize, u32, usize), bool>,
    valid_cache: FxHashMap<u32, Vec<bool>>,
    hidden_cache: FxHashMap<(u32, usize), (BeliefSet, BeliefSet)>,
    post_cache: FxHashMap<(u32, u32, usize), (BeliefSet, BeliefSet)>,
    /// Optional per-model-state mask of live `(u, p)` pairs in `M x B_proj`.
    live_mask: Option<Vec<BeliefSet>>,
    /// Optional per-model-state mask of `(u, p)` whose outgoing live edges are all accepting.
    all_out_acc: Option<Vec<BeliefSet>>,
}

impl<'p, 'v, 'a, 'c, 's> ProjAutomaton<'p, 'v, 'a, 'c, 's> {
    fn new(
        view: &'p StateView<'v>,
        dom: &'p DomainProduct,
        nba: &'p Nba,
        planner: &'p Planner,
        body: &'p ExistsLtl,
        ctx: &'p mut EvalCtx<'a, 'c, 's>,
    ) -> Result<Self, Error> {
        // Without step predicates, two valid tuples at the same (u, q)
        // have identical outgoing transitions and acceptance. The next
        // letter may choose its own tuple, even on a visible stutter.
        let k = if planner.steps.is_empty() { 1 } else { dom.len };
        let n = nba
            .labels
            .len()
            .checked_mul(k)
            .ok_or_else(|| Error::new("`exists_var` projected NBA state count overflowed"))?;
        if n > MAX_BELIEF_DOMAIN {
            return Err(Error::new(format!(
                "`exists_var` projected NBA has {n} control states (exceeding {MAX_BELIEF_DOMAIN})"
            )));
        }
        Ok(Self {
            view,
            dom,
            nba,
            state_preds: &planner.states,
            step_preds: &planner.steps,
            step_scopes: planner
                .steps
                .iter()
                .map(|(p, _)| body.scopes.get(&p.f).map(Vec::as_slice))
                .collect(),
            ctx,
            k,
            n,
            state_val_cache: FxHashMap::default(),
            step_val_cache: FxHashMap::default(),
            valid_cache: FxHashMap::default(),
            hidden_cache: FxHashMap::default(),
            post_cache: FxHashMap::default(),
            live_mask: None,
            all_out_acc: None,
        })
    }

    #[inline]
    fn is_all_out_acc(&self, u: u32, p: usize) -> bool {
        self.nba.accepting[p / self.k]
            || self.all_out_acc.as_ref().is_some_and(|m| m[u as usize].contains(p))
    }

    fn eval_state_pred(&mut self, pred_id: u32, u: u32, x: usize) -> Result<bool, Error> {
        if let Some(&v) = self.state_val_cache.get(&(pred_id, x)) {
            return Ok(v);
        }
        let pred = &self.state_preds[pred_id as usize].0;
        let mut args = pred.args.clone();
        self.view.fill_pre(u, &mut args);
        self.dom.write_pre(x, &mut args);
        let v = self.ctx.eval_state_bool(pred.f, self.view.visible_state(u), &args)?;
        self.state_val_cache.insert((pred_id, x), v);
        Ok(v)
    }

    fn eval_step_pred(
        &mut self,
        pred_id: u32,
        u: u32,
        x: usize,
        v: u32,
        x2: usize,
    ) -> Result<bool, Error> {
        if let Some(&res) = self.step_val_cache.get(&(pred_id, u, x, v, x2)) {
            return Ok(res);
        }
        let pred = &self.step_preds[pred_id as usize].0;
        let mut args = pred.args.clone();
        self.view.fill_pre(u, &mut args);
        self.view.fill_post(v, &mut args);
        self.dom.write_pre(x, &mut args);
        self.dom.write_post(x2, &mut args);
        let res = self.ctx.eval_step_bool(
            pred.f,
            self.view.visible_state(u),
            self.view.visible_state(v),
            &args,
        )?;
        self.step_val_cache.insert((pred_id, u, x, v, x2), res);
        Ok(res)
    }

    fn state_lits_hold(&mut self, lits: &[Literal], u: u32, x: usize) -> Result<bool, Error> {
        for l in lits {
            if !l.atom.step && self.eval_state_pred(l.atom.pred, u, x)? != l.positive {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn step_lits_hold(
        &mut self,
        lits: &[Literal],
        u: u32,
        x: usize,
        v: u32,
        x2: usize,
        same_u: bool,
    ) -> Result<bool, Error> {
        let full_stutter = same_u && x == x2;
        for l in lits {
            if !l.atom.step {
                continue;
            }
            let stutter = full_stutter
                || (same_u
                    && self.step_scopes[l.atom.pred as usize]
                        .is_some_and(|scope| self.dom.same_in_scope(x, x2, scope)));
            let holds = if stutter {
                l.stutter.expect("step literal under temporal operator")
            } else {
                self.eval_step_pred(l.atom.pred, u, x, v, x2)? == l.positive
            };
            if !holds {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn valid_at(&mut self, u: u32) -> Result<Vec<bool>, Error> {
        if let Some(cached) = self.valid_cache.get(&u) {
            return Ok(cached.clone());
        }
        let mut valid = vec![false; self.n];
        for q in 0..self.nba.labels.len() {
            // All literals in the label must share one witness. Evaluate
            // all tuples in order so errors in partial predicates still surface.
            for x in 0..self.dom.len {
                if self.state_lits_hold(&self.nba.labels[q], u, x)? {
                    let offset = if self.k == 1 { 0 } else { x };
                    valid[q * self.k + offset] = true;
                }
            }
        }
        // Only the projected label mask is needed after leaving u.
        self.state_val_cache.clear();
        self.valid_cache.insert(u, valid.clone());
        Ok(valid)
    }

    fn initial_subset_raw(&mut self, u0: u32) -> Result<BeliefSet, Error> {
        let valid = self.valid_at(u0)?;
        let mut set = BeliefSet::empty(self.n);
        for &q in &self.nba.initial {
            for x in 0..self.k {
                let p = q as usize * self.k + x;
                if valid[p] {
                    set.insert(p);
                }
            }
        }
        Ok(set)
    }

    fn initial_subset(&mut self, u0: u32) -> Result<BeliefSet, Error> {
        let mut set = self.initial_subset_raw(u0)?;
        if let Some(mask) = &self.live_mask {
            set.intersect_with(&mask[u0 as usize]);
        }
        Ok(set)
    }

    /// Computes `(reach_plain, reach_acc)` from `p` via `0+` hidden-only steps at fixed `u`.
    fn hidden_closure(&mut self, u: u32, p: usize) -> Result<(BeliefSet, BeliefSet), Error> {
        if let Some(cached) = self.hidden_cache.get(&(u, p)) {
            return Ok(cached.clone());
        }
        let valid_u = self.valid_at(u)?;
        let mut reach_plain = BeliefSet::empty(self.n);
        let mut reach_acc = BeliefSet::empty(self.n);
        let mut queue = VecDeque::new();

        let start_acc = self.nba.accepting[p / self.k];
        reach_plain.insert(p);
        if start_acc {
            reach_acc.insert(p);
        }
        queue.push_back((p, start_acc));

        while let Some((cur, seen_acc)) = queue.pop_front() {
            let q = cur / self.k;
            let x = cur % self.k;
            let next_qs = self.nba.next[q].clone();
            for q2 in next_qs {
                for x2 in 0..self.k {
                    let p2 = q2 as usize * self.k + x2;
                    if !valid_u[p2] {
                        continue;
                    }
                    let next_acc = seen_acc || self.nba.accepting[q2 as usize];
                    let already =
                        if next_acc { reach_acc.contains(p2) } else { reach_plain.contains(p2) };
                    if already {
                        continue;
                    }
                    if !self.step_lits_hold(&self.nba.labels[q], u, x, u, x2, true)? {
                        continue;
                    }
                    reach_plain.insert(p2);
                    if next_acc {
                        reach_acc.insert(p2);
                    }
                    queue.push_back((p2, next_acc));
                }
            }
        }

        self.hidden_cache.insert((u, p), (reach_plain.clone(), reach_acc.clone()));
        Ok((reach_plain, reach_acc))
    }

    /// Computes `(succ_all, succ_acc)` from `p` across step `u -> v` (`same_u` iff `u == v` stutter),
    /// without applying `live_mask`.
    fn post_step_raw(
        &mut self,
        u: u32,
        v: u32,
        same_u: bool,
        p: usize,
    ) -> Result<(BeliefSet, BeliefSet), Error> {
        if let Some(cached) = self.post_cache.get(&(u, v, p)) {
            return Ok(cached.clone());
        }
        let (reach_plain, reach_acc) = self.hidden_closure(u, p)?;
        let valid_v = self.valid_at(v)?;
        let mut succ_all = BeliefSet::empty(self.n);
        let mut succ_acc = BeliefSet::empty(self.n);

        for pm in reach_plain.iter_ones() {
            let qm = pm / self.k;
            let xm = pm % self.k;
            let m_acc = reach_acc.contains(pm);
            let next_qs = self.nba.next[qm].clone();
            for q2 in next_qs {
                for x2 in 0..self.k {
                    let p2 = q2 as usize * self.k + x2;
                    if !valid_v[p2] {
                        continue;
                    }
                    let edge_acc = m_acc || self.nba.accepting[q2 as usize];
                    if succ_acc.contains(p2) || (!edge_acc && succ_all.contains(p2)) {
                        continue;
                    }
                    if !self.step_lits_hold(&self.nba.labels[qm], u, xm, v, x2, same_u)? {
                        continue;
                    }
                    succ_all.insert(p2);
                    if edge_acc {
                        succ_acc.insert(p2);
                    }
                }
            }
        }

        self.post_cache.insert((u, v, p), (succ_all.clone(), succ_acc.clone()));
        Ok((succ_all, succ_acc))
    }

    /// Computes `(succ_all, succ_acc)` from `p` across step `u -> v`, pruned to `live_mask[v]`.
    fn post_step(
        &mut self,
        u: u32,
        v: u32,
        same_u: bool,
        p: usize,
    ) -> Result<(BeliefSet, BeliefSet), Error> {
        let (mut succ_all, mut succ_acc) = self.post_step_raw(u, v, same_u, p)?;
        if let Some(mask) = &self.live_mask {
            succ_all.intersect_with(&mask[v as usize]);
            succ_acc.intersect_with(&mask[v as usize]);
        }
        Ok((succ_all, succ_acc))
    }

    /// Prunes `B_proj` to vertices `(u, p)` in `M x B_proj` that can reach an accepting cycle,
    /// identifies vertices whose live outgoing edges are all accepting, and detects whether the
    /// live product graph is weak (exact for Miyano–Hayashi).
    fn prune_live_graph(&mut self) -> Result<LiveAnalysis, Error> {
        const MAX_LIVE_PRODUCT: usize = 250_000;
        let model_states = self.view.states();
        if model_states.checked_mul(self.n).is_none_or(|sz| sz > MAX_LIVE_PRODUCT) {
            return Ok(LiveAnalysis { any_initial_live: true, is_weak_live: false });
        }

        let mut id_of: FxHashMap<(u32, u16), u32> = FxHashMap::default();
        let mut nodes: Vec<(u32, u16)> = Vec::new();
        let mut queue: VecDeque<u32> = VecDeque::new();
        let mut init_ids: Vec<u32> = Vec::new();

        let initial: Vec<u32> = self.view.initial.to_vec();
        for u0 in initial {
            let s0 = self.initial_subset_raw(u0)?;
            for p in s0.iter_ones() {
                let key = (u0, p as u16);
                let id = *id_of.entry(key).or_insert_with(|| {
                    let next_id = nodes.len() as u32;
                    nodes.push(key);
                    queue.push_back(next_id);
                    next_id
                });
                init_ids.push(id);
            }
        }
        if nodes.is_empty() {
            return Ok(LiveAnalysis { any_initial_live: false, is_weak_live: true });
        }

        let mut adj: Vec<Vec<u32>> = Vec::new();
        let mut acc_edges: Vec<Vec<bool>> = Vec::new();
        while let Some(vid) = queue.pop_front() {
            let (u, p_u16) = nodes[vid as usize];
            let p = p_u16 as usize;
            let steps = self.view.steps(u);
            let mut out = Vec::new();
            let mut out_acc = Vec::new();
            for (v, e) in steps {
                let (all, acc) = self.post_step_raw(u, v, e == STUTTER, p)?;
                for p2 in all.iter_ones() {
                    let key = (v, p2 as u16);
                    let tid = *id_of.entry(key).or_insert_with(|| {
                        let next_id = nodes.len() as u32;
                        nodes.push(key);
                        queue.push_back(next_id);
                        next_id
                    });
                    out.push(tid);
                    out_acc.push(acc.contains(p2));
                }
            }
            if adj.len() <= vid as usize {
                adj.resize(vid as usize + 1, Vec::new());
                acc_edges.resize(vid as usize + 1, Vec::new());
            }
            adj[vid as usize] = out;
            acc_edges[vid as usize] = out_acc;
        }

        let v_count = nodes.len();
        adj.resize(v_count, Vec::new());
        acc_edges.resize(v_count, Vec::new());

        let (live, is_weak_live) = live_projection(&adj, &acc_edges);
        let any_initial_live = init_ids.iter().any(|&id| live[id as usize]);
        if !any_initial_live {
            return Ok(LiveAnalysis { any_initial_live: false, is_weak_live: true });
        }

        let mut live_mask = vec![BeliefSet::empty(self.n); model_states];
        let mut all_out_acc = vec![BeliefSet::empty(self.n); model_states];
        for (vid, &(u, p_u16)) in nodes.iter().enumerate() {
            if !live[vid] {
                continue;
            }
            let p = p_u16 as usize;
            live_mask[u as usize].insert(p);
            let every_live_out_acc = adj[vid]
                .iter()
                .zip(&acc_edges[vid])
                .filter(|&(&y, _)| live[y as usize])
                .all(|(_, &is_acc)| is_acc);
            if every_live_out_acc {
                all_out_acc[u as usize].insert(p);
            }
        }

        self.live_mask = Some(live_mask);
        self.all_out_acc = Some(all_out_acc);
        Ok(LiveAnalysis { any_initial_live: true, is_weak_live })
    }

    /// Computes a tight sound-and-complete upper bound `r_max = 2 * m_cyc` for rank-based
    /// complementation by exploring the deterministic subset automaton over `M` and taking the
    /// maximum number of active non-accepting states across all cyclic subset SCCs.
    fn compute_r_max(&mut self) -> Result<u8, Error> {
        const SUBSET_LIMIT: usize = 50_000;
        let mut id_of: FxHashMap<(u32, BeliefSet), u32> = FxHashMap::default();
        let mut nodes: Vec<(u32, BeliefSet)> = Vec::new();
        let mut queue: VecDeque<u32> = VecDeque::new();

        let initial: Vec<u32> = self.view.initial.to_vec();
        for u0 in initial {
            let s0 = self.initial_subset(u0)?;
            let key = (u0, s0);
            if let std::collections::hash_map::Entry::Vacant(slot) = id_of.entry(key) {
                let id = nodes.len() as u32;
                nodes.push(slot.key().clone());
                slot.insert(id);
                queue.push_back(id);
            }
        }

        let mut adj: Vec<Vec<u32>> = Vec::new();
        let mut exceeded = false;
        while let Some(id) = queue.pop_front() {
            let (u, s_set) = nodes[id as usize].clone();
            let steps = self.view.steps(u);
            let mut succs = Vec::with_capacity(self.view.step_count(u));
            for (v, e) in steps {
                let same_u = e == STUTTER;
                let mut s_next = BeliefSet::empty(self.n);
                for p in s_set.iter_ones() {
                    let (all, _) = self.post_step(u, v, same_u, p)?;
                    s_next.union_with(&all);
                }
                let key = (v, s_next);
                let tid = if let Some(&existing) = id_of.get(&key) {
                    existing
                } else {
                    if nodes.len() >= SUBSET_LIMIT {
                        exceeded = true;
                        break;
                    }
                    let next_id = nodes.len() as u32;
                    nodes.push(key.clone());
                    id_of.insert(key, next_id);
                    queue.push_back(next_id);
                    next_id
                };
                succs.push(tid);
            }
            if exceeded {
                break;
            }
            if adj.len() <= id as usize {
                adj.resize(id as usize + 1, Vec::new());
            }
            adj[id as usize] = succs;
        }

        let m = if !exceeded {
            adj.resize(nodes.len(), Vec::new());
            let sccs = automata::tarjan_static(nodes.len(), &adj);
            let mut max_non_acc = 0usize;
            for scc in &sccs {
                let has_cycle = match scc.as_slice() {
                    [id] => adj[*id as usize].contains(id),
                    _ => true,
                };
                if !has_cycle {
                    continue;
                }
                for &id in scc {
                    let (u, ref s_set) = nodes[id as usize];
                    let non_acc = s_set.iter_ones().filter(|&p| !self.is_all_out_acc(u, p)).count();
                    if non_acc > max_non_acc {
                        max_non_acc = non_acc;
                    }
                }
            }
            max_non_acc
        } else {
            (0..self.n).filter(|&p| !self.nba.accepting[p / self.k]).count()
        };

        if m * 2 > 254 {
            return Err(Error::new(format!(
                "`exists_var` general Büchi complementation requires rank bound {} (max 254)",
                m * 2
            )));
        }
        Ok((2 * m) as u8)
    }
}

/// Miyano–Hayashi breakpoint complementation for weak `B_proj`.
///
/// State `(u, S, O)` tracks all active runs `S` and runs `O` that have stayed on accepting
/// transitions since the last breakpoint. Accepting iff `O == ∅` infinitely often.
struct MiyanoHayashiSys<'p, 'v, 'a, 'c, 's> {
    proj: ProjAutomaton<'p, 'v, 'a, 'c, 's>,
    limit: u64,
    nodes: Vec<(u32, BeliefSet, BeliefSet)>,
    node_of: FxHashMap<(u32, BeliefSet, BeliefSet), u32>,
    succs: Vec<Vec<(u32, u32)>>,
    expanded: Vec<bool>,
}

impl<'p, 'v, 'a, 'c, 's> MiyanoHayashiSys<'p, 'v, 'a, 'c, 's> {
    fn new(proj: ProjAutomaton<'p, 'v, 'a, 'c, 's>, limit: u64) -> Self {
        Self {
            proj,
            limit,
            nodes: Vec::new(),
            node_of: FxHashMap::default(),
            succs: Vec::new(),
            expanded: Vec::new(),
        }
    }

    fn intern(&mut self, u: u32, s_set: BeliefSet, o_set: BeliefSet) -> Result<u32, Error> {
        let key = (u, s_set, o_set);
        if let Some(&id) = self.node_of.get(&key) {
            return Ok(id);
        }
        if self.nodes.len() as u64 >= self.limit {
            return Err(Error::new(format!(
                "`exists_var` complementation exceeded {} product states",
                self.limit
            )));
        }
        let id = self.nodes.len() as u32;
        self.nodes.push(key.clone());
        self.node_of.insert(key, id);
        self.succs.push(Vec::new());
        self.expanded.push(false);
        Ok(id)
    }
}

impl FairSystem for MiyanoHayashiSys<'_, '_, '_, '_, '_> {
    fn roots(&mut self) -> Result<Vec<u32>, Error> {
        let initial: Vec<u32> = self.proj.view.initial.to_vec();
        let n = self.proj.n;
        let mut roots = Vec::with_capacity(initial.len());
        for u0 in initial {
            let s0 = self.proj.initial_subset(u0)?;
            let o0 = BeliefSet::empty(n);
            roots.push(self.intern(u0, s0, o0)?);
        }
        Ok(roots)
    }

    fn expand(&mut self, node: u32) -> Result<&[(u32, u32)], Error> {
        if !self.expanded[node as usize] {
            let (u, s_set, o_set) = self.nodes[node as usize].clone();
            let n = self.proj.n;
            let steps = self.proj.view.steps(u);
            let mut edges = Vec::with_capacity(self.proj.view.step_count(u));
            for (v, e) in steps {
                let same_u = e == STUTTER;
                let mut s_next = BeliefSet::empty(n);
                let mut o_next = BeliefSet::empty(n);
                if o_set.is_empty() {
                    for p in s_set.iter_ones() {
                        let (all, acc) = self.proj.post_step(u, v, same_u, p)?;
                        s_next.union_with(&all);
                        o_next.union_with(&acc);
                    }
                } else {
                    for p in s_set.iter_ones() {
                        let (all, acc) = self.proj.post_step(u, v, same_u, p)?;
                        s_next.union_with(&all);
                        if o_set.contains(p) {
                            o_next.union_with(&acc);
                        }
                    }
                }
                let m = self.intern(v, s_next, o_next)?;
                edges.push((m, v));
            }
            self.succs[node as usize] = edges;
            self.expanded[node as usize] = true;
        }
        Ok(&self.succs[node as usize])
    }

    fn successors(&self, n: u32) -> &[(u32, u32)] {
        &self.succs[n as usize]
    }

    fn num_accepting_sets(&self) -> usize {
        1
    }

    fn is_accepting(&self, _set: usize, n: u32) -> bool {
        self.nodes[n as usize].2.is_empty()
    }

    fn num_fair(&self) -> usize {
        self.proj.ctx.fair.len()
    }

    fn fair_is_strong(&self, idx: usize) -> bool {
        self.proj.ctx.fair.is_strong(idx)
    }

    fn fair_enabled(&self, idx: usize, n: u32) -> bool {
        let vis_s = self.proj.view.visible_state(self.nodes[n as usize].0);
        self.proj.ctx.fair.enabled(idx, vis_s)
    }

    fn fair_taken(&self, idx: usize, from: u32, edge_tag: u32) -> bool {
        let vis_s = self.proj.view.visible_state(self.nodes[from as usize].0);
        let vis_t = self.proj.view.visible_state(edge_tag);
        self.proj.ctx.fair.taken(idx, self.proj.view.base_graph, vis_s, vis_t)
    }

    fn visible_state(&self, n: u32) -> u32 {
        self.proj.view.visible_state(self.nodes[n as usize].0)
    }
}

/// Rank-based (Kupferman–Vardi / Schewe) general Büchi complementation for non-weak `B_proj`.
///
/// State `(u, ranks, o_set)`:
/// - `ranks`: sorted `(p, r)` assigning each active control state `p` an odd/even rank in `0..=r_max`;
/// - `o_set`: sorted `p` of even-ranked states that must drop out of their even rank before the
///   next breakpoint.
///
/// Accepting states (`all_out_acc`) always take even ranks (`ub` clamped to even, zero branching).
/// Non-accepting states branch on `{ub, ub - 1}` only when continuing an even-ranked path in
/// `o_set`, which is sound and complete for general transition-based Büchi automata.
#[derive(Clone, PartialEq, Eq, Hash)]
struct RankKey {
    u: u32,
    ranks: Vec<(u16, u8)>,
    o_set: Vec<u16>,
}

struct RankComplementSys<'p, 'v, 'a, 'c, 's> {
    proj: ProjAutomaton<'p, 'v, 'a, 'c, 's>,
    r_max: u8,
    limit: u64,
    nodes: Vec<RankKey>,
    node_of: FxHashMap<RankKey, u32>,
    succs: Vec<Vec<(u32, u32)>>,
    expanded: Vec<bool>,
}

impl<'p, 'v, 'a, 'c, 's> RankComplementSys<'p, 'v, 'a, 'c, 's> {
    fn new(proj: ProjAutomaton<'p, 'v, 'a, 'c, 's>, r_max: u8, limit: u64) -> Self {
        Self {
            proj,
            r_max,
            limit,
            nodes: Vec::new(),
            node_of: FxHashMap::default(),
            succs: Vec::new(),
            expanded: Vec::new(),
        }
    }

    fn intern(&mut self, key: RankKey) -> Result<u32, Error> {
        if let Some(&id) = self.node_of.get(&key) {
            return Ok(id);
        }
        if self.nodes.len() as u64 >= self.limit {
            return Err(Error::new(format!(
                "`exists_var` rank-based Büchi complementation exceeded {} product states",
                self.limit
            )));
        }
        let id = self.nodes.len() as u32;
        self.nodes.push(key.clone());
        self.node_of.insert(key, id);
        self.succs.push(Vec::new());
        self.expanded.push(false);
        Ok(id)
    }
}

impl FairSystem for RankComplementSys<'_, '_, '_, '_, '_> {
    fn roots(&mut self) -> Result<Vec<u32>, Error> {
        let initial: Vec<u32> = self.proj.view.initial.to_vec();
        let r_max = self.r_max;
        let mut roots = Vec::with_capacity(initial.len());
        for u0 in initial {
            let s0 = self.proj.initial_subset(u0)?;
            let ranks: Vec<(u16, u8)> = s0.iter_ones().map(|p| (p as u16, r_max)).collect();
            let key = RankKey { u: u0, ranks, o_set: Vec::new() };
            roots.push(self.intern(key)?);
        }
        Ok(roots)
    }

    fn expand(&mut self, node: u32) -> Result<&[(u32, u32)], Error> {
        if !self.expanded[node as usize] {
            let cur = self.nodes[node as usize].clone();
            let n = self.proj.n;
            let steps = self.proj.view.steps(cur.u);
            let mut edges = Vec::new();

            for (v, e) in steps {
                if cur.ranks.is_empty() {
                    let key = RankKey { u: v, ranks: Vec::new(), o_set: Vec::new() };
                    let m = self.intern(key)?;
                    edges.push((m, v));
                    continue;
                }
                let same_u = e == STUTTER;
                let mut ub = vec![u8::MAX; n];
                // For each target `p2`, record which even ranks from `cur.o_set` can reach `p2`.
                let mut o_preds: Vec<Vec<u8>> = vec![Vec::new(); n];

                for &(p_u16, r) in &cur.ranks {
                    let p = p_u16 as usize;
                    let in_o = cur.o_set.binary_search(&p_u16).is_ok();
                    let (all, acc) = self.proj.post_step(cur.u, v, same_u, p)?;
                    for p2 in all.iter_ones() {
                        let is_acc = acc.contains(p2);
                        let bound = if is_acc && (r % 2 == 1) { r - 1 } else { r };
                        if bound < ub[p2] {
                            ub[p2] = bound;
                        }
                        if in_o && !o_preds[p2].contains(&r) {
                            o_preds[p2].push(r);
                        }
                    }
                }

                let o_was_empty = cur.o_set.is_empty();
                let active: Vec<(u16, u8, bool)> = ub
                    .iter()
                    .enumerate()
                    .filter_map(|(p2, &raw_b)| {
                        if raw_b == u8::MAX {
                            return None;
                        }
                        let acc_only = self.proj.is_all_out_acc(v, p2);
                        let b = if acc_only && raw_b % 2 == 1 { raw_b - 1 } else { raw_b };
                        let can_drop = !o_was_empty
                            && !acc_only
                            && b > 0
                            && b % 2 == 0
                            && o_preds[p2].contains(&b);
                        Some((p2 as u16, b, can_drop))
                    })
                    .collect();

                let mut chosen = Vec::with_capacity(active.len());
                enumerate_rankings(&active, 0, &mut chosen, &mut |ranks_next| {
                    let o_next: Vec<u16> = if o_was_empty {
                        ranks_next
                            .iter()
                            .filter(|&&(_, r2)| r2 % 2 == 0)
                            .map(|&(p2, _)| p2)
                            .collect()
                    } else {
                        ranks_next
                            .iter()
                            .filter(|&&(p2, r2)| r2 % 2 == 0 && o_preds[p2 as usize].contains(&r2))
                            .map(|&(p2, _)| p2)
                            .collect()
                    };
                    let key = RankKey { u: v, ranks: ranks_next.to_vec(), o_set: o_next };
                    let m = self.intern(key)?;
                    edges.push((m, v));
                    Ok(())
                })?;
            }

            edges.sort_unstable();
            edges.dedup();
            self.succs[node as usize] = edges;
            self.expanded[node as usize] = true;
        }
        Ok(&self.succs[node as usize])
    }

    fn successors(&self, n: u32) -> &[(u32, u32)] {
        &self.succs[n as usize]
    }

    fn num_accepting_sets(&self) -> usize {
        1
    }

    fn is_accepting(&self, _set: usize, n: u32) -> bool {
        self.nodes[n as usize].o_set.is_empty()
    }

    fn num_fair(&self) -> usize {
        self.proj.ctx.fair.len()
    }

    fn fair_is_strong(&self, idx: usize) -> bool {
        self.proj.ctx.fair.is_strong(idx)
    }

    fn fair_enabled(&self, idx: usize, n: u32) -> bool {
        let vis_s = self.proj.view.visible_state(self.nodes[n as usize].u);
        self.proj.ctx.fair.enabled(idx, vis_s)
    }

    fn fair_taken(&self, idx: usize, from: u32, edge_tag: u32) -> bool {
        let vis_s = self.proj.view.visible_state(self.nodes[from as usize].u);
        let vis_t = self.proj.view.visible_state(edge_tag);
        self.proj.ctx.fair.taken(idx, self.proj.view.base_graph, vis_s, vis_t)
    }

    fn visible_state(&self, n: u32) -> u32 {
        self.proj.view.visible_state(self.nodes[n as usize].u)
    }
}

/// Generates all valid successor rankings where each `p2` chooses `ub`, or `ub - 1` when
/// `can_drop` holds (non-accepting state continuing an even-ranked path in `o_set`).
fn enumerate_rankings(
    active: &[(u16, u8, bool)],
    idx: usize,
    chosen: &mut Vec<(u16, u8)>,
    emit: &mut impl FnMut(&[(u16, u8)]) -> Result<(), Error>,
) -> Result<(), Error> {
    if idx == active.len() {
        return emit(chosen);
    }
    let (p2, ub, can_drop) = active[idx];
    // Try odd drop first so accepting odd-rank cycles are discovered quickly.
    if can_drop {
        chosen.push((p2, ub - 1));
        enumerate_rankings(active, idx + 1, chosen, emit)?;
        chosen.pop();
    }
    chosen.push((p2, ub));
    enumerate_rankings(active, idx + 1, chosen, emit)?;
    chosen.pop();
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::live_projection;

    #[test]
    fn projected_acceptance_only_counts_internal_edges() {
        // 0 reaches a mixed cycle. The accepting edge 3 -> 4 leaves
        // its SCC and does not make 3 live. 6 reaches the loop at 5.
        let adj = vec![vec![1], vec![2], vec![1], vec![4], vec![4], vec![5], vec![6, 5]];
        let mut acc = vec![
            vec![false],
            vec![false],
            vec![true],
            vec![true],
            vec![false],
            vec![true],
            vec![false, true],
        ];
        let live = vec![true, true, true, false, false, true, true];
        assert_eq!(live_projection(&adj, &acc), (live.clone(), false));
        acc[1][0] = true;
        assert_eq!(live_projection(&adj, &acc), (live, true));
    }
}
