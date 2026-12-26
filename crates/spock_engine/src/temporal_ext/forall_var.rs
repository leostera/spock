//! Exact `S x T` product-graph checker for `Temporal::ForallVar` (`\AA x: T . F`, RFD0027).
//!
//! Directly implements `forallVar_iff_product` from `TypedTLA/TemporalOps.lean`:
//! - Product states: `(s, x) ∈ S x T`
//! - Product initial states: `{ (s0, x) | s0 ∈ initial, x ∈ T }`
//! - Product transitions: `(s, x) -> (s, x')` (`x' != x`, hidden change during visible stutter)
//!   and `(s, x) -> (t, x')` (`(s, t) ∈ E`, `x' ∈ T`), plus implicit full stutter `(s, x) -> (s, x)`.
//! - Model fairness lifts with `taken = false` whenever the visible state `s` stutters.

use std::collections::VecDeque;

use rustc_hash::FxHashMap;

use crate::{
    live::{self, Automaton, FairInstance, Graph, Literal, Planner, Pred, STUTTER},
    properties::Formula,
    rt::Error,
    word::Word,
};

use super::{
    DomainProduct, EvalCtx, ExtEnding, ExtFailure, ForallBody, MAX_BELIEF_DOMAIN, SafetySpecFns,
    StateView, TemporalBinder,
    automata::{self, FairSystem},
    exists_var, guarantees,
};

pub(crate) fn check(
    base_graph: &Graph,
    base_initial: &[u32],
    name: &str,
    binders: &[TemporalBinder],
    body: &ForallBody,
    args: &mut Vec<Word>,
    ctx: &mut EvalCtx<'_, '_, '_>,
) -> Result<Option<ExtFailure>, Error> {
    let dom = {
        let any = (ctx.words)(0);
        let mut env = ctx.env(any);
        DomainProduct::build(binders, args, &mut env, MAX_BELIEF_DOMAIN)?
    };
    let k = dom.len;
    if k == 0 {
        // Universal quantification over an empty domain holds vacuously.
        return Ok(None);
    }

    let n_vis = base_graph.states();
    let n_prod = n_vis
        .checked_mul(k)
        .ok_or_else(|| Error::new("`forall_var` product graph size overflowed"))?;
    let limit = ctx.product_limit().min(u64::from(u32::MAX));
    if n_prod as u64 > limit {
        return Err(Error::new(format!(
            "`forall_var` product graph has {n_prod} states, exceeding limit of {limit}"
        )));
    }

    if let ForallBody::Safety(spec) = body {
        return check_safety(base_graph, base_initial, &dom, spec, args, ctx);
    }

    // Only the roots are materialized. StateView streams successors lazily.
    let initial_count = base_initial
        .len()
        .checked_mul(k)
        .ok_or_else(|| Error::new("`forall_var` initial state count overflowed"))?;
    let mut prod_initial = Vec::with_capacity(initial_count);
    for &s0 in base_initial {
        let base = s0 * k as u32;
        for x in 0..k as u32 {
            prod_initial.push(base + x);
        }
    }

    let view = StateView { initial: &prod_initial, base_graph, prod: Some(&dom) };

    match body {
        ForallBody::Safety(_) => unreachable!("safety uses the implicit product"),
        ForallBody::Ltl(formula) => check_ltl(&view, name, formula, args, ctx),
        ForallBody::GuaranteesSafety { lhs, rhs } => {
            guarantees::check_safety(&view, lhs, rhs, args, ctx)
        }
        ForallBody::GuaranteesLtl { lhs, rhs, checks } => {
            guarantees::check_ltl(&view, name, lhs, rhs, checks, args, ctx)
        }
        ForallBody::ExistsVarSafety { binders: inner, spec } => {
            exists_var::check_safety(&view, inner, spec, args, ctx)
        }
        ForallBody::ExistsVarLtl { binders: inner, body: inner_body } => {
            exists_var::check_ltl(&view, name, inner, inner_body, args, ctx)
        }
    }
}

/// Every visible prefix admits *every* hidden sequence. Visit each visible state
/// once in BFS order and check its hidden assignments together, without building
/// the quadratic product edges or repeating invariants for each incoming edge.
fn check_safety(
    graph: &Graph,
    initial: &[u32],
    dom: &DomainProduct,
    spec: &SafetySpecFns,
    args: &mut [Word],
    ctx: &mut EvalCtx<'_, '_, '_>,
) -> Result<Option<ExtFailure>, Error> {
    let view = StateView::concrete(graph, initial);
    let n = graph.states();
    let mut visited = vec![false; n];
    let mut parent = vec![u32::MAX; n];
    let mut queue = VecDeque::new();

    for &u in initial {
        if !visited[u as usize] && ctx.fair.admits_suffix(&view, u) {
            for x in 0..dom.len {
                dom.write_pre(x, args);
                if !ctx.eval_spec_init(&view, spec, u, args)? {
                    return Ok(Some(ExtFailure { states: vec![u], ending: ExtEnding::Prefix }));
                }
            }
            visited[u as usize] = true;
            queue.push_back(u);
        }
    }
    if spec.inv.is_none() && spec.step.is_none() {
        return Ok(None);
    }

    while let Some(u) = queue.pop_front() {
        // Without a step predicate, invariants depend only on the destination.
        let sources = if spec.step.is_some() { dom.len } else { 1 };
        for x in 0..sources {
            for (v, _) in graph.steps(u) {
                let new = !visited[v as usize];
                if (!new && spec.step.is_none()) || !ctx.fair.admits_suffix(&view, v) {
                    continue;
                }
                for y in 0..dom.len {
                    // A visible stutter with a hidden change is still a real step.
                    if u == v && x == y {
                        continue;
                    }
                    if new && let Some(inv) = spec.inv {
                        dom.write_pre(y, args);
                        if !ctx.eval_state_bool(inv, v, args)? {
                            return Ok(Some(violation(u, v, &parent)));
                        }
                    }
                    if let Some(step) = spec.step {
                        dom.write_pre(x, args);
                        dom.write_post(y, args);
                        if !ctx.eval_step_bool(step, u, v, args)? {
                            return Ok(Some(violation(u, v, &parent)));
                        }
                    }
                }
                if new {
                    visited[v as usize] = true;
                    parent[v as usize] = u;
                    queue.push_back(v);
                }
            }
        }
    }
    Ok(None)
}

fn violation(u: u32, v: u32, parent: &[u32]) -> ExtFailure {
    let mut rev = vec![v, u];
    let mut cur = parent[u as usize];
    while cur != u32::MAX {
        rev.push(cur);
        cur = parent[cur as usize];
    }
    rev.reverse();
    ExtFailure { states: rev, ending: ExtEnding::Prefix }
}

/// General LTL checker on `G_prod` with GPVW Büchi automaton + Tarjan + Emerson–Lei fairness.
fn check_ltl(
    view: &StateView<'_>,
    name: &str,
    formula: &Formula,
    args: &mut Vec<Word>,
    ctx: &mut EvalCtx<'_, '_, '_>,
) -> Result<Option<ExtFailure>, Error> {
    let mut planner = Planner::for_formula(name.to_owned());
    let negated = {
        let any = (ctx.words)(0);
        let mut env = ctx.env(any);
        live::negate(formula, args, true, &mut env, &mut planner)?
    };
    let (ltl_body, extracted_fair) = live::extract_fairness(negated);
    let aut = Automaton::new(&ltl_body);
    let limit = ctx.product_limit();

    // Counterexample search is existential. Without step predicates,
    // any hidden tuple satisfying the next whole label can follow this
    // one, even on a visible stutter. Model fairness observes only visible
    // states. Keep the full product if a hidden step can be observed.
    let block =
        if planner.steps.is_empty() && extracted_fair.is_empty() { view.width() } else { 1 };
    let mut sys = ForallLtlSys {
        view,
        block,
        projected: FxHashMap::default(),
        aut: &aut,
        state_preds: &planner.states,
        step_preds: &planner.steps,
        extracted_fair: &extracted_fair,
        ctx,
        limit,
        state_cache: FxHashMap::default(),
        step_cache: FxHashMap::default(),
        nodes: Vec::new(),
        node_of: FxHashMap::default(),
        succs: Vec::new(),
        expanded: Vec::new(),
        ext_enabled: Vec::new(),
        ext_taken: FxHashMap::default(),
    };

    let lasso = automata::find_fair_lasso(&mut sys)?;
    Ok(lasso.map(|(states, back_to)| ExtFailure { states, ending: ExtEnding::Lasso { back_to } }))
}

struct ForallLtlSys<'p, 'v, 'a, 'c, 's> {
    view: &'p StateView<'v>,
    aut: &'p Automaton,
    state_preds: &'p [(Pred, String)],
    step_preds: &'p [(Pred, String)],
    extracted_fair: &'p [FairInstance],
    ctx: &'p mut EvalCtx<'a, 'c, 's>,
    limit: u64,
    /// A block's first product ID represents all its hidden assignments.
    block: usize,
    /// Matching target nodes by (block, predecessor control). None means roots.
    projected: FxHashMap<(u32, Option<u32>), Vec<u32>>,
    state_cache: FxHashMap<(u32, u32), bool>,
    step_cache: FxHashMap<(u32, u32, u32), bool>,
    nodes: Vec<(u32, u32)>,
    node_of: FxHashMap<(u32, u32), u32>,
    succs: Vec<Vec<(u32, u32)>>,
    expanded: Vec<bool>,
    /// Pre-evaluated `extracted_fair` enabled bits per expanded product node.
    ext_enabled: Vec<Vec<bool>>,
    /// Pre-evaluated `extracted_fair` taken bits per non-stutter `(node, destination)`.
    ext_taken: FxHashMap<(u32, u32), Vec<bool>>,
}

impl ForallLtlSys<'_, '_, '_, '_, '_> {
    fn eval_state(&mut self, pred_id: u32, u: u32) -> Result<bool, Error> {
        if let Some(&v) = self.state_cache.get(&(pred_id, u)) {
            return Ok(v);
        }
        let pred = &self.state_preds[pred_id as usize].0;
        let mut args = pred.args.clone();
        self.view.fill_pre(u, &mut args);
        let val = self.ctx.eval_state_bool(pred.f, self.view.visible_state(u), &args)?;
        self.state_cache.insert((pred_id, u), val);
        Ok(val)
    }

    fn eval_step(&mut self, pred_id: u32, u: u32, v: u32) -> Result<bool, Error> {
        if let Some(&res) = self.step_cache.get(&(pred_id, u, v)) {
            return Ok(res);
        }
        let pred = &self.step_preds[pred_id as usize].0;
        let mut args = pred.args.clone();
        self.view.fill_pre(u, &mut args);
        self.view.fill_post(v, &mut args);
        let val = self.ctx.eval_step_bool(
            pred.f,
            self.view.visible_state(u),
            self.view.visible_state(v),
            &args,
        )?;
        self.step_cache.insert((pred_id, u, v), val);
        Ok(val)
    }

    fn state_lits_hold(&mut self, lits: &[Literal], u: u32) -> Result<bool, Error> {
        for l in lits {
            if !l.atom.step && self.eval_state(l.atom.pred, u)? != l.positive {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn step_lits_hold(&mut self, lits: &[Literal], u: u32, v: u32, e: u32) -> Result<bool, Error> {
        for l in lits {
            if !l.atom.step {
                continue;
            }
            let holds = if e == STUTTER {
                l.stutter.expect("step literal under temporal operator")
            } else {
                self.eval_step(l.atom.pred, u, v)? == l.positive
            };
            if !holds {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Preserve tuple-major discovery order and evaluate every candidate
    /// even after a witness, so a later partial predicate still reports errors.
    fn projected_targets(&mut self, first: u32, from: Option<u32>) -> Result<&[u32], Error> {
        let key = (first, from);
        if !self.projected.contains_key(&key) {
            let controls = match from {
                Some(q) => &self.aut.next[q as usize],
                None => &self.aut.initial,
            };
            let mut emitted = vec![false; controls.len()];
            let mut targets = Vec::new();
            for x in 0..self.block as u32 {
                for (index, &q) in controls.iter().enumerate() {
                    if self.state_lits_hold(&self.aut.labels[q as usize], first + x)?
                        && !emitted[index]
                    {
                        targets.push(self.intern(first, q)?);
                        emitted[index] = true;
                    }
                }
                // Only this tuple's predicates are shared between labels.
                self.state_cache.clear();
            }
            self.projected.insert(key, targets);
        }
        Ok(&self.projected[&key])
    }

    fn intern(&mut self, u: u32, q: u32) -> Result<u32, Error> {
        if let Some(&id) = self.node_of.get(&(u, q)) {
            return Ok(id);
        }
        if self.nodes.len() as u64 >= self.limit {
            return Err(Error::new(format!(
                "`forall_var` Büchi product exceeded {} states",
                self.limit
            )));
        }
        let id = self.nodes.len() as u32;
        self.nodes.push((u, q));
        self.node_of.insert((u, q), id);
        self.succs.push(Vec::new());
        self.expanded.push(false);
        self.ext_enabled.push(Vec::new());
        Ok(id)
    }
}

impl FairSystem for ForallLtlSys<'_, '_, '_, '_, '_> {
    fn roots(&mut self) -> Result<Vec<u32>, Error> {
        let mut roots = Vec::new();
        for &u0 in self.view.initial.iter().step_by(self.block) {
            if self.block > 1 {
                roots.extend_from_slice(self.projected_targets(u0, None)?);
                continue;
            }
            for &q0 in &self.aut.initial {
                if self.state_lits_hold(&self.aut.labels[q0 as usize], u0)? {
                    roots.push(self.intern(u0, q0)?);
                }
            }
        }
        Ok(roots)
    }

    fn expand(&mut self, node: u32) -> Result<&[(u32, u32)], Error> {
        if !self.expanded[node as usize] {
            let (u, q) = self.nodes[node as usize];
            if !self.extracted_fair.is_empty() {
                let mut en = Vec::with_capacity(self.extracted_fair.len());
                for f in self.extracted_fair {
                    let v = self.eval_state(f.enabled, u)? == f.enabled_positive;
                    en.push(v);
                }
                self.ext_enabled[node as usize] = en;
            }

            let steps = self.view.steps(u).step_by(self.block);
            let mut edges = Vec::new();
            for (v, e) in steps {
                if self.block > 1 {
                    edges.extend(self.projected_targets(v, Some(q))?.iter().map(|&m| (m, e)));
                    continue;
                }
                if !self.step_lits_hold(&self.aut.labels[q as usize], u, v, e)? {
                    continue;
                }
                if e != STUTTER
                    && !self.extracted_fair.is_empty()
                    && !self.ext_taken.contains_key(&(node, e))
                {
                    let mut tk = Vec::with_capacity(self.extracted_fair.len());
                    for f in self.extracted_fair {
                        let val = self.eval_step(f.taken, u, v)? == f.taken_positive;
                        tk.push(val);
                    }
                    self.ext_taken.insert((node, e), tk);
                }
                for &q2 in &self.aut.next[q as usize] {
                    if self.state_lits_hold(&self.aut.labels[q2 as usize], v)? {
                        let m = self.intern(v, q2)?;
                        edges.push((m, e));
                    }
                }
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
        self.aut.accepting.len()
    }

    fn is_accepting(&self, set: usize, n: u32) -> bool {
        let q = self.nodes[n as usize].1 as usize;
        self.aut.accepting[set][q]
    }

    fn num_fair(&self) -> usize {
        self.ctx.fair.len() + self.extracted_fair.len()
    }

    fn fair_is_strong(&self, idx: usize) -> bool {
        let m = self.ctx.fair.len();
        if idx < m { self.ctx.fair.is_strong(idx) } else { self.extracted_fair[idx - m].strong }
    }

    fn fair_enabled(&self, idx: usize, n: u32) -> bool {
        let m = self.ctx.fair.len();
        if idx < m {
            let vis_s = self.view.visible_state(self.nodes[n as usize].0);
            self.ctx.fair.enabled(idx, vis_s)
        } else {
            self.ext_enabled[n as usize][idx - m]
        }
    }

    fn fair_taken(&self, idx: usize, from: u32, edge_tag: u32) -> bool {
        let m = self.ctx.fair.len();
        if idx < m {
            let u = self.nodes[from as usize].0;
            let v = if edge_tag == STUTTER { u } else { edge_tag };
            let vis_s = self.view.visible_state(u);
            let vis_t = self.view.visible_state(v);
            self.ctx.fair.taken(idx, self.view.base_graph, vis_s, vis_t)
        } else if edge_tag == STUTTER {
            false
        } else {
            self.ext_taken[&(from, edge_tag)][idx - m]
        }
    }

    fn visible_state(&self, n: u32) -> u32 {
        self.view.visible_state(self.nodes[n as usize].0)
    }
}
