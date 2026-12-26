//! Engine checkers for RFD0027 extended temporal operators:
//! - `guarantees(F, G)` (Abadi–Lamport while-plus `-+->`), Phase 1 safety + Phase 2 general LTL;
//! - `exists_var x: T { F }` (stuttering-closed `\EE`), Phase 1 belief-set + Phase 2 NBA complementation;
//! - `forall_var x: T { F }` (stuttering-closed `\AA`), exact `S x T` product (safety + liveness).

pub(crate) mod automata;
pub(crate) mod exists_var;
pub(crate) mod forall_var;
pub(crate) mod guarantees;
pub(crate) mod lower;

pub(crate) use lower::{
    ExtKind, ExtProperty, ForallBody, Properties, SafetySpecFns, TemporalBinder,
};

use std::collections::HashMap;

use spock_ir::{FnId, LocalId, Model};

use crate::{
    code::Param,
    live::{self, Env, FairInstance, Graph, Values},
    rt::{Error, Heap},
    store::Store,
    vm::Vm,
    word::Word,
};

/// Default upper bound on cartesian product size `|T_1 x ... x T_m|` for `exists_var` / `forall_var`.
pub(crate) const MAX_BELIEF_DOMAIN: usize = 4096;

/// Default product-state budget when `options.max_distinct` is unset.
pub(crate) const DEFAULT_PRODUCT_LIMIT: u64 = 1_000_000;

/// Reject model settings that would make extended temporal checks unsound (RFD0027).
pub(crate) fn check_model(model: &Model) -> Result<(), Error> {
    if !model.symmetry.is_empty() {
        return Err(Error::new(
            "the engine doesn't check `guarantees`, `exists_var`, or `forall_var` under symmetry",
        )
        .at(model.span));
    }
    if model.view.is_some() {
        return Err(Error::new(
            "the engine doesn't check `guarantees`, `exists_var`, or `forall_var` under a view",
        )
        .at(model.span));
    }
    Ok(())
}

/// How a counterexample trace for an extended temporal property ends.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum ExtEnding {
    /// Finite prefix violating a safety property (or `guarantees` / safety `exists_var`).
    Prefix,
    /// Infinite lasso whose last state loops back to `states[back_to]`.
    Lasso { back_to: usize },
}

/// A counterexample in concrete visible graph state IDs (`0..graph.states()`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct ExtFailure {
    pub states: Vec<u32>,
    pub ending: ExtEnding,
}

/// Compact bitset over a finite domain `0..len` for `exists_var` belief sets and DFA subsets.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) enum BeliefSet {
    Small(u64),
    Medium([u64; 2]),
    Large(Box<[u64]>),
}

impl BeliefSet {
    pub(crate) fn empty(len: usize) -> Self {
        if len <= 64 {
            Self::Small(0)
        } else if len <= 128 {
            Self::Medium([0, 0])
        } else {
            Self::Large(vec![0u64; len.div_ceil(64)].into_boxed_slice())
        }
    }

    #[inline]
    pub(crate) fn is_empty(&self) -> bool {
        match self {
            Self::Small(w) => *w == 0,
            Self::Medium([a, b]) => (*a | *b) == 0,
            Self::Large(ws) => ws.iter().all(|&w| w == 0),
        }
    }

    #[inline]
    pub(crate) fn contains(&self, i: usize) -> bool {
        match self {
            Self::Small(w) => (*w & (1u64 << i)) != 0,
            Self::Medium(ws) => (ws[i / 64] & (1u64 << (i % 64))) != 0,
            Self::Large(ws) => (ws[i / 64] & (1u64 << (i % 64))) != 0,
        }
    }

    #[inline]
    pub(crate) fn insert(&mut self, i: usize) {
        match self {
            Self::Small(w) => *w |= 1u64 << i,
            Self::Medium(ws) => ws[i / 64] |= 1u64 << (i % 64),
            Self::Large(ws) => ws[i / 64] |= 1u64 << (i % 64),
        }
    }

    #[inline]
    pub(crate) fn is_subset_of(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Small(a), Self::Small(b)) => (*a & !*b) == 0,
            (Self::Medium(a), Self::Medium(b)) => ((a[0] & !b[0]) | (a[1] & !b[1])) == 0,
            (Self::Large(a), Self::Large(b)) => {
                a.iter().zip(b.iter()).all(|(&x, &y)| (x & !y) == 0)
            }
            _ => unreachable!("mismatched BeliefSet sizes"),
        }
    }

    #[inline]
    pub(crate) fn union_with(&mut self, other: &Self) {
        match (self, other) {
            (Self::Small(a), Self::Small(b)) => *a |= *b,
            (Self::Medium(a), Self::Medium(b)) => {
                a[0] |= b[0];
                a[1] |= b[1];
            }
            (Self::Large(a), Self::Large(b)) => {
                for (x, &y) in a.iter_mut().zip(b.iter()) {
                    *x |= y;
                }
            }
            _ => unreachable!("mismatched BeliefSet sizes"),
        }
    }

    #[inline]
    pub(crate) fn intersect_with(&mut self, other: &Self) {
        match (self, other) {
            (Self::Small(a), Self::Small(b)) => *a &= *b,
            (Self::Medium(a), Self::Medium(b)) => {
                a[0] &= b[0];
                a[1] &= b[1];
            }
            (Self::Large(a), Self::Large(b)) => {
                for (x, &y) in a.iter_mut().zip(b.iter()) {
                    *x &= y;
                }
            }
            _ => unreachable!("mismatched BeliefSet sizes"),
        }
    }

    #[inline]
    pub(crate) fn words(&self) -> &[u64] {
        match self {
            Self::Small(w) => std::slice::from_ref(w),
            Self::Medium(ws) => ws,
            Self::Large(ws) => ws,
        }
    }

    pub(crate) fn iter_ones(&self) -> BeliefOnes<'_> {
        let words = self.words();
        let cur = words.first().copied().unwrap_or(0);
        BeliefOnes { words, word_idx: 0, cur }
    }
}

pub(crate) struct BeliefOnes<'a> {
    words: &'a [u64],
    word_idx: usize,
    cur: u64,
}

impl Iterator for BeliefOnes<'_> {
    type Item = usize;

    #[inline]
    fn next(&mut self) -> Option<usize> {
        while self.cur == 0 {
            self.word_idx += 1;
            if self.word_idx >= self.words.len() {
                return None;
            }
            self.cur = self.words[self.word_idx];
        }
        let tz = self.cur.trailing_zeros() as usize;
        self.cur &= self.cur - 1;
        Some(self.word_idx * 64 + tz)
    }
}

/// Enumerated finite Cartesian product `T = T_1 x ... x T_m` for `exists_var` or `forall_var`.
pub(crate) struct DomainProduct {
    /// `(pre_local, post_local, domain_elements)` for each binder.
    pub binders: Vec<(LocalId, LocalId, Vec<Word>)>,
    /// Total cardinality `K = |T_1| * ... * |T_m|`.
    pub len: usize,
}

impl DomainProduct {
    pub(crate) fn build(
        binders: &[TemporalBinder],
        args: &[Word],
        env: &mut Env<'_, '_, '_>,
        limit: usize,
    ) -> Result<Self, Error> {
        let mut lists = Vec::with_capacity(binders.len());
        let mut total = 1usize;
        for b in binders {
            let elems = live::domain(env, b.domain, args)?;
            total = total.checked_mul(elems.len()).ok_or_else(|| {
                Error::new(format!(
                    "temporal quantifier domain exceeds maximum cardinality of {limit}"
                ))
            })?;
            if total > limit {
                return Err(Error::new(format!(
                    "temporal quantifier domain has {total} elements, exceeding limit of {limit}"
                )));
            }
            lists.push((b.pre, b.post, elems));
        }
        Ok(Self { binders: lists, len: total })
    }

    /// Writes tuple `idx` into `args[pre]` for every binder.
    #[inline]
    pub(crate) fn write_pre(&self, mut idx: usize, args: &mut [Word]) {
        for (pre, _, elems) in self.binders.iter().rev() {
            let n = elems.len();
            args[pre.index()] = elems[idx % n];
            idx /= n;
        }
    }

    /// Writes tuple `idx` into `args[post]` for every binder.
    #[inline]
    pub(crate) fn write_post(&self, mut idx: usize, args: &mut [Word]) {
        for (_, post, elems) in self.binders.iter().rev() {
            let n = elems.len();
            args[post.index()] = elems[idx % n];
            idx /= n;
        }
    }
}

/// View over either the concrete reachable `Graph` (`prod == None`) or a `forall_var` product
/// graph `S x T` (`prod == Some(dom)`).
#[derive(Clone, Copy)]
pub(crate) struct StateView<'a> {
    pub initial: &'a [u32],
    pub base_graph: &'a Graph,
    pub prod: Option<&'a DomainProduct>,
}

impl<'a> StateView<'a> {
    pub(crate) fn concrete(graph: &'a Graph, initial: &'a [u32]) -> Self {
        Self { initial, base_graph: graph, prod: None }
    }

    fn width(&self) -> usize {
        self.prod.map_or(1, |dom| dom.len)
    }

    fn states(&self) -> usize {
        // forall_var::check bounds this product before constructing the view.
        self.base_graph.states() * self.width()
    }

    fn step_count(&self, u: u32) -> usize {
        (1 + self.base_graph.successors(self.visible_state(u)).len()) * self.width()
    }

    /// The base graph includes the visible stutter in sorted order. Expand
    /// each visible destination into its contiguous block of hidden values.
    /// Only the unchanged pair fully stutters. Other steps use their target
    /// as a tag, unique per source even when the edge count exceeds u32.
    fn steps(self, u: u32) -> impl Iterator<Item = (u32, u32)> + 'a {
        let width = self.width() as u32;
        self.base_graph.steps(self.visible_state(u)).flat_map(move |(t, _)| {
            (0..width).map(move |y| {
                let v = t * width + y;
                (v, if v == u { live::STUTTER } else { v })
            })
        })
    }

    fn successors(self, u: u32) -> impl Iterator<Item = u32> + 'a {
        self.steps(u).filter_map(move |(v, _)| (u != v).then_some(v))
    }

    #[inline]
    pub(crate) fn visible_state(&self, u: u32) -> u32 {
        match self.prod {
            None => u,
            Some(dom) => u / dom.len as u32,
        }
    }

    #[inline]
    pub(crate) fn fill_pre(&self, u: u32, args: &mut [Word]) {
        if let Some(dom) = self.prod {
            dom.write_pre((u as usize) % dom.len, args);
        }
    }

    #[inline]
    pub(crate) fn fill_post(&self, v: u32, args: &mut [Word]) {
        if let Some(dom) = self.prod {
            dom.write_post((v as usize) % dom.len, args);
        }
    }
}

/// Pre-evaluated model fairness on the concrete graph `base_graph`.
pub(crate) struct ModelFair<'a> {
    pub instances: &'a [FairInstance],
    pub values: Option<&'a Values<'a>>,
    /// Visible states admitting fair continuations, for finite-prefix checks.
    pub suffix: Option<&'a [bool]>,
}

impl ModelFair<'_> {
    /// Model fairness constrains observed prefixes. The hypothetical extensions of
    /// the two contract formulas still range over the full typed domain.
    fn admits_suffix(&self, view: &StateView<'_>, u: u32) -> bool {
        self.suffix.is_none_or(|mask| mask[view.visible_state(u) as usize])
    }

    pub(crate) fn len(&self) -> usize {
        self.instances.len()
    }

    pub(crate) fn is_strong(&self, idx: usize) -> bool {
        self.instances[idx].strong
    }

    pub(crate) fn enabled(&self, idx: usize, vis_s: u32) -> bool {
        let f = &self.instances[idx];
        let v = self.values.expect("fair values");
        v.state(f.enabled, vis_s) == f.enabled_positive
    }

    /// Whether visible transition `vis_s -> vis_t` satisfies `taken` of fairness clause `idx`.
    /// A visible stutter (`vis_s == vis_t`) NEVER takes a model fairness action!
    pub(crate) fn taken(&self, idx: usize, base_graph: &Graph, vis_s: u32, vis_t: u32) -> bool {
        let f = &self.instances[idx];
        if vis_s == vis_t {
            // Stuttering of visible state `s`: `taken` is false.
            return !f.taken_positive;
        }
        let v = self.values.expect("fair values");
        let edges = base_graph.edges(vis_s);
        let succs = base_graph.successors(vis_s);
        let pos = succs.binary_search(&vis_t).expect("visible edge in base graph");
        let e = (edges.start + pos) as u32;
        v.step(f.taken, e) == f.taken_positive
    }
}

/// Shared execution context for evaluating compiled predicates on both JIT and VM backends.
pub(crate) struct EvalCtx<'a, 'c, 's> {
    pub params: &'c HashMap<FnId, Param>,
    pub store: &'s Store,
    pub heap: &'a mut Heap<'s>,
    pub vm: &'a mut Vm<'c, 's>,
    pub words: &'a dyn Fn(u32) -> &'s [Word],
    pub max_distinct: Option<u64>,
    pub fair: ModelFair<'a>,
}

impl<'a, 'c, 's> EvalCtx<'a, 'c, 's> {
    pub(crate) fn env<'b>(&'b mut self, any: &'b [Word]) -> Env<'b, 'c, 's> {
        Env { params: self.params, store: self.store, heap: self.heap, vm: self.vm, any }
    }

    pub(crate) fn product_limit(&self) -> u64 {
        self.max_distinct.unwrap_or(DEFAULT_PRODUCT_LIMIT)
    }

    /// Evaluates a 0-state function `f(args)` returning `Bool`.
    pub(crate) fn eval_const_bool(&mut self, f: FnId, args: &[Word]) -> Result<bool, Error> {
        let param = self.params.get(&f).expect("extended temporal function is compiled");
        let any = (self.words)(0);
        let w = self.vm.value_with(self.heap, param, args, any, None)?;
        Ok(self.heap.as_bool(w))
    }

    /// Evaluates a 1-state predicate `f(s, args)` on concrete visible state `vis_s`.
    pub(crate) fn eval_state_bool(
        &mut self,
        f: FnId,
        vis_s: u32,
        args: &[Word],
    ) -> Result<bool, Error> {
        let param = self.params.get(&f).expect("extended temporal predicate is compiled");
        let cur = (self.words)(vis_s);
        let w = self.vm.value_with(self.heap, param, args, cur, None)?;
        Ok(self.heap.as_bool(w))
    }

    /// Evaluates a 2-state predicate `f(s, t, args)` on concrete visible states `(vis_s, vis_t)`.
    pub(crate) fn eval_step_bool(
        &mut self,
        f: FnId,
        vis_s: u32,
        vis_t: u32,
        args: &[Word],
    ) -> Result<bool, Error> {
        let param = self.params.get(&f).expect("extended temporal predicate is compiled");
        let cur = (self.words)(vis_s);
        let next = (self.words)(vis_t);
        let w = self.vm.value_with(self.heap, param, args, cur, Some(next))?;
        Ok(self.heap.as_bool(w))
    }

    /// Evaluates `SafetySpecFns::init && inv` on `u` in `view`.
    pub(crate) fn eval_spec_init(
        &mut self,
        view: &StateView<'_>,
        spec: &SafetySpecFns,
        u: u32,
        args: &mut [Word],
    ) -> Result<bool, Error> {
        view.fill_pre(u, args);
        let vis_s = view.visible_state(u);
        if let Some(f) = spec.init
            && !self.eval_state_bool(f, vis_s, args)?
        {
            return Ok(false);
        }
        if let Some(f) = spec.inv
            && !self.eval_state_bool(f, vis_s, args)?
        {
            return Ok(false);
        }
        Ok(true)
    }

    /// Evaluates `SafetySpecFns::inv` on `u` in `view`.
    pub(crate) fn eval_spec_inv(
        &mut self,
        view: &StateView<'_>,
        spec: &SafetySpecFns,
        u: u32,
        args: &mut [Word],
    ) -> Result<bool, Error> {
        view.fill_pre(u, args);
        let vis_s = view.visible_state(u);
        if let Some(f) = spec.inv {
            return self.eval_state_bool(f, vis_s, args);
        }
        Ok(true)
    }

    /// Evaluates `SafetySpecFns::step(u, v) && inv(v)` on `(u, v)` in `view`.
    pub(crate) fn eval_spec_step(
        &mut self,
        view: &StateView<'_>,
        spec: &SafetySpecFns,
        u: u32,
        v: u32,
        args: &mut [Word],
    ) -> Result<bool, Error> {
        if let Some(f) = spec.inv {
            view.fill_pre(v, args);
            if !self.eval_state_bool(f, view.visible_state(v), args)? {
                return Ok(false);
            }
        }
        if let Some(f) = spec.step {
            view.fill_pre(u, args);
            view.fill_post(v, args);
            if !self.eval_step_bool(f, view.visible_state(u), view.visible_state(v), args)? {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

/// Checks one lowered `ExtProperty` (expanding any outer rigid `all` binders).
pub(crate) fn check_property(
    prop: &ExtProperty,
    graph: &Graph,
    initial: &[u32],
    ctx: &mut EvalCtx<'_, '_, '_>,
) -> Result<Option<ExtFailure>, Error> {
    let mut base_args = vec![Word::FALSE; prop.locals];
    let mut combos = Vec::new();
    {
        let any = (ctx.words)(0);
        let mut env = ctx.env(any);
        live::combinations(&prop.outer_binders, &mut base_args, &mut env, &mut combos)
            .map_err(|e| e.context(&prop.name))?;
    }
    let view = StateView::concrete(graph, initial);
    for mut args in combos {
        let failure = match &prop.kind {
            ExtKind::GuaranteesSafety { lhs, rhs } => {
                guarantees::check_safety(&view, lhs, rhs, &mut args, ctx)
            }
            ExtKind::GuaranteesLtl { lhs, rhs, checks } => {
                guarantees::check_ltl(&view, &prop.name, lhs, rhs, checks, &mut args, ctx)
            }
            ExtKind::ExistsVarSafety { binders, spec } => {
                exists_var::check_safety(&view, binders, spec, &mut args, ctx)
            }
            ExtKind::ExistsVarLtl { binders, body } => {
                exists_var::check_ltl(&view, &prop.name, binders, body, &mut args, ctx)
            }
            ExtKind::ForallVar { binders, body } => {
                forall_var::check(graph, initial, &prop.name, binders, body, &mut args, ctx)
            }
        }
        .map_err(|e| e.context(&prop.name))?;
        if failure.is_some() {
            return Ok(failure);
        }
    }
    Ok(None)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn implicit_product_enumerates_sorted_visible_and_hidden_steps() {
        let base_graph = Graph::new(3, &[(1, 2), (1, 0), (1, 1), (1, 2)]);
        let dom = DomainProduct { binders: vec![], len: 3 };
        let view = StateView { initial: &[3, 4, 5], base_graph: &base_graph, prod: Some(&dom) };
        assert_eq!(view.states(), 9);
        for u in 0..9 {
            let expected = match u / 3 {
                0 => 0..3,
                1 => 0..9,
                _ => 6..9,
            };
            assert_eq!(view.step_count(u), expected.len());
            assert!(
                view.steps(u)
                    .eq(expected.clone().map(|v| { (v, if u == v { live::STUTTER } else { v }) }))
            );
            assert!(view.successors(u).eq(expected.filter(|&v| v != u)));
        }
    }
}
