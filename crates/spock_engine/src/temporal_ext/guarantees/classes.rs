//! A finite quotient of unrestricted continuations for literal and equality guards.
//!
//! Partition each field at the union of its pre- and post-state cuts. Within
//! an interval no predicate sees the value, only whether it changed. Two
//! representatives suffice for a nonsingleton interval: from either one,
//! both keeping and changing are possible. Unread fields need just one
//! joint change bit. This works in both directions, edge by edge, even on
//! infinite runs. Comparing different fields would break this symmetry.

use super::*;
use std::collections::BTreeMap;

#[derive(Default)]
struct Column {
    values: Vec<i128>,
    stride: usize,
}

impl Column {
    fn value(&self, row: usize) -> i128 {
        self.values[row / self.stride % self.values.len()]
    }

    fn partition(&mut self, lo: i128, hi: i128) {
        let mut cuts = std::mem::take(&mut self.values);
        cuts.push(lo);
        cuts.sort_unstable();
        cuts.dedup();
        for (i, &start) in cuts.iter().enumerate() {
            self.values.push(start);
            let end = cuts.get(i + 1).map_or(hi, |&next| next - 1);
            if start < end {
                self.values.push(start + 1);
            }
        }
    }
}

impl Classifier<'_> {
    pub(super) fn partition(
        &self,
        aut: &Automaton,
        view: &StateView<'_>,
        ctx: &EvalCtx<'_, '_, '_>,
    ) -> Result<Option<Continuations>, Error> {
        let Some(fields) = &self.checks.fields else { return Ok(None) };
        let mut columns: BTreeMap<&[u32], Column> = BTreeMap::new();
        for literal in aut.labels.iter().flatten() {
            let i = literal.atom.pred as usize;
            let guard = if literal.atom.step {
                if matches!(self.steps[i], StepTable::Uniform(_)) {
                    continue;
                }
                let id = self.planner.steps[i].0.f;
                if let Some((path, _)) = self.checks.equality.get(&id) {
                    columns.entry(path).or_default();
                    continue;
                }
                self.checks.steps.get(&id)
            } else {
                if self.tables[i].is_some() {
                    continue;
                }
                self.checks.integer.get(&self.planner.states[i].0.f)
            };
            let Some(guard) = guard else { return Ok(None) };
            if guard.has_relations() {
                return Ok(None);
            }
            for (_, path, _, _, cuts) in guard.axes() {
                columns.entry(path).or_default().values.extend_from_slice(cuts);
            }
        }
        let hidden = view.prod.map_or(1, |dom| dom.len);
        let mut width = hidden;
        let mut spare = false;
        for (path, &(lo, hi)) in fields {
            if let Some(col) = columns.get_mut(path.as_slice()) {
                col.partition(lo, hi);
                col.stride = width;
                width = width.saturating_mul(col.values.len());
            } else {
                spare |= lo < hi;
            }
        }
        if columns.values().any(|col| col.stride == 0) {
            return Ok(None);
        }
        if spare {
            width = width.saturating_mul(2);
        }
        check_size(aut, width)?;
        // The initial representative is arbitrary within its interval.
        // Never use equality of two projected graph rows as a step test:
        // the observed prefix is evaluated on the original State values.
        let mut rows = Vec::with_capacity(view.states());
        for u in 0..view.states() {
            let state = (ctx.words)(view.visible_state(u as u32));
            let mut row = u % hidden;
            for (&path, col) in &columns {
                let mut word = state[path[0] as usize];
                for &field in &path[1..] {
                    word = ctx.store.words(word)[field as usize];
                }
                let value =
                    word.as_bool().map_or_else(|| i128::from(ctx.heap.as_int(word)), i128::from);
                let i = col.values.partition_point(|&v| v <= value);
                row += i.saturating_sub(1) * col.stride;
            }
            rows.push(row);
        }
        let state = |i: usize, x: usize| {
            if let Some(values) = &self.tables[i] {
                return values[x % hidden];
            }
            self.checks.integer[&self.planner.states[i].0.f].holds(|_, path| columns[path].value(x))
        };
        let step = |i: usize, x: usize, y: usize| {
            if let StepTable::Uniform(v) = self.steps[i] {
                return v;
            }
            let id = self.planner.steps[i].0.f;
            if let Some((path, same)) = self.checks.equality.get(&id) {
                let col = &columns[path.as_slice()];
                return (col.value(x) == col.value(y)) == *same;
            }
            self.checks.steps[&id].holds(|post, path| columns[path].value(if post { y } else { x }))
        };
        Ok(Some(product(aut, width, rows, state, step)))
    }
}
