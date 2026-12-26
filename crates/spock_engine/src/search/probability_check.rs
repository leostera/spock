//! Rebuild the choice boundaries after the safety search has finished.

use std::collections::HashMap;
use std::collections::hash_map::Entry;

use spock_ir::{FnId, ProbabilityOp};

use super::{Ending, Error, Outcome, Search, StateId, Word, as_u32, hash, temporal_error};
use crate::probability::{Choice, Mdp};

// Replay stores the support and builds a reverse index. Bound their size before
// collecting them; reaching the limit is an error, never a partial verdict.
const MAX_OUTCOMES: usize = if cfg!(target_family = "wasm") { 1 << 20 } else { 1 << 24 };

/// Properties have already been validated as top-level operators over state predicates.
pub(super) type Query<'a> = (&'a str, ProbabilityOp, FnId);

impl Search<'_, '_> {
    pub(super) fn probability(&mut self, queries: &[Query<'_>]) -> (Outcome, Vec<String>) {
        let unchecked = |from| queries[from..].iter().map(|(name, _, _)| (*name).into()).collect();
        let Some(first) = self.frontiers.first().filter(|first| !first.is_empty()) else {
            return (Outcome::Ok, Vec::new());
        };
        let initial = first.len();
        let ids: Vec<_> = self.frontiers.iter().flat_map(|f| f.iter().copied()).collect();
        let mdp = match self.replay_choices(&ids) {
            Ok(mdp) => mdp,
            Err(err) => return (temporal_error(err), unchecked(0)),
        };
        // All three questions use the same support and closed target. Remember
        // only their first losing initials, not a state-sized mask per predicate.
        // Evaluate on first use so errors still follow the property order.
        let mut losses = HashMap::new();
        for (i, &(name, op, predicate)) in queries.iter().enumerate() {
            let (exists, all, sure) = match losses.entry(predicate) {
                Entry::Occupied(entry) => *entry.get(),
                Entry::Vacant(entry) => {
                    let target = match self.probability_target(&ids, predicate) {
                        Ok(target) => target,
                        Err(err) => return (temporal_error(err.context(name)), unchecked(i)),
                    };
                    let regions = mdp.reachability(|state| target[state]);
                    let loss = |wins: &[bool]| wins[..initial].iter().position(|&wins| !wins);
                    *entry.insert((
                        loss(&regions.positively_exists),
                        loss(&regions.positively_all),
                        loss(&regions.almost_surely),
                    ))
                }
            };
            let lost = match op {
                ProbabilityOp::PositivelyExists => exists,
                ProbabilityOp::PositivelyAll => all,
                ProbabilityOp::AlmostSurely => sure,
            };
            if let Some(failed) = lost {
                let outcome = Outcome::TemporalViolated {
                    name: name.into(),
                    trace: vec![self.values(ids[failed])],
                    ending: Ending::Probability,
                };
                return (outcome, unchecked(i + 1));
            }
        }
        (Outcome::Ok, Vec::new())
    }

    fn probability_target(&mut self, ids: &[StateId], predicate: FnId) -> Result<Vec<bool>, Error> {
        let shared = self.shared;
        let entry = shared.compiled.params[&predicate].entry;
        let mut cur_buf = Vec::new();
        ids.iter()
            .map(|&source| {
                // SAFETY: the completed search's frontiers name published entries.
                let cur = unsafe { shared.read_state(source, &mut cur_buf) };
                self.walk.holds(&mut self.heap, &entry, cur, None)
            })
            .collect()
    }

    fn replay_choices(&mut self, ids: &[StateId]) -> Result<Mdp, Error> {
        let shared = self.shared;
        let compiled = shared.compiled;
        let numbers: HashMap<_, _> = ids.iter().enumerate().map(|(n, &id)| (id, n)).collect();
        let mut mdp = Mdp::empty(ids.len());
        let mut budget = MAX_OUTCOMES;
        let mut cur_buf = Vec::new();
        let mut pack_buf = vec![Word::FALSE; shared.packer.as_ref().map_or(0, |p| p.packed_words)];
        for (state, &source) in ids.iter().enumerate() {
            // SAFETY: the completed search's frontiers name published entries.
            let cur = unsafe { shared.read_state(source, &mut cur_buf) };
            let mut row = Row::default();
            self.walk
                .run(&mut self.heap, &compiled.next, cur, &mut |_, successor, emitted| {
                    budget = budget.checked_sub(1).ok_or_else(|| {
                        Error::new(format!("probability graph exceeds {MAX_OUTCOMES} outcomes"))
                    })?;
                    if emitted.overflow.is_some() {
                        return Err(Error::new("a probability outcome has out-of-layout fields"));
                    }
                    // With no stored slots there is exactly one possible packed state.
                    let found = if compiled.vars == 0 {
                        Some(source)
                    } else if let Some(p) = &shared.packer {
                        p.pack(successor, &mut pack_buf);
                        let words = as_u32(&pack_buf);
                        shared.seen.find(words, hash::words(words))
                    } else {
                        let words = as_u32(successor);
                        shared.seen.find(words, hash::words(words))
                    };
                    let target =
                        found.and_then(|id| numbers.get(&id).copied()).ok_or_else(|| {
                            Error::new("a probability outcome is outside the completed search")
                        })?;
                    row.push(emitted.site, target)?;
                    Ok(true)
                })
                .map_err(|err| err.context("probability choices"))?;
            mdp.add_row(state, &row.choices).map_err(|err| Error::new(err.to_string()))?;
        }
        Ok(mdp)
    }
}

#[derive(Default)]
struct Row {
    site: Option<u32>,
    choices: Vec<Choice>,
}

impl Row {
    fn push(&mut self, site: u32, target: usize) -> Result<(), Error> {
        // A validated arm ends in one Yield or Random. `yield_state` allocates
        // one site, including inside `each`, whose body is compiled once. All
        // outcomes in the arm visit this site before the next arm runs. The
        // action ID cannot distinguish arms of the same action.
        if self.site == Some(site) {
            let Some(Choice::Enabled(support)) = self.choices.last_mut() else {
                unreachable!("a recorded site has a support");
            };
            support.push(target);
        } else {
            if self.site.is_some_and(|previous| site < previous) {
                return Err(Error::new("probability choice sites are out of order"));
            }
            self.choices.push(Choice::Enabled(vec![target]));
            self.site = Some(site);
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn grouping_keeps_self_outcomes_and_distinct_arms() {
        let mut row = Row::default();
        row.push(2, 0).unwrap();
        row.push(2, 1).unwrap();
        row.push(2, 1).unwrap();
        row.push(4, 0).unwrap();
        assert!(row.push(2, 0).is_err());
        assert_eq!(row.choices, [Choice::Enabled(vec![0, 1, 1]), Choice::Enabled(vec![0])]);
    }
}
