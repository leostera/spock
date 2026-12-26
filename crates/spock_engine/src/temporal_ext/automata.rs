//! Büchi automaton utilities shared by Phase 2 `guarantees`, `exists_var`, and `forall_var`:
//! - Tarjan live-state pruning (`live_states`) for safety closure `C(F)`;
//! - Generalized-to-standard Büchi degeneralization (`Nba::from_gba`) and weakness detection;
//! - Generic Tarjan + Emerson–Lei fair-cycle search (`find_fair_lasso`).

use std::collections::{HashMap, VecDeque};

use crate::{
    live::{Automaton, Literal, shortest},
    rt::Error,
};

/// Tarjan's SCC algorithm over a static directed graph `0..n` with adjacency `next`.
/// Returns SCCs in reverse topological order, each sorted.
pub(crate) fn tarjan_static(n: usize, next: &[Vec<u32>]) -> Vec<Vec<u32>> {
    let mut index_of = vec![u32::MAX; n];
    let mut low_of = vec![0u32; n];
    let mut on_stack = vec![false; n];
    let mut stack = Vec::new();
    let mut sccs = Vec::new();
    let mut counter = 0u32;
    let mut calls: Vec<(usize, usize)> = Vec::new();

    for root in 0..n {
        if index_of[root] != u32::MAX {
            continue;
        }
        index_of[root] = counter;
        low_of[root] = counter;
        counter += 1;
        on_stack[root] = true;
        stack.push(root as u32);
        calls.push((root, 0));

        while let Some((u, ei)) = calls.last_mut() {
            let u = *u;
            if *ei < next[u].len() {
                let v = next[u][*ei] as usize;
                *ei += 1;
                if index_of[v] == u32::MAX {
                    index_of[v] = counter;
                    low_of[v] = counter;
                    counter += 1;
                    on_stack[v] = true;
                    stack.push(v as u32);
                    calls.push((v, 0));
                } else if on_stack[v] {
                    low_of[u] = low_of[u].min(index_of[v]);
                }
            } else {
                calls.pop();
                if let Some(&(parent, _)) = calls.last() {
                    low_of[parent] = low_of[parent].min(low_of[u]);
                }
                if low_of[u] == index_of[u] {
                    let mut scc = Vec::new();
                    loop {
                        let w = stack.pop().expect("on stack");
                        on_stack[w as usize] = false;
                        scc.push(w);
                        if w as usize == u {
                            break;
                        }
                    }
                    scc.sort_unstable();
                    sccs.push(scc);
                }
            }
        }
    }
    sccs
}

/// Computes `live[q]` for a generalized Büchi automaton: `true` iff state `q` can reach an
/// accepting cycle (an SCC with at least one edge that intersects every acceptance set).
///
/// Used both for safety closure `C(F)` (Phase 2 `guarantees`) and dead-state pruning.
pub(crate) fn live_states(automaton: &Automaton) -> Vec<bool> {
    live_product_states(&automaton.next, &automaton.accepting, 1)
}

/// A block of `width` consecutive valuations has one control state's
/// acceptance flags. The ordinary graph is the special case of width 1.
pub(super) fn live_product_states(
    next: &[Vec<u32>],
    accepting: &[Vec<bool>],
    width: usize,
) -> Vec<bool> {
    let n = next.len();
    if n == 0 {
        return Vec::new();
    }
    let sccs = tarjan_static(n, next);
    let mut live = vec![false; n];
    let mut queue = VecDeque::new();

    for scc in &sccs {
        let has_cycle = match scc.as_slice() {
            [q] => next[*q as usize].contains(q),
            _ => true,
        };
        if !has_cycle {
            continue;
        }
        let all_acc = accepting.iter().all(|set| scc.iter().any(|&q| set[q as usize / width]));
        if all_acc {
            for &q in scc {
                if !live[q as usize] {
                    live[q as usize] = true;
                    queue.push_back(q);
                }
            }
        }
    }

    let mut rev: Vec<Vec<u32>> = vec![Vec::new(); n];
    for (u, succs) in next.iter().enumerate() {
        for &v in succs {
            rev[v as usize].push(u as u32);
        }
    }
    while let Some(v) = queue.pop_front() {
        for &u in &rev[v as usize] {
            if !live[u as usize] {
                live[u as usize] = true;
                queue.push_back(u);
            }
        }
    }
    live
}

/// A standard (single acceptance set) nondeterministic Büchi automaton, pruned to live
/// reachable states.
pub(crate) struct Nba {
    pub initial: Vec<u32>,
    pub labels: Vec<Vec<Literal>>,
    pub next: Vec<Vec<u32>>,
    pub accepting: Vec<bool>,
}

impl Nba {
    /// Degeneralizes a GPVW generalized Büchi automaton to an equivalent standard NBA using
    /// per-SCC acceptance minimization, prunes unreachable/dead states, and collapses strongly
    /// bisimilar states.
    pub(crate) fn from_gba(gba: &Automaton) -> Self {
        let q_len = gba.labels.len();
        if q_len == 0 || gba.initial.is_empty() {
            return Self {
                initial: Vec::new(),
                labels: Vec::new(),
                next: Vec::new(),
                accepting: Vec::new(),
            };
        }

        // First prune the GBA itself to reachable + live states.
        let mut g_reach = vec![false; q_len];
        let mut queue = VecDeque::new();
        for &q in &gba.initial {
            if !g_reach[q as usize] {
                g_reach[q as usize] = true;
                queue.push_back(q);
            }
        }
        while let Some(u) = queue.pop_front() {
            for &v in &gba.next[u as usize] {
                if !g_reach[v as usize] {
                    g_reach[v as usize] = true;
                    queue.push_back(v);
                }
            }
        }
        let g_live = live_states(gba);
        let mut g_remap = vec![u32::MAX; q_len];
        let mut g_labels = Vec::new();
        for q in 0..q_len {
            if g_reach[q] && g_live[q] {
                g_remap[q] = g_labels.len() as u32;
                g_labels.push(gba.labels[q].clone());
            }
        }
        let g_n = g_labels.len();
        if g_n == 0 {
            return Self {
                initial: Vec::new(),
                labels: Vec::new(),
                next: Vec::new(),
                accepting: Vec::new(),
            };
        }
        let g_initial: Vec<u32> = gba
            .initial
            .iter()
            .filter_map(|&q| {
                let r = g_remap[q as usize];
                (r != u32::MAX).then_some(r)
            })
            .collect();
        if g_initial.is_empty() {
            return Self {
                initial: Vec::new(),
                labels: Vec::new(),
                next: Vec::new(),
                accepting: Vec::new(),
            };
        }
        let mut g_next = vec![Vec::new(); g_n];
        for q in 0..q_len {
            let rq = g_remap[q];
            if rq == u32::MAX {
                continue;
            }
            let succs = &mut g_next[rq as usize];
            for &v in &gba.next[q] {
                let rv = g_remap[v as usize];
                if rv != u32::MAX {
                    succs.push(rv);
                }
            }
            succs.sort_unstable();
            succs.dedup();
        }
        let g_acc: Vec<Vec<bool>> = gba
            .accepting
            .iter()
            .map(|set| (0..q_len).filter(|&q| g_remap[q] != u32::MAX).map(|q| set[q]).collect())
            .collect();

        // Per-SCC degeneralization: an infinite run stays in one cyclic SCC forever, so only
        // acceptance sets that are non-trivial inside that SCC need counter copies.
        enum SccMode {
            Rejecting,
            Accepting,
            Single(usize),
            Counter(Vec<usize>),
        }

        let sccs = tarjan_static(g_n, &g_next);
        let mut scc_of = vec![0usize; g_n];
        let mut modes = Vec::with_capacity(sccs.len());
        let mut copies = Vec::with_capacity(sccs.len());
        let m = g_acc.len();

        for (sid, scc) in sccs.iter().enumerate() {
            for &q in scc {
                scc_of[q as usize] = sid;
            }
            let has_cycle = match scc.as_slice() {
                [q] => g_next[*q as usize].contains(q),
                _ => true,
            };
            if !has_cycle {
                modes.push(SccMode::Rejecting);
                copies.push(1usize);
                continue;
            }
            let any_all_false = (0..m).any(|i| scc.iter().all(|&q| !g_acc[i][q as usize]));
            if any_all_false {
                modes.push(SccMode::Rejecting);
                copies.push(1usize);
                continue;
            }
            let active: Vec<usize> =
                (0..m).filter(|&i| scc.iter().any(|&q| !g_acc[i][q as usize])).collect();
            match active.as_slice() {
                [] => {
                    modes.push(SccMode::Accepting);
                    copies.push(1usize);
                }
                [single] => {
                    modes.push(SccMode::Single(*single));
                    copies.push(1usize);
                }
                _ => {
                    copies.push(active.len());
                    modes.push(SccMode::Counter(active));
                }
            }
        }

        let mut base = vec![0u32; g_n];
        let mut raw_n = 0usize;
        for q in 0..g_n {
            base[q] = raw_n as u32;
            raw_n += copies[scc_of[q]];
        }
        let raw_initial: Vec<u32> = g_initial.iter().map(|&q| base[q as usize]).collect();
        let mut raw_labels = Vec::with_capacity(raw_n);
        let mut raw_next = Vec::with_capacity(raw_n);
        let mut raw_acc = Vec::with_capacity(raw_n);

        for q in 0..g_n {
            let sid = scc_of[q];
            let k = copies[sid];
            for c in 0..k {
                raw_labels.push(g_labels[q].clone());
                let (acc_here, next_c) = match &modes[sid] {
                    SccMode::Rejecting => (false, 0usize),
                    SccMode::Accepting => (true, 0usize),
                    SccMode::Single(i) => (g_acc[*i][q], 0usize),
                    SccMode::Counter(active) => {
                        let hit = g_acc[active[c]][q];
                        let nc = if hit { (c + 1) % k } else { c };
                        (c == k - 1 && hit, nc)
                    }
                };
                raw_acc.push(acc_here);
                let mut succs = Vec::with_capacity(g_next[q].len());
                for &q2 in &g_next[q] {
                    let target = if scc_of[q2 as usize] == sid {
                        base[q2 as usize] + next_c as u32
                    } else {
                        base[q2 as usize]
                    };
                    succs.push(target);
                }
                succs.sort_unstable();
                succs.dedup();
                raw_next.push(succs);
            }
        }

        // Prune unreachable and dead states of the degeneralized NBA.
        let mut reachable = vec![false; raw_n];
        let mut queue = VecDeque::new();
        for &q in &raw_initial {
            if !reachable[q as usize] {
                reachable[q as usize] = true;
                queue.push_back(q);
            }
        }
        while let Some(u) = queue.pop_front() {
            for &v in &raw_next[u as usize] {
                if !reachable[v as usize] {
                    reachable[v as usize] = true;
                    queue.push_back(v);
                }
            }
        }

        let temp = Automaton {
            initial: raw_initial.clone(),
            labels: raw_labels,
            next: raw_next,
            accepting: vec![raw_acc],
        };
        let live = live_states(&temp);

        let mut remap = vec![u32::MAX; raw_n];
        let mut labels = Vec::new();
        let mut accepting = Vec::new();
        for q in 0..raw_n {
            if reachable[q] && live[q] {
                remap[q] = labels.len() as u32;
                labels.push(temp.labels[q].clone());
                accepting.push(temp.accepting[0][q]);
            }
        }
        let initial: Vec<u32> = raw_initial
            .into_iter()
            .filter_map(|q| {
                let r = remap[q as usize];
                (r != u32::MAX).then_some(r)
            })
            .collect();
        let mut next = vec![Vec::new(); labels.len()];
        for q in 0..raw_n {
            let rq = remap[q];
            if rq == u32::MAX {
                continue;
            }
            let succs = &mut next[rq as usize];
            for &v in &temp.next[q] {
                let rv = remap[v as usize];
                if rv != u32::MAX {
                    succs.push(rv);
                }
            }
            succs.sort_unstable();
            succs.dedup();
        }
        let nba = Self { initial, labels, next, accepting };
        nba.minimize_bisim()
    }

    /// Collapses strongly bisimilar states (same canonical literals, same acceptance bit, and
    /// identical set of successor equivalence classes). Exact language preservation.
    fn minimize_bisim(self) -> Self {
        let n = self.labels.len();
        if n <= 1 {
            return self;
        }
        // Initial partition by `(accepting, canonical sorted literals)`.
        type LitKey = (bool, u32, bool, Option<bool>);
        let mut init_map: HashMap<(bool, Vec<LitKey>), u32> = HashMap::new();
        let mut class = vec![0u32; n];
        for q in 0..n {
            let mut key_lits: Vec<LitKey> = self.labels[q]
                .iter()
                .map(|l| (l.atom.step, l.atom.pred, l.positive, l.stutter))
                .collect();
            key_lits.sort_unstable();
            key_lits.dedup();
            let next_id = init_map.len() as u32;
            let cid = *init_map.entry((self.accepting[q], key_lits)).or_insert(next_id);
            class[q] = cid;
        }
        let mut num_classes = init_map.len();

        // Partition refinement until fixpoint.
        loop {
            let mut sig_map: HashMap<(u32, Vec<u32>), u32> = HashMap::new();
            let mut next_class = vec![0u32; n];
            for q in 0..n {
                let mut succ_classes: Vec<u32> =
                    self.next[q].iter().map(|&v| class[v as usize]).collect();
                succ_classes.sort_unstable();
                succ_classes.dedup();
                let next_id = sig_map.len() as u32;
                let cid = *sig_map.entry((class[q], succ_classes)).or_insert(next_id);
                next_class[q] = cid;
            }
            let new_num = sig_map.len();
            class = next_class;
            if new_num == num_classes {
                break;
            }
            num_classes = new_num;
        }

        if num_classes == n {
            return self;
        }

        let mut rep = vec![usize::MAX; num_classes];
        for (q, &c) in class.iter().enumerate() {
            if rep[c as usize] == usize::MAX {
                rep[c as usize] = q;
            }
        }
        let labels: Vec<Vec<Literal>> = rep.iter().map(|&q| self.labels[q].clone()).collect();
        let accepting: Vec<bool> = rep.iter().map(|&q| self.accepting[q]).collect();
        let mut initial: Vec<u32> = self.initial.iter().map(|&q| class[q as usize]).collect();
        initial.sort_unstable();
        initial.dedup();
        let next: Vec<Vec<u32>> = rep
            .iter()
            .map(|&q| {
                let mut succs: Vec<u32> = self.next[q].iter().map(|&v| class[v as usize]).collect();
                succs.sort_unstable();
                succs.dedup();
                succs
            })
            .collect();
        Self { initial, labels, next, accepting }
    }

    /// True iff every cyclic SCC of this NBA is either wholly accepting or wholly rejecting.
    /// When true, Miyano–Hayashi breakpoint complementation is exact.
    pub(crate) fn is_weak(&self) -> bool {
        let sccs = tarjan_static(self.labels.len(), &self.next);
        for scc in &sccs {
            let has_cycle = match scc.as_slice() {
                [q] => self.next[*q as usize].contains(q),
                _ => true,
            };
            if !has_cycle {
                continue;
            }
            let first = self.accepting[scc[0] as usize];
            if scc.iter().any(|&q| self.accepting[q as usize] != first) {
                return false;
            }
        }
        true
    }
}

/// Abstract on-the-fly product system searched for a fair accepting lasso.
pub(crate) trait FairSystem {
    /// Initial product node IDs.
    fn roots(&mut self) -> Result<Vec<u32>, Error>;
    /// Ensures node `n` is expanded and returns its `(successor_node, edge_tag)` list.
    fn expand(&mut self, n: u32) -> Result<&[(u32, u32)], Error>;
    /// Already-expanded successors of `n`.
    fn successors(&self, n: u32) -> &[(u32, u32)];
    /// Number of Büchi acceptance sets (may be 0).
    fn num_accepting_sets(&self) -> usize;
    /// Whether node `n` belongs to acceptance set `set`.
    fn is_accepting(&self, set: usize, n: u32) -> bool;
    /// Number of fairness constraints (weak or strong).
    fn num_fair(&self) -> usize;
    fn fair_is_strong(&self, idx: usize) -> bool;
    fn fair_enabled(&self, idx: usize, n: u32) -> bool;
    fn fair_taken(&self, idx: usize, from: u32, edge_tag: u32) -> bool;
    /// Concrete visible graph state ID corresponding to product node `n`.
    fn visible_state(&self, n: u32) -> u32;
}

#[derive(Clone, Copy)]
struct Mark {
    index: u32,
    low: u32,
    on_stack: bool,
}

struct Marks {
    dense: Vec<Option<Mark>>,
    sparse: Option<HashMap<u32, Mark>>,
    counter: u32,
}

impl Marks {
    fn dense() -> Self {
        Self { dense: Vec::new(), sparse: None, counter: 0 }
    }

    fn sparse() -> Self {
        Self { dense: Vec::new(), sparse: Some(HashMap::new()), counter: 0 }
    }

    fn get(&self, n: u32) -> Option<Mark> {
        match &self.sparse {
            Some(m) => m.get(&n).copied(),
            None => self.dense.get(n as usize).copied().flatten(),
        }
    }

    fn visit(&mut self, n: u32) {
        let index = self.counter;
        self.counter += 1;
        let mark = Mark { index, low: index, on_stack: true };
        match &mut self.sparse {
            Some(m) => {
                m.insert(n, mark);
            }
            None => {
                if self.dense.len() <= n as usize {
                    self.dense.resize(n as usize + 1, None);
                }
                self.dense[n as usize] = Some(mark);
            }
        }
    }

    fn lower(&mut self, n: u32, low: u32) {
        let mark = match &mut self.sparse {
            Some(m) => m.get_mut(&n).expect("marked"),
            None => self.dense[n as usize].as_mut().expect("marked"),
        };
        mark.low = mark.low.min(low);
    }

    fn leave(&mut self, n: u32) {
        let mark = match &mut self.sparse {
            Some(m) => m.get_mut(&n).expect("marked"),
            None => self.dense[n as usize].as_mut().expect("marked"),
        };
        mark.on_stack = false;
    }
}

/// Runs Tarjan SCC + Emerson–Lei fairness search on `sys`, returning the shortest visible-state
/// lasso `(states, back_to)` of an accepting fair cycle, if one exists.
pub(crate) fn find_fair_lasso<S: FairSystem>(
    sys: &mut S,
) -> Result<Option<(Vec<u32>, usize)>, Error> {
    let roots = sys.roots()?;
    if roots.is_empty() {
        return Ok(None);
    }
    let mut marks = Marks::dense();
    let mut candidates: Vec<Vec<u32>> = Vec::new();
    for &root in &roots {
        if marks.get(root).is_none() {
            tarjan_on_fly(sys, root, None, &mut marks, &mut |sys, scc| {
                if scc_accepting(sys, &scc) {
                    candidates.push(scc);
                }
                Ok(false)
            })?;
        }
    }
    let mut fair_sccs: Vec<Vec<u32>> = Vec::new();
    for scc in candidates {
        if let Some(fair_scc) = fair_component(sys, scc)? {
            fair_sccs.push(fair_scc);
        }
    }
    if fair_sccs.is_empty() {
        return Ok(None);
    }
    // Find the fair component nearest to `roots`.
    let mut owner: HashMap<u32, usize> = HashMap::new();
    for (k, scc) in fair_sccs.iter().enumerate() {
        for &n in scc {
            owner.insert(n, k);
        }
    }
    let prefix_to_nearest = bfs_path(sys, &roots, |n| owner.contains_key(&n));
    let target_k = owner[prefix_to_nearest.last().expect("reachable")];
    let component = &fair_sccs[target_k];
    Ok(Some(extract_lasso(sys, &roots, component)))
}

fn scc_accepting<S: FairSystem>(sys: &S, component: &[u32]) -> bool {
    let has_cycle = match component {
        [n] => sys.successors(*n).iter().any(|&(m, _)| m == *n),
        _ => true,
    };
    if !has_cycle {
        return false;
    }
    (0..sys.num_accepting_sets()).all(|set| component.iter().any(|&n| sys.is_accepting(set, n)))
}

type SccVisitor<'a, S> = &'a mut dyn FnMut(&mut S, Vec<u32>) -> Result<bool, Error>;

fn tarjan_on_fly<S: FairSystem>(
    sys: &mut S,
    root: u32,
    within: Option<&[u32]>,
    marks: &mut Marks,
    emit: SccVisitor<'_, S>,
) -> Result<bool, Error> {
    let inside = |m: u32| within.is_none_or(|w| w.binary_search(&m).is_ok());
    let mut stack: Vec<u32> = Vec::new();
    let mut calls: Vec<(u32, usize)> = Vec::new();
    marks.visit(root);
    let _ = sys.expand(root)?;
    stack.push(root);
    calls.push((root, 0));

    while let Some((n, ei)) = calls.last_mut() {
        let n = *n;
        let next_m = sys.successors(n).get(*ei).map(|&(m, _)| m);
        if let Some(m) = next_m {
            *ei += 1;
            if !inside(m) {
                continue;
            }
            match marks.get(m) {
                None => {
                    marks.visit(m);
                    let _ = sys.expand(m)?;
                    stack.push(m);
                    calls.push((m, 0));
                }
                Some(mark) if mark.on_stack => marks.lower(n, mark.index),
                Some(_) => {}
            }
        } else {
            calls.pop();
            let mark = marks.get(n).expect("marked");
            if let Some(&(parent, _)) = calls.last() {
                marks.lower(parent, mark.low);
            }
            if mark.low == mark.index {
                let mut component = Vec::new();
                loop {
                    let m = stack.pop().expect("on stack");
                    marks.leave(m);
                    component.push(m);
                    if m == n {
                        break;
                    }
                }
                component.sort_unstable();
                if emit(sys, component)? {
                    return Ok(true);
                }
            }
        }
    }
    Ok(false)
}

fn fair_component<S: FairSystem>(
    sys: &mut S,
    component: Vec<u32>,
) -> Result<Option<Vec<u32>>, Error> {
    if !scc_accepting(sys, &component) {
        return Ok(None);
    }
    let mut steps: Vec<(u32, u32, u32)> = Vec::new();
    for &n in &component {
        for &(m, e) in sys.successors(n) {
            if component.binary_search(&m).is_ok() {
                steps.push((n, m, e));
            }
        }
    }
    if steps.is_empty() {
        return Ok(None);
    }
    for f in 0..sys.num_fair() {
        let taken = steps.iter().any(|&(n, _, e)| sys.fair_taken(f, n, e));
        if taken {
            continue;
        }
        let any_enabled = component.iter().any(|&n| sys.fair_enabled(f, n));
        if !any_enabled {
            continue;
        }
        if !sys.fair_is_strong(f) {
            // Weak fairness: needs at least one disabled state in the SCC.
            if component.iter().any(|&n| !sys.fair_enabled(f, n)) {
                continue;
            }
            return Ok(None);
        }
        // Strong fairness (Emerson–Lei): remove all enabled states and recurse on inner SCCs.
        let rest: Vec<u32> =
            component.iter().copied().filter(|&n| !sys.fair_enabled(f, n)).collect();
        let mut marks = Marks::sparse();
        let mut found = None;
        for &root in &rest {
            if marks.get(root).is_none()
                && tarjan_on_fly(sys, root, Some(&rest), &mut marks, &mut |sys, inner| {
                    found = fair_component(sys, inner)?;
                    Ok(found.is_some())
                })?
            {
                break;
            }
        }
        return Ok(found);
    }
    Ok(Some(component))
}

fn bfs_path<S: FairSystem>(sys: &S, roots: &[u32], goal: impl Fn(u32) -> bool) -> Vec<u32> {
    let mut parent: HashMap<u32, u32> = HashMap::new();
    let mut queue = VecDeque::new();
    for &r in roots {
        if parent.insert(r, r).is_none() {
            queue.push_back(r);
        }
    }
    while let Some(n) = queue.pop_front() {
        if goal(n) {
            let mut path = vec![n];
            let mut at = n;
            while parent[&at] != at {
                at = parent[&at];
                path.push(at);
            }
            path.reverse();
            return path;
        }
        for &(m, _) in sys.successors(n) {
            if let std::collections::hash_map::Entry::Vacant(slot) = parent.entry(m) {
                slot.insert(n);
                queue.push_back(m);
            }
        }
    }
    unreachable!("fair component is reachable from roots")
}

fn walk_to_edge<S: FairSystem>(
    sys: &S,
    from: u32,
    component: &[u32],
    accepts: impl Fn(u32, u32, u32) -> bool,
) -> (Vec<u32>, Vec<(u32, u32, u32)>) {
    let mut parent: HashMap<u32, (u32, u32)> = HashMap::new();
    let mut queue = VecDeque::new();
    parent.insert(from, (from, u32::MAX));
    queue.push_back(from);
    while let Some(n) = queue.pop_front() {
        for &(m, e) in sys.successors(n) {
            if component.binary_search(&m).is_err() {
                continue;
            }
            if accepts(n, m, e) {
                let mut nodes = Vec::new();
                let mut edges = Vec::new();
                let mut at = n;
                while at != from {
                    let (prev, pe) = parent[&at];
                    nodes.push(at);
                    edges.push((prev, at, pe));
                    at = prev;
                }
                nodes.reverse();
                edges.reverse();
                nodes.push(m);
                edges.push((n, m, e));
                return (nodes, edges);
            }
            if let std::collections::hash_map::Entry::Vacant(slot) = parent.entry(m) {
                slot.insert((n, e));
                queue.push_back(m);
            }
        }
    }
    unreachable!("target edge exists in fair SCC")
}

fn extract_lasso<S: FairSystem>(sys: &S, roots: &[u32], component: &[u32]) -> (Vec<u32>, usize) {
    let prefix = bfs_path(sys, roots, |n| component.binary_search(&n).is_ok());
    let entry = *prefix.last().expect("entry");
    let mut cycle_nodes = vec![entry];
    let mut cycle_edges: Vec<(u32, u32, u32)> = Vec::new();

    for set in 0..sys.num_accepting_sets() {
        if !cycle_nodes.iter().any(|&n| sys.is_accepting(set, n)) {
            let at = *cycle_nodes.last().expect("node");
            let (nodes, edges) =
                walk_to_edge(sys, at, component, |_, m, _| sys.is_accepting(set, m));
            cycle_nodes.extend(nodes);
            cycle_edges.extend(edges);
        }
    }

    for f in 0..sys.num_fair() {
        if sys.fair_is_strong(f) {
            continue;
        }
        let sat = cycle_nodes.iter().any(|&n| !sys.fair_enabled(f, n))
            || cycle_edges.iter().any(|&(n, _, e)| sys.fair_taken(f, n, e));
        if !sat {
            let at = *cycle_nodes.last().expect("node");
            let (nodes, edges) = walk_to_edge(sys, at, component, |n, m, e| {
                !sys.fair_enabled(f, m) || sys.fair_taken(f, n, e)
            });
            cycle_nodes.extend(nodes);
            cycle_edges.extend(edges);
        }
    }

    let at = *cycle_nodes.last().expect("node");
    if cycle_edges.is_empty() || at != entry {
        let (nodes, edges) = walk_to_edge(sys, at, component, |_, m, _| m == entry);
        cycle_nodes.extend(nodes);
        cycle_edges.extend(edges);
    }

    loop {
        let mut extended = false;
        for f in 0..sys.num_fair() {
            if !sys.fair_is_strong(f) {
                continue;
            }
            if !cycle_nodes.iter().any(|&n| sys.fair_enabled(f, n)) {
                continue;
            }
            if cycle_edges.iter().any(|&(n, _, e)| sys.fair_taken(f, n, e)) {
                continue;
            }
            let at = *cycle_nodes.last().expect("node");
            let (nodes, edges) =
                walk_to_edge(sys, at, component, |n, _, e| sys.fair_taken(f, n, e));
            cycle_nodes.extend(nodes);
            cycle_edges.extend(edges);
            let now = *cycle_nodes.last().expect("node");
            if now != entry {
                let (bn, be) = walk_to_edge(sys, now, component, |_, m, _| m == entry);
                cycle_nodes.extend(bn);
                cycle_edges.extend(be);
            }
            extended = true;
        }
        if !extended {
            break;
        }
    }

    let mut states: Vec<u32> = Vec::new();
    for &n in &prefix {
        let s = sys.visible_state(n);
        if states.last() != Some(&s) {
            states.push(s);
        }
    }
    let back_to = states.len() - 1;
    for &n in &cycle_nodes[1..] {
        let s = sys.visible_state(n);
        if states.last() != Some(&s) {
            states.push(s);
        }
    }
    if states.len() - 1 > back_to && states.last() == Some(&states[back_to]) {
        states.pop();
    }
    shortest(&mut states, back_to)
}
