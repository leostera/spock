//! Finding initial states on every core (RFD0004). Every worker runs `init` whole, and its
//! split points (each iteration of an outermost choice, and each emit outside any) are
//! units, each run by the one worker that claims it. Workers reach the same split points in
//! the same order, since `init` reads nothing but constants, so a shared counter hands each
//! unit to exactly one of them. Positions number the states in the order one worker running
//! `init` alone would find them: `(unit << 32) | k` for the `k`th state of a unit.

use std::sync::atomic::{AtomicU64, Ordering};

/// What to do at a split point.
pub(crate) enum Enter {
    Run,
    /// Another worker's unit: go on to the next split point.
    Skip,
    /// Past the first problem found: nothing after it matters.
    Stop,
}

enum Entered {
    /// The iteration is this worker's unit.
    Unit,
    /// An iteration of a loop too small to split, with this many iterations: its inner
    /// choices are split instead, for finer units.
    Through(u64),
}

pub(crate) struct Splitter<'a> {
    /// The next unit to hand out.
    next: &'a AtomicU64,
    /// Units past this one aren't run: a problem was found in it.
    cut: &'a AtomicU64,
    /// Number of workers sharing this splitter.
    workers: u64,
    /// A loop with a choice inside is split only if it and the loops around it have this many
    /// iterations together, so that the units can be spread over the workers.
    min_units: u64,
    /// Split points reached so far.
    points: u64,
    /// Next claimed unit this worker hasn't reached yet, and the exclusive end of its claimed
    /// batch (`batch_next == batch_end` means no claimed units remain).
    batch_next: u64,
    batch_end: u64,
    stack: Vec<Entered>,
    /// The iterations entered inside the unit running, which are part of it.
    inside: u32,
    /// The iterations of the loops passed through, multiplied.
    product: u64,
    /// The unit running, and the states it found so far.
    running: Option<(u64, u64)>,
    /// Each unit this worker ran, with the states it found.
    units: Vec<(u64, u64)>,
}

impl<'a> Splitter<'a> {
    pub fn new(next: &'a AtomicU64, cut: &'a AtomicU64, workers: usize) -> Self {
        let workers = (workers as u64).max(1);
        Splitter {
            next,
            cut,
            workers,
            min_units: 64 * workers,
            points: 0,
            batch_next: 0,
            batch_end: 0,
            stack: Vec::new(),
            inside: 0,
            product: 1,
            running: None,
            units: Vec::new(),
        }
    }

    /// The start of an iteration of a loop with `n` iterations; `nested` if it holds a
    /// choice.
    pub fn enter(&mut self, n: usize, nested: bool) -> Enter {
        if self.running.is_some() {
            self.inside += 1;
            return Enter::Run;
        }
        let n = n as u64;
        if nested && self.product.saturating_mul(n) < self.min_units {
            self.product *= n;
            self.stack.push(Entered::Through(n));
            return Enter::Run;
        }
        // Leaf choices with many iterations claim contiguous batches of unit numbers to
        // amortize atomic contention across workers while keeping exact per-unit ordering.
        let batch = if nested { 1 } else { (n / (self.workers * 16)).clamp(1, 256) };
        let enter = self.claim(batch);
        if matches!(enter, Enter::Run) {
            self.stack.push(Entered::Unit);
        }
        enter
    }

    /// The end of an iteration `enter` ran.
    pub fn leave(&mut self) {
        if self.inside > 0 {
            self.inside -= 1;
            return;
        }
        match self.stack.pop().expect("an iteration entered") {
            Entered::Unit => self.finish(),
            Entered::Through(n) => self.product /= n,
        }
    }

    /// An emit: whether to hand the state on, and its position.
    pub fn emit(&mut self) -> Result<u64, Enter> {
        if self.running.is_none() {
            // An emit outside any unit is a unit of its own.
            match self.claim(1) {
                Enter::Run => {}
                other => return Err(other),
            }
            let pos = self.position();
            self.finish();
            return Ok(pos);
        }
        Ok(self.position())
    }

    /// The position of the state found next, counting it.
    fn position(&mut self) -> u64 {
        let (unit, k) = self.running.as_mut().expect("a unit running");
        assert!(*k < 1 << 32, "a unit of init with more than 2^32 states");
        let pos = (*unit << 32) | *k;
        *k += 1;
        pos
    }

    /// The unit at this split point, if it's this worker's.
    fn claim(&mut self, batch: u64) -> Enter {
        let point = self.points;
        self.points += 1;
        if self.batch_next >= self.batch_end {
            let batch = batch.max(1);
            let start = self.next.fetch_add(batch, Ordering::Relaxed);
            self.batch_next = start;
            self.batch_end = start.saturating_add(batch);
        }
        let ticket = self.batch_next;
        if ticket > self.cut.load(Ordering::Relaxed) {
            return Enter::Stop;
        }
        if point < ticket {
            return Enter::Skip;
        }
        self.batch_next += 1;
        self.running = Some((point, 0));
        Enter::Run
    }

    fn finish(&mut self) {
        let (unit, found) = self.running.take().expect("a unit running");
        self.units.push((unit, found));
    }

    /// A budget stop can end the walk at Emit, before Unsplit finishes its unit.
    /// Include its emissions so the coordinator sees the state that exceeded the cap.
    pub fn into_units(mut self) -> Vec<(u64, u64)> {
        if let Some(unit) = self.running {
            self.units.push(unit);
        }
        self.units
    }

    /// Where a run that failed stopped: in the unit running, before the state it would have
    /// found next; or, outside any unit, before the next split point, which every worker
    /// reaches alike.
    pub fn stop_position(&self) -> u64 {
        match self.running {
            Some((unit, k)) => (unit << 32) | k,
            None => self.points << 32,
        }
    }
}
