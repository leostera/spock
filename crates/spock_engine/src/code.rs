//! The compiled program: register bytecode over words (RFD0004).
//!
//! An action's step tree is code with explicit loops and branches. `Emit` hands a finished
//! state to the search. A yield inside an action that another action called non-tail
//! `Call`s the rest of the caller, a subroutine compiled once. Registers, iterators and
//! builders are never shared by two places in the code, so a subroutine reads the bindings
//! of the loops around the code that called it. A recursive function is a subroutine too,
//! with a frame for each call ([`FnCode`]).

use spock_ir::Span;

use crate::{layout::Layout, types::TypeChecks, word::Word};

pub(crate) type Reg = u32;

/// Static representation domain of a collection operand, derived from Spock's static
/// type system in `compile.rs` and consumed by `vm/native.rs` to eliminate dynamic tag
/// dispatch and emit branchless bitset or zero-overhead slice code.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub(crate) enum SetDom {
    /// Unknown / generic: fall back to dynamic tag dispatch.
    #[default]
    Dynamic,
    /// `Seq<T>` or `Map<K, V>`: never an unboxed small bitset and never `Word::EMPTY_SET`.
    NeverBitset,
    /// `Set<T>` whose elements cannot pack into a small bitset: only `Word::EMPTY_SET` is
    /// unboxed; every non-empty set is a heap `Tag::Set`.
    EmptyOnly,
    /// `Set<Int>` / `Set<Nat>` / `Set<Range>`: small iff `tag == Tag::SmallIntSet`.
    MaybeInt,
    /// `Set<Atom(ty)>` with `|atoms| <= 32` and `ty < 2^24`: unconditionally unboxed
    /// (`SmallAtomSet(ty, mask)` or `Word::EMPTY_SET`), never heap `Tag::Set`.
    /// Soundness mechanized in `TypedTLA.encodeNamedSmallSet_{low32,testBit}`.
    AlwaysAtom(u32),
    /// `Set<Enum(ty)>` (all 0-payload variants, `|variants| <= 32`, `ty < 2^24`):
    /// unconditionally unboxed (`SmallCtorSet(ty, mask)` or `Word::EMPTY_SET`).
    AlwaysCtor(u32),
    /// `Set<Atom(ty)>` with `|atoms| > 32`: may be `SmallAtomSet(ty, _)` or heap `Tag::Set`.
    MaybeAtom(u32),
    /// `Set<Enum(ty)>` with `|variants| > 32`: may be `SmallCtorSet(ty, _)` or heap `Tag::Set`.
    MaybeCtor(u32),
}

impl SetDom {
    /// For `AlwaysAtom(ty)` / `AlwaysCtor(ty)` / `MaybeAtom(ty)` / `MaybeCtor(ty)`, returns
    /// `(elem_base_word, set_hdr_word)` for bits 32..63.
    #[inline]
    pub(crate) const fn named_words(self) -> Option<(u64, u64)> {
        use crate::word::{TAG_SHIFT, Tag};
        match self {
            SetDom::AlwaysAtom(ty) | SetDom::MaybeAtom(ty) => Some((
                ((Tag::Atom as u64) << TAG_SHIFT) | ((ty as u64) << 32),
                ((Tag::SmallAtomSet as u64) << TAG_SHIFT) | ((ty as u64) << 32),
            )),
            SetDom::AlwaysCtor(ty) | SetDom::MaybeCtor(ty) => Some((
                ((Tag::Ctor as u64) << TAG_SHIFT) | ((ty as u64) << 32),
                ((Tag::SmallCtorSet as u64) << TAG_SHIFT) | ((ty as u64) << 32),
            )),
            _ => None,
        }
    }
}

/// Which state code reads: the current one, or the next one, being built or checked.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Src {
    Cur,
    Next,
}

/// A position in the code: an index into the label table while compiling, an instruction
/// index once the code is finished.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) struct Label(pub u32);

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Op1 {
    Not,
    Neg,
    /// The elements of a set or a sequence, or the keys of a map.
    Len,
    Keys,
    Head,
    Tail,
    Elements,
    UnionAll,
    Subsets,
    Min,
    Max,
    /// A constructor value's `Ctor` word.
    CtorOf,
    /// The integer as a `Nat`: itself, an error if it is negative (RFD0018).
    ToNat,
    /// How many subsets the set `a` has, without building them.
    SubsetsLen,
    /// Transitive closure `r+` of a binary relation `Set<(A, A)>` (bitset Warshall for `|V| <= 64`).
    RelClosure,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Op2 {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    Union,
    Intersect,
    Diff,
    /// `a in b`.
    In,
    /// `a <= b` on sets.
    Subset,
    Concat,
    /// `a[b]` of a map.
    Get,
    HasKey,
    Remove,
    /// `a[b]` of a sequence.
    Index,
    Push,
    /// The set `a..=b`.
    Range,
    /// The set `a..b`.
    RangeExcl,
    /// Every map with keys `a` and values in `b`.
    Maps,
    /// The set `a` with the element `b`: `a | {b}`.
    With,
    /// The set `a` without the element `b`: `a - {b}`.
    Without,
    /// How many elements the set `a..=b` has, without building it.
    RangeLen,
    /// How many the set `a..b` has.
    RangeLenExcl,
    /// The `b`-th subset of set `a`, in Spock's canonical set order.
    SubsetAt,
    /// How many elements `maps(a, b)` has, without building it.
    MapsLen,
    /// Reflexive-transitive reachability `r*(b)` from root set `b` over relation `a` (bitset BFS).
    RelReachable,
    /// Relational composition `a.join(b)`: `{(x, z) | (x, y) ∈ a, (y, z) ∈ b}` via linear hash-join.
    RelJoin,
    /// Single-payload constructor `ctor(payload)`: packs unboxed `SmallCtor1` inline when
    /// eligible, falling back to interned `Kind::Data`.
    Ctor1,
    /// Saturating magnitude sum `a + |b|` in `0..=i64::MAX`, or `-1` on overflow. Never errors.
    AddMag,
    /// Saturating magnitude product `a * max(|b|, 1)` in `1..=i64::MAX`, or `-1` on overflow. Never errors.
    MulMag,
    /// Whether sets `a` and `b` share no element, `(a & b) == {}`, without building `a & b`.
    /// Never errors.
    Disjoint,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Op3 {
    /// A map with `b` mapped to `c`.
    Put,
    /// A sequence with `a[b]` replaced by `c`.
    SetIndex,
    /// The elements `b..c` of a sequence.
    Slice,
    /// The `c`-th map of `maps(a, b)`, in Spock's canonical map order.
    MapAt,
    /// Whether map `a` is in `maps(b, c)`, without building `maps(b, c)`.
    InMaps,
}

/// What a builder makes of the words pushed into it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Build {
    /// Sorted, without duplicates.
    Set,
    Seq,
    /// Keys and values alternating; a key twice is an error.
    Map,
    /// Keys and values alternating, keys sorted and distinct.
    SortedMap,
    Tuple,
    /// A constructor: its `Ctor` word, then its fields.
    Data,
}

impl Build {
    /// The words a builder pushes for `elements` elements: a map's keys and values.
    pub fn words(self, elements: usize) -> usize {
        match self {
            Build::Map | Build::SortedMap => 2 * elements,
            Build::Set | Build::Seq | Build::Tuple | Build::Data => elements,
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub(crate) enum Inst {
    Const {
        dst: Reg,
        w: Word,
    },
    Move {
        dst: Reg,
        src: Reg,
    },
    /// Loads slot `var` of the current state.
    LoadCur {
        dst: Reg,
        var: u32,
    },
    /// Loads slot `var` of the next state.
    LoadNext {
        dst: Reg,
        var: u32,
    },
    /// Stores slot `var` of the next state.
    StoreNext {
        var: u32,
        src: Reg,
    },
    /// Starts building the next state: forgets the maps the last one kept whole.
    Fresh,
    /// The map field `field`'s value at `key`, in the state `src`. An error if the map lacks
    /// the key.
    GetSlot {
        dst: Reg,
        src: Src,
        field: u32,
        key: Reg,
    },
    /// Whether the map field `field` has `key`, in the state `src`.
    HasSlot {
        dst: Reg,
        src: Src,
        field: u32,
        key: Reg,
    },
    /// Sets the next state's map field `field` at `key` to `src`.
    PutSlot {
        field: u32,
        key: Reg,
        src: Reg,
    },
    /// The map field `field` of the state `src`, as a map.
    LoadField {
        dst: Reg,
        src: Src,
        field: u32,
    },
    /// Lays the map `src` out in the next state's map field `field`.
    StoreField {
        field: u32,
        src: Reg,
    },
    /// Writes the `idx`-th map of `maps(keys, vals)` straight into the next state's map
    /// field `field`, without interning the map when `keys` matches the field's slot domain.
    StoreMapAt {
        field: u32,
        keys: Reg,
        vals: Reg,
        idx: Reg,
    },
    /// Copies the map field `field` from the current state into the next one.
    CopyField {
        field: u32,
    },
    Jump {
        to: Label,
    },
    /// Jumps if `cond` is `when`.
    Test {
        cond: Reg,
        when: bool,
        to: Label,
    },
    Call {
        to: Label,
    },
    Ret,
    /// Hands the state being built to the search, copying the slots in `masks[mask]` from
    /// the current state. `sites[site]` says which action made it.
    Emit {
        mask: u32,
        site: u32,
    },
    /// Starts an iteration of a choice in `init`, which may be split among workers: run it
    /// if it is this worker's, or jump to `skip`, which goes on to the next iteration.
    /// `nested` says whether the iteration holds another choice. `iters[it]` is the loop's.
    Split {
        it: u32,
        nested: bool,
        skip: Label,
    },
    /// Ends an iteration that `Split` started.
    Unsplit,
    Fail {
        message: u32,
    },
    /// Iterates over the elements of a set or a sequence, in order.
    IterStart {
        it: u32,
        src: Reg,
    },
    /// Iterates over `lo..=hi` (`inclusive`) or `lo..hi` (`!inclusive`).
    IterRange {
        it: u32,
        lo: Reg,
        hi: Reg,
        inclusive: bool,
    },
    /// Iterates over the indices `0..|vals|^|keys|` of `maps(keys, vals)`.
    IterMaps {
        it: u32,
        keys: Reg,
        vals: Reg,
    },
    /// Iterates over the indices `0..2^|src|` of `src.subsets()`.
    IterSubsets {
        it: u32,
        src: Reg,
    },
    IterNext {
        it: u32,
        dst: Reg,
        done: Label,
    },
    /// Jumps to `to` if the value cached with `epoch` is still good: if the loop over `it`
    /// hasn't started again since.
    Cached {
        epoch: Reg,
        it: u32,
        to: Label,
    },
    /// Caches `src` in `dst`, until the loop over `it` starts again.
    Cache {
        dst: Reg,
        src: Reg,
        epoch: Reg,
        it: u32,
    },
    BuildStart {
        b: u32,
    },
    BuildPush {
        b: u32,
        src: Reg,
    },
    BuildFinish {
        b: u32,
        dst: Reg,
        kind: Build,
    },
    Op1 {
        op: Op1,
        dst: Reg,
        a: Reg,
    },
    Op2 {
        op: Op2,
        dst: Reg,
        a: Reg,
        b: Reg,
    },
    Op3 {
        op: Op3,
        dst: Reg,
        a: Reg,
        b: Reg,
        c: Reg,
    },
    BitVec {
        op: spock_ir::bitvec::BvOp,
        dst: Reg,
        a: Reg,
        b: Option<Reg>,
    },
    Float {
        op: spock_ir::float::FloatOp,
        dst: Reg,
        a: Reg,
        b: Option<Reg>,
    },
    Rational {
        op: spock_ir::RationalOp,
        dst: Reg,
        a: Reg,
        b: Option<Reg>,
    },
    Text {
        op: spock_ir::TextOp,
        dst: Reg,
        a: Reg,
        b: Option<Reg>,
        c: Option<Reg>,
        option_ty: Option<u32>,
    },
    /// A struct's or a tuple's field.
    Field {
        dst: Reg,
        src: Reg,
        index: u32,
    },
    SetField {
        dst: Reg,
        src: Reg,
        index: u32,
        value: Reg,
    },
    /// A field of a constructor's payload.
    Payload {
        dst: Reg,
        src: Reg,
        index: u32,
    },
    /// Calls `functions[func]` with the registers `args[args..]`, one per parameter.
    CallFn {
        func: u32,
        args: u32,
        dst: Reg,
    },
    RetFn {
        src: Reg,
    },
    /// Remembers how deep the subroutine stack is.
    StackMark {
        dst: Reg,
    },
    /// Returns the subroutine stack to a depth `StackMark` remembered.
    StackReset {
        src: Reg,
    },
    /// Marks an arm of a decision (`Code::arms[arm]`) taken during `check_arms`.
    Hit {
        arm: u32,
    },
}

impl Inst {
    /// Compact opcode + sub-operation tag for AFL-style VM edge coverage (`crate::cov`).
    #[inline]
    pub(crate) fn cov_tag(&self) -> u16 {
        use std::hash::{Hash, Hasher};
        let mut h = rustc_hash::FxHasher::default();
        std::mem::discriminant(self).hash(&mut h);
        match *self {
            Inst::Op1 { op, .. } => (op as u8).hash(&mut h),
            Inst::Op2 { op, .. } => (op as u8).hash(&mut h),
            Inst::Op3 { op, .. } => (op as u8).hash(&mut h),
            Inst::BuildFinish { kind, .. } => (kind as u8).hash(&mut h),
            Inst::BitVec { op, .. } => op.hash(&mut h),
            Inst::Float { op, .. } => op.hash(&mut h),
            Inst::Rational { op, .. } => op.hash(&mut h),
            Inst::Text { op, .. } => op.hash(&mut h),
            Inst::Test { when, .. } => when.hash(&mut h),
            _ => {}
        }
        (h.finish() as u16) ^ ((h.finish() >> 16) as u16)
    }

    /// The registers the instruction writes. A `CallFn` also sets its function's parameters,
    /// and a `RetFn` puts back the registers its call saved.
    fn writes(&self) -> impl Iterator<Item = Reg> {
        let (first, second) = match *self {
            Inst::Cache { dst, epoch, .. } => (Some(dst), Some(epoch)),
            other => (other.writes_one(), None),
        };
        first.into_iter().chain(second)
    }

    fn writes_one(&self) -> Option<Reg> {
        match *self {
            Inst::Const { dst, .. }
            | Inst::Move { dst, .. }
            | Inst::LoadCur { dst, .. }
            | Inst::LoadNext { dst, .. }
            | Inst::GetSlot { dst, .. }
            | Inst::HasSlot { dst, .. }
            | Inst::LoadField { dst, .. }
            | Inst::IterNext { dst, .. }
            | Inst::BuildFinish { dst, .. }
            | Inst::Op1 { dst, .. }
            | Inst::Op2 { dst, .. }
            | Inst::Op3 { dst, .. }
            | Inst::BitVec { dst, .. }
            | Inst::Float { dst, .. }
            | Inst::Rational { dst, .. }
            | Inst::Text { dst, .. }
            | Inst::Field { dst, .. }
            | Inst::SetField { dst, .. }
            | Inst::Payload { dst, .. }
            | Inst::CallFn { dst, .. }
            | Inst::StackMark { dst } => Some(dst),
            Inst::StoreNext { .. }
            | Inst::Fresh
            | Inst::PutSlot { .. }
            | Inst::StoreField { .. }
            | Inst::StoreMapAt { .. }
            | Inst::CopyField { .. }
            | Inst::Jump { .. }
            | Inst::Test { .. }
            | Inst::Call { .. }
            | Inst::Ret
            | Inst::Emit { .. }
            | Inst::Split { .. }
            | Inst::Unsplit
            | Inst::Fail { .. }
            | Inst::IterStart { .. }
            | Inst::IterRange { .. }
            | Inst::IterMaps { .. }
            | Inst::IterSubsets { .. }
            | Inst::BuildStart { .. }
            | Inst::BuildPush { .. }
            | Inst::RetFn { .. }
            | Inst::StackReset { .. }
            | Inst::Hit { .. }
            | Inst::Cached { .. } => None,
            Inst::Cache { .. } => unreachable!("Inst::writes takes Cache's two registers"),
        }
    }

    fn labels(&mut self) -> Option<&mut Label> {
        match self {
            Inst::Jump { to } | Inst::Test { to, .. } | Inst::Call { to } => Some(to),
            Inst::IterNext { done, .. } => Some(done),
            Inst::Cached { to, .. } => Some(to),
            Inst::Split { skip, .. } => Some(skip),
            _ => None,
        }
    }
}

/// A compiled check, or walk: where it starts, and the register its value is left in.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Entry {
    pub at: Label,
    pub result: Reg,
}

/// A function the liveness check runs with arguments after its states: a predicate of a
/// state or a step, or a binder's domain (RFD0006).
#[derive(Clone, Debug)]
pub(crate) struct Param {
    pub entry: Entry,
    /// The registers its arguments go in, in order.
    pub params: Vec<Reg>,
}

/// A recursive function: where it starts, its parameters, and what a call saves.
#[derive(Clone, Debug)]
pub(crate) struct FnCode {
    pub at: Label,
    pub params: Vec<Reg>,
    /// The registers, iterators and builders its body uses, which a call saves and restores.
    pub regs: (Reg, Reg),
    pub iters: (u32, u32),
    pub builders: (u32, u32),
}

/// Where a state is emitted: the action whose body yields it, and where that action's
/// arguments are when it does, for naming the steps of a trace.
#[derive(Debug)]
pub(crate) struct Site {
    pub action: u32,
    /// The arguments after `self`.
    pub args: Vec<Arg>,
}

/// Where an argument is at an emit.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Arg {
    Reg(Reg),
    /// The current state, never built as a value.
    Cur,
    /// The state being built.
    Next,
}

/// Failure metadata indexed by the same Fail instruction in native code and the VM.
/// Contract operands are read only on the failing branch, while the frame is live.
pub(crate) enum Failure {
    Message(String),
    Contract { name: String, post: bool, values: Vec<(Reg, spock_ir::Ty)> },
}

#[derive(Default)]
pub(crate) struct Code {
    pub insts: Vec<Inst>,
    /// Where an error at each instruction is reported.
    pub spans: Vec<Span>,
    /// Static collection-representation hints keyed by instruction PC (only populated for
    /// non-`Dynamic` set/seq/map operations, consumed by `vm/native.rs`).
    pub set_doms: std::collections::HashMap<u32, SetDom>,
    pub labels: Vec<u32>,
    pub masks: Vec<Vec<u32>>,
    pub sites: Vec<Site>,
    pub messages: Vec<Failure>,
    pub args: Vec<Reg>,
    pub functions: Vec<FnCode>,
    /// Where each field of the state lives.
    pub layout: Layout,
    /// Registers that hold a constant word: each is set once, when a VM is made, and no
    /// instruction writes it.
    pub consts: Vec<(Reg, Word)>,
    pub regs: u32,
    pub iters: u32,
    pub builders: u32,
    /// For each builder, what it builds if no collection that exists bounds the words its
    /// loops push: a comprehension over a range, which is never built, or over several
    /// binders. The runtime keeps such a set or map within `MAX_ELEMENTS` elements
    /// (`Vm::build_room`). None for a builder that a collection or the code itself bounds.
    pub limited: Vec<Option<Build>>,
    /// The arms of the model's decisions (`if`s that aren't `require`s, and `match`es), when
    /// compiled for `check_arms`, and whether a run has taken each: set by `Inst::Hit` on any
    /// worker, only from false to true.
    pub arms: Vec<crate::report::Arm>,
    pub hits: Vec<std::sync::atomic::AtomicBool>,
    /// The machine code of the finished program (RFD0004, slice 5), initialized either eagerly
    /// or lazily when a tiered search crosses its promotion threshold.
    pub native: std::sync::OnceLock<crate::vm::Native>,
    /// Instruction positions that machine code may start at, for lazy tier-up.
    pub native_entries: Vec<usize>,
    /// Whether this code should be promoted to Cranelift machine code once hot.
    pub wants_native: bool,
    /// Whether `init` iterates over large function/subset spaces (e.g. `IterMaps`) and
    /// should promote to native machine code before running `Search::initial`.
    pub init_heavy: bool,
}

impl Code {
    /// Static collection-representation hint for instruction `pc`, or `SetDom::Dynamic`.
    #[inline]
    pub(crate) fn set_dom(&self, pc: usize) -> SetDom {
        self.set_doms.get(&(pc as u32)).copied().unwrap_or(SetDom::Dynamic)
    }

    /// Compiles machine code for this `Code` if `wants_native` is set and not yet compiled.
    pub(crate) fn promote_native(&self, store: &crate::store::Store) -> crate::rt::Result<()> {
        if !self.wants_native || self.native.get().is_some() {
            return Ok(());
        }
        #[cfg(not(target_family = "wasm"))]
        {
            let built =
                crate::vm::Native::compile(self, &self.native_entries, store).map_err(|e| {
                    crate::rt::Error::new(format!("the engine couldn't make machine code: {e}"))
                })?;
            let _ = self.native.set(built);
            Ok(())
        }
        #[cfg(target_family = "wasm")]
        {
            let _ = store;
            Err(crate::rt::Error::new(
                "wasm can't run machine code made at run time: check with the VM's loop",
            ))
        }
    }

    /// Each arm, and whether a run of this code took it (read after the run).
    pub(crate) fn arm_hits(&self) -> Vec<(crate::report::Arm, bool)> {
        let hits = self.hits.iter().map(|h| h.load(std::sync::atomic::Ordering::Relaxed));
        self.arms.iter().copied().zip(hits).collect()
    }

    /// Replaces labels with the positions they name.
    pub fn resolve(&mut self) {
        let labels = std::mem::take(&mut self.labels);
        for inst in &mut self.insts {
            if let Some(label) = inst.labels() {
                *label = Label(labels[label.0 as usize]);
            }
        }
        self.labels = labels;
        let consts: std::collections::HashSet<Reg> = self.consts.iter().map(|(r, _)| *r).collect();
        let written = self.insts.iter().flat_map(Inst::writes).find(|r| consts.contains(r));
        assert!(written.is_none(), "an instruction writes the constant register {written:?}");
    }

    pub fn pos(&self, label: Label) -> usize {
        self.labels[label.0 as usize] as usize
    }
}

/// Fields of the state: bit `i` for field `i`, the fields past the 63rd sharing bit 63.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Fields(pub u64);

impl Fields {
    pub const NONE: Fields = Fields(0);
    pub const ALL: Fields = Fields(u64::MAX);

    pub fn of(field: usize) -> Fields {
        Fields(1 << field.min(63))
    }

    pub fn meets(self, other: Fields) -> bool {
        self.0 & other.0 != 0
    }
}

/// A predicate the search checks.
#[derive(Clone, Debug)]
pub(crate) struct Predicate {
    pub name: String,
    pub entry: Entry,
    /// The fields of the state it reads, `Fields::ALL` for one on a step. A predicate of one
    /// state that holds in a state holds in a successor that changes none of them, since it
    /// reads nothing else that can differ.
    pub reads: Fields,
}

/// Step properties always run together. The entry stops at the first false value or error.
pub(crate) struct StepProperties {
    pub entry: Entry,
    pub names: Vec<String>,
    /// Register holding the current property number, unnecessary for a single check.
    pub index: Option<Reg>,
}

/// A compiled static ample-set candidate for BFS Partial-Order Reduction.
#[derive(Clone, Copy, Debug)]
pub(crate) struct PorCandidate {
    pub ample: Entry,
    pub guard_disabled: Option<Entry>,
}

/// A compiled model: its code, and the entries the search runs.
pub(crate) struct Compiled {
    pub code: std::sync::Arc<Code>,
    /// The slots in a state: `code.layout`'s.
    pub vars: usize,
    pub init: Entry,
    pub next: Entry,
    /// Checked in this order before the initial states: TLA+'s `ASSUME`s, which read no state.
    pub assumptions: Vec<Predicate>,
    /// Checked in every state found, before the invariants.
    pub types: TypeChecks,
    /// Checked in every state found, in this order.
    pub invariants: Vec<Predicate>,
    /// Checked in every initial state, after the invariants: the parts of temporal properties
    /// about the first state (TLC's implied inits).
    pub initial: Vec<Predicate>,
    /// Checked on every step that changes the state.
    pub step_properties: Option<StepProperties>,
    /// A successor that fails one isn't reached.
    pub constraints: Vec<Predicate>,
    /// A step that fails one isn't taken.
    pub step_constraints: Vec<Predicate>,
    /// The functions the liveness check runs with arguments, by id (RFD0006).
    pub params: std::collections::HashMap<spock_ir::FnId, Param>,
    /// The model's constants, in order.
    pub consts: Vec<Word>,
    /// The model's symmetry, if it has one: then a state's key is its least renaming
    /// (RFD0007). The search makes it once the assumptions hold.
    pub symmetry: Option<crate::symmetry::Symmetry>,
    /// The model's view, if it has one: then a state's key is the 1-word value of `view(state)`
    /// (or `view(least_renaming(state))` under symmetry, RFD0007).
    pub view: Option<Predicate>,
    /// Whether a state without successors is a deadlock.
    pub deadlock: bool,
    /// A state without successors where this holds is not a deadlock.
    pub terminal: Option<Predicate>,
    /// Static ample-set candidates for safety + deadlock BFS POR (`Options::por`).
    pub por_candidates: Vec<PorCandidate>,
    /// Extra state predicates/projections compiled on demand (e.g. witness `--goal` / `--project`).
    pub extra: Vec<Predicate>,
}

impl Compiled {
    /// Whether the seen set stores a separate key after each state (symmetry or view, RFD0007).
    pub(crate) fn keyed(&self) -> bool {
        self.symmetry.is_some() || self.view.is_some()
    }

    /// Number of `Word`s stored per seen-set entry (state + optional key).
    pub(crate) fn entry_words(&self) -> usize {
        if self.view.is_some() {
            self.vars + 1
        } else if self.symmetry.is_some() {
            2 * self.vars
        } else {
            self.vars
        }
    }
}
