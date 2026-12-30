//! What a check reports, and how it is asked for (RFD0004).

use std::time::Duration;

use serde::{Deserialize, Serialize};

pub use spock_ir::Value;
use spock_ir::{ActionId, Program, Span, Ty, Type, TypeDef, TypeDefKind, TypeId};

use crate::{
    layout::Layout,
    order::{data_of, int_of},
    store::Store,
    word::Word,
};

/// How an error's message starts when the engine itself failed (a panic), rather than the model.
pub(crate) const ENGINE_FAILED: &str = "the engine failed";

pub struct Options {
    pub workers: usize,
    /// Print a line to stderr after each level that took the search past another second.
    pub progress: bool,
    /// Stop with an error once this many distinct states are found.
    pub max_distinct: Option<u64>,
    /// Stop with an error once this many states are generated (issue #29).
    pub max_generated: Option<u64>,
    /// Cooperative wall-time budget per explicit search, including compilation.
    /// Polled during initialization and BFS, never a hard process deadline.
    pub max_duration: Option<Duration>,
    /// Stop cleanly with `"Out of available memory"` if this process's physical footprint
    /// exceeds this many bytes (in addition to the automatic host available-RAM safety floor).
    pub max_memory_bytes: Option<u64>,
    /// Cone-of-influence dead-field projection for safety + deadlock models.
    /// Reduces distinct states while preserving exact safety/deadlock verdicts and replaying
    /// genuine concrete counterexamples on violation.
    pub coi: bool,
    /// Safety + deadlock BFS Ample-Set Partial-Order Reduction (C0/C1/C2/C3-BFS proviso).
    pub por: bool,
    /// Opt-in type-driven automatic symmetry reduction (`infer_symmetric_atom_types`,
    /// mechanized in `TypedTLA.symmetry_quotient_safety_iff`). Default `false` to preserve
    /// exact unreduced `distinct` counts unless explicitly enabled.
    pub auto_symmetry: bool,
}

impl Default for Options {
    fn default() -> Self {
        let workers = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(1);
        Self {
            workers,
            progress: false,
            max_distinct: None,
            max_generated: None,
            max_duration: None,
            max_memory_bytes: None,
            coi: true,
            por: true,
            auto_symmetry: false,
        }
    }
}

impl Options {
    /// Exact unreduced BFS (`coi: false, por: false`), for 1:1 TLC state-count parity.
    pub fn exact() -> Self {
        Self { coi: false, por: false, ..Self::default() }
    }
}

/// What a check found. It serializes, so a cache can keep it (RFD0002).
#[derive(Debug, Serialize, Deserialize)]
pub struct Report {
    pub distinct: u64,
    pub generated: u64,
    pub depth: u32,
    pub elapsed: Duration,
    pub outcome: Outcome,
    /// The model's temporal properties with a liveness part the check didn't get to, since it
    /// stopped before (RFD0006): the outcome is about the rest of the model, their other parts
    /// included.
    pub unchecked: Vec<String>,
    /// Examples for successful reachability queries, separate from a failure's trace.
    pub witnesses: Vec<Witness>,
    /// Cumulative distinct states after each completed BFS level (used by `spock_lint` for
    /// equal-depth comparisons when `--max-distinct` stops a search).
    #[serde(default)]
    pub distinct_by_depth: Vec<u64>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Witness {
    pub name: String,
    pub kind: WitnessKind,
    /// One shortest prefix from Init to a qualifying target. Not an infinite fair run.
    pub trace: Vec<State>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum WitnessKind {
    Reachability,
    FairReachability,
}

/// An arm of a decision: the `then` (0) or `else` (1) of an `if` that isn't a `require`, or
/// a `match`'s arm by position. A decision in a function the compiler inlines in several
/// places is one decision, at its place in the source: arms are per location.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct Arm {
    /// The decision: an `if`'s condition, a `match`'s scrutinee.
    pub decision: Span,
    pub kind: ArmKind,
    pub index: u32,
    /// How many arms the decision has.
    pub of: u32,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ArmKind {
    If,
    Match,
}

/// What a `--cover` search found for one goal: an action, a guard, a row of conditions or a
/// MUMCUT point (RFD0016). One type, so no criterion can call a goal unreachable after a
/// search the budget stopped.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Status {
    /// A shortest behavior to it.
    Reached,
    /// No reachable state has it: the search explored every one.
    Unreachable,
    /// No state the model's state or step constraints allow has it, and the search explored
    /// every one; a state past the constraints may.
    UnreachableWithinConstraints,
    /// `--max-distinct` stopped the search first: no behavior to it has `depth` inputs or
    /// fewer, counting the goal's own (the action's step, or a guard's or row's probe), but a
    /// longer one may. The search stops only between BFS levels, so this is exact.
    BudgetExhausted { depth: usize },
}

impl Status {
    pub fn of(reached: bool, complete: bool, constrained: bool, depth: usize) -> Status {
        match (reached, complete, constrained) {
            (true, ..) => Status::Reached,
            (false, true, false) => Status::Unreachable,
            (false, true, true) => Status::UnreachableWithinConstraints,
            (false, false, _) => Status::BudgetExhausted { depth },
        }
    }

    /// The name in a JSON report.
    pub fn as_str(self) -> &'static str {
        match self {
            Status::Reached => "reached",
            Status::Unreachable => "unreachable",
            Status::UnreachableWithinConstraints => "unreachable_within_constraints",
            Status::BudgetExhausted { .. } => "budget_exhausted",
        }
    }

    /// For a terminal, a goal without a behavior; `unreachable` says why it has none.
    pub fn missed(self, unreachable: &str) -> String {
        match self {
            Status::BudgetExhausted { depth } => {
                format!("not reached within the budget (no witness of {depth} inputs or fewer)")
            }
            Status::UnreachableWithinConstraints => {
                "unreachable within the model's constraints".to_string()
            }
            _ => unreachable.to_string(),
        }
    }
}

/// What [`crate::cover_actions`] found (RFD0016): for each action a step of
/// `next` can be named by, a shortest behavior whose last step it takes, and the actions no
/// reachable state takes a step of. Behaviors are in TLC's order: the first such step of the
/// least position, so they are the same on any number of workers.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct Coverage {
    pub witnesses: Vec<(ActionId, Vec<State>)>,
    /// The actions no state found takes a step of: unreachable when `complete`, and not
    /// reached within the budget (`--max-distinct`) when not.
    pub unreachable: Vec<ActionId>,
    /// Whether every reachable state was explored.
    #[serde(default)]
    pub complete: bool,
    /// The levels explored in full: when not `complete`, no witness missing here is
    /// `depth` steps long or shorter.
    #[serde(default)]
    pub depth: usize,
    /// Whether the model has state or step constraints. The search explores only the states
    /// they allow, so an action it never reaches is unreachable within them, not in the
    /// model's own behaviors; every witness is still a behavior of the model.
    #[serde(default)]
    pub constrained: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum Outcome {
    /// Every state was explored and nothing was violated.
    Ok,
    /// The assumption `name` is false: TLA+'s `ASSUME`, checked before the initial states.
    AssumptionViolated { name: String },
    /// `trace` is a shortest behavior to the violating state.
    InvariantViolated { name: String, trace: Vec<State> },
    /// A precondition failed at an actual call, or a postcondition at a return.
    /// The trace reaches the calling state. The result is present only for ensures.
    ContractViolated {
        name: String,
        post: bool,
        span: Option<Span>,
        args: Vec<Value>,
        result: Option<Value>,
        trace: Vec<State>,
    },
    /// A step property is violated by the trace's last step.
    PropertyViolated { name: String, trace: Vec<State> },
    /// A temporal property is false of a behavior: `trace`, then as `ending` says (RFD0006).
    TemporalViolated { name: String, trace: Vec<State>, ending: Ending },
    /// The trace's last state has no successor.
    Deadlock { trace: Vec<State> },
    /// Evaluation failed, at `span` if the engine knows where. `trace` leads to the state
    /// being explored, if any.
    Error { message: String, span: Option<Span>, trace: Vec<State> },
}

impl Outcome {
    /// TLC's exit code for the outcome.
    pub fn exit_code(&self) -> i32 {
        match self {
            Outcome::Ok => 0,
            Outcome::AssumptionViolated { .. } => 10,
            Outcome::Deadlock { .. } => 11,
            Outcome::InvariantViolated { .. } | Outcome::ContractViolated { .. } => 12,
            Outcome::PropertyViolated { .. } | Outcome::TemporalViolated { .. } => 13,
            Outcome::Error { .. } => 150,
        }
    }

    /// Whether the engine failed: a bug in spock, not an answer about the model.
    pub fn is_engine_failure(&self) -> bool {
        matches!(self, Outcome::Error { message, .. } if message.starts_with(ENGINE_FAILED))
    }

    /// Whether the check stopped due to host or configured memory limits (never cached as a
    /// model answer).
    pub fn is_out_of_memory(&self) -> bool {
        matches!(self, Outcome::Error { message, .. } if message == crate::memory::OUT_OF_MEMORY)
    }

    pub fn trace(&self) -> &[State] {
        match self {
            Outcome::Ok | Outcome::AssumptionViolated { .. } => &[],
            Outcome::InvariantViolated { trace, .. }
            | Outcome::PropertyViolated { trace, .. }
            | Outcome::TemporalViolated { trace, .. }
            | Outcome::Deadlock { trace }
            | Outcome::ContractViolated { trace, .. }
            | Outcome::Error { trace, .. } => trace,
        }
    }
}

/// How a behavior that violates a temporal property goes on after its trace.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum Ending {
    /// However it goes on: the trace is an initial state that fails a part of the property
    /// about the first state.
    Prefix,
    /// Its last state stutters forever.
    Stutters,
    /// Its last state steps back to `trace[to]`, by `step`, and it loops forever.
    Back { to: usize, step: State },
    /// A reachable-state diagnostic for a failed branching formula, not a claim that
    /// one behavior by itself refutes the formula.
    Branch,
    /// An initial state that fails a probability property, not a counterexample run.
    Probability,
}

impl Ending {
    /// The index in a trace of `len` states of the state its last steps back to forever: the
    /// last when it stutters.
    pub fn back_to(&self, len: usize) -> Option<usize> {
        match self {
            Ending::Prefix | Ending::Branch | Ending::Probability => None,
            Ending::Stutters => Some(len - 1),
            Ending::Back { to, .. } => Some(*to),
        }
    }
}

/// A state in a trace, and the action that reached it: the innermost action the step reaches
/// through tail calls on `self`, with its arguments after `self`, as TLC names a step by the
/// innermost disjunct it went through. A call on a state another action made belongs to that
/// action's step. None for an initial state.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct State {
    pub action: Option<ActionId>,
    /// The action's arguments after `self`, in order.
    pub args: Vec<Value>,
    /// The fields of the state struct, in declared order.
    pub fields: Vec<Value>,
}

/// The value the word `w`, of type `ty`, is.
pub(crate) fn decode(program: &Program, store: &Store, w: Word, ty: Ty) -> Value {
    decode_with_types(&program.tys, &program.types, store, w, ty)
}

/// Decodes `w` of type `ty` using only the IR type tables (`tys` and `types`), without needing
/// the full [`Program`].
pub(crate) fn decode_with_types(
    tys: &[Type],
    types: &[TypeDef],
    store: &Store,
    w: Word,
    ty: Ty,
) -> Value {
    let all = |words: &[Word], ty: Ty| -> Vec<Value> {
        words.iter().map(|w| decode_with_types(tys, types, store, *w, ty)).collect()
    };
    match &tys[ty.index()] {
        Type::Bool => Value::Bool(w == Word::TRUE),
        Type::Int | Type::Nat | Type::Range { .. } => Value::Int(int_of(store, w)),
        Type::BitVec(_) => Value::BitVec(crate::bitvec::read(store, w)),
        Type::Float(_) => Value::Float(crate::float::read(store, w)),
        Type::Rational => Value::Rational(crate::rational::read(store, w)),
        Type::Char => Value::Char(w.as_char()),
        Type::String => Value::String(crate::text::read_str(store, w)),
        Type::Def(id) => match &types[id.index()].kind {
            TypeDefKind::Atoms(_) | TypeDefKind::Abstract => Value::Atom(*id, w.index()),
            TypeDefKind::Variant(ctors) => {
                let (ctor, fields) = data_of(store, w);
                let decl = &ctors[ctor.index() as usize];
                let fields = fields.as_slice().iter().zip(&decl.fields);
                Value::Ctor(
                    *id,
                    ctor.index(),
                    fields.map(|(w, f)| decode_with_types(tys, types, store, *w, f.ty)).collect(),
                )
            }
            TypeDefKind::Struct(decl) => {
                let fields = store.words(w).iter().zip(decl);
                Value::Struct(
                    *id,
                    fields.map(|(w, f)| decode_with_types(tys, types, store, *w, f.ty)).collect(),
                )
            }
        },
        Type::Set(t) => {
            let mut buf = [Word::FALSE; 56];
            Value::Set(all(crate::rt::set_words(store, w, &mut buf), *t))
        }
        Type::Seq(t) => Value::Seq(all(store.words(w), *t)),
        Type::Map(k, v) => Value::Map(
            store
                .words(w)
                .as_chunks::<2>()
                .0
                .iter()
                .map(|p| {
                    (
                        decode_with_types(tys, types, store, p[0], *k),
                        decode_with_types(tys, types, store, p[1], *v),
                    )
                })
                .collect(),
        ),
        Type::Tuple(tys_inner) => Value::Tuple(
            store
                .words(w)
                .iter()
                .zip(tys_inner)
                .map(|(w, t)| decode_with_types(tys, types, store, *w, *t))
                .collect(),
        ),
    }
}

/// Decodes a single field `field` of the state whose slots are `slots`, returning `None` if
/// `field` is out of range for the state struct.
pub(crate) fn decode_field_with_types(
    tys: &[Type],
    types: &[TypeDef],
    state: TypeId,
    layout: &Layout,
    store: &Store,
    slots: &[Word],
    field: usize,
) -> Option<Value> {
    let TypeDefKind::Struct(fields) = &types.get(state.index())?.kind else {
        return None;
    };
    let f = fields.get(field)?;
    let at = layout.fields.get(field)?;
    if let (Some(keys), Type::Map(k, v)) = (at.keys, &tys[f.ty.index()]) {
        let keys = &layout.domains[keys as usize].keys;
        let held = keys.iter().zip(layout.slots(field, slots)).filter(|(_, w)| **w != Word::ABSENT);
        let pair = |(key, w): (&Word, &Word)| {
            (
                decode_with_types(tys, types, store, *key, *k),
                decode_with_types(tys, types, store, *w, *v),
            )
        };
        Some(Value::Map(held.map(pair).collect()))
    } else {
        Some(decode_with_types(tys, types, store, slots[at.slot as usize], f.ty))
    }
}

/// The fields of the state whose slots, laid out by `layout`, are `slots`.
pub(crate) fn decode_fields(
    program: &Program,
    layout: &Layout,
    store: &Store,
    slots: &[Word],
) -> Vec<Value> {
    decode_overflowing(program, layout, store, slots, &[])
}

/// The fields of a state outside its types: from its slots, except for the map fields that
/// `overflow` holds whole because they hold a key outside their slots.
pub(crate) fn decode_overflowing(
    program: &Program,
    layout: &Layout,
    store: &Store,
    slots: &[Word],
    overflow: &[Option<Word>],
) -> Vec<Value> {
    let fields = program.state_fields().iter().enumerate();
    fields
        .map(|(i, f)| {
            if let Some(Some(map)) = overflow.get(i) {
                return decode(program, store, *map, f.ty);
            }
            let at = layout.fields[i];
            let (Some(keys), Type::Map(k, v)) = (at.keys, program.ty(f.ty)) else {
                return decode(program, store, slots[at.slot as usize], f.ty);
            };
            let keys = &layout.domains[keys as usize].keys;
            let held = keys.iter().zip(layout.slots(i, slots)).filter(|(_, w)| **w != Word::ABSENT);
            let pair = |(key, w): (&Word, &Word)| {
                (decode(program, store, *key, *k), decode(program, store, *w, *v))
            };
            Value::Map(held.map(pair).collect())
        })
        .collect()
}

/// The initial state whose slots are `slots`.
pub(crate) fn decode_state(
    program: &Program,
    layout: &Layout,
    store: &Store,
    slots: &[Word],
) -> State {
    State { action: None, args: Vec::new(), fields: decode_fields(program, layout, store, slots) }
}
