//! Range types, checked on every state found and on the constants. RFD0001: "a range is
//! checked where types are checked at run time: on every reached state, the way TLC checks
//! `TypeOK`." A field whose type holds a range, at any depth, must hold only values within
//! it, and so must a constant. A field whose type holds none is never looked at.

use spock_ir::{ConstId, Program, Ty, Type, TypeDef, TypeDefKind, TypeId};

use crate::{
    layout::Layout,
    order::{data_of, int_of},
    rt::Error,
    store::Store,
    word::Word,
};

/// What to check in a value of a type: only the parts that can hold a range.
enum Plan {
    /// An integer within `lo..=hi`.
    Range(i64, i64),
    /// A value of a named type, checked by the type's plan. Types can be recursive.
    Def(TypeId),
    /// A tuple's components that need checking.
    Fields(Vec<(usize, Plan)>),
    /// Every element of a set or a sequence.
    Elements(Box<Plan>),
    /// Every key and every value of a map. At least one of the two needs checking.
    Map(Option<Box<Plan>>, Option<Box<Plan>>),
}

/// What to check in a value of a named type.
enum DefPlan {
    /// The struct's fields that need checking.
    Struct(Vec<(usize, Plan)>),
    /// For each constructor, its payload's fields that need checking.
    Variant(Vec<Vec<(usize, Plan)>>),
}

/// What to check in a field of the state, in its slots.
enum Check {
    /// A field in one slot.
    Slot(usize, Plan),
    /// A map with a slot per key. Its keys are its key type's values, so only its values may
    /// need checking, in the slots that hold one.
    Slots(std::ops::Range<usize>, Option<Plan>),
}

/// The checks of a model's state.
pub(crate) struct TypeChecks {
    /// Each state field whose type holds a range: its index, the name a violation is
    /// reported by, and what to check.
    fields: Vec<(usize, String, Check)>,
    /// Each constant whose declared type holds a range, by index, with what to check.
    consts: Vec<(usize, Plan)>,
    /// The plan of each named type that holds a range, by type id.
    defs: Vec<Option<DefPlan>>,
}

impl TypeChecks {
    /// The checks of `program`'s state, laid out by `layout`, with `bound` the value of each
    /// range bound.
    pub(crate) fn new(
        program: &Program,
        layout: &Layout,
        bound: impl Fn(ConstId) -> i64,
    ) -> TypeChecks {
        // A named type holds a range if one of its fields' types does. Types refer to each
        // other and to themselves, so this grows until nothing changes.
        let mut holds = vec![false; program.types.len()];
        loop {
            let mut changed = false;
            for (i, def) in program.types.iter().enumerate() {
                if !holds[i] && field_types(def).any(|ty| holds_range(program, ty, &holds)) {
                    holds[i] = true;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        let planner = Planner { program, holds, bound };
        let defs = program
            .types
            .iter()
            .enumerate()
            .map(|(i, def)| planner.holds[i].then(|| planner.def(def)))
            .collect();
        let state = &program.def(program.state).name;
        let fields = program.state_fields().iter().enumerate().filter_map(|(i, field)| {
            let name = format!("{state}.{}: {}", field.name, program.show(field.ty));
            let slot = layout.fields[i].slot as usize;
            let check = match (planner.plan(field.ty)?, layout.fields[i].keys) {
                (Plan::Map(_, values), Some(_)) => {
                    Check::Slots(slot..slot + layout.width(i), values.map(|p| *p))
                }
                (plan, _) => Check::Slot(slot, plan),
            };
            Some((i, name, check))
        });
        let consts = program.consts.iter().enumerate();
        let consts = consts.filter_map(|(i, c)| planner.plan(c.ty).map(|plan| (i, plan)));
        TypeChecks { fields: fields.collect(), consts: consts.collect(), defs }
    }

    /// Fails at the first constant whose value, in `values`, is outside its declared type.
    pub(crate) fn constants(
        &self,
        program: &Program,
        store: &Store,
        values: &[Word],
    ) -> Result<(), Error> {
        match self.consts.iter().find(|(i, plan)| !self.holds(store, values[*i], plan)) {
            Some((i, _)) => {
                let c = &program.consts[*i];
                let message =
                    format!("the constant {} is outside its type {}", c.name, program.show(c.ty));
                Err(Error::new(message).at(c.span))
            }
            None => Ok(()),
        }
    }

    /// The name of the first of `state`'s fields that holds a value outside its type. With a
    /// `parent`, a state the search explores and so within its types, a slot that holds the
    /// parent's word holds the parent's value, and isn't checked again.
    pub(crate) fn failing(
        &self,
        store: &Store,
        state: &[Word],
        parent: Option<&[Word]>,
    ) -> Option<&str> {
        let mut fields = self.fields.iter();
        fields
            .find(|(_, _, check)| !self.passes(store, state, parent, check))
            .map(|(_, name, _)| &**name)
    }

    /// The name of the first field that holds a value outside its type, in a state whose map
    /// fields in `overflow` hold a key outside their slots, and so outside their key type.
    pub(crate) fn overflowing(
        &self,
        store: &Store,
        state: &[Word],
        overflow: &[Option<Word>],
    ) -> Option<&str> {
        let mut fields = self.fields.iter();
        fields
            .find(|(i, _, check)| overflow[*i].is_some() || !self.passes(store, state, None, check))
            .map(|(_, name, _)| &**name)
    }

    fn passes(
        &self,
        store: &Store,
        state: &[Word],
        parent: Option<&[Word]>,
        check: &Check,
    ) -> bool {
        let changed = |slot: usize| parent.is_none_or(|parent| parent[slot] != state[slot]);
        match check {
            Check::Slot(slot, plan) => !changed(*slot) || self.holds(store, state[*slot], plan),
            Check::Slots(slots, values) => values.as_ref().is_none_or(|plan| {
                let mut held = slots.clone().filter(|j| changed(*j) && state[*j] != Word::ABSENT);
                match plan {
                    Plan::Range(lo, hi) => held.all(|j| match state[j].as_small() {
                        Some(n) => (*lo..=*hi).contains(&n),
                        None => self.holds(store, state[j], plan),
                    }),
                    _ => held.all(|j| self.holds(store, state[j], plan)),
                }
            }),
        }
    }

    fn holds(&self, store: &Store, w: Word, plan: &Plan) -> bool {
        match plan {
            Plan::Range(lo, hi) => (*lo..=*hi).contains(&int_of(store, w)),
            Plan::Def(id) => match self.defs[id.index()].as_ref().expect("a plan for the type") {
                DefPlan::Struct(fields) => self.all(store, store.words(w), fields),
                DefPlan::Variant(ctors) => {
                    let (ctor, fields) = data_of(store, w);
                    self.all(store, fields, &ctors[ctor.index() as usize])
                }
            },
            Plan::Fields(fields) => self.all(store, store.words(w), fields),
            Plan::Elements(plan) => store.words(w).iter().all(|x| self.holds(store, *x, plan)),
            Plan::Map(keys, values) => {
                let pairs = store.words(w).as_chunks::<2>().0;
                let ok = |w: Word, plan: &Option<Box<Plan>>| {
                    plan.as_ref().is_none_or(|plan| self.holds(store, w, plan))
                };
                pairs.iter().all(|[k, v]| ok(*k, keys) && ok(*v, values))
            }
        }
    }

    fn all(&self, store: &Store, words: &[Word], fields: &[(usize, Plan)]) -> bool {
        fields.iter().all(|(i, plan)| self.holds(store, words[*i], plan))
    }
}

/// The types of a named type's fields, over all its constructors.
fn field_types(def: &TypeDef) -> Box<dyn Iterator<Item = Ty> + '_> {
    match &def.kind {
        TypeDefKind::Atoms(_) | TypeDefKind::Abstract => Box::new(std::iter::empty()),
        TypeDefKind::Struct(fields) => Box::new(fields.iter().map(|f| f.ty)),
        TypeDefKind::Variant(ctors) => {
            Box::new(ctors.iter().flat_map(|c| c.fields.iter().map(|f| f.ty)))
        }
    }
}

/// Whether a value of `ty` can hold a range, given which named types can.
fn holds_range(program: &Program, ty: Ty, holds: &[bool]) -> bool {
    match program.ty(ty) {
        Type::Bool
        | Type::Int
        | Type::Nat
        | Type::BitVec(_)
        | Type::Float(_)
        | Type::Rational
        | Type::Char
        | Type::String => false,
        Type::Range { .. } => true,
        Type::Def(id) => holds[id.index()],
        Type::Set(t) | Type::Seq(t) => holds_range(program, *t, holds),
        Type::Map(k, v) => holds_range(program, *k, holds) || holds_range(program, *v, holds),
        Type::Tuple(items) => items.iter().any(|t| holds_range(program, *t, holds)),
    }
}

struct Planner<'p, B> {
    program: &'p Program,
    /// Which named types hold a range.
    holds: Vec<bool>,
    bound: B,
}

impl<B: Fn(ConstId) -> i64> Planner<'_, B> {
    /// What to check in a value of `ty`, if anything.
    fn plan(&self, ty: Ty) -> Option<Plan> {
        match self.program.ty(ty) {
            // A `Nat` is never negative by construction (`Builtin::ToNat`), so there's nothing
            // to check on a state.
            Type::Bool
            | Type::Int
            | Type::Nat
            | Type::BitVec(_)
            | Type::Float(_)
            | Type::Rational
            | Type::Char
            | Type::String => None,
            Type::Range { lo, hi } => Some(Plan::Range((self.bound)(*lo), (self.bound)(*hi))),
            Type::Def(id) => self.holds[id.index()].then_some(Plan::Def(*id)),
            Type::Set(t) | Type::Seq(t) => self.plan(*t).map(|p| Plan::Elements(Box::new(p))),
            Type::Map(k, v) => {
                let (keys, values) = (self.plan(*k), self.plan(*v));
                (keys.is_some() || values.is_some())
                    .then(|| Plan::Map(keys.map(Box::new), values.map(Box::new)))
            }
            Type::Tuple(items) => {
                let fields = self.fields(items.iter().copied());
                (!fields.is_empty()).then_some(Plan::Fields(fields))
            }
        }
    }

    /// The fields among `tys` that need checking, with their indexes.
    fn fields(&self, tys: impl Iterator<Item = Ty>) -> Vec<(usize, Plan)> {
        tys.enumerate().filter_map(|(i, ty)| self.plan(ty).map(|p| (i, p))).collect()
    }

    fn def(&self, def: &TypeDef) -> DefPlan {
        match &def.kind {
            TypeDefKind::Struct(fields) => {
                DefPlan::Struct(self.fields(fields.iter().map(|f| f.ty)))
            }
            TypeDefKind::Variant(ctors) => DefPlan::Variant(
                ctors.iter().map(|c| self.fields(c.fields.iter().map(|f| f.ty))).collect(),
            ),
            TypeDefKind::Atoms(_) | TypeDefKind::Abstract => {
                unreachable!("atoms hold no range")
            }
        }
    }
}
