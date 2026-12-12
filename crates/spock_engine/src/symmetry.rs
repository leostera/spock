//! Symmetry (RFD0007): renaming the atoms of the model's symmetric types, and the least
//! renaming of a state in spock's order, which is the state's key in the seen set.
//!
//! The group is every combination of a permutation of each type in `symmetry`. A renaming
//! maps each atom of a permuted type through its permutation, re-sorts the sets and maps it
//! changes, and moves the slots of a map field with a slot per key from each key to its
//! renaming. The least renaming is found as TLC finds it: try each permutation, slot by slot,
//! and give up on one as soon as a slot is greater than the least found so far. The order is
//! spock's order on values ([`crate::order`]), never the store's ids, so the key doesn't
//! depend on which worker interned what.

use std::cmp::Ordering;

use rustc_hash::FxHashMap;

use spock_ir::{Program, Ty, Type, TypeDefKind};

use crate::{
    layout::Layout,
    order,
    rt::{Error, Heap},
    word::{Tag, Word},
};

/// The most renamings the engine tries for each state: 9!.
const MAX_RENAMINGS: usize = 362_880;

/// A renaming: for each type, by id, the new index of each of its atoms, if it is permuted.
struct Perm {
    atoms: Vec<Option<Vec<u32>>>,
}

impl Perm {
    fn atom(&self, w: Word) -> Word {
        match &self.atoms[w.type_id() as usize] {
            Some(to) => Word::atom(w.type_id(), to[w.index() as usize]),
            None => w,
        }
    }
}

/// A model's symmetry: its renamings, and where they act on the state.
pub(crate) struct Symmetry {
    /// Every renaming but the identity.
    perms: Vec<Perm>,
    /// For each slot, whether its values can hold a permuted atom.
    renamed: Vec<bool>,
    /// For each renaming, the slot each slot's value comes from: itself, except in a map
    /// field with a slot per key whose keys are renamed.
    sources: Vec<Vec<u32>>,
}

impl Symmetry {
    /// The symmetry of `program`'s model, whose state is laid out by `layout`, if it has
    /// one. `consts` are the constants' values: each must be the same under every renaming.
    pub(crate) fn new(
        program: &Program,
        layout: &Layout,
        heap: &mut Heap,
        consts: &[Word],
    ) -> Result<Option<Symmetry>, Error> {
        let model = &program.model;
        if model.symmetry.is_empty() {
            return Ok(None);
        }
        let mut sizes = vec![None; program.types.len()];
        for id in &model.symmetry {
            let TypeDefKind::Atoms(atoms) = &program.def(*id).kind else {
                unreachable!("spock_ir validates that symmetry lists atom types");
            };
            sizes[id.index()] = Some(atoms.len());
        }
        let count = sizes.iter().flatten().try_fold(1usize, |n, size| {
            (1..=*size).try_fold(n, |n, k| n.checked_mul(k).filter(|n| *n <= MAX_RENAMINGS))
        });
        let Some(count) = count else {
            let message = format!(
                "the symmetry has more than {MAX_RENAMINGS} renamings, more than the engine tries"
            );
            return Err(Error::new(message).at(model.span));
        };
        let mentions = Mentions::new(program, &sizes);
        let generators = generators(&sizes);
        let mut renamer = Renamer::default();
        for (c, value) in program.consts.iter().zip(consts) {
            if !mentions.ty(program, c.ty) {
                continue;
            }
            let changed = generators.iter().any(|g| renamer.value(heap, g, None, *value) != *value);
            if changed {
                let names: Vec<&str> =
                    model.symmetry.iter().map(|id| &*program.def(*id).name).collect();
                let message = format!(
                    "symmetry over {}, but the constant {} isn't the same when its atoms are \
                     renamed",
                    names.join(" and "),
                    c.name
                );
                return Err(Error::new(message).at(c.span));
            }
        }
        // A model without state variables has one state, which no renaming changes.
        if layout.slots == 0 {
            return Ok(None);
        }
        let perms: Vec<Perm> = group(&sizes).filter(|p| !is_identity(p)).collect();
        debug_assert_eq!(perms.len() + 1, count);
        let fields = program.state_fields();
        let mut renamed = vec![false; layout.slots];
        let mut sources: Vec<Vec<u32>> =
            perms.iter().map(|_| (0..layout.slots as u32).collect()).collect();
        for (i, field) in fields.iter().enumerate() {
            let f = layout.fields[i];
            let slots = f.slot as usize..f.slot as usize + layout.width(i);
            let (keys, values) = match (program.ty(field.ty), f.keys) {
                (Type::Map(k, v), Some(_)) => (mentions.ty(program, *k), mentions.ty(program, *v)),
                _ => (false, mentions.ty(program, field.ty)),
            };
            renamed[slots.clone()].fill(values);
            let Some(domain) = f.keys.filter(|_| keys) else { continue };
            let domain = &layout.domains[domain as usize];
            for (perm, sources) in perms.iter().zip(&mut sources) {
                for (k, key) in domain.keys.iter().enumerate() {
                    let to = renamer.value(heap, perm, None, *key);
                    let to = domain.index(heap.store, to).expect("a renamed key is a key");
                    sources[slots.start + to] = (slots.start + k) as u32;
                }
            }
        }
        Ok(Some(Symmetry { perms, renamed, sources }))
    }
}

/// Which types can hold an atom of a permuted type.
struct Mentions {
    /// By type id.
    defs: Vec<bool>,
}

impl Mentions {
    fn new(program: &Program, sizes: &[Option<usize>]) -> Mentions {
        let mut m = Mentions { defs: sizes.iter().map(Option::is_some).collect() };
        // Types refer to each other and to themselves, so this grows until nothing changes.
        loop {
            let mut changed = false;
            for (i, def) in program.types.iter().enumerate() {
                let tys: Vec<Ty> = match &def.kind {
                    TypeDefKind::Atoms(_) | TypeDefKind::Abstract => continue,
                    TypeDefKind::Struct(fields) => fields.iter().map(|f| f.ty).collect(),
                    TypeDefKind::Variant(ctors) => {
                        ctors.iter().flat_map(|c| c.fields.iter().map(|f| f.ty)).collect()
                    }
                };
                if !m.defs[i] && tys.iter().any(|ty| m.ty(program, *ty)) {
                    m.defs[i] = true;
                    changed = true;
                }
            }
            if !changed {
                return m;
            }
        }
    }

    fn ty(&self, program: &Program, ty: Ty) -> bool {
        match program.ty(ty) {
            Type::Bool
            | Type::Int
            | Type::Nat
            | Type::Range { .. }
            | Type::BitVec(_)
            | Type::Float(_)
            | Type::Rational
            | Type::Char
            | Type::String => false,
            Type::Def(id) => self.defs[id.index()],
            Type::Set(t) | Type::Seq(t) => self.ty(program, *t),
            Type::Map(k, v) => self.ty(program, *k) || self.ty(program, *v),
            Type::Tuple(items) => items.iter().any(|t| self.ty(program, *t)),
        }
    }
}

/// Every element of the group: each combination of a permutation of each permuted type, the
/// identity first.
fn group(sizes: &[Option<usize>]) -> impl Iterator<Item = Perm> + '_ {
    let types: Vec<(usize, usize)> =
        sizes.iter().enumerate().filter_map(|(t, n)| n.map(|n| (t, n))).collect();
    let each: Vec<Vec<Vec<u32>>> = types.iter().map(|(_, n)| permutations(*n)).collect();
    let total: usize = each.iter().map(Vec::len).product();
    (0..total).map(move |mut k| {
        let mut atoms = vec![None; sizes.len()];
        for ((t, _), perms) in types.iter().zip(&each) {
            atoms[*t] = Some(perms[k % perms.len()].clone());
            k /= perms.len();
        }
        Perm { atoms }
    })
}

/// Every permutation of `0..n`, the identity first, in lexicographic order.
fn permutations(n: usize) -> Vec<Vec<u32>> {
    let mut p: Vec<u32> = (0..n as u32).collect();
    let mut all = vec![p.clone()];
    // The next permutation in lexicographic order, until the last.
    loop {
        let Some(i) = (1..n).rev().find(|&i| p[i - 1] < p[i]) else { return all };
        let j = (i..n).rev().find(|&j| p[j] > p[i - 1]).expect("a larger element");
        p.swap(i - 1, j);
        p[i..].reverse();
        all.push(p.clone());
    }
}

fn is_identity(p: &Perm) -> bool {
    p.atoms.iter().flatten().all(|to| to.iter().enumerate().all(|(i, j)| i as u32 == *j))
}

/// Renamings that generate the group: for each permuted type of two atoms or more, a swap of
/// its first two and a rotation of all of them.
fn generators(sizes: &[Option<usize>]) -> Vec<Perm> {
    let identity: Vec<Option<Vec<u32>>> = sizes.iter().map(|_| None).collect();
    let mut gens = Vec::new();
    for (t, n) in sizes.iter().enumerate() {
        let Some(n) = *n else { continue };
        if n < 2 {
            continue;
        }
        let mut swap: Vec<u32> = (0..n as u32).collect();
        swap.swap(0, 1);
        let rotate: Vec<u32> = (0..n as u32).map(|i| (i + 1) % n as u32).collect();
        for to in [swap, rotate] {
            let mut atoms = identity.clone();
            atoms[t] = Some(to);
            gens.push(Perm { atoms });
        }
    }
    gens
}

/// A worker's renaming of states: its cache of renamed values, and room for two states.
#[derive(Default)]
pub(crate) struct Renamer {
    /// Renamed compound values, by value and renaming.
    cache: FxHashMap<(Word, u32), Word>,
    best: Vec<Word>,
    candidate: Vec<Word>,
}

/// Cached renamings a worker keeps before it starts over.
const CACHE_MAX: usize = 1 << 20;

impl Renamer {
    /// The least renaming of `state` in spock's order: the state's key.
    pub(crate) fn key(&mut self, sym: &Symmetry, heap: &mut Heap, state: &[Word]) -> &[Word] {
        if self.cache.len() > CACHE_MAX {
            self.cache.clear();
        }
        self.best.clear();
        self.best.extend_from_slice(state);
        for (k, perm) in sym.perms.iter().enumerate() {
            let sources = &sym.sources[k];
            let mut order = Ordering::Equal;
            self.candidate.clear();
            for (j, renamed) in sym.renamed.iter().enumerate() {
                let w = state[sources[j] as usize];
                let w = if *renamed { self.value(heap, perm, Some(k as u32), w) } else { w };
                if order == Ordering::Equal && w != self.best[j] {
                    order = order::cmp(heap.store, w, self.best[j]);
                    if order == Ordering::Greater {
                        break;
                    }
                }
                self.candidate.push(w);
            }
            if order == Ordering::Less {
                std::mem::swap(&mut self.best, &mut self.candidate);
            }
        }
        &self.best
    }

    /// `w` with its atoms renamed by `perm`, cached under `k` if it has one. A value's atoms
    /// carry their type, so the value says what to rename.
    fn value(&mut self, heap: &mut Heap, perm: &Perm, k: Option<u32>, w: Word) -> Word {
        match w.tag() {
            Tag::Bool
            | Tag::Int
            | Tag::Big
            | Tag::Ctor
            | Tag::BitVec
            | Tag::Float
            | Tag::Rational
            | Tag::SmallRat
            | Tag::Char
            | Tag::String => return w,
            Tag::Atom => return perm.atom(w),
            _ => {}
        }
        if let Some(k) = k
            && let Some(renamed) = self.cache.get(&(w, k))
        {
            return *renamed;
        }
        let words = heap.store.words(w).to_vec();
        // A constructor's first word is its `Ctor` word, which renaming leaves alone.
        let start = usize::from(w.tag() == Tag::Data);
        let mut parts: Vec<Word> =
            words[start..].iter().map(|x| self.value(heap, perm, k, *x)).collect();
        let renamed = match w.tag() {
            Tag::Data => heap.data(words[0], &parts),
            Tag::Tuple => heap.tuple(&parts),
            Tag::Seq => heap.seq(&parts),
            Tag::Set => heap.set(&mut parts),
            Tag::Map => {
                let mut pairs: Vec<(Word, Word)> =
                    parts.as_chunks::<2>().0.iter().map(|[k, v]| (*k, *v)).collect();
                heap.map(&mut pairs).expect("a renaming keeps a map's keys apart")
            }
            Tag::Bool
            | Tag::Int
            | Tag::Big
            | Tag::Ctor
            | Tag::Atom
            | Tag::BitVec
            | Tag::Float
            | Tag::Rational
            | Tag::SmallRat
            | Tag::Char
            | Tag::String => unreachable!(),
        };
        if let Some(k) = k {
            self.cache.insert((w, k), renamed);
        }
        renamed
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn permutations_are_all_there_once_identity_first() {
        let all = permutations(4);
        assert_eq!(all.len(), 24);
        assert_eq!(all[0], [0, 1, 2, 3]);
        let mut sorted = all.clone();
        sorted.sort();
        sorted.dedup();
        assert_eq!(sorted.len(), 24);
        assert_eq!(permutations(1), [vec![0]]);
        assert_eq!(permutations(0), [Vec::<u32>::new()]);
    }

    #[test]
    fn the_group_is_the_product_of_each_types_permutations() {
        let sizes = [Some(3), None, Some(2)];
        let all: Vec<Perm> = group(&sizes).collect();
        assert_eq!(all.len(), 12);
        assert!(is_identity(&all[0]));
        assert_eq!(all.iter().filter(|p| is_identity(p)).count(), 1);
        assert!(all.iter().all(|p| p.atoms[1].is_none()));
        let mut seen: Vec<_> =
            all.iter().map(|p| (p.atoms[0].clone(), p.atoms[2].clone())).collect();
        seen.sort();
        seen.dedup();
        assert_eq!(seen.len(), 12);
    }

    #[test]
    fn generators_swap_and_rotate_each_type() {
        let gens = generators(&[Some(3), Some(1), Some(2)]);
        let to: Vec<_> = gens.iter().map(|g| g.atoms.clone()).collect();
        assert_eq!(
            to,
            [
                vec![Some(vec![1, 0, 2]), None, None],
                vec![Some(vec![1, 2, 0]), None, None],
                vec![None, None, Some(vec![1, 0])],
                vec![None, None, Some(vec![1, 0])],
            ]
        );
    }
}
