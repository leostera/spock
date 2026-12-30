//! Concrete model construction, expression evaluation, SMT-LIB2 Sexp formatting, and
//! SAT self-verification for the native CDCL(T) solver.

use rustc_hash::FxHashMap;

use crate::cdcl::Lit;
use crate::native::adt::AdtTheory;
use crate::native::arrays::ArrayTheory;
use crate::native::ast::{Sort, SortId, Term, TermArena, TermId};
use crate::native::euf::{EufSolver, NodeId};
use crate::native::lia::LiaSolver;
use crate::native::rational::{BigInt, BigRat};
use crate::sexp::Sexp;

/// Concrete semantic value produced by the native solver's model.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ModelVal {
    Bool(bool),
    Int(BigInt),
    Real(BigRat),
    Bv {
        value: BigInt,
        width: u32,
    },
    Fp {
        eb: u32,
        sb: u32,
        bits: BigInt,
    },
    Rm(crate::native::ast::RoundingMode),
    Str(String),
    Seq(SortId, Vec<ModelVal>),
    Uninterpreted(String),
    Datatype {
        ctor: String,
        args: Vec<ModelVal>,
    },
    Array {
        sort: SortId,
        default: Box<ModelVal>,
        entries: Vec<(ModelVal, ModelVal)>,
    },
    /// Pointwise-defined array `(lambda ((var var_sort)) body_term)` with optional `store` overrides.
    Lambda {
        sort: SortId,
        var: String,
        var_sort: SortId,
        body_term: TermId,
        body_sexp: Sexp,
        overrides: Vec<(ModelVal, ModelVal)>,
    },
}

/// Decoding can reparse a model lambda in a fresh SMT session to enumerate
/// its support. Use a legal, non-capturing symbol for both the binder and
/// its references, keeping the internal identity for model evaluation.
fn binder_atom(arena: &TermArena, var: &str) -> Sexp {
    let Some(id) = var.strip_prefix('\0') else {
        return Sexp::Atom(var.to_owned());
    };
    let mut name = format!("__spock_{id}");
    while arena.funcs.contains_key(&name) || arena.defined_funs.contains_key(&name) {
        name.push('!');
    }
    Sexp::Atom(name)
}

impl ModelVal {
    /// Formats this value as an SMT-LIB2 `Sexp` directly consumable by `decode.rs`.
    pub fn to_sexp(&self, arena: &TermArena) -> Sexp {
        match self {
            ModelVal::Bool(b) => Sexp::Atom(if *b { "true" } else { "false" }.to_owned()),
            ModelVal::Int(n) => {
                if n.is_neg() {
                    Sexp::List(vec![Sexp::Atom("-".to_owned()), Sexp::Atom(n.abs().to_string())])
                } else {
                    Sexp::Atom(n.to_string())
                }
            }
            ModelVal::Real(r) => {
                let mag = if r.den().is_one() {
                    Sexp::Atom(format!("{}.0", r.num().abs()))
                } else {
                    Sexp::List(vec![
                        Sexp::Atom("/".to_owned()),
                        Sexp::Atom(format!("{}.0", r.num().abs())),
                        Sexp::Atom(format!("{}.0", r.den())),
                    ])
                };
                if r.is_neg() { Sexp::List(vec![Sexp::Atom("-".to_owned()), mag]) } else { mag }
            }
            ModelVal::Bv { value, width } => Sexp::Atom(value.to_bv_smt2(*width)),
            ModelVal::Fp { eb, sb, bits } => {
                let s = crate::native::fp::format_fp_smt2(bits, *eb, *sb);
                crate::sexp::parse_one(&s).map(|(e, _)| e).unwrap_or(Sexp::Atom(s))
            }
            ModelVal::Rm(rm) => Sexp::Atom(
                match rm {
                    crate::native::ast::RoundingMode::Rne => "RNE",
                    crate::native::ast::RoundingMode::Rna => "RNA",
                    crate::native::ast::RoundingMode::Rtp => "RTP",
                    crate::native::ast::RoundingMode::Rtn => "RTN",
                    crate::native::ast::RoundingMode::Rtz => "RTZ",
                }
                .to_owned(),
            ),
            ModelVal::Str(s) => Sexp::Atom(encode_smt_string_atom(s)),
            ModelVal::Seq(elem_sort, elems) => {
                if elems.is_empty() {
                    Sexp::List(vec![
                        Sexp::Atom("as".to_owned()),
                        Sexp::Atom("seq.empty".to_owned()),
                        Sexp::List(vec![
                            Sexp::Atom("Seq".to_owned()),
                            sort_to_sexp(arena, *elem_sort),
                        ]),
                    ])
                } else if elems.len() == 1 {
                    Sexp::List(vec![Sexp::Atom("seq.unit".to_owned()), elems[0].to_sexp(arena)])
                } else {
                    let mut items = Vec::with_capacity(elems.len() + 1);
                    items.push(Sexp::Atom("seq.++".to_owned()));
                    for e in elems {
                        items.push(Sexp::List(vec![
                            Sexp::Atom("seq.unit".to_owned()),
                            e.to_sexp(arena),
                        ]));
                    }
                    Sexp::List(items)
                }
            }
            ModelVal::Uninterpreted(atom) => Sexp::Atom(atom.clone()),
            ModelVal::Datatype { ctor, args } => {
                if args.is_empty() {
                    Sexp::Atom(ctor.clone())
                } else {
                    let mut items = Vec::with_capacity(args.len() + 1);
                    items.push(Sexp::Atom(ctor.clone()));
                    for a in args {
                        items.push(a.to_sexp(arena));
                    }
                    Sexp::List(items)
                }
            }
            ModelVal::Array { sort, default, entries } => {
                let sort_sexp = sort_to_sexp(arena, *sort);
                let mut acc = Sexp::List(vec![
                    Sexp::List(vec![
                        Sexp::Atom("as".to_owned()),
                        Sexp::Atom("const".to_owned()),
                        sort_sexp,
                    ]),
                    default.to_sexp(arena),
                ]);
                for (k, v) in entries {
                    acc = Sexp::List(vec![
                        Sexp::Atom("store".to_owned()),
                        acc,
                        k.to_sexp(arena),
                        v.to_sexp(arena),
                    ]);
                }
                acc
            }
            ModelVal::Lambda { var, var_sort, body_sexp, overrides, .. } => {
                let mut acc = Sexp::List(vec![
                    Sexp::Atom("lambda".to_owned()),
                    Sexp::List(vec![Sexp::List(vec![
                        binder_atom(arena, var),
                        sort_to_sexp(arena, *var_sort),
                    ])]),
                    body_sexp.clone(),
                ]);
                for (k, v) in overrides {
                    acc = Sexp::List(vec![
                        Sexp::Atom("store".to_owned()),
                        acc,
                        k.to_sexp(arena),
                        v.to_sexp(arena),
                    ]);
                }
                acc
            }
        }
    }

    /// Structural array equality (comparing default + all keys present in either array).
    pub fn array_eq(&self, other: &ModelVal) -> bool {
        match (self, other) {
            (
                ModelVal::Array { default: d1, entries: e1, .. },
                ModelVal::Array { default: d2, entries: e2, .. },
            ) => {
                if !d1.sem_eq(d2) {
                    return false;
                }
                for (k, _) in e1.iter().chain(e2.iter()) {
                    if !self.array_select(k).sem_eq(&other.array_select(k)) {
                        return false;
                    }
                }
                true
            }
            _ => self == other,
        }
    }

    pub fn sem_eq(&self, other: &ModelVal) -> bool {
        match (self, other) {
            (ModelVal::Array { .. }, ModelVal::Array { .. }) => self.array_eq(other),
            (ModelVal::Seq(_, a), ModelVal::Seq(_, b)) => {
                a.len() == b.len() && a.iter().zip(b.iter()).all(|(x, y)| x.sem_eq(y))
            }
            (
                ModelVal::Datatype { ctor: c1, args: a1 },
                ModelVal::Datatype { ctor: c2, args: a2 },
            ) => c1 == c2 && a1.len() == a2.len() && a1.iter().zip(a2).all(|(x, y)| x.sem_eq(y)),
            _ => self == other,
        }
    }

    pub fn array_select(&self, key: &ModelVal) -> ModelVal {
        let ModelVal::Array { default, entries, .. } = self else {
            return self.clone();
        };
        for (k, v) in entries.iter().rev() {
            if k.sem_eq(key) {
                return v.clone();
            }
        }
        (**default).clone()
    }
}

fn sort_to_sexp(arena: &TermArena, sort: SortId) -> Sexp {
    match arena.sort(sort) {
        Sort::Bool => Sexp::Atom("Bool".to_owned()),
        Sort::Int => Sexp::Atom("Int".to_owned()),
        Sort::Real => Sexp::Atom("Real".to_owned()),
        Sort::String => Sexp::Atom("String".to_owned()),
        Sort::BitVec(w) => Sexp::List(vec![
            Sexp::Atom("_".to_owned()),
            Sexp::Atom("BitVec".to_owned()),
            Sexp::Atom(w.to_string()),
        ]),
        Sort::FloatingPoint { eb, sb } => Sexp::List(vec![
            Sexp::Atom("_".to_owned()),
            Sexp::Atom("FloatingPoint".to_owned()),
            Sexp::Atom(eb.to_string()),
            Sexp::Atom(sb.to_string()),
        ]),
        Sort::RoundingMode => Sexp::Atom("RoundingMode".to_owned()),
        Sort::Seq(e) => Sexp::List(vec![Sexp::Atom("Seq".to_owned()), sort_to_sexp(arena, *e)]),
        Sort::Array(k, v) => Sexp::List(vec![
            Sexp::Atom("Array".to_owned()),
            sort_to_sexp(arena, *k),
            sort_to_sexp(arena, *v),
        ]),
        Sort::Uninterpreted(n) | Sort::Datatype(n) => Sexp::Atom(n.clone()),
    }
}

/// Complete model extracted from a `Sat` CDCL(T) state.
#[derive(Debug, Clone, Default)]
pub struct Model {
    /// Assigned value for every EUF equivalence-class representative `TermId` / `Var` name.
    pub var_vals: FxHashMap<String, ModelVal>,
    /// Function interpretation tables: `func_name -> list of (args, result)`.
    pub func_tables: FxHashMap<String, Vec<(Vec<ModelVal>, ModelVal)>>,
    /// Direct values for interned terms present during solving.
    pub term_vals: FxHashMap<TermId, ModelVal>,
    /// Finite universe of concrete atoms assigned to each `Uninterpreted(name)` sort in this model.
    pub uninterp_domains: FxHashMap<String, Vec<String>>,
}

impl Model {
    /// Builds a concrete [`Model`] from a consistent SAT + EUF + LIA + Arrays + ADT + BV state.
    #[allow(clippy::too_many_arguments)]
    pub fn build(
        arena: &TermArena,
        sat_model: &[bool],
        term_to_lit: &FxHashMap<TermId, Lit>,
        euf: &EufSolver,
        lia: &LiaSolver,
        arrays: &ArrayTheory,
        adt: &AdtTheory,
        bv_vals: &FxHashMap<TermId, (BigInt, u32)>,
        has_active_quants: bool,
    ) -> Self {
        let lia_vals = lia.compute_concrete_model();
        let mut builder = ModelBuilder {
            arena,
            sat_model,
            term_to_lit,
            euf,
            lia,
            lia_vals,
            arrays,
            adt,
            has_active_quants,
            class_vals: FxHashMap::default(),
            uninterp_counters: FxHashMap::default(),
            in_progress: FxHashMap::default(),
            class_str_const: FxHashMap::default(),
            class_seq_len: FxHashMap::default(),
            class_seq_nth: FxHashMap::default(),
        };

        // Pre-index constructors, const-arrays, and sequence/string facts by EUF root.
        let mut class_ctor: FxHashMap<NodeId, usize> = FxHashMap::default();
        for (i, c) in adt.ctors.iter().enumerate() {
            class_ctor.entry(euf.find(c.node)).or_insert(i);
        }
        let mut class_const_arr: FxHashMap<NodeId, TermId> = FxHashMap::default();
        for ca in &arrays.consts {
            class_const_arr.entry(euf.find(ca.node)).or_insert(ca.val_term);
        }
        for tid_raw in 0..arena.num_terms() {
            let tid = TermId(tid_raw as u32);
            match arena.term(tid) {
                Term::StrConst(s) => {
                    if let Some(n) = euf.node_of(tid) {
                        builder.class_str_const.entry(euf.find(n)).or_insert_with(|| s.clone());
                    }
                }
                Term::SeqLen(s) => {
                    if let Some(sn) = euf.node_of(*s)
                        && (euf.node_of(tid).is_some() || lia.var_of(tid).is_some())
                    {
                        builder.class_seq_len.entry(euf.find(sn)).or_insert(tid);
                    }
                }
                Term::SeqNth(s, idx) => {
                    if let Some(sn) = euf.node_of(*s)
                        && (euf.node_of(tid).is_some()
                            || lia.var_of(tid).is_some()
                            || term_to_lit.contains_key(&tid))
                    {
                        builder.class_seq_nth.entry(euf.find(sn)).or_default().push((*idx, tid));
                    }
                }
                _ => {}
            }
        }

        // Seed concrete bit-vector & floating-point values into EUF class roots BEFORE bottom-up
        // container resolution so `Struct`/`Tuple`/`Option`/`Array`/`Seq` containing `BitVec` or
        // `FloatingPoint` fields immediately inherit exact values.
        for (&tid, (v, w)) in bv_vals {
            if let Some(node) = euf.node_of(tid) {
                let root = euf.find(node);
                builder.class_vals.entry(root).or_insert_with(|| bv_or_fp_val(arena, tid, v, *w));
            }
        }

        // Collect all EUF roots and resolve them bottom-up by sort nesting depth across
        // `Array`, `Seq`, and `Datatype` so containers like `Seq<Set<Int>>`, `Tag::Many(Set<Int>)`,
        // and `Map<Node, Opt<Set<Int>>>` always see their inner arrays already resolved.
        fn sort_nesting_depth(
            arena: &TermArena,
            s: SortId,
            visiting: &mut rustc_hash::FxHashSet<SortId>,
        ) -> usize {
            if !visiting.insert(s) {
                return 0;
            }
            let d = match arena.sort(s).clone() {
                Sort::Array(k, v) => {
                    1 + sort_nesting_depth(arena, k, visiting)
                        .max(sort_nesting_depth(arena, v, visiting))
                }
                Sort::Seq(e) => 1 + sort_nesting_depth(arena, e, visiting),
                Sort::Datatype(ref dt_name) => {
                    let max_f = arena
                        .datatypes
                        .get(dt_name)
                        .map(|dt| {
                            dt.ctors
                                .iter()
                                .flat_map(|c| c.fields.iter().map(|(_, fs)| *fs))
                                .map(|fs| sort_nesting_depth(arena, fs, visiting))
                                .max()
                                .unwrap_or(0)
                        })
                        .unwrap_or(0);
                    let has_fields = arena
                        .datatypes
                        .get(dt_name)
                        .is_some_and(|dt| dt.ctors.iter().any(|c| !c.fields.is_empty()));
                    if has_fields { 1 + max_f } else { 0 }
                }
                _ => 0,
            };
            visiting.remove(&s);
            d
        }

        let mut all_roots: Vec<(NodeId, SortId, usize)> = Vec::new();
        let mut seen_roots = rustc_hash::FxHashSet::default();
        let mut visiting = rustc_hash::FxHashSet::default();
        for tid_raw in 0..arena.num_terms() {
            let tid = TermId(tid_raw as u32);
            if let Some(node) = euf.node_of(tid) {
                let root = euf.find(node);
                if seen_roots.insert(root) {
                    let sort = arena.term_sort(tid);
                    let depth = sort_nesting_depth(arena, sort, &mut visiting);
                    all_roots.push((root, sort, depth));
                }
            }
        }
        all_roots.sort_by_key(|&(_, _, d)| d);

        let max_depth = all_roots.last().map_or(0, |&(_, _, d)| d);
        let passes = if max_depth > 1 { 2 } else { 1 };
        for pass in 0..passes {
            if pass > 0 {
                // Re-resolve nested containers (`depth >= 2`) after inner array classes stabilize.
                for &(root, _, depth) in &all_roots {
                    if depth >= 2 {
                        builder.class_vals.remove(&root);
                    }
                }
            }
            for &(root, sort, depth) in &all_roots {
                if pass > 0 && depth < 2 {
                    continue;
                }
                if pass == 0 && builder.class_vals.contains_key(&root) {
                    continue;
                }
                let val = if matches!(arena.sort(sort), Sort::Array(_, _)) {
                    builder.resolve_array_root(root, sort, &class_ctor, &class_const_arr)
                } else {
                    builder.resolve_node(root, &class_ctor, &class_const_arr)
                };
                builder.class_vals.insert(root, val);
            }
        }

        let mut model = Model::default();

        // Populate `model.term_vals`, `model.var_vals`, and `model.func_tables`.
        for tid_raw in 0..arena.num_terms() {
            let tid = TermId(tid_raw as u32);
            let val =
                if let Some(node) = euf.node_of(tid) {
                    let root = euf.find(node);
                    builder.class_vals.get(&root).cloned().unwrap_or_else(|| {
                        builder.resolve_node(node, &class_ctor, &class_const_arr)
                    })
                } else if let Some(&lit) = term_to_lit.get(&tid) {
                    ModelVal::Bool(eval_lit(sat_model, lit))
                } else if let Some(av) = lia.var_of(tid) {
                    let r = &builder.lia_vals[av as usize];
                    if arena.term_sort(tid) == arena.int_sort {
                        ModelVal::Int(r.num().clone())
                    } else {
                        ModelVal::Real(r.clone())
                    }
                } else if let Some((v, w)) = bv_vals.get(&tid) {
                    bv_or_fp_val(arena, tid, v, *w)
                } else {
                    continue;
                };
            model.term_vals.insert(tid, val.clone());
            match arena.term(tid) {
                Term::Var { name, .. } => {
                    model.var_vals.insert(name.clone(), val);
                }
                Term::App { func, args, .. } if !arena.ctor_lookup.contains_key(func.as_str()) => {
                    let arg_vals: Vec<ModelVal> = args
                        .iter()
                        .map(|&a| {
                            euf.node_of(a)
                                .and_then(|n| builder.class_vals.get(&euf.find(n)).cloned())
                                .unwrap_or_else(|| default_val_for_sort(arena, arena.term_sort(a)))
                        })
                        .collect();
                    let entry = model.func_tables.entry(func.clone()).or_default();
                    if !entry.iter().any(|(k, _)| {
                        k.len() == arg_vals.len()
                            && k.iter().zip(&arg_vals).all(|(x, y)| x.sem_eq(y))
                    }) {
                        entry.push((arg_vals, val));
                    }
                }
                _ => {}
            }
        }

        // Record finite domains of every Uninterpreted sort present in this model.
        for (name, &count) in &builder.uninterp_counters {
            let n = count.max(1);
            let dom = (0..n).map(|i| format!("{name}!val!{i}")).collect();
            model.uninterp_domains.insert(name.clone(), dom);
        }

        model
    }

    /// Installs bit-blasted `BitVec` and `FloatingPoint` term values into `term_vals` and `var_vals`.
    pub fn apply_bv_values(
        &mut self,
        arena: &TermArena,
        bv_vals: &FxHashMap<TermId, (BigInt, u32)>,
    ) {
        for (&tid, (val, width)) in bv_vals {
            let mv = bv_or_fp_val(arena, tid, val, *width);
            self.term_vals.insert(tid, mv.clone());
            if let Term::Var { name, .. } = arena.term(tid) {
                self.var_vals.insert(name.clone(), mv);
            }
        }
    }

    /// Installs pointwise-defined lambda interpretations `(var, var_sort, body_term)` onto
    /// specified array EUF classes, updating `term_vals`, `var_vals`, and enclosing structs/stores.
    pub fn apply_defined_arrays(
        &mut self,
        arena: &mut TermArena,
        euf: &EufSolver,
        arrays: &ArrayTheory,
        defined: &FxHashMap<NodeId, (String, SortId, TermId)>,
    ) {
        if defined.is_empty() {
            return;
        }
        let mut root_lambdas: FxHashMap<NodeId, ModelVal> = FxHashMap::default();
        for (&root, (var, var_sort, body_term)) in defined {
            let sort = arena.term_sort(euf.term_of(root));
            let lam = ModelVal::Lambda {
                sort,
                var: var.clone(),
                var_sort: *var_sort,
                body_term: *body_term,
                body_sexp: Sexp::Atom("false".to_owned()),
                overrides: Vec::new(),
            };
            root_lambdas.insert(root, lam);
        }
        let mut changed = true;
        while changed {
            changed = false;
            for st in &arrays.stores {
                let st_root = euf.find(st.node);
                let base_root = euf.find(st.base_node);
                if st_root == base_root || root_lambdas.contains_key(&st_root) {
                    continue;
                }
                if let Some(ModelVal::Lambda {
                    sort,
                    var,
                    var_sort,
                    body_term,
                    body_sexp,
                    mut overrides,
                }) = root_lambdas.get(&base_root).cloned()
                {
                    let k = self.eval(arena, st.idx_term);
                    let v = self.eval(arena, st.val_term);
                    overrides.retain(|(ek, _)| !ek.sem_eq(&k));
                    overrides.push((k, v));
                    root_lambdas.insert(
                        st_root,
                        ModelVal::Lambda { sort, var, var_sort, body_term, body_sexp, overrides },
                    );
                    changed = true;
                }
            }
            let orig_terms = arena.num_terms();
            for tid_raw in 0..orig_terms {
                let tid = TermId(tid_raw as u32);
                let (op, args, sort) = match arena.term(tid) {
                    Term::MapArray { op, args, sort } => (op.clone(), args.clone(), *sort),
                    _ => continue,
                };
                let Some(node) = euf.node_of(tid) else {
                    continue;
                };
                let map_root = euf.find(node);
                if root_lambdas.contains_key(&map_root) {
                    continue;
                }
                let touches_lambda = args.iter().any(|&a| {
                    euf.node_of(a).is_some_and(|an| root_lambdas.contains_key(&euf.find(an)))
                });
                let self_cycle =
                    args.iter().any(|&a| euf.node_of(a).is_some_and(|an| euf.find(an) == map_root));
                if !touches_lambda || self_cycle {
                    continue;
                }
                let Sort::Array(ksort, _) = *arena.sort(sort) else {
                    continue;
                };
                let vname = format!("__map_k_{tid_raw}");
                let k_var = arena.mk_var(vname.clone(), ksort);
                let sels: Vec<TermId> = args.iter().map(|&a| arena.mk_select(a, k_var)).collect();
                let body_term = match op.as_str() {
                    "not" if sels.len() == 1 => arena.mk_not(sels[0]),
                    "and" => arena.mk_and(sels),
                    "or" => arena.mk_or(sels),
                    "=>" if sels.len() == 2 => arena.mk_implies(sels[0], sels[1]),
                    "xor" if sels.len() == 2 => {
                        arena.intern_term(Term::Xor(sels[0], sels[1]), arena.bool_sort)
                    }
                    _ => continue,
                };
                root_lambdas.insert(
                    map_root,
                    ModelVal::Lambda {
                        sort,
                        var: vname,
                        var_sort: ksort,
                        body_term,
                        body_sexp: Sexp::Atom("false".to_owned()),
                        overrides: Vec::new(),
                    },
                );
                changed = true;
            }
        }
        // Install lambdas first so `term_to_lambda_sexp` can beta-reduce nested defined arrays!
        for tid_raw in 0..arena.num_terms() {
            let tid = TermId(tid_raw as u32);
            if let Some(node) = euf.node_of(tid)
                && let Some(lam) = root_lambdas.get(&euf.find(node))
            {
                self.term_vals.insert(tid, lam.clone());
                if let Term::Var { name, .. } = arena.term(tid) {
                    self.var_vals.insert(name.clone(), lam.clone());
                }
            }
        }
        // Now format every lambda's `body_sexp` with nested `(select arr x)` beta-reduced.
        let formatted: Vec<(NodeId, Sexp)> = root_lambdas
            .iter()
            .filter_map(|(&root, val)| {
                if let ModelVal::Lambda { var, body_term, .. } = val {
                    let var_sexp = binder_atom(arena, var);
                    Some((root, self.term_to_lambda_sexp(arena, *body_term, var, &var_sexp, 0)))
                } else {
                    None
                }
            })
            .collect();
        for (root, sexp) in formatted {
            if let Some(ModelVal::Lambda { body_sexp, .. }) = root_lambdas.get_mut(&root) {
                *body_sexp = sexp;
            }
        }
        for tid_raw in 0..arena.num_terms() {
            let tid = TermId(tid_raw as u32);
            if let Some(node) = euf.node_of(tid)
                && let Some(lam) = root_lambdas.get(&euf.find(node))
            {
                self.term_vals.insert(tid, lam.clone());
                if let Term::Var { name, .. } = arena.term(tid) {
                    self.var_vals.insert(name.clone(), lam.clone());
                }
            }
        }
        // Propagate updated lambda values bottom-up through enclosing Datatypes (e.g. `OptSome`,
        // `Many`, `State`), Sequences (`seq.unit`, `seq.++`), and Arrays (`store`) until fixpoint.
        let mut updated_roots: FxHashMap<NodeId, ModelVal> = root_lambdas;
        let apply_root_val = |model: &mut Model, root: NodeId, val: &ModelVal| {
            for tid_raw in 0..arena.num_terms() {
                let tid = TermId(tid_raw as u32);
                if let Some(n) = euf.node_of(tid)
                    && euf.find(n) == root
                {
                    model.term_vals.insert(tid, val.clone());
                    if let Term::Var { name, .. } = arena.term(tid) {
                        model.var_vals.insert(name.clone(), val.clone());
                    }
                }
            }
        };

        for _pass in 0..4 {
            let mut progress = false;
            // (a) Datatype constructor applications (`OptSome_2(lam)`, `Many(lam)`, `mk_T_2(...)`).
            for tid_raw in 0..arena.num_terms() {
                let tid = TermId(tid_raw as u32);
                if let Term::App { func, args, .. } = arena.term(tid)
                    && arena.ctor_lookup.contains_key(func.as_str())
                    && let Some(node) = euf.node_of(tid)
                {
                    let root = euf.find(node);
                    let mut new_args = Vec::with_capacity(args.len());
                    let mut touched = false;
                    for &a in args {
                        if let Some(an) = euf.node_of(a)
                            && let Some(uv) = updated_roots.get(&euf.find(an))
                        {
                            new_args.push(uv.clone());
                            touched = true;
                        } else {
                            new_args.push(self.eval(arena, a));
                        }
                    }
                    if touched {
                        let new_dt = ModelVal::Datatype { ctor: func.clone(), args: new_args };
                        if updated_roots.get(&root) != Some(&new_dt) {
                            apply_root_val(self, root, &new_dt);
                            updated_roots.insert(root, new_dt);
                            progress = true;
                        }
                    }
                }
            }
            // (b) Sequences containing updated elements (`seq.unit(lam)`, `seq.++`).
            for tid_raw in 0..arena.num_terms() {
                let tid = TermId(tid_raw as u32);
                if let Some(node) = euf.node_of(tid) {
                    let root = euf.find(node);
                    let new_seq = match arena.term(tid) {
                        Term::SeqUnit(elem, ssort) => {
                            if let Some(en) = euf.node_of(*elem)
                                && let Some(uv) = updated_roots.get(&euf.find(en))
                                && let Sort::Seq(es) = *arena.sort(*ssort)
                            {
                                Some(ModelVal::Seq(es, vec![uv.clone()]))
                            } else {
                                None
                            }
                        }
                        Term::SeqConcat(a, b) => {
                            let a_upd = euf
                                .node_of(*a)
                                .is_some_and(|n| updated_roots.contains_key(&euf.find(n)));
                            let b_upd = euf
                                .node_of(*b)
                                .is_some_and(|n| updated_roots.contains_key(&euf.find(n)));
                            if a_upd || b_upd {
                                match (self.eval(arena, *a), self.eval(arena, *b)) {
                                    (ModelVal::Seq(es, mut ea), ModelVal::Seq(_, eb)) => {
                                        ea.extend(eb);
                                        Some(ModelVal::Seq(es, ea))
                                    }
                                    _ => None,
                                }
                            } else {
                                None
                            }
                        }
                        _ => None,
                    };
                    if let Some(val) = new_seq
                        && updated_roots.get(&root) != Some(&val)
                    {
                        apply_root_val(self, root, &val);
                        updated_roots.insert(root, val);
                        progress = true;
                    }
                }
            }
            // (c) Arrays (`store(base, k, v)`) whose base or stored value was updated.
            for st in &arrays.stores {
                let st_root = euf.find(st.node);
                let base_upd = updated_roots.contains_key(&euf.find(st.base_node));
                let val_upd = updated_roots.contains_key(&euf.find(st.val_node));
                if !base_upd && !val_upd {
                    continue;
                }
                let base_val = updated_roots
                    .get(&euf.find(st.base_node))
                    .cloned()
                    .unwrap_or_else(|| self.eval(arena, st.base_term));
                if let ModelVal::Array { sort, default, mut entries } = base_val {
                    let kv = self.eval(arena, st.idx_term);
                    let vv = updated_roots
                        .get(&euf.find(st.val_node))
                        .cloned()
                        .unwrap_or_else(|| self.eval(arena, st.val_term));
                    entries.push((kv, vv));
                    let new_arr = ModelVal::Array { sort, default, entries };
                    if updated_roots.get(&st_root) != Some(&new_arr) {
                        apply_root_val(self, st_root, &new_arr);
                        updated_roots.insert(st_root, new_arr);
                        progress = true;
                    }
                }
            }
            // (d) 1-constructor structs whose selector terms point to updated roots.
            for tid_raw in 0..arena.num_terms() {
                let tid = TermId(tid_raw as u32);
                if let Sort::Datatype(dt_name) = arena.sort(arena.term_sort(tid)).clone()
                    && let Some(def) = arena.datatypes.get(&dt_name)
                    && def.ctors.len() == 1
                    && let Some(node) = euf.node_of(tid)
                    && let Some(ModelVal::Datatype { ctor, args }) =
                        self.term_vals.get(&tid).cloned()
                {
                    let root = euf.find(node);
                    let mut new_args = args;
                    let mut updated = false;
                    for (fi, (sel_name, _)) in def.ctors[0].fields.iter().enumerate() {
                        if let Some(sel_tid) = (0..arena.num_terms()).find_map(|r| {
                            let t = TermId(r as u32);
                            match arena.term(t) {
                                Term::App { func, args, .. }
                                    if func == sel_name
                                        && args.len() == 1
                                        && euf.node_of(args[0]).is_some()
                                        && euf.are_equal(euf.node_of(args[0]).unwrap(), node) =>
                                {
                                    Some(t)
                                }
                                _ => None,
                            }
                        }) && let Some(sn) = euf.node_of(sel_tid)
                            && let Some(uv) = updated_roots.get(&euf.find(sn))
                            && fi < new_args.len()
                            && new_args[fi] != *uv
                        {
                            new_args[fi] = uv.clone();
                            updated = true;
                        }
                    }
                    if updated {
                        let new_dt = ModelVal::Datatype { ctor, args: new_args };
                        apply_root_val(self, root, &new_dt);
                        updated_roots.insert(root, new_dt);
                        progress = true;
                    }
                }
            }
            if !progress {
                break;
            }
        }
    }

    fn term_to_lambda_sexp(
        &self,
        arena: &TermArena,
        term: TermId,
        bound_var: &str,
        bound_sexp: &Sexp,
        depth: usize,
    ) -> Sexp {
        if depth > 32 || !term_contains_var(arena, term, bound_var) {
            return self.eval(arena, term).to_sexp(arena);
        }
        match arena.term(term).clone() {
            Term::Var { name, .. } => {
                if name == bound_var {
                    bound_sexp.clone()
                } else {
                    Sexp::Atom(name)
                }
            }
            Term::BoolConst(b) => Sexp::Atom(if b { "true" } else { "false" }.to_owned()),
            Term::IntConst(n) => ModelVal::Int(n).to_sexp(arena),
            Term::RealConst(r) => ModelVal::Real(r).to_sexp(arena),
            Term::Not(a) => Sexp::List(vec![
                Sexp::Atom("not".to_owned()),
                self.term_to_lambda_sexp(arena, a, bound_var, bound_sexp, depth + 1),
            ]),
            Term::And(args) => {
                let mut v = vec![Sexp::Atom("and".to_owned())];
                v.extend(
                    args.into_iter().map(|a| {
                        self.term_to_lambda_sexp(arena, a, bound_var, bound_sexp, depth + 1)
                    }),
                );
                Sexp::List(v)
            }
            Term::Or(args) => {
                let mut v = vec![Sexp::Atom("or".to_owned())];
                v.extend(
                    args.into_iter().map(|a| {
                        self.term_to_lambda_sexp(arena, a, bound_var, bound_sexp, depth + 1)
                    }),
                );
                Sexp::List(v)
            }
            Term::Implies(a, b) => Sexp::List(vec![
                Sexp::Atom("=>".to_owned()),
                self.term_to_lambda_sexp(arena, a, bound_var, bound_sexp, depth + 1),
                self.term_to_lambda_sexp(arena, b, bound_var, bound_sexp, depth + 1),
            ]),
            Term::Eq(a, b) => Sexp::List(vec![
                Sexp::Atom("=".to_owned()),
                self.term_to_lambda_sexp(arena, a, bound_var, bound_sexp, depth + 1),
                self.term_to_lambda_sexp(arena, b, bound_var, bound_sexp, depth + 1),
            ]),
            Term::Ite(c, t, f) => Sexp::List(vec![
                Sexp::Atom("ite".to_owned()),
                self.term_to_lambda_sexp(arena, c, bound_var, bound_sexp, depth + 1),
                self.term_to_lambda_sexp(arena, t, bound_var, bound_sexp, depth + 1),
                self.term_to_lambda_sexp(arena, f, bound_var, bound_sexp, depth + 1),
            ]),
            Term::Neg(a) => Sexp::List(vec![
                Sexp::Atom("-".to_owned()),
                self.term_to_lambda_sexp(arena, a, bound_var, bound_sexp, depth + 1),
            ]),
            Term::Add(args) => {
                let mut v = vec![Sexp::Atom("+".to_owned())];
                v.extend(
                    args.into_iter().map(|a| {
                        self.term_to_lambda_sexp(arena, a, bound_var, bound_sexp, depth + 1)
                    }),
                );
                Sexp::List(v)
            }
            Term::Sub(args) => {
                let mut v = vec![Sexp::Atom("-".to_owned())];
                v.extend(
                    args.into_iter().map(|a| {
                        self.term_to_lambda_sexp(arena, a, bound_var, bound_sexp, depth + 1)
                    }),
                );
                Sexp::List(v)
            }
            Term::Mul(args) => {
                let mut v = vec![Sexp::Atom("*".to_owned())];
                v.extend(
                    args.into_iter().map(|a| {
                        self.term_to_lambda_sexp(arena, a, bound_var, bound_sexp, depth + 1)
                    }),
                );
                Sexp::List(v)
            }
            Term::IntDiv(a, b) => Sexp::List(vec![
                Sexp::Atom("div".to_owned()),
                self.term_to_lambda_sexp(arena, a, bound_var, bound_sexp, depth + 1),
                self.term_to_lambda_sexp(arena, b, bound_var, bound_sexp, depth + 1),
            ]),
            Term::IntMod(a, b) => Sexp::List(vec![
                Sexp::Atom("mod".to_owned()),
                self.term_to_lambda_sexp(arena, a, bound_var, bound_sexp, depth + 1),
                self.term_to_lambda_sexp(arena, b, bound_var, bound_sexp, depth + 1),
            ]),
            Term::Lt(a, b) => Sexp::List(vec![
                Sexp::Atom("<".to_owned()),
                self.term_to_lambda_sexp(arena, a, bound_var, bound_sexp, depth + 1),
                self.term_to_lambda_sexp(arena, b, bound_var, bound_sexp, depth + 1),
            ]),
            Term::Le(a, b) => Sexp::List(vec![
                Sexp::Atom("<=".to_owned()),
                self.term_to_lambda_sexp(arena, a, bound_var, bound_sexp, depth + 1),
                self.term_to_lambda_sexp(arena, b, bound_var, bound_sexp, depth + 1),
            ]),
            Term::Gt(a, b) => Sexp::List(vec![
                Sexp::Atom(">".to_owned()),
                self.term_to_lambda_sexp(arena, a, bound_var, bound_sexp, depth + 1),
                self.term_to_lambda_sexp(arena, b, bound_var, bound_sexp, depth + 1),
            ]),
            Term::Ge(a, b) => Sexp::List(vec![
                Sexp::Atom(">=".to_owned()),
                self.term_to_lambda_sexp(arena, a, bound_var, bound_sexp, depth + 1),
                self.term_to_lambda_sexp(arena, b, bound_var, bound_sexp, depth + 1),
            ]),
            Term::Select(a, i) => {
                let idx_sexp = self.term_to_lambda_sexp(arena, i, bound_var, bound_sexp, depth + 1);
                if !term_contains_var(arena, a, bound_var) {
                    match self.eval(arena, a) {
                        ModelVal::Lambda { var, body_term, overrides, .. } => {
                            let mut acc = self.term_to_lambda_sexp(
                                arena,
                                body_term,
                                &var,
                                &idx_sexp,
                                depth + 1,
                            );
                            for (k, v) in overrides {
                                let cond = Sexp::List(vec![
                                    Sexp::Atom("=".to_owned()),
                                    idx_sexp.clone(),
                                    k.to_sexp(arena),
                                ]);
                                acc = Sexp::List(vec![
                                    Sexp::Atom("ite".to_owned()),
                                    cond,
                                    v.to_sexp(arena),
                                    acc,
                                ]);
                            }
                            return acc;
                        }
                        ModelVal::Array { default, entries, .. } => {
                            let mut acc = default.to_sexp(arena);
                            for (k, v) in entries {
                                let cond = Sexp::List(vec![
                                    Sexp::Atom("=".to_owned()),
                                    idx_sexp.clone(),
                                    k.to_sexp(arena),
                                ]);
                                acc = match (&v, &acc) {
                                    (ModelVal::Bool(true), Sexp::Atom(s)) if s == "false" => cond,
                                    (ModelVal::Bool(false), Sexp::Atom(s)) if s == "true" => {
                                        Sexp::List(vec![Sexp::Atom("not".to_owned()), cond])
                                    }
                                    _ => Sexp::List(vec![
                                        Sexp::Atom("ite".to_owned()),
                                        cond,
                                        v.to_sexp(arena),
                                        acc,
                                    ]),
                                };
                            }
                            return acc;
                        }
                        _ => {}
                    }
                }
                Sexp::List(vec![
                    Sexp::Atom("select".to_owned()),
                    self.term_to_lambda_sexp(arena, a, bound_var, bound_sexp, depth + 1),
                    idx_sexp,
                ])
            }
            Term::Tester { ctor, arg } => Sexp::List(vec![
                Sexp::List(vec![
                    Sexp::Atom("_".to_owned()),
                    Sexp::Atom("is".to_owned()),
                    Sexp::Atom(ctor),
                ]),
                self.term_to_lambda_sexp(arena, arg, bound_var, bound_sexp, depth + 1),
            ]),
            Term::App { func, args, .. } => {
                if args.is_empty() {
                    Sexp::Atom(func)
                } else {
                    let mut v = vec![Sexp::Atom(func)];
                    v.extend(args.into_iter().map(|a| {
                        self.term_to_lambda_sexp(arena, a, bound_var, bound_sexp, depth + 1)
                    }));
                    Sexp::List(v)
                }
            }
            _ => self.eval(arena, term).to_sexp(arena),
        }
    }

    /// Extensional semantic equality between two [`ModelVal`]s in this model's universe.
    pub fn val_eq(&self, arena: &TermArena, a: &ModelVal, b: &ModelVal) -> bool {
        match (a, b) {
            (
                ModelVal::Array { sort, default: d1, entries: e1 },
                ModelVal::Array { default: d2, entries: e2, .. },
            ) => {
                if let Sort::Array(key_sort, _) = *arena.sort(*sort)
                    && let Some(dom) = self.finite_domain_vals(arena, key_sort, 64)
                {
                    return dom
                        .iter()
                        .all(|k| self.val_eq(arena, &a.array_select(k), &b.array_select(k)));
                }
                if !self.val_eq(arena, d1, d2) {
                    return false;
                }
                for (k, _) in e1.iter().chain(e2.iter()) {
                    if !self.val_eq(arena, &a.array_select(k), &b.array_select(k)) {
                        return false;
                    }
                }
                true
            }
            (
                ModelVal::Lambda { sort, body_term: b1, overrides: o1, .. },
                ModelVal::Lambda { body_term: b2, overrides: o2, .. },
            ) => {
                if let Sort::Array(key_sort, _) = *arena.sort(*sort)
                    && let Some(dom) = self.finite_domain_vals(arena, key_sort, 64)
                {
                    return dom.iter().all(|k| {
                        self.val_eq(
                            arena,
                            &self.eval_array_select(arena, a, k),
                            &self.eval_array_select(arena, b, k),
                        )
                    });
                }
                if b1 == b2 {
                    return o1.iter().chain(o2.iter()).all(|(k, _)| {
                        self.val_eq(
                            arena,
                            &self.eval_array_select(arena, a, k),
                            &self.eval_array_select(arena, b, k),
                        )
                    });
                }
                false
            }
            (
                ModelVal::Lambda { sort, var, var_sort, body_term, overrides, .. },
                ModelVal::Array { default, entries, .. },
            )
            | (
                ModelVal::Array { sort, default, entries, .. },
                ModelVal::Lambda { var, var_sort, body_term, overrides, .. },
            ) => {
                if let Sort::Array(key_sort, val_sort) = *arena.sort(*sort) {
                    if let Some(dom) = self.finite_domain_vals(arena, key_sort, 64) {
                        return dom.iter().all(|k| {
                            self.val_eq(
                                arena,
                                &self.eval_array_select(arena, a, k),
                                &self.eval_array_select(arena, b, k),
                            )
                        });
                    }
                    // Bounded integer Boolean-set lambda `(lambda ((x Int)) (and (<= lo x) (<= x hi) ...))`:
                    // provably `false` outside `[lo, hi]`, so exact equality with a finite `Array`
                    // reduces to `default == false` plus pointwise checks on `[lo, hi]` and all entries!
                    if *var_sort == arena.int_sort
                        && val_sort == arena.bool_sort
                        && let Some((lo, hi)) = crate::native::quant::extract_int_range_bounds(
                            arena, var, *body_term, false,
                        )
                        && lo <= hi
                        && let Some(span) = hi.sub_ref(&lo).to_i64()
                        && (0..=64).contains(&span)
                    {
                        if **default != ModelVal::Bool(false) {
                            return false;
                        }
                        let mut cur = lo;
                        while cur <= hi {
                            let kv = ModelVal::Int(cur.clone());
                            if !self.val_eq(
                                arena,
                                &self.eval_array_select(arena, a, &kv),
                                &self.eval_array_select(arena, b, &kv),
                            ) {
                                return false;
                            }
                            cur = cur.add_ref(&BigInt::ONE);
                        }
                        for (k, _) in entries.iter().chain(overrides.iter()) {
                            if !self.val_eq(
                                arena,
                                &self.eval_array_select(arena, a, k),
                                &self.eval_array_select(arena, b, k),
                            ) {
                                return false;
                            }
                        }
                        return true;
                    }
                }
                false
            }
            (ModelVal::Seq(_, s1), ModelVal::Seq(_, s2)) => {
                s1.len() == s2.len() && s1.iter().zip(s2).all(|(x, y)| self.val_eq(arena, x, y))
            }
            (
                ModelVal::Datatype { ctor: c1, args: a1 },
                ModelVal::Datatype { ctor: c2, args: a2 },
            ) => {
                c1 == c2
                    && a1.len() == a2.len()
                    && a1.iter().zip(a2).all(|(x, y)| self.val_eq(arena, x, y))
            }
            _ => a == b,
        }
    }

    fn finite_domain_vals(
        &self,
        arena: &TermArena,
        sort: SortId,
        limit: usize,
    ) -> Option<Vec<ModelVal>> {
        match arena.sort(sort).clone() {
            Sort::Bool => Some(vec![ModelVal::Bool(false), ModelVal::Bool(true)]),
            Sort::Uninterpreted(name) => {
                let atoms = self
                    .uninterp_domains
                    .get(&name)
                    .cloned()
                    .unwrap_or_else(|| vec![format!("{name}!val!0")]);
                Some(atoms.into_iter().map(ModelVal::Uninterpreted).collect())
            }
            Sort::Datatype(dt_name) => {
                let def = arena.datatypes.get(&dt_name)?;
                let mut out = Vec::new();
                for ctor in &def.ctors {
                    if ctor.fields.is_empty() {
                        out.push(ModelVal::Datatype { ctor: ctor.name.clone(), args: Vec::new() });
                        if out.len() > limit {
                            return None;
                        }
                    } else {
                        let mut fdoms = Vec::with_capacity(ctor.fields.len());
                        let mut prod = 1usize;
                        for (_, fs) in &ctor.fields {
                            if *fs == sort {
                                return None; // recursive datatype
                            }
                            let fd = self.finite_domain_vals(arena, *fs, limit)?;
                            prod = prod.saturating_mul(fd.len());
                            if prod == 0 || out.len().saturating_add(prod) > limit {
                                return None;
                            }
                            fdoms.push(fd);
                        }
                        let mut idx = vec![0usize; fdoms.len()];
                        loop {
                            let args = fdoms
                                .iter()
                                .enumerate()
                                .map(|(i, fd)| fd[idx[i]].clone())
                                .collect();
                            out.push(ModelVal::Datatype { ctor: ctor.name.clone(), args });
                            let mut pos = fdoms.len();
                            while pos > 0 {
                                pos -= 1;
                                idx[pos] += 1;
                                if idx[pos] < fdoms[pos].len() {
                                    break;
                                }
                                idx[pos] = 0;
                                if pos == 0 {
                                    pos = usize::MAX;
                                    break;
                                }
                            }
                            if pos == usize::MAX {
                                break;
                            }
                        }
                    }
                }
                Some(out)
            }
            _ => None,
        }
    }

    /// Evaluates an arbitrary term in this model.
    pub fn eval(&self, arena: &TermArena, term: TermId) -> ModelVal {
        let empty = FxHashMap::default();
        self.eval_with_env(arena, term, &empty)
    }

    /// Evaluates `term` in this model under a local bound-variable environment (used for lambdas).
    pub fn eval_with_env(
        &self,
        arena: &TermArena,
        term: TermId,
        env: &FxHashMap<String, ModelVal>,
    ) -> ModelVal {
        // Prefer direct structural evaluation for compound expressions so newly parsed
        // `(get-value ...)` queries (not in assertions) always evaluate accurately.
        match arena.term(term) {
            Term::BoolConst(b) => ModelVal::Bool(*b),
            Term::IntConst(n) => ModelVal::Int(n.clone()),
            Term::RealConst(r) => ModelVal::Real(r.clone()),
            Term::StrConst(s) => ModelVal::Str(s.clone()),
            Term::SeqEmpty(sort) => match arena.sort(*sort) {
                Sort::String => ModelVal::Str(String::new()),
                Sort::Seq(elem_sort) => ModelVal::Seq(*elem_sort, Vec::new()),
                _ => ModelVal::Str(String::new()),
            },
            Term::SeqUnit(elem, sort) => {
                let v = self.eval_with_env(arena, *elem, env);
                match arena.sort(*sort) {
                    Sort::String => {
                        let ch = match v {
                            ModelVal::Int(n) => n
                                .to_i64()
                                .and_then(|cp| u32::try_from(cp).ok())
                                .and_then(char::from_u32)
                                .unwrap_or('\0'),
                            _ => '\0',
                        };
                        ModelVal::Str(ch.to_string())
                    }
                    Sort::Seq(elem_sort) => ModelVal::Seq(*elem_sort, vec![v]),
                    _ => ModelVal::Seq(arena.term_sort(*elem), vec![v]),
                }
            }
            Term::SeqConcat(a, b) => {
                let va = self.eval_with_env(arena, *a, env);
                let vb = self.eval_with_env(arena, *b, env);
                match (va, vb) {
                    (ModelVal::Str(mut sa), ModelVal::Str(sb)) => {
                        sa.push_str(&sb);
                        ModelVal::Str(sa)
                    }
                    (ModelVal::Seq(es, mut ea), ModelVal::Seq(_, eb)) => {
                        ea.extend(eb);
                        ModelVal::Seq(es, ea)
                    }
                    (other, _) => other,
                }
            }
            Term::SeqLen(s) => match self.eval_with_env(arena, *s, env) {
                ModelVal::Str(st) => ModelVal::Int(BigInt::from_i64(st.chars().count() as i64)),
                ModelVal::Seq(_, vs) => ModelVal::Int(BigInt::from_i64(vs.len() as i64)),
                _ => self.term_vals.get(&term).cloned().unwrap_or(ModelVal::Int(BigInt::ZERO)),
            },
            Term::SeqNth(s, idx) => {
                let sv = self.eval_with_env(arena, *s, env);
                let iv = self.eval_int_env(arena, *idx, env);
                if let Some(i) = iv.to_i64()
                    && i >= 0
                {
                    let iu = i as usize;
                    match sv {
                        ModelVal::Str(st) => {
                            if let Some(ch) = st.chars().nth(iu) {
                                return ModelVal::Int(BigInt::from_i64(i64::from(ch as u32)));
                            }
                        }
                        ModelVal::Seq(_, vs) => {
                            if let Some(el) = vs.get(iu) {
                                return el.clone();
                            }
                        }
                        _ => {}
                    }
                }
                self.term_vals
                    .get(&term)
                    .cloned()
                    .unwrap_or_else(|| default_val_for_sort(arena, arena.term_sort(term)))
            }
            Term::SeqExtract(s, off, n) => {
                let sv = self.eval_with_env(arena, *s, env);
                let ov = self.eval_int_env(arena, *off, env).to_i64();
                let nv = self.eval_int_env(arena, *n, env).to_i64();
                match sv {
                    ModelVal::Str(st) => {
                        let chars: Vec<char> = st.chars().collect();
                        if let (Some(o), Some(len)) = (ov, nv)
                            && o >= 0
                            && len > 0
                            && (o as usize) < chars.len()
                        {
                            let start = o as usize;
                            let end = start.saturating_add(len as usize).min(chars.len());
                            ModelVal::Str(chars[start..end].iter().collect())
                        } else {
                            ModelVal::Str(String::new())
                        }
                    }
                    ModelVal::Seq(es, vs) => {
                        if let (Some(o), Some(len)) = (ov, nv)
                            && o >= 0
                            && len > 0
                            && (o as usize) < vs.len()
                        {
                            let start = o as usize;
                            let end = start.saturating_add(len as usize).min(vs.len());
                            ModelVal::Seq(es, vs[start..end].to_vec())
                        } else {
                            ModelVal::Seq(es, Vec::new())
                        }
                    }
                    other => other,
                }
            }
            Term::StrFromCode(c) => {
                let cv = self.eval_int_env(arena, *c, env).to_i64();
                if let Some(cp) = cv
                    && (0..=crate::native::seq::SMT_MAX_CODEPOINT).contains(&cp)
                    && let Some(ch) = char::from_u32(cp as u32)
                {
                    ModelVal::Str(ch.to_string())
                } else {
                    ModelVal::Str(String::new())
                }
            }
            Term::StrToCode(s) => match self.eval_with_env(arena, *s, env) {
                ModelVal::Str(st) => {
                    let mut cs = st.chars();
                    match (cs.next(), cs.next()) {
                        (Some(ch), None) => ModelVal::Int(BigInt::from_i64(i64::from(ch as u32))),
                        _ => ModelVal::Int(BigInt::from_i64(-1)),
                    }
                }
                _ => ModelVal::Int(BigInt::from_i64(-1)),
            },
            Term::StrPrefixOf(p, s) => {
                match (self.eval_with_env(arena, *p, env), self.eval_with_env(arena, *s, env)) {
                    (ModelVal::Str(ps), ModelVal::Str(ss)) => ModelVal::Bool(ss.starts_with(&ps)),
                    _ => ModelVal::Bool(false),
                }
            }
            Term::StrSuffixOf(p, s) => {
                match (self.eval_with_env(arena, *p, env), self.eval_with_env(arena, *s, env)) {
                    (ModelVal::Str(ps), ModelVal::Str(ss)) => ModelVal::Bool(ss.ends_with(&ps)),
                    _ => ModelVal::Bool(false),
                }
            }
            Term::StrContains(s, t) => {
                match (self.eval_with_env(arena, *s, env), self.eval_with_env(arena, *t, env)) {
                    (ModelVal::Str(ss), ModelVal::Str(ts)) => ModelVal::Bool(ss.contains(&ts)),
                    _ => ModelVal::Bool(false),
                }
            }
            Term::StrLt(a, b) => {
                match (self.eval_with_env(arena, *a, env), self.eval_with_env(arena, *b, env)) {
                    (ModelVal::Str(sa), ModelVal::Str(sb)) => ModelVal::Bool(sa < sb),
                    _ => ModelVal::Bool(false),
                }
            }
            Term::StrLe(a, b) => {
                match (self.eval_with_env(arena, *a, env), self.eval_with_env(arena, *b, env)) {
                    (ModelVal::Str(sa), ModelVal::Str(sb)) => ModelVal::Bool(sa <= sb),
                    _ => ModelVal::Bool(false),
                }
            }
            Term::StrInCharRanges { str_term, ranges } => {
                match self.eval_with_env(arena, *str_term, env) {
                    ModelVal::Str(st) => ModelVal::Bool(st.chars().all(|ch| {
                        let cp = ch as u32;
                        ranges.iter().any(|&(lo, hi)| cp >= lo && cp <= hi)
                    })),
                    _ => ModelVal::Bool(false),
                }
            }
            Term::BvConst { value, width } => ModelVal::Bv { value: value.clone(), width: *width },
            Term::BvUnary { op, arg, width } => {
                let (v, in_w) = match self.eval_with_env(arena, *arg, env) {
                    ModelVal::Bv { value, width } => (value, width),
                    _ => (BigInt::ZERO, *width),
                };
                ModelVal::Bv {
                    value: crate::native::bv::eval_bv_unary(*op, &v, in_w, *width),
                    width: *width,
                }
            }
            Term::BvBinary { op, lhs, rhs, width } => {
                let (lv, lw) = match self.eval_with_env(arena, *lhs, env) {
                    ModelVal::Bv { value, width } => (value, width),
                    _ => (BigInt::ZERO, *width),
                };
                let (rv, rw) = match self.eval_with_env(arena, *rhs, env) {
                    ModelVal::Bv { value, width } => (value, width),
                    _ => (BigInt::ZERO, *width),
                };
                ModelVal::Bv {
                    value: crate::native::bv::eval_bv_binary(*op, &lv, lw, &rv, rw, *width),
                    width: *width,
                }
            }
            Term::BvCmp { op, lhs, rhs } => {
                let (lv, lw) = match self.eval_with_env(arena, *lhs, env) {
                    ModelVal::Bv { value, width } => (value, width),
                    _ => (BigInt::ZERO, 1),
                };
                let (rv, _) = match self.eval_with_env(arena, *rhs, env) {
                    ModelVal::Bv { value, width } => (value, width),
                    _ => (BigInt::ZERO, lw),
                };
                let b = crate::native::bv::eval_bv_cmp(*op, &lv, &rv, lw);
                if *op == crate::native::ast::BvCmpOp::Comp {
                    ModelVal::Bv { value: if b { BigInt::ONE } else { BigInt::ZERO }, width: 1 }
                } else {
                    ModelVal::Bool(b)
                }
            }
            Term::BvToNat(arg) => {
                let (v, w) = match self.eval_with_env(arena, *arg, env) {
                    ModelVal::Bv { value, width } => (value, width),
                    _ => (BigInt::ZERO, 1),
                };
                ModelVal::Int(crate::native::bv::mask_bv(&v, w))
            }
            Term::IntToBv { arg, width } => {
                let n = match self.eval_with_env(arena, *arg, env) {
                    ModelVal::Int(n) => n,
                    _ => BigInt::ZERO,
                };
                ModelVal::Bv { value: crate::native::bv::mask_bv(&n, *width), width: *width }
            }
            Term::RoundingModeConst(rm) => ModelVal::Rm(*rm),
            Term::FpConst { eb, sb, bits } => ModelVal::Fp {
                eb: *eb,
                sb: *sb,
                bits: crate::native::fp::canonicalize_fp(bits, *eb, *sb),
            },
            Term::FpFromParts { sign, exp, sig, eb, sb } => {
                let sv = match self.eval_with_env(arena, *sign, env) {
                    ModelVal::Bv { value, .. } => value,
                    _ => BigInt::ZERO,
                };
                let ev = match self.eval_with_env(arena, *exp, env) {
                    ModelVal::Bv { value, .. } => value,
                    _ => BigInt::ZERO,
                };
                let fv = match self.eval_with_env(arena, *sig, env) {
                    ModelVal::Bv { value, .. } => value,
                    _ => BigInt::ZERO,
                };
                ModelVal::Fp {
                    eb: *eb,
                    sb: *sb,
                    bits: crate::native::fp::fp_from_parts(&sv, &ev, &fv, *eb, *sb),
                }
            }
            Term::FpPred { op, arg } => {
                let (eb, sb, bits) = match self.eval_with_env(arena, *arg, env) {
                    ModelVal::Fp { eb, sb, bits } => (eb, sb, bits),
                    _ => (5, 11, BigInt::ZERO),
                };
                ModelVal::Bool(crate::native::fp::eval_fp_pred(*op, &bits, eb, sb))
            }
            Term::FpCmp { op, lhs, rhs } => {
                let (eb, sb, lb) = match self.eval_with_env(arena, *lhs, env) {
                    ModelVal::Fp { eb, sb, bits } => (eb, sb, bits),
                    _ => (5, 11, BigInt::ZERO),
                };
                let rb = match self.eval_with_env(arena, *rhs, env) {
                    ModelVal::Fp { bits, .. } => bits,
                    _ => BigInt::ZERO,
                };
                ModelVal::Bool(crate::native::fp::eval_fp_cmp(*op, &lb, &rb, eb, sb))
            }
            Term::FpUnary { op, arg, eb, sb } => {
                let (in_eb, in_sb, bits) = match self.eval_with_env(arena, *arg, env) {
                    ModelVal::Fp { eb, sb, bits } => (eb, sb, bits),
                    _ => (*eb, *sb, BigInt::ZERO),
                };
                ModelVal::Fp {
                    eb: *eb,
                    sb: *sb,
                    bits: crate::native::fp::eval_fp_unary(*op, &bits, in_eb, in_sb),
                }
            }
            Term::FpBinary { op, lhs, rhs, eb, sb } => {
                let lb = match self.eval_with_env(arena, *lhs, env) {
                    ModelVal::Fp { bits, .. } => bits,
                    _ => BigInt::ZERO,
                };
                let rb = match self.eval_with_env(arena, *rhs, env) {
                    ModelVal::Fp { bits, .. } => bits,
                    _ => BigInt::ZERO,
                };
                ModelVal::Fp {
                    eb: *eb,
                    sb: *sb,
                    bits: crate::native::fp::eval_fp_binary(*op, &lb, &rb, *eb, *sb),
                }
            }
            Term::FpFromReal { rm, arg, eb, sb } => {
                let r = match self.eval_with_env(arena, *arg, env) {
                    ModelVal::Real(r) => r,
                    ModelVal::Int(n) => BigRat::from_bigint(n),
                    _ => BigRat::ZERO,
                };
                ModelVal::Fp {
                    eb: *eb,
                    sb: *sb,
                    bits: crate::native::fp::round_exact_rat_to_fp(&r, false, *eb, *sb, *rm),
                }
            }
            Term::FpFromBv { arg, eb, sb, signed, unsigned } => {
                let (bv, w) = match self.eval_with_env(arena, *arg, env) {
                    ModelVal::Bv { value, width } => (value, width),
                    _ => (BigInt::ZERO, *eb + *sb),
                };
                let bits = if let Some(rm) = signed {
                    let u = crate::native::bv::mask_bv(&bv, w);
                    let val = if w > 0 && u.bit(w - 1) {
                        u.sub_ref(&crate::native::bv::pow2(w))
                    } else {
                        u
                    };
                    crate::native::fp::round_exact_rat_to_fp(
                        &BigRat::from_bigint(val),
                        false,
                        *eb,
                        *sb,
                        *rm,
                    )
                } else if let Some(rm) = unsigned {
                    let u = crate::native::bv::mask_bv(&bv, w);
                    crate::native::fp::round_exact_rat_to_fp(
                        &BigRat::from_bigint(u),
                        false,
                        *eb,
                        *sb,
                        *rm,
                    )
                } else {
                    crate::native::fp::canonicalize_fp(&bv, *eb, *sb)
                };
                ModelVal::Fp { eb: *eb, sb: *sb, bits }
            }
            Term::FpToBv { rm, arg, width, signed } => {
                let (eb, sb, bits) = match self.eval_with_env(arena, *arg, env) {
                    ModelVal::Fp { eb, sb, bits } => (eb, sb, bits),
                    _ => (5, 11, BigInt::ZERO),
                };
                let val = crate::native::fp::eval_fp_to_bv(*rm, &bits, eb, sb, *width, *signed)
                    .unwrap_or_else(|| {
                        if let Some(ModelVal::Bv { value, .. }) = self.term_vals.get(&term) {
                            value.clone()
                        } else {
                            BigInt::ZERO
                        }
                    });
                ModelVal::Bv { value: val, width: *width }
            }
            Term::FpToReal(arg) => {
                let (eb, sb, bits) = match self.eval_with_env(arena, *arg, env) {
                    ModelVal::Fp { eb, sb, bits } => (eb, sb, bits),
                    _ => (5, 11, BigInt::ZERO),
                };
                let r = crate::native::fp::fp_to_exact_rat(&bits, eb, sb).unwrap_or_else(|| {
                    if let Some(ModelVal::Real(r)) = self.term_vals.get(&term) {
                        r.clone()
                    } else {
                        BigRat::ZERO
                    }
                });
                ModelVal::Real(r)
            }
            Term::Var { name, sort } => env
                .get(name)
                .cloned()
                .or_else(|| self.var_vals.get(name).cloned())
                .or_else(|| self.term_vals.get(&term).cloned())
                .unwrap_or_else(|| default_val_for_sort(arena, *sort)),
            Term::Not(a) => ModelVal::Bool(!self.eval_bool_env(arena, *a, env)),
            Term::And(args) => {
                ModelVal::Bool(args.iter().all(|&a| self.eval_bool_env(arena, a, env)))
            }
            Term::Or(args) => {
                ModelVal::Bool(args.iter().any(|&a| self.eval_bool_env(arena, a, env)))
            }
            Term::Xor(a, b) => ModelVal::Bool(
                self.eval_bool_env(arena, *a, env) ^ self.eval_bool_env(arena, *b, env),
            ),
            Term::Implies(a, b) => ModelVal::Bool(
                !self.eval_bool_env(arena, *a, env) || self.eval_bool_env(arena, *b, env),
            ),
            Term::Eq(a, b) => {
                let va = self.eval_with_env(arena, *a, env);
                let vb = self.eval_with_env(arena, *b, env);
                ModelVal::Bool(self.val_eq(arena, &va, &vb))
            }
            Term::Distinct(args) => {
                let vals: Vec<ModelVal> =
                    args.iter().map(|&a| self.eval_with_env(arena, a, env)).collect();
                for i in 0..vals.len() {
                    for j in (i + 1)..vals.len() {
                        if self.val_eq(arena, &vals[i], &vals[j]) {
                            return ModelVal::Bool(false);
                        }
                    }
                }
                ModelVal::Bool(true)
            }
            Term::Ite(c, t, f) => {
                if self.eval_bool_env(arena, *c, env) {
                    self.eval_with_env(arena, *t, env)
                } else {
                    self.eval_with_env(arena, *f, env)
                }
            }
            Term::Neg(a) => match self.eval_with_env(arena, *a, env) {
                ModelVal::Int(n) => ModelVal::Int(n.negate()),
                ModelVal::Real(r) => ModelVal::Real(r.negate()),
                other => other,
            },
            Term::Add(args) => {
                if arena.term_sort(term) == arena.real_sort {
                    let mut acc = BigRat::ZERO;
                    for &a in args {
                        acc = acc.add_ref(&self.eval_rat_env(arena, a, env));
                    }
                    ModelVal::Real(acc)
                } else {
                    let mut acc = BigInt::ZERO;
                    for &a in args {
                        acc = acc.add_ref(&self.eval_int_env(arena, a, env));
                    }
                    ModelVal::Int(acc)
                }
            }
            Term::Sub(args) => {
                if arena.term_sort(term) == arena.real_sort {
                    let mut acc = self.eval_rat_env(arena, args[0], env);
                    for &a in &args[1..] {
                        acc = acc.sub_ref(&self.eval_rat_env(arena, a, env));
                    }
                    ModelVal::Real(acc)
                } else {
                    let mut acc = self.eval_int_env(arena, args[0], env);
                    for &a in &args[1..] {
                        acc = acc.sub_ref(&self.eval_int_env(arena, a, env));
                    }
                    ModelVal::Int(acc)
                }
            }
            Term::Mul(args) => {
                if arena.term_sort(term) == arena.real_sort {
                    let mut acc = BigRat::ONE;
                    for &a in args {
                        acc = acc.mul_ref(&self.eval_rat_env(arena, a, env));
                    }
                    ModelVal::Real(acc)
                } else {
                    let mut acc = BigInt::ONE;
                    for &a in args {
                        acc = acc.mul_ref(&self.eval_int_env(arena, a, env));
                    }
                    ModelVal::Int(acc)
                }
            }
            Term::RealDiv(a, b) => {
                let va = self.eval_rat_env(arena, *a, env);
                let vb = self.eval_rat_env(arena, *b, env);
                if vb.is_zero() {
                    self.term_vals
                        .get(&term)
                        .cloned()
                        .or_else(|| {
                            self.term_vals.iter().find_map(|(&tid, val)| {
                                if tid != term
                                    && let Term::RealDiv(ta, tb) = *arena.term(tid)
                                    && self.lookup_cached_rat(arena, ta).is_some_and(|r| r == va)
                                    && self
                                        .lookup_cached_rat(arena, tb)
                                        .is_some_and(|r| r.is_zero())
                                {
                                    Some(val.clone())
                                } else {
                                    None
                                }
                            })
                        })
                        .unwrap_or(ModelVal::Real(BigRat::ZERO))
                } else {
                    ModelVal::Real(va.div_ref(&vb))
                }
            }
            Term::IntDiv(a, b) => {
                let va = self.eval_int_env(arena, *a, env);
                let vb = self.eval_int_env(arena, *b, env);
                if vb.is_zero() {
                    self.term_vals
                        .get(&term)
                        .cloned()
                        .or_else(|| {
                            self.term_vals.iter().find_map(|(&tid, val)| {
                                if tid != term
                                    && let Term::IntDiv(ta, tb) = *arena.term(tid)
                                    && self.lookup_cached_int(arena, ta).is_some_and(|n| n == va)
                                    && self
                                        .lookup_cached_int(arena, tb)
                                        .is_some_and(|n| n.is_zero())
                                {
                                    Some(val.clone())
                                } else {
                                    None
                                }
                            })
                        })
                        .unwrap_or(ModelVal::Int(BigInt::ZERO))
                } else {
                    ModelVal::Int(va.div_rem_euclid(&vb).0)
                }
            }
            Term::IntMod(a, b) => {
                let va = self.eval_int_env(arena, *a, env);
                let vb = self.eval_int_env(arena, *b, env);
                if vb.is_zero() {
                    self.term_vals
                        .get(&term)
                        .cloned()
                        .or_else(|| {
                            self.term_vals.iter().find_map(|(&tid, val)| {
                                if tid != term
                                    && let Term::IntMod(ta, tb) = *arena.term(tid)
                                    && self.lookup_cached_int(arena, ta).is_some_and(|n| n == va)
                                    && self
                                        .lookup_cached_int(arena, tb)
                                        .is_some_and(|n| n.is_zero())
                                {
                                    Some(val.clone())
                                } else {
                                    None
                                }
                            })
                        })
                        .unwrap_or(ModelVal::Int(BigInt::ZERO))
                } else {
                    ModelVal::Int(va.div_rem_euclid(&vb).1)
                }
            }
            Term::Abs(a) => match self.eval_with_env(arena, *a, env) {
                ModelVal::Int(n) => ModelVal::Int(n.abs()),
                ModelVal::Real(r) => ModelVal::Real(r.abs()),
                other => other,
            },
            Term::Lt(a, b) => ModelVal::Bool(
                self.eval_rat_env(arena, *a, env) < self.eval_rat_env(arena, *b, env),
            ),
            Term::Le(a, b) => ModelVal::Bool(
                self.eval_rat_env(arena, *a, env) <= self.eval_rat_env(arena, *b, env),
            ),
            Term::Gt(a, b) => ModelVal::Bool(
                self.eval_rat_env(arena, *a, env) > self.eval_rat_env(arena, *b, env),
            ),
            Term::Ge(a, b) => ModelVal::Bool(
                self.eval_rat_env(arena, *a, env) >= self.eval_rat_env(arena, *b, env),
            ),
            Term::ToReal(a) => {
                ModelVal::Real(BigRat::from_bigint(self.eval_int_env(arena, *a, env)))
            }
            Term::ToInt(a) => ModelVal::Int(self.eval_rat_env(arena, *a, env).floor()),
            Term::IsInt(a) => ModelVal::Bool(self.eval_rat_env(arena, *a, env).is_integer()),
            Term::Select(arr, idx) => {
                let va = self.eval_with_env(arena, *arr, env);
                let vi = self.eval_with_env(arena, *idx, env);
                self.eval_array_select(arena, &va, &vi)
            }
            Term::Store(arr, idx, val) => {
                let va = self.eval_with_env(arena, *arr, env);
                let vi = self.eval_with_env(arena, *idx, env);
                let vv = self.eval_with_env(arena, *val, env);
                match va {
                    ModelVal::Array { sort, default, mut entries } => {
                        entries.push((vi, vv));
                        ModelVal::Array { sort, default, entries }
                    }
                    ModelVal::Lambda {
                        sort,
                        var,
                        var_sort,
                        body_term,
                        body_sexp,
                        mut overrides,
                    } => {
                        overrides.push((vi, vv));
                        ModelVal::Lambda { sort, var, var_sort, body_term, body_sexp, overrides }
                    }
                    other => other,
                }
            }
            Term::ConstArray { sort, value } => ModelVal::Array {
                sort: *sort,
                default: Box::new(self.eval_with_env(arena, *value, env)),
                entries: Vec::new(),
            },
            Term::MapArray { op, args, sort } => {
                if env.is_empty()
                    && let Some(v) = self.term_vals.get(&term)
                {
                    return v.clone();
                }
                let arg_arrs: Vec<ModelVal> =
                    args.iter().map(|&a| self.eval_with_env(arena, a, env)).collect();
                let defaults: Vec<ModelVal> = arg_arrs
                    .iter()
                    .map(|a| match a {
                        ModelVal::Array { default, .. } => (**default).clone(),
                        other => other.clone(),
                    })
                    .collect();
                let default = eval_map_op(op, &defaults);
                let mut keys: Vec<ModelVal> = Vec::new();
                for a in &arg_arrs {
                    if let ModelVal::Array { entries, .. } = a {
                        for (k, _) in entries {
                            if !keys.iter().any(|ek| ek.sem_eq(k)) {
                                keys.push(k.clone());
                            }
                        }
                    }
                }
                let mut entries = Vec::new();
                for k in keys {
                    let vals: Vec<ModelVal> =
                        arg_arrs.iter().map(|a| self.eval_array_select(arena, a, &k)).collect();
                    let out_v = eval_map_op(op, &vals);
                    if !out_v.sem_eq(&default) {
                        entries.push((k, out_v));
                    }
                }
                ModelVal::Array { sort: *sort, default: Box::new(default), entries }
            }
            Term::Tester { ctor, arg } => {
                let va = self.eval_with_env(arena, *arg, env);
                match va {
                    ModelVal::Datatype { ctor: c, .. } => ModelVal::Bool(c == *ctor),
                    _ => ModelVal::Bool(false),
                }
            }
            Term::App { func, args, sort } => {
                if arena.ctor_lookup.contains_key(func.as_str()) {
                    let eval_args =
                        args.iter().map(|&a| self.eval_with_env(arena, a, env)).collect();
                    return ModelVal::Datatype { ctor: func.clone(), args: eval_args };
                }
                if let Some((dt_name, ctor_idx, field_idx)) =
                    arena.selector_lookup.get(func.as_str())
                    && args.len() == 1
                {
                    let scr = self.eval_with_env(arena, args[0], env);
                    if let ModelVal::Datatype { ctor, args: fields } = scr
                        && arena.datatypes[dt_name].ctors[*ctor_idx].name == ctor
                        && let Some(fv) = fields.get(*field_idx)
                    {
                        return fv.clone();
                    }
                }
                let arg_vals: Vec<ModelVal> =
                    args.iter().map(|&a| self.eval_with_env(arena, a, env)).collect();
                if let Some(table) = self.func_tables.get(func.as_str()) {
                    for (k, v) in table {
                        if k.len() == arg_vals.len()
                            && k.iter().zip(&arg_vals).all(|(x, y)| x.sem_eq(y))
                        {
                            return v.clone();
                        }
                    }
                }
                self.term_vals
                    .get(&term)
                    .cloned()
                    .unwrap_or_else(|| default_val_for_sort(arena, *sort))
            }
            Term::Lambda { vars, body, sort } if vars.len() == 1 => {
                if let Some(v) = self.term_vals.get(&term) {
                    return v.clone();
                }
                let (var, var_sort) = vars[0].clone();
                let body_sexp =
                    self.term_to_lambda_sexp(arena, *body, &var, &binder_atom(arena, &var), 0);
                ModelVal::Lambda {
                    sort: *sort,
                    var,
                    var_sort,
                    body_term: *body,
                    body_sexp,
                    overrides: Vec::new(),
                }
            }
            _ => self
                .term_vals
                .get(&term)
                .cloned()
                .unwrap_or_else(|| default_val_for_sort(arena, arena.term_sort(term))),
        }
    }

    pub fn eval_array_select(&self, arena: &TermArena, arr: &ModelVal, idx: &ModelVal) -> ModelVal {
        match arr {
            ModelVal::Lambda { var, body_term, overrides, .. } => {
                for (k, v) in overrides.iter().rev() {
                    if self.val_eq(arena, k, idx) {
                        return v.clone();
                    }
                }
                let mut env = FxHashMap::default();
                env.insert(var.clone(), idx.clone());
                self.eval_with_env(arena, *body_term, &env)
            }
            _ => arr.array_select(idx),
        }
    }

    /// Verifies that every quantifier-free assertion evaluates to `true` in this model.
    /// Verifies that every quantifier-free assertion evaluates to `true` in this model.
    pub fn verify_assertions(
        &self,
        arena: &TermArena,
        assertions: &[TermId],
    ) -> Result<(), String> {
        for (i, &a) in assertions.iter().enumerate() {
            if let Err(detail) = self.verify_conjunct(arena, a) {
                return Err(format!("assertion #{i}: {detail}"));
            }
        }
        Ok(())
    }

    /// Verifies all quantifier-free conjuncts; skips conjuncts containing quantifiers
    /// already verified by MBQI / Skolemization.
    pub fn verify_assertions_skip_quants(
        &self,
        arena: &TermArena,
        assertions: &[TermId],
    ) -> Result<(), String> {
        for (i, &a) in assertions.iter().enumerate() {
            if let Err(detail) = self.verify_conjunct_skip_quants(arena, a) {
                return Err(format!("assertion #{i}: {detail}"));
            }
        }
        Ok(())
    }

    fn verify_conjunct_skip_quants(&self, arena: &TermArena, term: TermId) -> Result<(), String> {
        if let Term::And(args) = arena.term(term) {
            for &sub in args {
                self.verify_conjunct_skip_quants(arena, sub)?;
            }
            return Ok(());
        }
        if contains_quantifier(arena, term) {
            return Ok(());
        }
        self.verify_conjunct(arena, term)
    }

    fn verify_conjunct(&self, arena: &TermArena, term: TermId) -> Result<(), String> {
        if let Term::And(args) = arena.term(term) {
            for &sub in args {
                self.verify_conjunct(arena, sub)?;
            }
            return Ok(());
        }
        let v = self.eval(arena, term);
        if v != ModelVal::Bool(true) {
            let detail = self.describe_term_eval(arena, term, 0);
            return Err(format!("term {}: {detail}", term.0));
        }
        Ok(())
    }

    fn describe_term_eval(&self, arena: &TermArena, term: TermId, depth: usize) -> String {
        let v = self.eval(arena, term);
        if depth >= 5 {
            return format!("{:?}={v:?}", arena.term(term));
        }
        match arena.term(term) {
            Term::Eq(a, b) => format!(
                "Eq({:?}, {:?}) => lhs={:?}, rhs={:?}",
                arena.term(*a),
                arena.term(*b),
                self.eval(arena, *a),
                self.eval(arena, *b)
            ),
            Term::Implies(a, b) => format!(
                "Implies({}, {}) => {v:?}",
                self.describe_term_eval(arena, *a, depth + 1),
                self.describe_term_eval(arena, *b, depth + 1)
            ),
            Term::Ite(c, t, f) => format!(
                "Ite({}, {}, {}) => {v:?}",
                self.describe_term_eval(arena, *c, depth + 1),
                self.describe_term_eval(arena, *t, depth + 1),
                self.describe_term_eval(arena, *f, depth + 1)
            ),
            Term::Not(a) => {
                format!("Not({}) => {v:?}", self.describe_term_eval(arena, *a, depth + 1))
            }
            Term::And(args) => {
                let parts: Vec<String> = args
                    .iter()
                    .take(4)
                    .map(|&a| self.describe_term_eval(arena, a, depth + 1))
                    .collect();
                format!("And([{}]) => {v:?}", parts.join(", "))
            }
            Term::Or(args) => {
                let parts: Vec<String> = args
                    .iter()
                    .take(4)
                    .map(|&a| self.describe_term_eval(arena, a, depth + 1))
                    .collect();
                format!("Or([{}]) => {v:?}", parts.join(", "))
            }
            other => format!("{other:?} => {v:?}"),
        }
    }

    fn eval_bool_env(
        &self,
        arena: &TermArena,
        t: TermId,
        env: &FxHashMap<String, ModelVal>,
    ) -> bool {
        matches!(self.eval_with_env(arena, t, env), ModelVal::Bool(true))
    }

    fn lookup_cached_int(&self, arena: &TermArena, term: TermId) -> Option<BigInt> {
        if let Term::IntConst(n) = arena.term(term) {
            return Some(n.clone());
        }
        match self.term_vals.get(&term)? {
            ModelVal::Int(n) => Some(n.clone()),
            _ => None,
        }
    }

    fn lookup_cached_rat(&self, arena: &TermArena, term: TermId) -> Option<BigRat> {
        match arena.term(term) {
            Term::IntConst(n) => return Some(BigRat::from_bigint(n.clone())),
            Term::RealConst(r) => return Some(r.clone()),
            _ => {}
        }
        match self.term_vals.get(&term)? {
            ModelVal::Real(r) => Some(r.clone()),
            ModelVal::Int(n) => Some(BigRat::from_bigint(n.clone())),
            _ => None,
        }
    }

    fn eval_int_env(
        &self,
        arena: &TermArena,
        t: TermId,
        env: &FxHashMap<String, ModelVal>,
    ) -> BigInt {
        match self.eval_with_env(arena, t, env) {
            ModelVal::Int(n) => n,
            ModelVal::Real(r) => r.floor(),
            _ => BigInt::ZERO,
        }
    }

    fn eval_rat_env(
        &self,
        arena: &TermArena,
        t: TermId,
        env: &FxHashMap<String, ModelVal>,
    ) -> BigRat {
        match self.eval_with_env(arena, t, env) {
            ModelVal::Real(r) => r,
            ModelVal::Int(n) => BigRat::from_bigint(n),
            _ => BigRat::ZERO,
        }
    }
}

pub fn term_contains_var(arena: &TermArena, t: TermId, var_name: &str) -> bool {
    let mut stack = vec![t];
    let mut seen = rustc_hash::FxHashSet::default();
    while let Some(cur) = stack.pop() {
        if !seen.insert(cur) {
            continue;
        }
        match arena.term(cur) {
            Term::Var { name, .. } if name == var_name => return true,
            Term::Not(a)
            | Term::Neg(a)
            | Term::Abs(a)
            | Term::ToReal(a)
            | Term::ToInt(a)
            | Term::IsInt(a)
            | Term::Tester { arg: a, .. }
            | Term::ConstArray { value: a, .. }
            | Term::SeqUnit(a, _)
            | Term::SeqLen(a)
            | Term::StrFromCode(a)
            | Term::StrToCode(a)
            | Term::StrInCharRanges { str_term: a, .. } => stack.push(*a),
            Term::Xor(a, b)
            | Term::Implies(a, b)
            | Term::Eq(a, b)
            | Term::Lt(a, b)
            | Term::Le(a, b)
            | Term::Gt(a, b)
            | Term::Ge(a, b)
            | Term::RealDiv(a, b)
            | Term::IntDiv(a, b)
            | Term::IntMod(a, b)
            | Term::Select(a, b)
            | Term::SeqConcat(a, b)
            | Term::SeqNth(a, b)
            | Term::StrPrefixOf(a, b)
            | Term::StrSuffixOf(a, b)
            | Term::StrContains(a, b)
            | Term::StrLt(a, b)
            | Term::StrLe(a, b) => {
                stack.push(*a);
                stack.push(*b);
            }
            Term::Ite(a, b, c) | Term::Store(a, b, c) | Term::SeqExtract(a, b, c) => {
                stack.push(*a);
                stack.push(*b);
                stack.push(*c);
            }
            Term::And(args)
            | Term::Or(args)
            | Term::Distinct(args)
            | Term::Add(args)
            | Term::Sub(args)
            | Term::Mul(args)
            | Term::App { args, .. }
            | Term::MapArray { args, .. } => stack.extend(args),
            Term::Forall { vars, body, .. }
            | Term::Exists { vars, body, .. }
            | Term::Lambda { vars, body, .. }
                if !vars.iter().any(|(n, _)| n == var_name) =>
            {
                stack.push(*body);
            }
            _ => {}
        }
    }
    false
}

fn contains_quantifier(arena: &TermArena, t: TermId) -> bool {
    let mut stack = vec![t];
    let mut seen = rustc_hash::FxHashSet::default();
    while let Some(cur) = stack.pop() {
        if !seen.insert(cur) {
            continue;
        }
        match arena.term(cur) {
            Term::Forall { .. } | Term::Exists { .. } | Term::Lambda { .. } => return true,
            Term::Not(a)
            | Term::Neg(a)
            | Term::Abs(a)
            | Term::ToReal(a)
            | Term::ToInt(a)
            | Term::IsInt(a)
            | Term::Tester { arg: a, .. }
            | Term::ConstArray { value: a, .. }
            | Term::SeqUnit(a, _)
            | Term::SeqLen(a)
            | Term::StrFromCode(a)
            | Term::StrToCode(a)
            | Term::StrInCharRanges { str_term: a, .. } => stack.push(*a),
            Term::Xor(a, b)
            | Term::Implies(a, b)
            | Term::Eq(a, b)
            | Term::Lt(a, b)
            | Term::Le(a, b)
            | Term::Gt(a, b)
            | Term::Ge(a, b)
            | Term::RealDiv(a, b)
            | Term::IntDiv(a, b)
            | Term::IntMod(a, b)
            | Term::Select(a, b)
            | Term::SeqConcat(a, b)
            | Term::SeqNth(a, b)
            | Term::StrPrefixOf(a, b)
            | Term::StrSuffixOf(a, b)
            | Term::StrContains(a, b)
            | Term::StrLt(a, b)
            | Term::StrLe(a, b) => {
                stack.push(*a);
                stack.push(*b);
            }
            Term::Ite(a, b, c) | Term::Store(a, b, c) | Term::SeqExtract(a, b, c) => {
                stack.push(*a);
                stack.push(*b);
                stack.push(*c);
            }
            Term::And(args)
            | Term::Or(args)
            | Term::Distinct(args)
            | Term::Add(args)
            | Term::Sub(args)
            | Term::Mul(args)
            | Term::App { args, .. }
            | Term::MapArray { args, .. } => stack.extend(args),
            _ => {}
        }
    }
    false
}

fn eval_map_op(op: &str, args: &[ModelVal]) -> ModelVal {
    match op {
        "and" => ModelVal::Bool(args.iter().all(|a| matches!(a, ModelVal::Bool(true)))),
        "or" => ModelVal::Bool(args.iter().any(|a| matches!(a, ModelVal::Bool(true)))),
        "not" => ModelVal::Bool(!matches!(args.first(), Some(ModelVal::Bool(true)))),
        "=>" if args.len() == 2 => ModelVal::Bool(
            !matches!(args[0], ModelVal::Bool(true)) || matches!(args[1], ModelVal::Bool(true)),
        ),
        "xor" if args.len() == 2 => ModelVal::Bool(
            matches!(args[0], ModelVal::Bool(true)) ^ matches!(args[1], ModelVal::Bool(true)),
        ),
        "=" if args.len() == 2 => ModelVal::Bool(args[0].sem_eq(&args[1])),
        _ => ModelVal::Bool(false),
    }
}

struct ModelBuilder<'a> {
    arena: &'a TermArena,
    sat_model: &'a [bool],
    term_to_lit: &'a FxHashMap<TermId, Lit>,
    euf: &'a EufSolver,
    lia: &'a LiaSolver,
    lia_vals: Vec<BigRat>,
    arrays: &'a ArrayTheory,
    adt: &'a AdtTheory,
    has_active_quants: bool,
    class_vals: FxHashMap<NodeId, ModelVal>,
    uninterp_counters: FxHashMap<String, u32>,
    in_progress: FxHashMap<NodeId, bool>,
    class_str_const: FxHashMap<NodeId, String>,
    class_seq_len: FxHashMap<NodeId, TermId>,
    class_seq_nth: FxHashMap<NodeId, Vec<(TermId, TermId)>>,
}

impl<'a> ModelBuilder<'a> {
    fn resolve_node(
        &mut self,
        node: NodeId,
        class_ctor: &FxHashMap<NodeId, usize>,
        class_const_arr: &FxHashMap<NodeId, TermId>,
    ) -> ModelVal {
        let root = self.euf.find(node);
        if let Some(v) = self.class_vals.get(&root) {
            return v.clone();
        }
        let rep_term = self.euf.term_of(root);
        let sort = self.arena.term_sort(rep_term);
        if matches!(self.arena.sort(sort), Sort::Array(_, _)) {
            return self.resolve_array_root(root, sort, class_ctor, class_const_arr);
        }
        if self.in_progress.get(&root).copied().unwrap_or(false) {
            return default_val_for_sort(self.arena, sort);
        }
        self.in_progress.insert(root, true);

        let val = match self.arena.sort(sort).clone() {
            Sort::Bool => {
                let mut found = None;
                for &m in self.euf.class_members(root) {
                    let t = self.euf.term_of(m);
                    if let Term::BoolConst(b) = *self.arena.term(t) {
                        found = Some(b);
                        break;
                    }
                    if let Some(&lit) = self.term_to_lit.get(&t) {
                        found = Some(eval_lit(self.sat_model, lit));
                        break;
                    }
                }
                ModelVal::Bool(found.unwrap_or(false))
            }
            Sort::Int => {
                let mut found = None;
                for &m in self.euf.class_members(root) {
                    let t = self.euf.term_of(m);
                    if let Term::IntConst(n) = self.arena.term(t) {
                        found = Some(n.clone());
                        break;
                    }
                    if let Some(av) = self.lia.var_of(t) {
                        let r = &self.lia_vals[av as usize];
                        found = Some(r.floor());
                        break;
                    }
                }
                ModelVal::Int(found.unwrap_or(BigInt::ZERO))
            }
            Sort::Real => {
                let mut found = None;
                for &m in self.euf.class_members(root) {
                    let t = self.euf.term_of(m);
                    if let Term::RealConst(r) = self.arena.term(t) {
                        found = Some(r.clone());
                        break;
                    }
                    if let Some(av) = self.lia.var_of(t) {
                        found = Some(self.lia_vals[av as usize].clone());
                        break;
                    }
                }
                ModelVal::Real(found.unwrap_or(BigRat::ZERO))
            }
            Sort::Uninterpreted(name) => {
                let idx = self.uninterp_counters.entry(name.clone()).or_insert(0);
                let atom = format!("{name}!val!{idx}");
                *idx += 1;
                ModelVal::Uninterpreted(atom)
            }
            Sort::Datatype(dt_name) => {
                if let Some(&ci) = class_ctor.get(&root) {
                    let c = &self.adt.ctors[ci];
                    let ctor_name = self.arena.datatypes[&c.dt_name].ctors[c.ctor_idx].name.clone();
                    let mut args = Vec::with_capacity(c.args.len());
                    for &(_, arg_node) in &c.args {
                        let av = self.resolve_node(arg_node, class_ctor, class_const_arr);
                        args.push(av);
                    }
                    ModelVal::Datatype { ctor: ctor_name, args }
                } else {
                    // Pick the constructor selected by an active True tester, if any.
                    let active_ctor = self
                        .adt
                        .testers
                        .iter()
                        .find(|t| {
                            self.euf.find(t.arg_node) == root && eval_lit(self.sat_model, t.lit)
                        })
                        .map(|t| t.ctor_idx);
                    if let Some(def) = self.arena.datatypes.get(&dt_name) {
                        let ci = active_ctor.unwrap_or(0);
                        let ctor = &def.ctors[ci];
                        let mut args = Vec::with_capacity(ctor.fields.len());
                        for (fi, (_, fsort)) in ctor.fields.iter().enumerate() {
                            // Check if a selector `sel_fi(x)` for this class exists in EUF.
                            let sel_val = self
                                .adt
                                .selectors
                                .iter()
                                .find(|s| {
                                    self.euf.find(s.arg_node) == root
                                        && s.dt_name == dt_name
                                        && s.ctor_idx == ci
                                        && s.field_idx == fi
                                })
                                .map(|s| self.resolve_node(s.node, class_ctor, class_const_arr))
                                .unwrap_or_else(|| default_val_for_sort(self.arena, *fsort));
                            args.push(sel_val);
                        }
                        ModelVal::Datatype { ctor: ctor.name.clone(), args }
                    } else {
                        default_val_for_sort(self.arena, sort)
                    }
                }
            }
            Sort::Array(_, _) => self.resolve_array_root(root, sort, class_ctor, class_const_arr),
            Sort::String => {
                if let Some(s) = self.class_str_const.get(&root) {
                    ModelVal::Str(s.clone())
                } else {
                    let len = self.resolve_seq_len(root, class_ctor, class_const_arr);
                    let mut chars = vec!['a'; len];
                    if let Some(nths) = self.class_seq_nth.get(&root).cloned() {
                        for (idx_t, nth_t) in nths {
                            if let Some(i) =
                                self.resolve_int_term(idx_t, class_ctor, class_const_arr)
                                && i >= 0
                                && (i as usize) < len
                                && let Some(cp) =
                                    self.resolve_int_term(nth_t, class_ctor, class_const_arr)
                                && let Ok(u) = u32::try_from(cp)
                                && let Some(ch) = char::from_u32(u)
                            {
                                chars[i as usize] = ch;
                            }
                        }
                    }
                    ModelVal::Str(chars.into_iter().collect())
                }
            }
            Sort::Seq(elem_sort) => {
                let len = self.resolve_seq_len(root, class_ctor, class_const_arr);
                let mut elems = vec![default_val_for_sort(self.arena, elem_sort); len];
                if let Some(nths) = self.class_seq_nth.get(&root).cloned() {
                    for (idx_t, nth_t) in nths {
                        if let Some(i) = self.resolve_int_term(idx_t, class_ctor, class_const_arr)
                            && i >= 0
                            && (i as usize) < len
                        {
                            let v = if let Some(nn) = self.euf.node_of(nth_t) {
                                self.resolve_node(nn, class_ctor, class_const_arr)
                            } else if let Some(av) = self.lia.var_of(nth_t) {
                                let r = &self.lia_vals[av as usize];
                                if elem_sort == self.arena.int_sort {
                                    ModelVal::Int(r.floor())
                                } else {
                                    ModelVal::Real(r.clone())
                                }
                            } else if let Some(&lit) = self.term_to_lit.get(&nth_t) {
                                ModelVal::Bool(eval_lit(self.sat_model, lit))
                            } else {
                                default_val_for_sort(self.arena, elem_sort)
                            };
                            elems[i as usize] = v;
                        }
                    }
                }
                ModelVal::Seq(elem_sort, elems)
            }
            _ => default_val_for_sort(self.arena, sort),
        };

        self.in_progress.insert(root, false);
        self.class_vals.insert(root, val.clone());
        val
    }

    fn resolve_array_root(
        &mut self,
        root: NodeId,
        sort: SortId,
        class_ctor: &FxHashMap<NodeId, usize>,
        class_const_arr: &FxHashMap<NodeId, TermId>,
    ) -> ModelVal {
        if let Some(v) = self.class_vals.get(&root) {
            return v.clone();
        }
        if self.in_progress.get(&root).copied().unwrap_or(false) {
            return default_val_for_sort(self.arena, sort);
        }
        self.in_progress.insert(root, true);

        let val_sort = match *self.arena.sort(sort) {
            Sort::Array(_, v) => v,
            _ => self.arena.int_sort,
        };

        // 1. Determine base array value: prefer `ConstArray`, else `Store` chain, else `MapArray`,
        //    else default constant array for `val_sort`.
        let (default, mut entries) = if let Some(&val_term) = class_const_arr.get(&root) {
            let def = if let Some(vn) = self.euf.node_of(val_term) {
                self.resolve_node(vn, class_ctor, class_const_arr)
            } else {
                default_val_for_sort(self.arena, val_sort)
            };
            (def, Vec::new())
        } else if let Some(st) = self
            .arrays
            .stores
            .iter()
            .find(|st| self.euf.find(st.node) == root && self.euf.find(st.base_node) != root)
            .cloned()
        {
            let base_root = self.euf.find(st.base_node);
            let base_val = self.resolve_array_root(base_root, sort, class_ctor, class_const_arr);
            let k = self.resolve_node(st.idx_node, class_ctor, class_const_arr);
            let v = self.resolve_node(st.val_node, class_ctor, class_const_arr);
            if let ModelVal::Array { default, mut entries, .. } = base_val {
                entries.retain(|(ek, _)| !ek.sem_eq(&k));
                if !v.sem_eq(&default) {
                    entries.push((k, v));
                }
                (*default, entries)
            } else {
                (default_val_for_sort(self.arena, val_sort), vec![(k, v)])
            }
        } else if let Some(ma) =
            self.arrays.maps.iter().find(|ma| self.euf.find(ma.node) == root).cloned()
        {
            let mut arg_arrs = Vec::with_capacity(ma.args.len());
            for &a in &ma.args {
                let a_sort = self.arena.term_sort(a);
                let av = if let Some(an) = self.euf.node_of(a) {
                    self.resolve_array_root(self.euf.find(an), a_sort, class_ctor, class_const_arr)
                } else {
                    default_val_for_sort(self.arena, a_sort)
                };
                arg_arrs.push(av);
            }
            let defaults: Vec<ModelVal> = arg_arrs
                .iter()
                .map(|a| match a {
                    ModelVal::Array { default, .. } => (**default).clone(),
                    other => other.clone(),
                })
                .collect();
            let def = eval_map_op(&ma.op, &defaults);
            let mut keys: Vec<ModelVal> = Vec::new();
            for a in &arg_arrs {
                if let ModelVal::Array { entries, .. } = a {
                    for (k, _) in entries {
                        if !keys.iter().any(|ek| ek.sem_eq(k)) {
                            keys.push(k.clone());
                        }
                    }
                }
            }
            let mut ents = Vec::new();
            for k in keys {
                let vals: Vec<ModelVal> = arg_arrs.iter().map(|a| a.array_select(&k)).collect();
                let out_v = eval_map_op(&ma.op, &vals);
                if !out_v.sem_eq(&def) {
                    ents.push((k, out_v));
                }
            }
            (def, ents)
        } else {
            // For unconstrained base arrays under active universal quantifiers, pick the
            // majority observed `select` value as `default` so universal / co-finite / total-map
            // axioms (`forall x. select(s, x)`, `dom_f0`, `x != 5`) converge immediately in MBQI!
            let base_def = default_val_for_sort(self.arena, val_sort);
            let chosen_def = if self.has_active_quants {
                let mut counts: Vec<(ModelVal, usize)> = Vec::new();
                for sel in &self.arrays.selects {
                    if self.euf.find(sel.arr_node) == root {
                        let v = self.resolve_node(sel.node, class_ctor, class_const_arr);
                        if let Some((_, c)) = counts.iter_mut().find(|(ev, _)| ev.sem_eq(&v)) {
                            *c += 1;
                        } else {
                            counts.push((v, 1));
                        }
                    }
                }
                let def_cnt = counts
                    .iter()
                    .find(|(ev, _)| ev.sem_eq(&base_def))
                    .map(|(_, c)| *c)
                    .unwrap_or(0);
                let key_is_num = matches!(
                    self.arena.sort(sort),
                    Sort::Array(k, _)
                        if *k == self.arena.int_sort || *k == self.arena.real_sort
                );
                counts
                    .into_iter()
                    .filter(|(v, _)| !v.sem_eq(&base_def))
                    .max_by_key(|(_, c)| *c)
                    .and_then(|(v, c)| {
                        let ok =
                            if key_is_num { c >= 2 && c > def_cnt } else { c >= 1 && c >= def_cnt };
                        ok.then_some(v)
                    })
                    .unwrap_or(base_def)
            } else {
                base_def
            };
            (chosen_def, Vec::new())
        };

        // 2. Overlay all explicit `select` reads observed on this array class.
        for sel in &self.arrays.selects {
            if self.euf.find(sel.arr_node) == root {
                let k = self.resolve_node(sel.idx_node, class_ctor, class_const_arr);
                let v = self.resolve_node(sel.node, class_ctor, class_const_arr);
                entries.retain(|(ek, _)| !ek.sem_eq(&k));
                if !v.sem_eq(&default) {
                    entries.push((k, v));
                }
            }
        }
        // 3. Overlay any remaining `store` writes on this array class.
        for st in &self.arrays.stores {
            if self.euf.find(st.node) == root {
                let k = self.resolve_node(st.idx_node, class_ctor, class_const_arr);
                let v = self.resolve_node(st.val_node, class_ctor, class_const_arr);
                entries.retain(|(ek, _)| !ek.sem_eq(&k));
                if !v.sem_eq(&default) {
                    entries.push((k, v));
                }
            }
        }

        let val = ModelVal::Array { sort, default: Box::new(default), entries };
        self.in_progress.insert(root, false);
        self.class_vals.insert(root, val.clone());
        val
    }

    fn resolve_seq_len(
        &mut self,
        root: NodeId,
        class_ctor: &FxHashMap<NodeId, usize>,
        class_const_arr: &FxHashMap<NodeId, TermId>,
    ) -> usize {
        if let Some(&len_t) = self.class_seq_len.get(&root)
            && let Some(l) = self.resolve_int_term(len_t, class_ctor, class_const_arr)
            && l > 0
        {
            return (l as usize).min(crate::native::seq::MAX_SEQ_MODEL_LEN);
        }
        0
    }

    fn resolve_int_term(
        &mut self,
        tid: TermId,
        class_ctor: &FxHashMap<NodeId, usize>,
        class_const_arr: &FxHashMap<NodeId, TermId>,
    ) -> Option<i64> {
        if let Term::IntConst(n) = self.arena.term(tid) {
            return n.to_i64();
        }
        if let Some(av) = self.lia.var_of(tid) {
            return self.lia_vals[av as usize].floor().to_i64();
        }
        if let Some(n) = self.euf.node_of(tid)
            && let ModelVal::Int(bi) = self.resolve_node(n, class_ctor, class_const_arr)
        {
            return bi.to_i64();
        }
        None
    }
}

/// Encodes a Rust `String` into the SMT-LIB2 unquoted atom representation expected by
/// `crate::decode::decode_smt_string` (`\u{...}` escapes for non-printable/non-ASCII/`\` chars).
fn encode_smt_string_atom(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        let cp = ch as u32;
        if (0x20..=0x7E).contains(&cp) && ch != '\\' {
            out.push(ch);
        } else {
            out.push_str(&format!("\\u{{{cp:x}}}"));
        }
    }
    out
}

#[inline]
fn eval_lit(sat_model: &[bool], lit: Lit) -> bool {
    let v = sat_model.get(lit.var() as usize).copied().unwrap_or(false);
    if lit.is_neg() { !v } else { v }
}

/// Synthesizes a well-typed canonical default value for `sort` (avoiding infinite recursion on
/// recursive datatypes by picking a 0-ary / non-self-referential constructor first).
pub fn default_val_for_sort(arena: &TermArena, sort: SortId) -> ModelVal {
    default_val_rec(arena, sort, 0)
}

fn bv_or_fp_val(arena: &TermArena, tid: TermId, val: &BigInt, width: u32) -> ModelVal {
    if let Sort::FloatingPoint { eb, sb } = *arena.sort(arena.term_sort(tid)) {
        ModelVal::Fp { eb, sb, bits: crate::native::fp::canonicalize_fp(val, eb, sb) }
    } else {
        ModelVal::Bv { value: val.clone(), width }
    }
}

fn default_val_rec(arena: &TermArena, sort: SortId, depth: u32) -> ModelVal {
    match arena.sort(sort).clone() {
        Sort::Bool => ModelVal::Bool(false),
        Sort::Int => ModelVal::Int(BigInt::ZERO),
        Sort::Real => ModelVal::Real(BigRat::ZERO),
        Sort::BitVec(w) => ModelVal::Bv { value: BigInt::ZERO, width: w },
        Sort::FloatingPoint { eb, sb } => ModelVal::Fp { eb, sb, bits: BigInt::ZERO },
        Sort::RoundingMode => ModelVal::Rm(crate::native::ast::RoundingMode::Rne),
        Sort::String => ModelVal::Str(String::new()),
        Sort::Seq(e) => ModelVal::Seq(e, Vec::new()),
        Sort::Uninterpreted(name) => ModelVal::Uninterpreted(format!("{name}!val!0")),
        Sort::Array(_, v) => {
            let dv = default_val_rec(arena, v, depth + 1);
            ModelVal::Array { sort, default: Box::new(dv), entries: Vec::new() }
        }
        Sort::Datatype(dt_name) => {
            if let Some(def) = arena.datatypes.get(&dt_name) {
                // Prefer a constructor with no recursive self-fields (base case).
                let chosen = def
                    .ctors
                    .iter()
                    .find(|c| c.fields.is_empty())
                    .or_else(|| {
                        def.ctors.iter().find(|c| c.fields.iter().all(|(_, fs)| *fs != sort))
                    })
                    .unwrap_or(&def.ctors[0]);
                let args = if depth > 16 {
                    Vec::new()
                } else {
                    chosen
                        .fields
                        .iter()
                        .map(|(_, fs)| default_val_rec(arena, *fs, depth + 1))
                        .collect()
                };
                ModelVal::Datatype { ctor: chosen.name.clone(), args }
            } else {
                ModelVal::Uninterpreted(format!("{dt_name}!val!0"))
            }
        }
    }
}
