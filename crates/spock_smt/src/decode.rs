//! Decodes SMT-LIB2 model values returned by `(get-value ...)` into `spock_ir::Value`.

use rustc_hash::FxHashMap;
use spock_ir::{ActionId, Program, Ty, Type, TypeDefKind, TypeId, Value};

use crate::{encode::Encoded, sexp::Sexp, solver::Session};

/// A decoded state with its fields in declaration order (and optional step action + args).
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct DecodedState {
    pub action: Option<ActionId>,
    pub args: Vec<Value>,
    pub fields: Vec<Value>,
}

/// Decodes a `State` SMT expression from a `Sat` solver `session`, optionally knowing that
/// every abstract `declare-sort` was instantiated to a finite `card`-element datatype
/// (`T_{id}_a0 .. T_{id}_a{card-1}`).
pub(crate) fn decode_state_with_card(
    enc: &Encoded<'_>,
    session: &mut Session,
    state_expr: &str,
    action: Option<ActionId>,
    args: &[(String, Ty, String)],
    abstract_card: Option<usize>,
) -> Result<DecodedState, String> {
    let TypeDefKind::Struct(fields) = &enc.program.types[enc.program.state.index()].kind else {
        return Err("state type is not a struct".to_owned());
    };
    let mut queries = Vec::with_capacity(fields.len() + args.len());
    for fi in 0..fields.len() {
        queries.push(format!("(T_{}_f{fi} {state_expr})", enc.program.state.0));
    }
    for (_, _, expr) in args {
        queries.push(expr.clone());
    }
    // When decoding an un-instantiated abstract-sort model, also query abstract-typed model
    // constants so we have genuine in-scope SMT terms (`c_0`, ...) for every known atom.
    let const_query_start = queries.len();
    let mut const_query_tids = Vec::new();
    if abstract_card.is_none() && !enc.abstract_sorts.is_empty() {
        for (ci, c) in enc.program.consts.iter().enumerate() {
            if let Type::Def(tid) = enc.program.tys[c.ty.index()]
                && enc.abstract_sorts.contains(&tid.index())
            {
                queries.push(format!("c_{ci}"));
                const_query_tids.push(tid);
            }
        }
    }
    let sexps = session.get_values(&queries)?;
    let expanded: Vec<Sexp> = sexps.iter().map(|s| expand_lets(s, &FxHashMap::default())).collect();
    let mut seen_abstract_ids: FxHashMap<TypeId, Vec<u32>> = FxHashMap::default();
    let mut seen_abstract_terms: FxHashMap<TypeId, Vec<(String, u32)>> = FxHashMap::default();
    if abstract_card.is_none() && !enc.abstract_sorts.is_empty() {
        for s in &expanded {
            collect_abstract_atoms(s, &enc.abstract_sorts, &mut seen_abstract_ids);
        }
        for ((q, s), tid) in queries[const_query_start..]
            .iter()
            .zip(expanded[const_query_start..].iter())
            .zip(const_query_tids)
        {
            if let Some(atom) = s.as_atom()
                && let Some(idx) = parse_abstract_atom_idx(tid, atom)
            {
                let entry = seen_abstract_terms.entry(tid).or_default();
                if !entry.iter().any(|(_, existing)| *existing == idx) {
                    entry.push((q.clone(), idx));
                }
            }
        }
        for list in seen_abstract_ids.values_mut() {
            list.sort_unstable();
            list.dedup();
        }
        for list in seen_abstract_terms.values_mut() {
            list.sort_by_key(|(_, idx)| *idx);
        }
    }
    let mut dec = Decoder {
        enc,
        session,
        abstract_atoms: FxHashMap::default(),
        abstract_card,
        seen_abstract_ids,
        seen_abstract_terms,
    };
    let mut decoded_fields = Vec::with_capacity(fields.len());
    for ((field, sexp), q) in fields.iter().zip(expanded.iter()).zip(queries.iter()) {
        decoded_fields.push(dec.value(sexp, field.ty, Some(q))?);
    }
    let mut decoded_args = Vec::with_capacity(args.len());
    for (((_, ty, _), sexp), q) in args
        .iter()
        .zip(expanded[fields.len()..const_query_start].iter())
        .zip(queries[fields.len()..const_query_start].iter())
    {
        decoded_args.push(dec.value(sexp, *ty, Some(q))?);
    }
    Ok(DecodedState { action, args: decoded_args, fields: decoded_fields })
}

/// Decodes an integer SMT expression from a `Sat` solver `session`.
pub fn decode_int(session: &mut Session, expr: &str) -> Result<i64, String> {
    let vals = session.get_values(&[expr.to_owned()])?;
    parse_int(&vals[0])
}

struct Decoder<'a, 'p> {
    enc: &'a Encoded<'p>,
    session: &'a mut Session,
    abstract_atoms: FxHashMap<(TypeId, String), u32>,
    abstract_card: Option<usize>,
    seen_abstract_ids: FxHashMap<TypeId, Vec<u32>>,
    seen_abstract_terms: FxHashMap<TypeId, Vec<(String, u32)>>,
}

impl<'a, 'p> Decoder<'a, 'p> {
    fn program(&self) -> &'p Program {
        self.enc.program
    }

    fn value(&mut self, sexp: &Sexp, ty: Ty, smt_path: Option<&str>) -> Result<Value, String> {
        match &self.program().tys[ty.index()] {
            Type::Bool => match sexp.as_atom() {
                Some("true") => Ok(Value::Bool(true)),
                Some("false") => Ok(Value::Bool(false)),
                _ => Err(format!("expected Bool from solver, got {sexp:?}")),
            },
            Type::BitVec(_) => Err("SMT does not support fixed-width integers".into()),
            Type::Int | Type::Nat | Type::Range { .. } => Ok(Value::Int(parse_int(sexp)?)),
            Type::Char => {
                let code = parse_int(sexp)?;
                let ch = u32::try_from(code).ok().and_then(char::from_u32).ok_or_else(|| {
                    format!("invalid Unicode scalar codepoint {code} from solver")
                })?;
                Ok(Value::Char(ch))
            }
            Type::String => {
                let raw = sexp
                    .as_atom()
                    .ok_or_else(|| format!("expected String from solver, got {sexp:?}"))?;
                Ok(Value::String(decode_smt_string(raw)))
            }
            Type::Float(ft) => Ok(Value::Float(parse_float(sexp, *ft)?)),
            Type::Rational => Ok(Value::Rational(parse_rational(sexp)?)),
            Type::Def(id) => self.decode_def(sexp, *id, smt_path),
            Type::Tuple(elems) => {
                let elems = elems.clone();
                if elems.is_empty() {
                    return Ok(Value::Tuple(Vec::new()));
                }
                let list = sexp
                    .as_list()
                    .ok_or_else(|| format!("expected Tuple constructor, got {sexp:?}"))?;
                let ct = self.enc.canonical_tys[ty.index()].0;
                let mut out = Vec::with_capacity(elems.len());
                for (i, (sub, &et)) in list.iter().skip(1).zip(elems.iter()).enumerate() {
                    let sub_path = smt_path.map(|p| format!("(tup_{ct}_{i} {p})"));
                    out.push(self.value(sub, et, sub_path.as_deref())?);
                }
                Ok(Value::Tuple(out))
            }
            Type::Seq(elem) => {
                let elem = *elem;
                let mut items = Vec::new();
                self.decode_seq(sexp, elem, &mut items)?;
                Ok(Value::Seq(items))
            }
            Type::Set(elem) => {
                let elem = *elem;
                self.decode_set(sexp, elem, smt_path)
            }
            Type::Map(k, v) => {
                let (k, v) = (*k, *v);
                self.decode_map(sexp, k, v, smt_path)
            }
        }
    }

    fn decode_def(
        &mut self,
        sexp: &Sexp,
        id: TypeId,
        smt_path: Option<&str>,
    ) -> Result<Value, String> {
        match &self.program().types[id.index()].kind {
            TypeDefKind::Atoms(names) => {
                let atom = sexp
                    .as_atom()
                    .ok_or_else(|| format!("expected atom for T_{}, got {sexp:?}", id.0))?;
                let prefix = format!("T_{}_a", id.0);
                if let Some(rest) = atom.strip_prefix(&prefix)
                    && let Ok(idx) = rest.parse::<u32>()
                    && (idx as usize) < names.len()
                {
                    return Ok(Value::Atom(id, idx));
                }
                let next = self.abstract_atoms.keys().filter(|(t, _)| *t == id).count() as u32;
                let idx = *self.abstract_atoms.entry((id, atom.to_owned())).or_insert(next);
                Ok(Value::Atom(id, idx))
            }
            TypeDefKind::Abstract => {
                let atom = sexp.as_atom().ok_or_else(|| {
                    format!("expected abstract atom for T_{}, got {sexp:?}", id.0)
                })?;
                if let Some(idx) = parse_abstract_atom_idx(id, atom) {
                    return Ok(Value::Atom(id, idx));
                }
                let next = self.abstract_atoms.keys().filter(|(t, _)| *t == id).count() as u32;
                let idx = *self.abstract_atoms.entry((id, atom.to_owned())).or_insert(next);
                Ok(Value::Atom(id, idx))
            }
            TypeDefKind::Struct(fields) => {
                let field_tys: Vec<Ty> = fields.iter().map(|f| f.ty).collect();
                if field_tys.is_empty() {
                    return Ok(Value::Struct(id, Vec::new()));
                }
                let list = sexp
                    .as_list()
                    .ok_or_else(|| format!("expected struct constructor, got {sexp:?}"))?;
                let mut out = Vec::with_capacity(field_tys.len());
                for (fi, (sub, fty)) in list.iter().skip(1).zip(field_tys).enumerate() {
                    let sub_path = smt_path.map(|p| format!("(T_{}_f{fi} {p})", id.0));
                    out.push(self.value(sub, fty, sub_path.as_deref())?);
                }
                Ok(Value::Struct(id, out))
            }
            TypeDefKind::Variant(ctors) => {
                let (head, args): (&str, &[Sexp]) = match sexp {
                    Sexp::Atom(s) => (s.as_str(), &[]),
                    Sexp::List(items) => {
                        let h = items
                            .first()
                            .and_then(Sexp::as_atom)
                            .ok_or_else(|| format!("expected variant ctor, got {sexp:?}"))?;
                        (h, &items[1..])
                    }
                };
                let prefix = format!("T_{}_c", id.0);
                let ci: u32 = head
                    .strip_prefix(&prefix)
                    .and_then(|s| s.parse().ok())
                    .ok_or_else(|| format!("unexpected variant ctor `{head}` for T_{}", id.0))?;
                let field_tys: Vec<Ty> = ctors[ci as usize].fields.iter().map(|f| f.ty).collect();
                let mut out = Vec::with_capacity(field_tys.len());
                for (fi, (sub, fty)) in args.iter().zip(field_tys).enumerate() {
                    let sub_path = smt_path.map(|p| format!("(T_{}_c{ci}_f{fi} {p})", id.0));
                    out.push(self.value(sub, fty, sub_path.as_deref())?);
                }
                Ok(Value::Ctor(id, ci, out))
            }
        }
    }

    fn decode_seq(&mut self, sexp: &Sexp, elem: Ty, out: &mut Vec<Value>) -> Result<(), String> {
        if let Some(items) = sexp.as_list() {
            match items.first().and_then(Sexp::as_atom) {
                Some("as") => {
                    // `(as seq.empty (Seq ...))`
                    return Ok(());
                }
                Some("seq.unit") if items.len() == 2 => {
                    out.push(self.value(&items[1], elem, None)?);
                    return Ok(());
                }
                Some("seq.++") => {
                    for sub in &items[1..] {
                        self.decode_seq(sub, elem, out)?;
                    }
                    return Ok(());
                }
                _ => {}
            }
        }
        if sexp.as_atom() == Some("seq.empty") {
            return Ok(());
        }
        Err(format!("unexpected Seq value from solver: {sexp:?}"))
    }

    fn decode_set(
        &mut self,
        sexp: &Sexp,
        elem: Ty,
        smt_path: Option<&str>,
    ) -> Result<Value, String> {
        let mut entries = Vec::new();
        let mut default_in = false;
        let parsed = self.collect_array_stores(sexp, &mut entries, &mut default_in, true)?;
        if parsed
            && !default_in
            && entries.iter().all(|(_, v)| matches!(v.as_atom(), Some("true") | Some("false")))
        {
            let mut present: Vec<(Value, bool)> = Vec::new();
            for (k_sexp, v_sexp) in entries {
                let kv = self.value(&k_sexp, elem, None)?;
                let is_in = v_sexp.as_atom() == Some("true");
                if let Some(slot) = present.iter_mut().find(|(x, _)| *x == kv) {
                    slot.1 = is_in;
                } else {
                    present.push((kv, is_in));
                }
            }
            let mut items: Vec<Value> =
                present.into_iter().filter(|(_, b)| *b).map(|(v, _)| v).collect();
            items.sort_by(cmp_value);
            return Ok(Value::Set(items));
        }
        // Direct interval decoding for `(lambda ((v Int)) (and (<= lo v) (<= v hi)))` (etc.):
        // decode completely when `hi - lo <= 1024`, and fail cleanly (never silently truncate)
        // when the interval is larger than 1024 elements.
        if matches!(self.program().tys[elem.index()], Type::Int | Type::Nat | Type::Range { .. })
            && let Some((lo, hi)) = parse_int_interval_lambda(sexp)
            && lo <= hi
        {
            if hi.saturating_sub(lo) <= 1024 {
                return Ok(Value::Set((lo..=hi).map(Value::Int).collect()));
            }
            return Err(format!("integer set ({lo}..={hi}) is too large to decode completely"));
        }
        // Probe candidate elements using `smt_path` (always in scope in the solver, unlike Z3's
        // internal `(_ as-array k!N)` symbols) when the array is a lambda, complement, or `as-array`.
        if let Some(dom) = self.probe_domain_values(elem, sexp) {
            let arr_owned;
            let arr = match smt_path {
                Some(p) => p,
                None => {
                    arr_owned = format_sexp(sexp);
                    &arr_owned
                }
            };
            let queries: Vec<String> =
                dom.iter().map(|(smt_e, _)| format!("(select {arr} {smt_e})")).collect();
            let res = self.session.get_values(&queries)?;
            let flags = self.resolve_bool_answers(res)?;
            let mut pairs: Vec<(String, Value)> = dom
                .into_iter()
                .zip(flags)
                .filter(|(_, is_in)| *is_in)
                .map(|(pair, _)| pair)
                .collect();
            // For unbounded integer (or composite-containing-integer) sets, verify strictly
            // that the finite probe captured the entire set (`(= arr recon)` evaluates to literal
            // `true`). When the solver answers `false` or an unevaluated quantifier (e.g. a
            // lambda with computed elements outside the probe window), enumerate missing elements
            // in a fresh solver session and fail closed if completeness cannot be proved.
            if self.ty_has_int(elem) {
                let esort = self.enc.sort(elem);
                let mut recon = format!("((as const (Array {esort} Bool)) false)");
                for (smt_e, _) in &pairs {
                    recon = format!("(store {recon} {smt_e} true)");
                }
                let checks = self.session.get_values(&[format!("(= {arr} {recon})")])?;
                let complete = checks.first().and_then(Sexp::as_atom) == Some("true");
                if !complete {
                    if matches!(
                        self.program().tys[elem.index()],
                        Type::Int | Type::Nat | Type::Range { .. }
                    ) {
                        let known: Vec<i64> = pairs
                            .iter()
                            .filter_map(|(_, v)| match v {
                                Value::Int(n) => Some(*n),
                                _ => None,
                            })
                            .collect();
                        let extra = self.enumerate_int_keys(sexp, None, &known)?;
                        for k in extra {
                            pairs.push((crate::encode::smt_int(k), Value::Int(k)));
                        }
                    } else {
                        let known_smt: Vec<String> = pairs.iter().map(|(s, _)| s.clone()).collect();
                        let extra = self.enumerate_composite_keys(sexp, elem, None, &known_smt)?;
                        for k_sexp in extra {
                            let smt_k = format_sexp(&k_sexp);
                            let kv = self.value(&k_sexp, elem, None)?;
                            pairs.push((smt_k, kv));
                        }
                    }
                }
            }
            pairs.sort_by(|(_, a), (_, b)| cmp_value(a, b));
            pairs.dedup_by(|(_, a), (_, b)| a == b);
            return Ok(Value::Set(pairs.into_iter().map(|(_, v)| v).collect()));
        }
        // An un-instantiated abstract sort is always non-empty in SMT-LIB2. For a co-finite set
        // (`((as const (Array T_i Bool)) true)` with optional store overrides), populate the
        // discovered universe (or witness atom `0`) and apply every store override rather than
        // silently decoding a non-empty universal set as `{}`.
        if parsed
            && default_in
            && let Type::Def(id) = self.program().tys[elem.index()]
            && matches!(self.program().types[id.index()].kind, TypeDefKind::Abstract)
        {
            let universe = self
                .seen_abstract_ids
                .get(&id)
                .filter(|v| !v.is_empty())
                .cloned()
                .unwrap_or_else(|| vec![0]);
            let mut items: Vec<Value> = universe.into_iter().map(|i| Value::Atom(id, i)).collect();
            for (k_sexp, v_sexp) in entries {
                if let Ok(kv) = self.value(&k_sexp, elem, None) {
                    if v_sexp.as_atom() == Some("true") {
                        items.push(kv);
                    } else if v_sexp.as_atom() == Some("false") {
                        items.retain(|x| x != &kv);
                    }
                }
            }
            items.sort_by(cmp_value);
            items.dedup();
            return Ok(Value::Set(items));
        }
        Err("set value could not be decoded completely".to_owned())
    }

    /// Resolves a batch of solver boolean answers (e.g. `(select set elem)`). When the solver
    /// returns an unevaluated quantifier over finite sorts (such as Z3's response to probing a
    /// comprehension lambda), expands the quantifier into finite `or`/`and` instances and re-asks
    /// `get-value`. Never silently treats a non-literal answer as `false`.
    fn resolve_bool_answers(&mut self, mut answers: Vec<Sexp>) -> Result<Vec<bool>, String> {
        const MAX_ROUNDS: usize = 3;
        for _ in 0..MAX_ROUNDS {
            let mut pending: Vec<(usize, String)> = Vec::new();
            let mut unresolved = false;
            for (i, ans) in answers.iter().enumerate() {
                if matches!(ans.as_atom(), Some("true") | Some("false")) {
                    continue;
                }
                let expanded_let = expand_lets(ans, &FxHashMap::default());
                if let Some(ground) = self.expand_finite_quantifiers(&expanded_let) {
                    pending.push((i, ground));
                } else {
                    unresolved = true;
                }
            }
            if pending.is_empty() {
                break;
            }
            let queries: Vec<String> = pending.iter().map(|(_, q)| q.clone()).collect();
            let refreshed = self.session.get_values(&queries)?;
            for ((idx, _), val) in pending.into_iter().zip(refreshed) {
                answers[idx] = val;
            }
            if unresolved {
                break;
            }
        }
        let mut out = Vec::with_capacity(answers.len());
        for ans in answers {
            match ans.as_atom() {
                Some("true") => out.push(true),
                Some("false") => out.push(false),
                _ => {
                    return Err("set membership could not be decoded completely".to_owned());
                }
            }
        }
        Ok(out)
    }

    /// Expands finite-sort `exists`/`forall` quantifiers inside `sexp` into ground `or`/`and`
    /// `let`-expressions so the solver can evaluate them to `true` or `false`.
    fn expand_finite_quantifiers(&mut self, sexp: &Sexp) -> Option<String> {
        let (out, changed) = self.expand_finite_quantifiers_inner(sexp);
        changed.then_some(out)
    }

    fn expand_finite_quantifiers_inner(&mut self, sexp: &Sexp) -> (String, bool) {
        let Some(items) = sexp.as_list() else {
            return (format_sexp(sexp), false);
        };
        if items.len() == 3
            && let Some(q @ ("exists" | "forall")) = items[0].as_atom()
            && let Some(bindings) = items[1].as_list()
        {
            let mut domains: Vec<(String, Vec<String>)> = Vec::with_capacity(bindings.len());
            let mut total: usize = 1;
            let mut all_finite = !bindings.is_empty();
            for b in bindings {
                let Some(pair) = b.as_list() else {
                    all_finite = false;
                    break;
                };
                if pair.len() != 2 {
                    all_finite = false;
                    break;
                }
                let Some(var) = pair[0].as_atom() else {
                    all_finite = false;
                    break;
                };
                let Some(sort_name) = pair[1].as_atom() else {
                    all_finite = false;
                    break;
                };
                let Some(vals) = self.finite_sort_smt_terms(sort_name, 64) else {
                    all_finite = false;
                    break;
                };
                total = total.saturating_mul(vals.len());
                if total > 64 {
                    all_finite = false;
                    break;
                }
                domains.push((var.to_owned(), vals));
            }
            if all_finite {
                let (body_str, _) = self.expand_finite_quantifiers_inner(&items[2]);
                let mut rows: Vec<Vec<(String, String)>> = vec![Vec::new()];
                for (var, vals) in &domains {
                    let mut next = Vec::with_capacity(rows.len() * vals.len());
                    for row in &rows {
                        for v in vals {
                            let mut r = row.clone();
                            r.push((var.clone(), v.clone()));
                            next.push(r);
                        }
                    }
                    rows = next;
                }
                if rows.is_empty() {
                    return (if q == "exists" { "false" } else { "true" }.to_owned(), true);
                }
                let op = if q == "exists" { "or" } else { "and" };
                let mut parts = Vec::with_capacity(rows.len());
                for row in rows {
                    let binds: Vec<String> =
                        row.into_iter().map(|(var, val)| format!("({var} {val})")).collect();
                    parts.push(format!("(let ({}) {body_str})", binds.join(" ")));
                }
                return if parts.len() == 1
                    && let Some(part) = parts.pop()
                {
                    (part, true)
                } else {
                    (format!("({op} {})", parts.join(" ")), true)
                };
            }
        }
        let mut changed = false;
        let mut rendered = Vec::with_capacity(items.len());
        for item in items {
            let (s, c) = self.expand_finite_quantifiers_inner(item);
            changed |= c;
            rendered.push(s);
        }
        (format!("({})", rendered.join(" ")), changed)
    }

    fn finite_sort_smt_terms(&mut self, sort_name: &str, limit: usize) -> Option<Vec<String>> {
        if sort_name == "Bool" {
            return Some(vec!["false".to_owned(), "true".to_owned()]);
        }
        let id_str = sort_name.strip_prefix("T_")?;
        let id: u32 = id_str.parse().ok()?;
        let tid = TypeId(id);
        if tid.index() >= self.program().types.len() {
            return None;
        }
        self.finite_def_values(tid, limit)
            .map(|vals| vals.into_iter().map(|(smt, _)| smt).collect())
    }

    fn decode_map(
        &mut self,
        sexp: &Sexp,
        kty: Ty,
        vty: Ty,
        smt_path: Option<&str>,
    ) -> Result<Value, String> {
        let mut entries = Vec::new();
        let mut default_some = false;
        let parsed = self.collect_array_stores(sexp, &mut entries, &mut default_some, false)?;
        let cv = self.enc.canonical_tys[vty.index()].0;
        // When `parsed && !default_some`, `entries` already holds every explicit store (including
        // out-of-type keys of any sort) and preserves live `val_path` for nested values below.
        // For lambda / `as-array` / co-finite maps (`!parsed || default_some`), probe the key
        // domain and check array completeness whenever keys contain an unbounded integer sort.
        if (!parsed || default_some)
            && let Some(dom) = self.probe_domain_values(kty, sexp)
        {
            let arr_owned;
            let arr = match smt_path {
                Some(p) => p,
                None => {
                    arr_owned = format_sexp(sexp);
                    &arr_owned
                }
            };
            let queries: Vec<String> =
                dom.iter().map(|(smt_k, _)| format!("(select {arr} {smt_k})")).collect();
            let res = self.session.get_values(&queries)?;
            let mut pairs = Vec::new();
            let mut matched_smt_keys = Vec::new();
            let mut matched_ints = Vec::new();
            for ((smt_k, kv), opt_sexp) in dom.into_iter().zip(res) {
                let opt_sexp = expand_lets(&opt_sexp, &FxHashMap::default());
                let val_path = format!("(opt_val_{cv} (select {arr} {smt_k}))");
                if let Some(val) = self.decode_opt(&opt_sexp, vty, Some(&val_path))? {
                    if let Value::Int(n) = kv {
                        matched_ints.push(n);
                    }
                    matched_smt_keys.push(smt_k);
                    pairs.push((kv, val));
                }
            }
            if self.ty_has_int(kty) {
                let ksort = self.enc.sort(kty);
                let mut recon =
                    format!("((as const (Array {ksort} Opt_{cv})) (as OptNone_{cv} Opt_{cv}))");
                for smt_k in &matched_smt_keys {
                    recon = format!("(store {recon} {smt_k} (select {arr} {smt_k}))");
                }
                let checks = self.session.get_values(&[format!("(= {arr} {recon})")])?;
                let complete = checks.first().and_then(Sexp::as_atom) == Some("true");
                if !complete {
                    if matches!(
                        self.program().tys[kty.index()],
                        Type::Int | Type::Nat | Type::Range { .. }
                    ) {
                        let extra = self.enumerate_int_keys(sexp, Some(cv), &matched_ints)?;
                        if !extra.is_empty() {
                            let extra_queries: Vec<String> = extra
                                .iter()
                                .map(|k| format!("(select {arr} {})", crate::encode::smt_int(*k)))
                                .collect();
                            let extra_res = self.session.get_values(&extra_queries)?;
                            for (k, opt_sexp) in extra.into_iter().zip(extra_res) {
                                let smt_k = crate::encode::smt_int(k);
                                let opt_sexp = expand_lets(&opt_sexp, &FxHashMap::default());
                                let val_path = format!("(opt_val_{cv} (select {arr} {smt_k}))");
                                let val = self
                                    .decode_opt(&opt_sexp, vty, Some(&val_path))?
                                    .ok_or_else(|| {
                                        "integer-keyed map entry could not be decoded completely"
                                            .to_owned()
                                    })?;
                                pairs.push((Value::Int(k), val));
                            }
                        }
                    } else {
                        let extra =
                            self.enumerate_composite_keys(sexp, kty, Some(cv), &matched_smt_keys)?;
                        if !extra.is_empty() {
                            let extra_smt: Vec<String> = extra.iter().map(format_sexp).collect();
                            let extra_queries: Vec<String> =
                                extra_smt.iter().map(|sk| format!("(select {arr} {sk})")).collect();
                            let extra_res = self.session.get_values(&extra_queries)?;
                            for ((k_sexp, smt_k), opt_sexp) in
                                extra.into_iter().zip(extra_smt).zip(extra_res)
                            {
                                let kv = self.value(&k_sexp, kty, None)?;
                                let opt_sexp = expand_lets(&opt_sexp, &FxHashMap::default());
                                let val_path = format!("(opt_val_{cv} (select {arr} {smt_k}))");
                                let val = self
                                    .decode_opt(&opt_sexp, vty, Some(&val_path))?
                                    .ok_or_else(|| {
                                        "composite-keyed map entry could not be decoded completely"
                                            .to_owned()
                                    })?;
                                pairs.push((kv, val));
                            }
                        }
                    }
                }
            }
            pairs.sort_by(|(a, _), (b, _)| cmp_value(a, b));
            pairs.dedup_by(|(a, _), (b, _)| a == b);
            return Ok(Value::Map(pairs));
        }
        if parsed
            && default_some
            && matches!(self.program().tys[kty.index()], Type::Int | Type::Nat)
        {
            return Err("infinite integer-keyed map cannot be decoded completely".to_owned());
        }
        let mut pairs: Vec<(Value, Option<Value>)> = Vec::new();
        // Co-finite total map over an un-instantiated abstract sort (`((as const ...) (OptSome v))`):
        // seed every discovered atom (or witness atom `0`) with the default value before applying
        // store overrides.
        if parsed
            && default_some
            && let Type::Def(id) = self.program().tys[kty.index()]
            && matches!(self.program().types[id.index()].kind, TypeDefKind::Abstract)
            && let Some(def_sexp) = array_const_default(sexp)
            && let Some(def_val) = self.decode_opt(def_sexp, vty, None)?
        {
            let universe = self
                .seen_abstract_ids
                .get(&id)
                .filter(|v| !v.is_empty())
                .cloned()
                .unwrap_or_else(|| vec![0]);
            for idx in universe {
                pairs.push((Value::Atom(id, idx), Some(def_val.clone())));
            }
        }
        for (k_sexp, opt_sexp) in entries {
            let kv = self.value(&k_sexp, kty, None)?;
            let val_path =
                smt_path.map(|p| format!("(opt_val_{cv} (select {p} {}))", format_sexp(&k_sexp)));
            let vv = self.decode_opt(&opt_sexp, vty, val_path.as_deref())?;
            if let Some(slot) = pairs.iter_mut().find(|(k, _)| *k == kv) {
                slot.1 = vv;
            } else {
                pairs.push((kv, vv));
            }
        }
        let mut out: Vec<(Value, Value)> =
            pairs.into_iter().filter_map(|(k, v)| v.map(|v| (k, v))).collect();
        out.sort_by(|(a, _), (b, _)| cmp_value(a, b));
        Ok(Value::Map(out))
    }

    /// Returns true if `ty` (or any field/variant/tuple/element inside it) is encoded over
    /// SMT `Int`, so an unconstrained model array may contain keys outside `ty`'s finite domain.
    fn ty_has_int(&self, ty: Ty) -> bool {
        match &self.program().tys[ty.index()] {
            Type::Int | Type::Nat | Type::Range { .. } => true,
            Type::Bool
            | Type::BitVec(_)
            | Type::Float(_)
            | Type::Rational
            | Type::Char
            | Type::String => false,
            Type::Tuple(elems) => elems.iter().any(|&t| self.ty_has_int(t)),
            Type::Set(e) | Type::Seq(e) => self.ty_has_int(*e),
            Type::Map(k, v) => self.ty_has_int(*k) || self.ty_has_int(*v),
            Type::Def(id) => match &self.program().types[id.index()].kind {
                TypeDefKind::Atoms(_) | TypeDefKind::Abstract => false,
                TypeDefKind::Struct(fields) => fields.iter().any(|f| self.ty_has_int(f.ty)),
                TypeDefKind::Variant(ctors) => {
                    ctors.iter().any(|c| c.fields.iter().any(|f| self.ty_has_int(f.ty)))
                }
            },
        }
    }

    /// Enumerates composite keys (tuples, structs, variants/Options containing `Int`/`Range`)
    /// present in a closed model array term `sexp` that were not in `known_smt`.
    fn enumerate_composite_keys(
        &self,
        sexp: &Sexp,
        kty: Ty,
        opt_cv: Option<u32>,
        known_smt: &[String],
    ) -> Result<Vec<Sexp>, String> {
        use std::fmt::Write as _;
        const MAX_EXTRA_KEYS: usize = 64;
        let ksort = self.enc.sort(kty);
        let arr_term = format_sexp(sexp);
        let membership = match opt_cv {
            None => format!("(select {arr_term} __spock_enum_el)"),
            Some(cv) => format!("((_ is OptSome_{cv}) (select {arr_term} __spock_enum_el))"),
        };
        let mut helper =
            Session::start(self.session.solver(), std::time::Duration::from_secs(2), false)
                .map_err(|_| "composite set/map could not be decoded completely".to_owned())?;
        let mut blocked: Vec<String> = known_smt.to_vec();
        let mut found = Vec::new();
        loop {
            let mut script = String::with_capacity(self.enc.preamble.len() + 512);
            script.push_str(&self.enc.preamble);
            let _ = writeln!(script, "(declare-const __spock_enum_el {ksort})");
            let _ = writeln!(script, "(assert {membership})");
            for k in &blocked {
                let _ = writeln!(script, "(assert (not (= __spock_enum_el {k})))");
            }
            helper
                .send(&script)
                .map_err(|_| "composite set/map could not be decoded completely".to_owned())?;
            match helper.check_sat() {
                Ok(crate::solver::CheckSat::Unsat) => return Ok(found),
                Ok(crate::solver::CheckSat::Sat) => {
                    if found.len() >= MAX_EXTRA_KEYS {
                        return Err(
                            "composite set/map is too large to decode completely".to_owned()
                        );
                    }
                    let vals =
                        helper.get_values(&["__spock_enum_el".to_owned()]).map_err(|_| {
                            "composite set/map could not be decoded completely".to_owned()
                        })?;
                    let raw = vals.into_iter().next().ok_or_else(|| {
                        "composite set/map could not be decoded completely".to_owned()
                    })?;
                    let expanded = expand_lets(&raw, &FxHashMap::default());
                    let smt_k = format_sexp(&expanded);
                    if blocked.contains(&smt_k) {
                        return Err("composite set/map could not be decoded completely".to_owned());
                    }
                    blocked.push(smt_k);
                    found.push(expanded);
                    helper.reset().map_err(|_| {
                        "composite set/map could not be decoded completely".to_owned()
                    })?;
                }
                Ok(crate::solver::CheckSat::Unknown(_)) | Err(_) => {
                    return Err("composite set/map could not be decoded completely".to_owned());
                }
            }
        }
    }

    /// Enumerates all `Int` members (when `opt_cv` is `None`) or `Int` map keys (when
    /// `opt_cv` is `Some(cv)`) of a closed model array term `sexp` that were not already in
    /// `known`, using a fresh short-lived solver session. Succeeds only when the solver proves
    /// `unsat` (no further elements exist); fails closed on cap, `unknown`, or solver error.
    fn enumerate_int_keys(
        &self,
        sexp: &Sexp,
        opt_cv: Option<u32>,
        known: &[i64],
    ) -> Result<Vec<i64>, String> {
        use std::fmt::Write as _;
        const MAX_EXTRA_INT_KEYS: usize = 64;
        let arr_term = format_sexp(sexp);
        let membership = match opt_cv {
            None => format!("(select {arr_term} __spock_enum_el)"),
            Some(cv) => format!("((_ is OptSome_{cv}) (select {arr_term} __spock_enum_el))"),
        };
        let mut helper =
            Session::start(self.session.solver(), std::time::Duration::from_secs(2), false)
                .map_err(|_| "integer set/map could not be decoded completely".to_owned())?;
        let mut blocked: Vec<i64> = known.to_vec();
        blocked.sort_unstable();
        blocked.dedup();
        let mut found = Vec::new();
        loop {
            let mut script = String::with_capacity(self.enc.preamble.len() + 512);
            script.push_str(&self.enc.preamble);
            script.push_str("(declare-const __spock_enum_el Int)\n");
            let _ = writeln!(script, "(assert {membership})");
            for &k in &blocked {
                let _ = writeln!(
                    script,
                    "(assert (not (= __spock_enum_el {})))",
                    crate::encode::smt_int(k)
                );
            }
            helper
                .send(&script)
                .map_err(|_| "integer set/map could not be decoded completely".to_owned())?;
            match helper.check_sat() {
                Ok(crate::solver::CheckSat::Unsat) => return Ok(found),
                Ok(crate::solver::CheckSat::Sat) => {
                    if found.len() >= MAX_EXTRA_INT_KEYS {
                        return Err("integer set/map is too large to decode completely".to_owned());
                    }
                    let k = decode_int(&mut helper, "__spock_enum_el").map_err(|_| {
                        "integer set/map could not be decoded completely".to_owned()
                    })?;
                    if blocked.contains(&k) {
                        return Err("integer set/map could not be decoded completely".to_owned());
                    }
                    blocked.push(k);
                    found.push(k);
                    helper.reset().map_err(|_| {
                        "integer set/map could not be decoded completely".to_owned()
                    })?;
                }
                Ok(crate::solver::CheckSat::Unknown(_)) | Err(_) => {
                    return Err("integer set/map could not be decoded completely".to_owned());
                }
            }
        }
    }

    fn decode_opt(
        &mut self,
        sexp: &Sexp,
        vty: Ty,
        val_path: Option<&str>,
    ) -> Result<Option<Value>, String> {
        let cv = self.enc.canonical_tys[vty.index()].0;
        let none_name = format!("OptNone_{cv}");
        let some_name = format!("OptSome_{cv}");
        if sexp.as_atom() == Some(none_name.as_str()) {
            return Ok(None);
        }
        if let Some(items) = sexp.as_list()
            && items.len() == 2
            && items[0].as_atom() == Some(some_name.as_str())
        {
            return Ok(Some(self.value(&items[1], vty, val_path)?));
        }
        Err(format!("unexpected Option value for Opt_{cv}: {sexp:?}"))
    }

    /// Unwinds nested `(store (store ((as const ...) default) k1 v1) k2 v2)` in chronological
    /// order (earliest store first). Returns `false` if the array is a `lambda` or unknown form.
    fn collect_array_stores(
        &self,
        sexp: &Sexp,
        out: &mut Vec<(Sexp, Sexp)>,
        default_truthy: &mut bool,
        is_set: bool,
    ) -> Result<bool, String> {
        let Some(items) = sexp.as_list() else {
            return Ok(false);
        };
        if items.len() == 4 && items[0].as_atom() == Some("store") {
            let ok = self.collect_array_stores(&items[1], out, default_truthy, is_set)?;
            out.push((items[2].clone(), items[3].clone()));
            return Ok(ok);
        }
        if items.len() == 2
            && let Some(head) = items[0].as_list()
            && head.len() == 3
            && head[0].as_atom() == Some("as")
            && head[1].as_atom() == Some("const")
        {
            *default_truthy = if is_set {
                items[1].as_atom() == Some("true")
            } else {
                items[1].as_list().is_some()
            };
            return Ok(true);
        }
        Ok(false)
    }

    /// Like [`finite_domain_values`], plus a probe set for unbounded `Int` or `Nat` combining `-8..=32`
    /// with integer literals appearing in the program and in the solver's model S-expression
    /// (plus neighbors `n - 1, n, n + 1`), so large values like `150..=152` decode cleanly.
    fn probe_domain_values(&mut self, ty: Ty, hint_sexp: &Sexp) -> Option<Vec<(String, Value)>> {
        if let Some(dom) = self.finite_domain_values(ty) {
            return Some(dom);
        }
        let ints = &self.program().tys[ty.index()];
        if matches!(ints, Type::Int | Type::Nat) {
            let natural = matches!(ints, Type::Nat);
            let mut pts = std::collections::BTreeSet::new();
            for n in -8..=32_i64 {
                pts.insert(n);
            }
            let mut add_near = |n: i64| {
                pts.insert(n.saturating_sub(1));
                pts.insert(n);
                pts.insert(n.saturating_add(1));
            };
            for &n in self.enc.const_ints.values() {
                add_near(n);
            }
            let mut prog_ints = Vec::new();
            collect_program_ints(self.program(), &mut prog_ints);
            for n in prog_ints {
                add_near(n);
            }
            let mut sexp_ints = Vec::new();
            collect_sexp_ints(hint_sexp, &mut sexp_ints);
            for n in sexp_ints {
                add_near(n);
            }
            let sorted_hints: Vec<i64> = pts.iter().copied().collect();
            for win in sorted_hints.windows(2) {
                if win[1] > win[0] && win[1].saturating_sub(win[0]) <= 1024 {
                    for k in win[0]..=win[1] {
                        pts.insert(k);
                    }
                }
            }
            // A `Nat` has no negative values to probe (RFD0018).
            pts.retain(|n| !natural || *n >= 0);
            return Some(
                pts.into_iter().map(|n| (crate::encode::smt_int(n), Value::Int(n))).collect(),
            );
        }
        None
    }

    fn finite_domain_values(&mut self, ty: Ty) -> Option<Vec<(String, Value)>> {
        self.finite_domain_values_lim(ty, 64)
    }

    fn finite_domain_values_lim(&mut self, ty: Ty, limit: usize) -> Option<Vec<(String, Value)>> {
        match &self.program().tys[ty.index()] {
            Type::Bool => Some(vec![
                ("false".to_owned(), Value::Bool(false)),
                ("true".to_owned(), Value::Bool(true)),
            ]),
            Type::Range { lo, hi } => {
                let (&lo, &hi) = (self.enc.const_ints.get(lo)?, self.enc.const_ints.get(hi)?);
                if lo > hi || (hi - lo) as usize >= limit {
                    return None;
                }
                Some((lo..=hi).map(|n| (crate::encode::smt_int(n), Value::Int(n))).collect())
            }
            Type::Def(id) => self.finite_def_values(*id, limit),
            Type::Tuple(elems) => {
                let elems = elems.clone();
                let ct = self.enc.canonical_tys[ty.index()].0;
                let rows = self.cartesian_values(&elems, limit)?;
                Some(
                    rows.into_iter()
                        .map(|(s, v)| {
                            let smt = if s.is_empty() {
                                format!("mk_Tup_{ct}")
                            } else {
                                format!("(mk_Tup_{ct} {})", s.join(" "))
                            };
                            (smt, Value::Tuple(v))
                        })
                        .collect(),
                )
            }
            Type::Int
            | Type::Nat
            | Type::BitVec(_)
            | Type::Float(_)
            | Type::Rational
            | Type::Char
            | Type::String
            | Type::Set(_)
            | Type::Map(_, _)
            | Type::Seq(_) => None,
        }
    }

    fn finite_def_values(&mut self, id: TypeId, limit: usize) -> Option<Vec<(String, Value)>> {
        match &self.program().types[id.index()].kind {
            TypeDefKind::Atoms(names) if names.len() <= limit => Some(
                (0..names.len())
                    .map(|a| (format!("T_{}_a{a}", id.0), Value::Atom(id, a as u32)))
                    .collect(),
            ),
            TypeDefKind::Atoms(_) => None,
            TypeDefKind::Abstract => {
                if let Some(card) = self.abstract_card
                    && card <= limit
                {
                    return Some(
                        (0..card)
                            .map(|a| (format!("T_{}_a{a}", id.0), Value::Atom(id, a as u32)))
                            .collect(),
                    );
                }
                if let Some(terms) = self.seen_abstract_terms.get(&id)
                    && !terms.is_empty()
                    && terms.len() <= limit
                {
                    return Some(
                        terms
                            .iter()
                            .map(|(smt_term, idx)| (smt_term.clone(), Value::Atom(id, *idx)))
                            .collect(),
                    );
                }
                None
            }
            TypeDefKind::Struct(fields) => {
                let ftys: Vec<Ty> = fields.iter().map(|f| f.ty).collect();
                let rows = self.cartesian_values(&ftys, limit)?;
                Some(
                    rows.into_iter()
                        .map(|(s, v)| {
                            let smt = if s.is_empty() {
                                format!("mk_T_{}", id.0)
                            } else {
                                format!("(mk_T_{} {})", id.0, s.join(" "))
                            };
                            (smt, Value::Struct(id, v))
                        })
                        .collect(),
                )
            }
            TypeDefKind::Variant(ctors) => {
                let ctor_tys: Vec<Vec<Ty>> =
                    ctors.iter().map(|c| c.fields.iter().map(|f| f.ty).collect()).collect();
                let mut out = Vec::new();
                for (ci, ftys) in ctor_tys.into_iter().enumerate() {
                    for (s, v) in self.cartesian_values(&ftys, limit)? {
                        if out.len() >= limit {
                            return None;
                        }
                        let smt = if s.is_empty() {
                            format!("T_{}_c{ci}", id.0)
                        } else {
                            format!("(T_{}_c{ci} {})", id.0, s.join(" "))
                        };
                        out.push((smt, Value::Ctor(id, ci as u32, v)));
                    }
                }
                Some(out)
            }
        }
    }

    fn cartesian_values(
        &mut self,
        tys: &[Ty],
        limit: usize,
    ) -> Option<Vec<(Vec<String>, Vec<Value>)>> {
        let mut acc: Vec<(Vec<String>, Vec<Value>)> = vec![(Vec::new(), Vec::new())];
        for &ty in tys {
            let elems = self.finite_domain_values_lim(ty, limit)?;
            if acc.len().saturating_mul(elems.len()) > limit {
                return None;
            }
            acc = extend_cartesian(&acc, &elems);
        }
        Some(acc)
    }
}

fn collect_sexp_ints(sexp: &Sexp, out: &mut Vec<i64>) {
    if let Ok(n) = parse_int(sexp) {
        out.push(n);
        return;
    }
    if let Some(items) = sexp.as_list() {
        for item in items {
            collect_sexp_ints(item, out);
        }
    }
}

fn collect_program_ints(p: &Program, out: &mut Vec<i64>) {
    for f in &p.fns {
        collect_expr_ints(&f.body, out);
    }
    for a in &p.actions {
        collect_step_ints(&a.body, out);
    }
}

fn collect_expr_ints(e: &spock_ir::Expr, out: &mut Vec<i64>) {
    use spock_ir::{Domain, ExprKind, PathStep};
    match &e.kind {
        ExprKind::Int(n) => out.push(*n),
        ExprKind::BitVec(_)
        | ExprKind::Float(_)
        | ExprKind::Rational(_)
        | ExprKind::Char(_)
        | ExprKind::Str(_) => {}
        ExprKind::Bool(_) | ExprKind::Atom(..) | ExprKind::Const(_) | ExprKind::Local(_) => {}
        ExprKind::Field(x, _) | ExprKind::Component(x, _) | ExprKind::Unary(_, x) => {
            collect_expr_ints(x, out);
        }
        ExprKind::Index(a, b) | ExprKind::Binary(_, a, b) => {
            collect_expr_ints(a, out);
            collect_expr_ints(b, out);
        }
        ExprKind::Builtin(_, xs)
        | ExprKind::Call(_, xs)
        | ExprKind::Enabled(_, xs)
        | ExprKind::Struct(_, xs)
        | ExprKind::Ctor(_, _, xs)
        | ExprKind::Tuple(xs)
        | ExprKind::Set(xs)
        | ExprKind::Seq(xs) => {
            for x in xs {
                collect_expr_ints(x, out);
            }
        }
        ExprKind::Map(ps) => {
            for (k, v) in ps {
                collect_expr_ints(k, out);
                collect_expr_ints(v, out);
            }
        }
        ExprKind::If { cond, then, otherwise } => {
            collect_expr_ints(cond, out);
            collect_expr_ints(then, out);
            collect_expr_ints(otherwise, out);
        }
        ExprKind::Match { scrutinee, arms } => {
            collect_expr_ints(scrutinee, out);
            for (_, b) in arms {
                collect_expr_ints(b, out);
            }
        }
        ExprKind::Let { value, body, .. } => {
            collect_expr_ints(value, out);
            collect_expr_ints(body, out);
        }
        ExprKind::Update { base, updates } => {
            collect_expr_ints(base, out);
            for (path, v) in updates {
                for step in path {
                    if let PathStep::Index(idx) = step {
                        collect_expr_ints(idx, out);
                    }
                }
                collect_expr_ints(v, out);
            }
        }
        ExprKind::Quant { binders, body, .. } => {
            for (_, d) in binders {
                if let Domain::Set(s) = d {
                    collect_expr_ints(s, out);
                }
            }
            collect_expr_ints(body, out);
        }
        ExprKind::Choose { domain, body, .. } | ExprKind::MapOf { domain, value: body, .. } => {
            if let Domain::Set(s) = domain.as_ref() {
                collect_expr_ints(s, out);
            }
            collect_expr_ints(body, out);
        }
        ExprKind::SetOf { binders, filter, value } => {
            for (_, d) in binders {
                if let Domain::Set(s) = d {
                    collect_expr_ints(s, out);
                }
            }
            if let Some(f) = filter {
                collect_expr_ints(f, out);
            }
            collect_expr_ints(value, out);
        }
    }
}

fn collect_step_ints(s: &spock_ir::Step, out: &mut Vec<i64>) {
    use spock_ir::{Domain, Step};
    match s {
        Step::Stop => {}
        Step::Yield(e) => collect_expr_ints(e, out),
        Step::Random { domain, outcome, .. } => {
            if let Domain::Set(e) = domain {
                collect_expr_ints(e, out);
            }
            collect_expr_ints(outcome, out);
        }
        Step::Let { value, then, .. } => {
            collect_expr_ints(value, out);
            collect_step_ints(then, out);
        }
        Step::OneOf { domain, then, .. } => {
            if let Domain::Set(e) = domain {
                collect_expr_ints(e, out);
            }
            collect_step_ints(then, out);
        }
        Step::Any(xs) => {
            for x in xs {
                collect_step_ints(x, out);
            }
        }
        Step::If { cond, then, otherwise } => {
            collect_expr_ints(cond, out);
            collect_step_ints(then, out);
            collect_step_ints(otherwise, out);
        }
        Step::Match { scrutinee, arms } => {
            collect_expr_ints(scrutinee, out);
            for (_, b) in arms {
                collect_step_ints(b, out);
            }
        }
        Step::Bind { args, then, .. } => {
            for a in args {
                collect_expr_ints(a, out);
            }
            collect_step_ints(then, out);
        }
    }
}

fn extend_cartesian(
    prefixes: &[(Vec<String>, Vec<Value>)],
    elems: &[(String, Value)],
) -> Vec<(Vec<String>, Vec<Value>)> {
    let mut next = Vec::with_capacity(prefixes.len() * elems.len());
    for (ps, pv) in prefixes {
        for (es, ev) in elems {
            let mut ns = ps.clone();
            ns.push(es.clone());
            let mut nv = pv.clone();
            nv.push(ev.clone());
            next.push((ns, nv));
        }
    }
    next
}

fn cmp_value(a: &Value, b: &Value) -> std::cmp::Ordering {
    use std::cmp::Ordering;
    let rank = |v: &Value| -> u8 {
        match v {
            Value::Bool(_) => 0,
            Value::Int(_) => 1,
            Value::Atom(_, _) => 2,
            Value::Struct(_, _) => 3,
            Value::Ctor(_, _, _) => 4,
            Value::Tuple(_) => 5,
            Value::Set(_) => 6,
            Value::Seq(_) => 7,
            Value::Map(_) => 8,
            Value::BitVec(_) => 9,
            Value::Char(_) => 10,
            Value::String(_) => 11,
            Value::Float(_) => 12,
            Value::Rational(_) => 13,
        }
    };
    match (a, b) {
        (Value::Bool(x), Value::Bool(y)) => x.cmp(y),
        (Value::Int(x), Value::Int(y)) => x.cmp(y),
        (Value::BitVec(x), Value::BitVec(y)) => {
            x.ty().cmp(&y.ty()).then_with(|| x.to_int().cmp(&y.to_int()))
        }
        (Value::Char(x), Value::Char(y)) => x.cmp(y),
        (Value::String(x), Value::String(y)) => x.cmp(y),
        (Value::Float(x), Value::Float(y)) => x.total_cmp(*y),
        (Value::Rational(x), Value::Rational(y)) => x.cmp(y),
        (Value::Atom(t1, i1), Value::Atom(t2, i2)) => (t1, i1).cmp(&(t2, i2)),
        (Value::Struct(t1, f1), Value::Struct(t2, f2)) => {
            t1.cmp(t2).then_with(|| cmp_slice(f1, f2))
        }
        (Value::Ctor(t1, c1, f1), Value::Ctor(t2, c2, f2)) => {
            (t1, c1).cmp(&(t2, c2)).then_with(|| cmp_slice(f1, f2))
        }
        (Value::Tuple(x), Value::Tuple(y)) => cmp_slice(x, y),
        (Value::Set(x), Value::Set(y)) | (Value::Seq(x), Value::Seq(y)) => {
            x.len().cmp(&y.len()).then_with(|| cmp_slice(x, y))
        }
        (Value::Map(x), Value::Map(y)) => x.len().cmp(&y.len()).then_with(|| {
            for ((k1, v1), (k2, v2)) in x.iter().zip(y.iter()) {
                let ord = cmp_value(k1, k2).then_with(|| cmp_value(v1, v2));
                if ord != Ordering::Equal {
                    return ord;
                }
            }
            Ordering::Equal
        }),
        _ => rank(a).cmp(&rank(b)),
    }
}

fn cmp_slice(a: &[Value], b: &[Value]) -> std::cmp::Ordering {
    for (x, y) in a.iter().zip(b.iter()) {
        let ord = cmp_value(x, y);
        if ord != std::cmp::Ordering::Equal {
            return ord;
        }
    }
    a.len().cmp(&b.len())
}

fn decode_smt_string(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len());
    let mut rest = raw;
    while !rest.is_empty() {
        if let Some(after) = rest.strip_prefix("\\u{")
            && let Some(end) = after.find('}')
            && let Ok(code) = u32::from_str_radix(&after[..end], 16)
            && let Some(ch) = char::from_u32(code)
        {
            out.push(ch);
            rest = &after[end + 1..];
            continue;
        }
        if let Some(after) = rest.strip_prefix("\\u")
            && after.len() >= 4
            && after.as_bytes()[..4].iter().all(u8::is_ascii_hexdigit)
            && let Ok(code) = u32::from_str_radix(&after[..4], 16)
            && let Some(ch) = char::from_u32(code)
        {
            out.push(ch);
            rest = &after[4..];
            continue;
        }
        let ch = rest.chars().next().unwrap();
        out.push(ch);
        rest = &rest[ch.len_utf8()..];
    }
    out
}

fn parse_bv_atom(s: &str) -> Option<(u64, u32)> {
    if let Some(bits) = s.strip_prefix("#b") {
        let v = u64::from_str_radix(bits, 2).ok()?;
        Some((v, bits.len() as u32))
    } else if let Some(hex) = s.strip_prefix("#x") {
        let v = u64::from_str_radix(hex, 16).ok()?;
        Some((v, (hex.len() * 4) as u32))
    } else {
        None
    }
}

fn parse_float(
    sexp: &Sexp,
    ft: spock_ir::float::FloatType,
) -> Result<spock_ir::float::FloatVal, String> {
    use spock_ir::float::FloatVal;
    let items =
        sexp.as_list().ok_or_else(|| format!("expected SMT floating-point value, got {sexp:?}"))?;
    match items.first().and_then(|s| s.as_atom()) {
        Some("_") if items.len() >= 2 => match items[1].as_atom() {
            Some("+zero") => Ok(FloatVal::from_bits(ft, 0)),
            Some("-zero") => Ok(FloatVal::from_bits(ft, 1u64 << (ft.bits() - 1))),
            Some("+oo") => Ok(FloatVal::inf(ft)),
            Some("-oo") => Ok(FloatVal::neg_inf(ft)),
            Some("NaN") => Ok(FloatVal::nan(ft)),
            _ => Err(format!("unexpected SMT float special constant {sexp:?}")),
        },
        Some("fp") if items.len() == 4 => {
            let (s, _) = items[1]
                .as_atom()
                .and_then(parse_bv_atom)
                .ok_or_else(|| format!("bad fp sign in {sexp:?}"))?;
            let (e, eb) = items[2]
                .as_atom()
                .and_then(parse_bv_atom)
                .ok_or_else(|| format!("bad fp exponent in {sexp:?}"))?;
            let (m, mb) = items[3]
                .as_atom()
                .and_then(parse_bv_atom)
                .ok_or_else(|| format!("bad fp significand in {sexp:?}"))?;
            let raw = (s << (eb + mb)) | (e << mb) | m;
            Ok(FloatVal::from_bits(ft, raw))
        }
        _ => Err(format!("expected SMT float term, got {sexp:?}")),
    }
}

fn parse_int(sexp: &Sexp) -> Result<i64, String> {
    match sexp {
        Sexp::Atom(s) => s.parse::<i64>().map_err(|_| format!("expected Int, got `{s}`")),
        Sexp::List(items) if items.len() == 2 && items[0].as_atom() == Some("-") => {
            let pos = items[1]
                .as_atom()
                .and_then(|s| s.parse::<i128>().ok())
                .ok_or_else(|| format!("expected negative Int, got {sexp:?}"))?;
            i64::try_from(-pos).map_err(|_| format!("integer out of i64 range: -{pos}"))
        }
        _ => Err(format!("expected Int, got {sexp:?}")),
    }
}

fn expand_lets(sexp: &Sexp, env: &FxHashMap<String, Sexp>) -> Sexp {
    match sexp {
        Sexp::Atom(s) => env.get(s).cloned().unwrap_or_else(|| sexp.clone()),
        Sexp::List(items) => {
            if items.len() == 3
                && items[0].as_atom() == Some("let")
                && let Some(bindings) = items[1].as_list()
            {
                let mut next_env = env.clone();
                for b in bindings {
                    if let Some([Sexp::Atom(name), val]) = b.as_list() {
                        let expanded = expand_lets(val, env);
                        next_env.insert(name.clone(), expanded);
                    }
                }
                return expand_lets(&items[2], &next_env);
            }
            Sexp::List(items.iter().map(|x| expand_lets(x, env)).collect())
        }
    }
}

fn format_sexp(sexp: &Sexp) -> String {
    match sexp {
        Sexp::Atom(s) => {
            if s.contains('!') || s.contains(' ') {
                format!("|{s}|")
            } else {
                s.clone()
            }
        }
        Sexp::List(items) => {
            // Z3 prints n-ary `((_ map and) A B C ...)` in models, then rejects > 2 args when
            // re-parsed in `get-value` probes; left-fold associative binary ops into binary form.
            if items.len() > 3
                && let Some(head) = items[0].as_list()
                && head.len() == 3
                && head[0].as_atom() == Some("_")
                && head[1].as_atom() == Some("map")
                && matches!(head[2].as_atom(), Some("and" | "or" | "xor" | "+" | "*"))
            {
                let head_str = format_sexp(&items[0]);
                let mut acc =
                    format!("({head_str} {} {})", format_sexp(&items[1]), format_sexp(&items[2]));
                for arg in &items[3..] {
                    acc = format!("({head_str} {acc} {})", format_sexp(arg));
                }
                return acc;
            }
            let inner: Vec<String> = items.iter().map(format_sexp).collect();
            format!("({})", inner.join(" "))
        }
    }
}

/// Parses a solver atom for abstract sort `T_{id}` into a deterministic 0-based index:
/// supports both instantiated datatypes (`T_0_a2`) and Z3 uninterpreted sort values (`T_0!val!2`).
fn parse_abstract_atom_idx(id: TypeId, atom: &str) -> Option<u32> {
    let inst_prefix = format!("T_{}_a", id.0);
    if let Some(rest) = atom.strip_prefix(&inst_prefix)
        && let Ok(idx) = rest.parse::<u32>()
    {
        return Some(idx);
    }
    let val_prefix = format!("T_{}!val!", id.0);
    if let Some(rest) = atom.strip_prefix(&val_prefix)
        && let Ok(idx) = rest.parse::<u32>()
    {
        return Some(idx);
    }
    None
}

fn collect_abstract_atoms(
    sexp: &Sexp,
    abstract_sorts: &[usize],
    out: &mut FxHashMap<TypeId, Vec<u32>>,
) {
    match sexp {
        Sexp::Atom(s) => {
            for &id in abstract_sorts {
                let tid = TypeId(id as u32);
                if let Some(idx) = parse_abstract_atom_idx(tid, s) {
                    out.entry(tid).or_default().push(idx);
                }
            }
        }
        Sexp::List(items) => {
            for item in items {
                collect_abstract_atoms(item, abstract_sorts, out);
            }
        }
    }
}

fn parse_rational(sexp: &Sexp) -> Result<spock_ir::Rational, String> {
    if let Some(atom) = sexp.as_atom() {
        return spock_ir::Rational::parse_decimal(atom)
            .ok_or_else(|| format!("expected Rational from solver, got {atom}"));
    }
    if let Some(items) = sexp.as_list() {
        if items.len() == 2 && items[0].as_atom() == Some("-") {
            let inner = parse_rational(&items[1])?;
            return inner
                .checked_neg()
                .ok_or_else(|| "rational negation overflow from solver".into());
        }
        if items.len() == 3 && items[0].as_atom() == Some("/") {
            let num = parse_rational(&items[1])?;
            let den = parse_rational(&items[2])?;
            return num
                .checked_div(den)
                .ok_or_else(|| "invalid rational quotient from solver".into());
        }
    }
    Err(format!("expected Rational from solver, got {sexp:?}"))
}

fn array_const_default(sexp: &Sexp) -> Option<&Sexp> {
    let items = sexp.as_list()?;
    if items.len() == 4 && items[0].as_atom() == Some("store") {
        return array_const_default(&items[1]);
    }
    if items.len() == 2
        && let Some(head) = items[0].as_list()
        && head.len() == 3
        && head[0].as_atom() == Some("as")
        && head[1].as_atom() == Some("const")
    {
        return Some(&items[1]);
    }
    None
}

/// Recognizes `(lambda ((v Int)) (and (<= lo v) (<= v hi)))` (or `<` / `>=` / `>` equivalents)
/// and returns `(lo, hi)` inclusive.
fn parse_int_interval_lambda(sexp: &Sexp) -> Option<(i64, i64)> {
    let items = sexp.as_list()?;
    if items.len() != 3 || items[0].as_atom() != Some("lambda") {
        return None;
    }
    let binders = items[1].as_list()?;
    if binders.len() != 1 {
        return None;
    }
    let binder = binders[0].as_list()?;
    if binder.len() != 2 || binder[1].as_atom() != Some("Int") {
        return None;
    }
    let var = binder[0].as_atom()?;
    let body = items[2].as_list()?;
    if body.len() != 3 || body[0].as_atom() != Some("and") {
        return None;
    }
    let mut lo: Option<i64> = None;
    let mut hi: Option<i64> = None;
    for clause in &body[1..] {
        let c = clause.as_list()?;
        if c.len() != 3 {
            return None;
        }
        let op = c[0].as_atom()?;
        if c[1].as_atom() == Some(var) {
            let n = parse_int(&c[2]).ok()?;
            match op {
                "<=" => hi = Some(hi.map_or(n, |cur| cur.min(n))),
                "<" => hi = Some(hi.map_or(n.checked_sub(1)?, |cur| cur.min(n - 1))),
                ">=" => lo = Some(lo.map_or(n, |cur| cur.max(n))),
                ">" => lo = Some(lo.map_or(n.checked_add(1)?, |cur| cur.max(n + 1))),
                _ => return None,
            }
        } else if c[2].as_atom() == Some(var) {
            let n = parse_int(&c[1]).ok()?;
            match op {
                "<=" => lo = Some(lo.map_or(n, |cur| cur.max(n))),
                "<" => lo = Some(lo.map_or(n.checked_add(1)?, |cur| cur.max(n + 1))),
                ">=" => hi = Some(hi.map_or(n, |cur| cur.min(n))),
                ">" => hi = Some(hi.map_or(n.checked_sub(1)?, |cur| cur.min(n - 1))),
                _ => return None,
            }
        } else {
            return None;
        }
    }
    Some((lo?, hi?))
}
