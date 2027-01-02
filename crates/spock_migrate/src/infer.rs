//! Static type inference for TLA+ specifications (Apalache Snowcat-inspired).
//!
//! Combines constraints from `.cfg` constants, `ASSUME`, `TypeOK`/`TypeInvariant` (when present),
//! `Init`, action bodies, and operator applications into concrete Spock types:
//! - Model-value sets -> `type T;` (atoms)
//! - Closed string sets -> `type E = | A | B` (unit enums)
//! - Sentinels (`CHOOSE v : v \notin T` or singleton model value `None`) -> `Option<T>`
//! - Tagged record-set unions -> `type Msg = | Tag1 { .. } | Tag2`
//! - Plain record sets -> `struct Rec { .. }`
//! - Tight integer ranges -> `lo..hi` / `lo..=hi`
//! - Sequences vs. Maps vs. Tuples disambiguation

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use crate::ast::*;
use crate::cfg::{AssignKind, CfgVal, TlcConfig};

mod quoted_domains;

/// A concrete or partially-inferred Spock type.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Ty {
    Var(usize),
    Bool,
    Int,
    Nat,
    Str,
    /// Named atom type (`type RM;`).
    Atom(String),
    /// Named type alias (`type Node = 0..N;`, `type Ballot = 0..=MAX_BALLOT;`).
    Alias(String),
    /// Integer range (`lo..hi` or `lo..=hi`), bounds rendered as Spock expressions.
    Range {
        lo: String,
        hi: String,
        inclusive: bool,
    },
    Set(Box<Ty>),
    Seq(Box<Ty>),
    Map(Box<Ty>, Box<Ty>),
    Option(Box<Ty>),
    Tuple(Vec<Ty>),
    /// Unit enum synthesized from a closed set of string literals.
    Enum(String),
    /// Tagged enum synthesized from a union of record sets with a discriminant field.
    TaggedEnum(String),
    /// Disjoint sum enum synthesized from a heterogeneous set union (`MReq \cup Val`, `Floor \cup Elevator`).
    Sum(String),
    /// Struct synthesized from a record set or record literals.
    Struct(String),
    /// Temporal property formula (`Temporal`).
    Temporal,
    /// Unresolved type (emits TODO marker).
    Unknown(String),
}

impl Ty {
    /// TLA+ sequences are integer-keyed functions. A restricted domain
    /// can have holes and therefore needs a map even for a sequence input.
    pub(crate) fn indexed_element(&self) -> Option<Ty> {
        match self {
            Ty::Seq(t) => Some((**t).clone()),
            Ty::Tuple(ts) if !ts.is_empty() && ts.iter().all(|t| t == &ts[0]) => {
                Some(ts[0].clone())
            }
            _ => None,
        }
    }

    pub fn render(&self) -> String {
        match self {
            Ty::Var(id) => format!("Int /* TODO: infer t{id} */"),
            Ty::Bool => "Bool".into(),
            Ty::Int => "Int".into(),
            Ty::Nat => "Nat".into(),
            Ty::Str => "String".into(),
            Ty::Atom(n)
            | Ty::Alias(n)
            | Ty::Enum(n)
            | Ty::TaggedEnum(n)
            | Ty::Sum(n)
            | Ty::Struct(n) => n.clone(),
            Ty::Range { lo, hi, .. } if lo == "0" && hi == "__zseq__" => "Int".into(),
            Ty::Range { lo, hi, inclusive } => {
                if *inclusive {
                    format!("{lo}..={hi}")
                } else {
                    format!("{lo}..{hi}")
                }
            }
            Ty::Set(t) => format!("Set<{}>", t.render()),
            Ty::Seq(t) => format!("Seq<{}>", t.render()),
            Ty::Map(k, v) => format!("Map<{}, {}>", k.render(), v.render()),
            Ty::Option(t) => format!("Option<{}>", t.render()),
            // `<<>>` is the empty sequence. Spock has no `()` type, so an
            // empty product is `Seq<Int>` (the same default an unsolved
            // element variable would print as).
            Ty::Tuple(ts) if ts.is_empty() => "Seq<Int>".into(),
            Ty::Tuple(ts) => {
                let inner: Vec<_> = ts.iter().map(Ty::render).collect();
                format!("({})", inner.join(", "))
            }
            Ty::Temporal => "Temporal".into(),
            Ty::Unknown(hint) if hint == "empty_seq" => "Int".into(),
            Ty::Unknown(hint) => format!("Int /* TODO: {hint} */"),
        }
    }

    pub fn is_int_like(&self) -> bool {
        matches!(self, Ty::Int | Ty::Nat | Ty::Range { .. } | Ty::Alias(_))
    }

    /// True if this type is a finite enumerable Spock type (so `x: T` works in quantifiers/maps).
    pub fn is_finite_type(&self, env: &TypeEnv) -> bool {
        self.finite_inner(env, &mut Vec::new())
    }

    fn finite_inner<'a>(&'a self, env: &'a TypeEnv, stack: &mut Vec<&'a str>) -> bool {
        // Reaching the same definition on this path means the payload can
        // nest without a finite depth bound. A sibling may reuse the type.
        let named = match self {
            Ty::Struct(n) | Ty::Alias(n) | Ty::TaggedEnum(n) | Ty::Sum(n) => {
                if stack.contains(&n.as_str()) {
                    return false;
                }
                stack.push(n);
                true
            }
            _ => false,
        };
        let finite = match self {
            Ty::Bool | Ty::Atom(_) | Ty::Enum(_) | Ty::Range { .. } => true,
            Ty::Alias(n) => env.aliases.get(n).is_some_and(|t| t.finite_inner(env, stack)),
            Ty::Struct(sn) => env.structs.get(sn).is_some_and(|sd| {
                !sd.fields.is_empty() && sd.fields.iter().all(|(_, t)| t.finite_inner(env, stack))
            }),
            Ty::TaggedEnum(tn) => env.tagged_enums.get(tn).is_some_and(|te| {
                !te.variants.is_empty()
                    && te
                        .variants
                        .iter()
                        .all(|v| v.fields.iter().all(|(_, t)| t.finite_inner(env, stack)))
            }),
            Ty::Sum(sn) => env.sums.get(sn).is_some_and(|sd| {
                !sd.variants.is_empty()
                    && sd.variants.iter().all(|(_, t)| t.finite_inner(env, stack))
            }),
            _ => false,
        };
        if named {
            stack.pop();
        }
        finite
    }
}

#[derive(Clone, Debug)]
pub struct EnumDef {
    pub name: String,
    /// Map from TLA+ string literal (e.g. `"working"`) -> Spock variant name (e.g. `Working`).
    pub variants: Vec<(String, String)>,
}

#[derive(Clone, Debug)]
pub struct TaggedVariant {
    /// Original TLA+ tag string (e.g. `"Prepared"`, `"1a"`).
    pub tla_tag: String,
    /// Spock constructor name (e.g. `Prepared`, `M1a`).
    pub ctor_name: String,
    /// Payload fields excluding the discriminant field.
    pub fields: Vec<(String, Ty)>,
}

#[derive(Clone, Debug)]
pub struct TaggedEnumDef {
    pub name: String,
    pub tag_field: String,
    pub variants: Vec<TaggedVariant>,
}

impl TaggedEnumDef {
    /// A shared field may be mandatory on one message and carry a
    /// sentinel on another. Absent fields are still projection errors.
    pub(crate) fn shared_optional_field(&self, field: &str) -> Option<&Ty> {
        let mut plain = None;
        let mut optional = None;
        for variant in &self.variants {
            let Some((_, ty)) = variant.fields.iter().find(|(k, _)| k == field) else {
                continue;
            };
            let slot = if matches!(ty, Ty::Option(_)) { &mut optional } else { &mut plain };
            if slot.replace(ty).is_some_and(|other| other != ty) {
                return None;
            }
        }
        let Ty::Option(inner) = optional? else { return None };
        (plain? == inner.as_ref()).then_some(optional?)
    }
}

#[derive(Clone, Debug)]
pub struct SumDef {
    pub name: String,
    /// `(variant_ctor_name, payload_ty)` pairs, e.g. `[("MReq", Ty::TaggedEnum("MReq")), ("Val", Ty::Atom("Val"))]`.
    pub variants: Vec<(String, Ty)>,
}

#[derive(Clone, Debug)]
pub struct StructDef {
    pub name: String,
    pub fields: Vec<(String, Ty)>,
}

impl StructDef {
    // Computed field names are safe when every field shares a storage
    // type. A record of rows of differing lengths can use Seq<T>.
    pub fn projected_type(&self) -> Option<Ty> {
        let (_, first) = self.fields.first()?;
        if self.fields.iter().all(|(_, ty)| ty == first) {
            return Some(first.clone());
        }
        // Distinct range bounds still permit a computed numeric projection.
        if self.fields.iter().all(|(_, ty)| matches!(ty, Ty::Int | Ty::Nat | Ty::Range { .. })) {
            return Some(Ty::Int);
        }
        let item = match first {
            Ty::Seq(item) => item.as_ref(),
            Ty::Tuple(items) => items.first()?,
            _ => return None,
        };
        self.fields
            .iter()
            .all(|(_, ty)| match ty {
                Ty::Seq(t) => t.as_ref() == item,
                Ty::Tuple(ts) => ts.iter().all(|t| t == item),
                _ => false,
            })
            .then(|| Ty::Seq(Box::new(item.clone())))
    }
}

#[derive(Clone, Debug)]
pub struct ConstInfo {
    pub tla_name: String,
    pub spock_name: String,
    pub ty: Ty,
    pub derived_expr: Option<Expr>,
    pub model_value: Option<String>,
}

#[derive(Clone, Debug)]
pub struct AtomTypeInfo {
    pub tla_name: String,
    pub spock_name: String,
    pub model_atoms: Vec<String>,
}

#[derive(Clone, Debug)]
pub struct SentinelInfo {
    pub tla_name: String,
    pub base_ty: Ty,
}

#[derive(Clone, Debug)]
pub struct OpSig {
    pub params: Vec<(String, Ty)>,
    pub ret: Ty,
    pub is_action: bool,
    pub is_temporal: bool,
    pub is_step_prop: bool,
    pub uses_state: bool,
}

#[derive(Clone, Debug)]
pub struct Diagnostic {
    pub message: String,
    pub span: Option<Span>,
}

/// Complete inferred type environment for a migrated module.
#[derive(Clone, Debug, Default)]
pub struct TypeEnv {
    /// Unconfigured variable memberships and inline record fields in source order.
    pub(crate) unchecked_hints: usize,
    pub atom_types: BTreeMap<String, AtomTypeInfo>,
    pub aliases: BTreeMap<String, Ty>,
    /// Named TLA+ set definitions that correspond to a Spock type (e.g. `Node` -> `Ty::Alias("Node")`,
    /// `Color` -> `Ty::Enum("Color")`, `Message` -> `Ty::TaggedEnum("Message")`).
    pub set_def_types: HashMap<String, Ty>,
    pub enums: BTreeMap<String, EnumDef>,
    /// Enums whose full variant set represents a named or configured TLA+ set.
    /// Widening one also changes every binder and membership check on that set.
    pub closed_domain_enums: HashSet<String>,
    pub tagged_enums: BTreeMap<String, TaggedEnumDef>,
    /// The discriminants in this layout are configured model values.
    pub(crate) model_value_tags: bool,
    pub sums: BTreeMap<String, SumDef>,
    /// Projection of a common field whose payload has different scalar types
    /// on the record variants. Preserve each record's concrete storage.
    pub sum_fields: HashMap<String, HashMap<String, String>>,
    pub structs: BTreeMap<String, StructDef>,
    pub sentinels: HashMap<String, SentinelInfo>,
    /// Numeric set, fixed atom and record-set unions where distinct
    /// configured absences required an explicit sum representation.
    pub(crate) mixed_payloads: BTreeSet<[String; 3]>,
    pub consts: BTreeMap<String, ConstInfo>,
    /// Constant overrides from `.cfg` (`C <- MCOp`), mapping base name -> override op name.
    pub cfg_overrides: HashMap<String, String>,
    /// Configured empty domains whose elements are never materialized.
    pub empty_quantifier_domains: HashSet<String>,
    /// If `.cfg` overrides `Nat <- NatOverride` (e.g. `0..MAX_NAT`), stores the overridden type.
    pub nat_override: Option<Ty>,
    /// State variable types (keyed by TLA+ variable name).
    pub vars: BTreeMap<String, Ty>,
    /// State variables with a domain in a configured type invariant.
    pub typeok_covered_vars: HashSet<String>,
    /// Operator signatures (keyed by TLA+ operator name).
    pub ops: HashMap<String, OpSig>,
    /// Duplicate enum constructor names across all enums/tagged enums (need `Enum::Ctor`).
    pub duplicate_ctors: HashSet<String>,
    /// Names of model-value atoms introduced via `CONSTANTS a1, a2` (belonging to an atom type).
    pub atom_members: HashMap<String, String>,
    /// Source spelling to emitted identifier. Type inference uses the source
    /// identity even when two distinct atoms need different escape suffixes.
    pub atom_names: HashMap<String, String>,
    /// Non-fatal diagnostics / warnings emitted during inference.
    pub diagnostics: Vec<Diagnostic>,
    /// Map variables whose domain is statically total over their key type `K` (enables `DOMAIN f` -> `K`).
    pub total_maps: HashSet<String>,
    /// Non-recursive pure operators called with incompatible concrete struct types across call
    /// sites (structural subtyping, e.g. `hasMatchLink` / `pureChannel` in SDP_Verification):
    /// inlined at each call site by the emitter.
    pub polymorphic_ops: HashSet<String>,
    /// String literals unioned into an `AtomType` set (e.g. `{"ClientRequest"}` in SlushProtocol's
    /// `ProcSet == SlushQueryProcess \cup SlushLoopProcess \cup {"ClientRequest"}`): maps raw string
    /// -> `(atom_type_name, spock_const_ident)`.
    pub str_atom_members: HashMap<String, (String, String)>,
    /// Zero-arg operators whose body is a single string literal (e.g. `Red == "Red"`,
    /// `QueryMessageType == "QueryMessageType"` in SlushProtocol): maps op name -> raw string.
    pub str_const_ops: HashMap<String, String>,
    /// Inferred types for temporally-quantified variables (`\EE x : F` / `\AA x : F`),
    /// keyed by `(quant_expr.span.start, tla_var_name)`.
    pub temporal_var_tys: HashMap<(usize, String), Ty>,
}

impl TypeEnv {
    /// TLA+ represents both fixed-length products and variable-length
    /// integer sequences as functions over 1..n. A sentinel of a different
    /// length can force both representations into a single value flow.
    /// Retry only when both shapes occur and the original program failed
    /// its self-check. Preserve ranges, aliases and heterogeneous tuples.
    pub(crate) fn integer_sequence_layout(&self) -> Option<Self> {
        #[derive(Default)]
        struct Layout {
            tuple: bool,
            sequence: bool,
        }
        impl Layout {
            fn visit(&mut self, ty: &mut Ty) {
                match ty {
                    Ty::Tuple(ts) if ts.len() > 1 && ts.iter().all(|t| t == &Ty::Int) => {
                        self.tuple = true;
                        *ty = Ty::Seq(Box::new(Ty::Int));
                    }
                    // A rectangular tuple of integer rows can itself be the
                    // one-based function rebuilt by an EXCEPT update.
                    Ty::Tuple(ts)
                        if ts.len() > 1
                            && ts.iter().all(|t| matches!(t, Ty::Seq(v) if **v == Ty::Int)) =>
                    {
                        self.tuple = true;
                        self.sequence = true;
                        *ty = Ty::Seq(Box::new(ts[0].clone()));
                    }
                    Ty::Seq(t) if **t == Ty::Int => self.sequence = true,
                    Ty::Option(t) | Ty::Set(t) | Ty::Seq(t) => self.visit(t),
                    Ty::Map(k, v) => {
                        self.visit(k);
                        self.visit(v);
                    }
                    Ty::Tuple(ts) => ts.iter_mut().for_each(|t| self.visit(t)),
                    _ => {}
                }
            }
        }
        let mut layout = Layout::default();
        let mut env = self.clone();
        for ty in env.vars.values_mut() {
            layout.visit(ty);
        }
        for op in env.ops.values_mut() {
            layout.visit(&mut op.ret);
            for (_, ty) in &mut op.params {
                layout.visit(ty);
            }
        }
        for record in env.structs.values_mut() {
            for (_, ty) in &mut record.fields {
                layout.visit(ty);
            }
        }
        (layout.tuple && layout.sequence).then_some(env)
    }

    /// Look up enum & variant name for a string literal given an expected type.
    pub fn resolve_enum_lit(&self, s: &str, expected: Option<&Ty>) -> Option<(String, String)> {
        if let Some(Ty::Enum(en)) = expected
            && let Some(def) = self.enums.get(en)
            && let Some((_, v)) = def.variants.iter().find(|(raw, _)| raw == s)
        {
            return Some((en.clone(), v.clone()));
        }
        // Fallback: unique match across all enums.
        let mut found = None;
        for (en, def) in &self.enums {
            if let Some((_, v)) = def.variants.iter().find(|(raw, _)| raw == s) {
                if found.is_some() {
                    return None; // Ambiguous without expected type
                }
                found = Some((en.clone(), v.clone()));
            }
        }
        found
    }

    fn quoted_type(&self, s: &str) -> Ty {
        if let Some((name, _)) = self.str_atom_members.get(s) {
            Ty::Atom(name.clone())
        } else if let Some((name, _)) = self.resolve_enum_lit(s, None) {
            Ty::Enum(name)
        } else {
            Ty::Str
        }
    }

    pub fn format_ctor(&self, enum_name: &str, ctor: &str) -> String {
        if self.duplicate_ctors.contains(ctor) {
            format!("{enum_name}::{ctor}")
        } else {
            ctor.to_string()
        }
    }

    /// Find the variant `(ctor_name, payload_ty)` of `SumDef(sum_name)` matching concrete type `ty`.
    pub fn find_sum_variant(&self, sum_name: &str, ty: &Ty) -> Option<(String, Ty)> {
        let sd = self.sums.get(sum_name)?;
        if let Some((c, t)) = sd.variants.iter().find(|(_, vt)| vt == ty) {
            return Some((c.clone(), t.clone()));
        }
        if ty.is_int_like()
            && let Some((c, t)) = sd.variants.iter().find(|(_, vt)| vt.is_int_like())
        {
            return Some((c.clone(), t.clone()));
        }
        None
    }

    /// Look up a tagged enum variant matching a record literal `[(field, expr), ...]`.
    pub fn match_tagged_record(
        &self,
        fields: &[(String, Expr)],
    ) -> Option<(&TaggedEnumDef, &TaggedVariant)> {
        let rec_keys: BTreeSet<&str> = fields.iter().map(|(k, _)| k.as_str()).collect();
        for te in self.tagged_enums.values() {
            let tag_opt: Option<&str> =
                fields.iter().find(|(k, _)| k == &te.tag_field).and_then(|(_, val)| {
                    match &val.kind {
                        ExprKind::Str(s) => Some(s.as_str()),
                        ExprKind::Ident(n) => self.str_const_ops.get(n).map(String::as_str),
                        _ => None,
                    }
                });
            if let Some(tag) = tag_opt {
                // Prefer exact match on both tag AND payload field set (needed when two
                // variants share a tag with different payload fields, e.g. VoucherCancel).
                if let Some(v) = te.variants.iter().find(|v| {
                    v.tla_tag == tag
                        && v.fields.len() + 1 == rec_keys.len()
                        && v.fields.iter().all(|(fk, _)| rec_keys.contains(fk.as_str()))
                }) {
                    return Some((te, v));
                }
            }
        }
        None
    }

    // TLA+ records are structural. Two named domains may constrain fields
    // differently while sharing a representation. Canonicalize only identical
    // layouts, leaving the original membership checks at the use sites.
    pub(crate) fn coalesce_record_storage(&mut self) {
        fn rewrite(ty: &mut Ty, names: &BTreeMap<String, String>) {
            match ty {
                Ty::Struct(n) => {
                    if let Some(name) = names.get(n) {
                        *n = name.clone();
                    }
                }
                Ty::Seq(t) | Ty::Option(t) | Ty::Set(t) => rewrite(t, names),
                Ty::Map(k, v) => {
                    rewrite(k, names);
                    rewrite(v, names);
                }
                Ty::Tuple(ts) => ts.iter_mut().for_each(|t| rewrite(t, names)),
                _ => (),
            }
        }
        let mut names = BTreeMap::new();
        for (n, sd) in &self.structs {
            if self
                .sums
                .values()
                .any(|sum| sum.variants.iter().any(|(_, t)| matches!(t, Ty::Struct(sn) if sn==n)))
            {
                continue;
            }
            if let Some((canonical, _)) =
                self.structs.range(..n.clone()).find(|(_, other)| sd.fields == other.fields)
            {
                names.insert(n.clone(), canonical.clone());
            }
        }
        if names.is_empty() {
            return;
        }
        self.structs.retain(|name, _| !names.contains_key(name));
        for ty in self.vars.values_mut().chain(self.set_def_types.values_mut()) {
            rewrite(ty, &names);
        }
        for op in self.ops.values_mut() {
            rewrite(&mut op.ret, &names);
            for (_, ty) in &mut op.params {
                rewrite(ty, &names);
            }
        }
        for r in self.structs.values_mut() {
            for (_, ty) in &mut r.fields {
                rewrite(ty, &names);
            }
        }
        for e in self.tagged_enums.values_mut() {
            for v in &mut e.variants {
                for (_, ty) in &mut v.fields {
                    rewrite(ty, &names);
                }
            }
        }
    }

    pub(crate) fn record_sum(&self, name: &str) -> Option<&SumDef> {
        self.sums
            .get(name)
            .filter(|sum| sum.variants.iter().all(|(_, ty)| matches!(ty, Ty::Struct(_))))
    }

    /// Look up a struct matching exact field names.
    pub fn match_struct(&self, fields: &[(String, Expr)]) -> Option<&StructDef> {
        self.match_struct_typed(fields, None)
    }

    pub fn match_struct_typed(
        &self,
        fields: &[(String, Expr)],
        expected: Option<&Ty>,
    ) -> Option<&StructDef> {
        let keys: BTreeSet<&str> = fields.iter().map(|(k, _)| k.as_str()).collect();
        if let Some(Ty::Struct(sn)) = expected
            && let Some(sd) = self.structs.get(sn)
        {
            let sk: BTreeSet<&str> = sd.fields.iter().map(|(k, _)| k.as_str()).collect();
            if sk == keys {
                return Some(sd);
            }
        }
        let mut best: Option<(&StructDef, usize)> = None;
        for sd in self.structs.values() {
            let sk: BTreeSet<&str> = sd.fields.iter().map(|(k, _)| k.as_str()).collect();
            if sk != keys {
                continue;
            }
            let mut score = 0usize;
            for (fk, fval) in fields {
                if let ExprKind::Str(s) = &fval.kind
                    && let Some((_, Ty::Enum(en))) = sd.fields.iter().find(|(k, _)| k == fk)
                    && let Some(ed) = self.enums.get(en)
                    && ed.variants.iter().any(|(raw, _)| raw == s)
                {
                    score += 10;
                }
            }
            if best.is_none() || score > best.unwrap().1 {
                best = Some((sd, score));
            }
        }
        best.map(|(sd, _)| sd)
    }
}

/// Union-find type solver.
#[derive(Clone)]
struct Solver {
    /// Only widen heterogeneous record slots on the configured-layout retry.
    join_fields: bool,
    /// Exact payload inclusions discovered while joining field producers.
    field_supersets: HashMap<String, HashSet<String>>,
    /// Strict variant-set inclusions between synthesized `Ty::Sum` types.
    sum_supersets: HashMap<String, HashSet<String>>,
    /// Sets of strings appearing in constant string tuples/sequences (e.g. `order == <<...>>`).
    /// A string-set enum that strictly overlaps one of these would split the sequence into
    /// a mixed tuple of `Enum` and `String`.
    seq_string_sets: Vec<BTreeSet<String>>,
    string_enums: bool,
    next_var: usize,
    subst: HashMap<usize, Ty>,
    pass: usize,
    /// Parameter positions that have received a signed integer argument.
    signed_args: HashMap<String, HashSet<usize>>,
    /// Raw string arguments seen on the retry without string enums.
    string_args: HashMap<String, HashSet<usize>>,
    /// Concrete command values can share a constructor argument with
    /// structured entries and the no-value sentinel.
    atom_args: HashMap<(String, usize), BTreeSet<String>>,
    /// Records inferred from literal expressions have no declared field domains.
    literal_structs: HashSet<String>,
    /// Inferred optionality alone is insufficient: calls must actually supply a sentinel.
    sentinel_params: HashSet<usize>,
    /// A synthesized variant may predate the final type of an operator argument.
    optional_variant_fields: HashSet<(String, String, String)>,
    /// An unchecked TypeOK can suggest a record layout but cannot impose integer bounds.
    unchecked_record_hint: bool,
    /// Named record sets that supply a hint, pending the configured dependency check.
    hinted_records: HashSet<String>,
    /// An unchecked hint, union sentinel or EXCEPT can leave a field outside its generator.
    updated_fields: HashMap<String, HashSet<String>>,
    /// Value at the innermost EXCEPT update path, visible as `@` on its RHS.
    previous_value: Option<Ty>,
    /// Distinct `Ty::Struct(a)` vs `Ty::Struct(b)` pairs unified during inference (candidates
    /// for synthesizing a `TaggedEnum` when they share a string-literal tag field, e.g. EWD998PCal).
    struct_clashes: Vec<(String, String)>,
    /// Value vs Set<Value> pairs unified during inference (e.g. `temp` in DijkstraMutex holding
    /// both `Proc` and `Set<Proc>` -> synthesized `Ty::Sum`).
    value_set_clashes: Vec<(Ty, Ty)>,
    /// State variables that hold a string sentinel and a structured value in the same slot.
    state_sums: HashMap<String, Ty>,
}

impl Solver {
    fn new(string_enums: bool) -> Self {
        Self {
            join_fields: false,
            field_supersets: HashMap::new(),
            sum_supersets: HashMap::new(),
            seq_string_sets: Vec::new(),
            string_enums,
            next_var: 0,
            subst: HashMap::new(),
            pass: 0,
            signed_args: HashMap::new(),
            string_args: HashMap::new(),
            atom_args: HashMap::new(),
            literal_structs: HashSet::new(),
            optional_variant_fields: HashSet::new(),
            sentinel_params: HashSet::new(),
            unchecked_record_hint: false,
            hinted_records: HashSet::new(),
            updated_fields: HashMap::new(),
            previous_value: None,
            struct_clashes: Vec::new(),
            value_set_clashes: Vec::new(),
            state_sums: HashMap::new(),
        }
    }

    // Reading or updating one entry of a mixed-domain function does not
    // require its index to range over the entire domain. Give the caller
    // time to supply an atom type after the pass-1 signature reset.
    fn atom_key_variant(&self, env: &TypeEnv, domain: &Ty, key: &Ty) -> bool {
        let Ty::Sum(name) = domain else { return false };
        let Some(sum) = env.sums.get(name) else { return false };
        match self.resolve_head(key) {
            Ty::Var(_) if self.pass < 3 => {
                sum.variants.iter().any(|(_, t)| matches!(t, Ty::Atom(_)))
            }
            atom @ Ty::Atom(_) => sum.variants.iter().any(|(_, t)| *t == atom),
            _ => false,
        }
    }

    fn fresh(&mut self) -> Ty {
        let id = self.next_var;
        self.next_var += 1;
        Ty::Var(id)
    }

    fn resolve(&self, ty: &Ty) -> Ty {
        self.resolve_depth(ty, 0)
    }

    fn resolve_depth(&self, ty: &Ty, depth: usize) -> Ty {
        let ty = self.head(ty);
        if depth > 48 {
            return ty.clone();
        }
        match ty {
            Ty::Set(t) => Ty::Set(Box::new(self.resolve_depth(t, depth + 1))),
            Ty::Seq(t) => Ty::Seq(Box::new(self.resolve_depth(t, depth + 1))),
            Ty::Map(k, v) => Ty::Map(
                Box::new(self.resolve_depth(k, depth + 1)),
                Box::new(self.resolve_depth(v, depth + 1)),
            ),
            // Every Option in this importer represents the same absent
            // value. Substituting an already optional variable into another
            // Option must not add an extra absence on each solver pass.
            Ty::Option(t) => match self.resolve_depth(t, depth + 1) {
                ty @ Ty::Option(_) => ty,
                ty => Ty::Option(Box::new(ty)),
            },
            Ty::Tuple(ts) => {
                Ty::Tuple(ts.iter().map(|t| self.resolve_depth(t, depth + 1)).collect())
            }
            other => other.clone(),
        }
    }

    // Follow every substitution, even through long chains of aliases. A depth
    // cutoff here can admit a cycle such as T = Option<...<T>>, causing
    // structural unification to recurse indefinitely.
    fn occurs_in(&self, target: usize, ty: &Ty) -> bool {
        let mut pending = Vec::new();
        let mut seen = HashSet::new();
        let mut current = Some(ty);
        while let Some(t) = current.take().or_else(|| pending.pop()) {
            match t {
                Ty::Var(id) if *id == target => return true,
                Ty::Var(id) => {
                    if let Some(bound) = self.subst.get(id)
                        && seen.insert(*id)
                    {
                        current = Some(bound);
                    }
                }
                Ty::Set(t) | Ty::Seq(t) | Ty::Option(t) => current = Some(t),
                Ty::Map(k, v) => {
                    pending.push(v.as_ref());
                    current = Some(k);
                }
                Ty::Tuple(ts) => pending.extend(ts),
                _ => {}
            }
        }
        false
    }

    fn bind(&mut self, id: usize, ty: Ty) {
        if !self.occurs_in(id, &ty) {
            self.subst.insert(id, ty);
        }
    }

    fn head<'a>(&'a self, mut ty: &'a Ty) -> &'a Ty {
        while let Ty::Var(id) = ty
            && let Some(next) = self.subst.get(id)
        {
            ty = next;
        }
        ty
    }

    fn resolve_head(&self, ty: &Ty) -> Ty {
        self.head(ty).clone()
    }

    fn unify_field(&mut self, slot: &Ty, value: &Ty, env: &mut TypeEnv) -> Ty {
        self.field_join(slot, value, env).unwrap_or_else(|| self.unify(slot, value))
    }

    // A record field can hold an ordinary model value or a nested
    // record. Preserve their disjoint shapes across constructors and
    // EXCEPT updates. Never widen a declared record domain here.
    fn field_join(&mut self, field: &Ty, value: &Ty, env: &mut TypeEnv) -> Option<Ty> {
        if self.pass == 0 || (!self.join_fields && self.string_enums) {
            return None;
        }
        let Ty::Var(id) = field else { return None };
        let old = self.resolve_head(field);
        let next = self.resolve_head(value);
        // On the string-layout retry a record may hold a raw string initially
        // and a model value later. Their tags are disjoint even if the atom
        // and string spellings coincide. Keep the configured atom domain exact.
        if !self.string_enums
            && matches!((&old, &next), (Ty::Atom(_), Ty::Str) | (Ty::Str, Ty::Atom(_)))
        {
            let result = find_or_create_sum_type(&old, &next, "field", env);
            self.bind(*id, result.clone());
            return Some(result);
        }
        if !self.join_fields
            || old == next
            || !matches!(old, Ty::Struct(_) | Ty::Sum(_))
            || !matches!(next, Ty::Struct(_) | Ty::Sum(_))
        {
            return None;
        }

        // Variant tags must be recoverable from the TLA+ value. In
        // particular two values with identical field names can coincide.
        let parts = sum_parts(&old, &next, env);
        let mut keys = BTreeSet::new();
        let mut atom_seen = false;
        for ty in &parts {
            match ty {
                Ty::Int => (),
                Ty::Atom(_) if !atom_seen => atom_seen = true,
                Ty::Struct(n) => {
                    let fields = &env.structs.get(n)?.fields;
                    if !keys.insert(fields.iter().map(|(k, _)| k).collect::<BTreeSet<_>>()) {
                        return None;
                    }
                }
                _ => return None,
            }
        }
        if keys.is_empty() || !self.nonrecursive_payload(field, &parts, env) {
            return None;
        }
        let result = find_or_create_sum_from_parts(parts, "field", env);
        if let Ty::Sum(wider) = &result {
            for t in [&old, &next] {
                if let Ty::Sum(n) = t
                    && n != wider
                {
                    self.field_supersets.entry(n.clone()).or_default().insert(wider.clone());
                }
            }
        }
        self.bind(*id, result.clone());
        Some(result)
    }

    // A Var can occur indirectly through a named record or sum, which
    // the ordinary substitution check treats as a leaf. Reject a field
    // widening that would require an infinitely sized payload.
    fn nonrecursive_payload<'a>(&'a self, field: &Ty, parts: &'a [Ty], env: &'a TypeEnv) -> bool {
        let mut pending = parts.iter().collect::<Vec<_>>();
        let mut visited = HashSet::new();
        while let Some(ty) = pending.pop() {
            match ty {
                Ty::Var(id) if ty != field => {
                    let Some(bound) = self.subst.get(id) else { return false };
                    pending.push(bound);
                }
                Ty::Struct(n) => {
                    if visited.insert(n) {
                        let Some(sd) = env.structs.get(n) else { return false };
                        pending.extend(sd.fields.iter().map(|(_, t)| t));
                    }
                }
                Ty::Sum(n) => {
                    if visited.insert(n) {
                        let Some(sd) = env.sums.get(n) else { return false };
                        pending.extend(sd.variants.iter().map(|(_, t)| t));
                    }
                }
                Ty::Bool
                | Ty::Str
                | Ty::Atom(_)
                | Ty::Int
                | Ty::Nat
                | Ty::Alias(_)
                | Ty::Range { .. } => (),
                _ => return false,
            }
        }
        true
    }

    // A configured constant bound to an operator denotes that operator's
    // value. Where both sides hold one record shape per key (a drive table,
    // a configured layout), keep every shape in a sum instead of letting
    // unification keep only the first one.
    fn merge_row_shapes(&mut self, current: &Ty, target: &Ty, env: &mut TypeEnv) -> Ty {
        let cur = self.resolve(current);
        let tgt = self.resolve(target);
        match (&cur, &tgt) {
            (Ty::Map(k1, v1), Ty::Map(k2, v2)) => {
                let key = self.merge_row_shapes(k1, k2, env);
                let value = self.merge_row_shapes(v1, v2, env);
                Ty::Map(Box::new(key), Box::new(value))
            }
            (Ty::Struct(a), Ty::Struct(b))
                if a != b
                    && self.record_rows_are_distinct(a, b, env)
                    && !has_tagged_discriminant(a, b, env, self) =>
            {
                let sum = find_or_create_sum_type(&cur, &tgt, "configured", env);
                self.record_sum_supersets(&sum, env);
                if let Ty::Sum(name) = &sum {
                    self.join_sum_row_fields(name, env);
                }
                sum
            }
            // An unconstrained hole (`<<>>`, `{}`) takes the concrete sibling
            // shape without binding the hole: two constants may override the
            // same operator with separately declared element types.
            (Ty::Var(_), _) | (Ty::Unknown(_), _) => tgt,
            (_, Ty::Var(_)) | (_, Ty::Unknown(_)) => cur,
            (Ty::Set(a), Ty::Set(b)) => {
                Ty::Set(Box::new(self.merge_row_shapes(a, b, env)))
            }
            (Ty::Seq(a), Ty::Seq(b)) => {
                Ty::Seq(Box::new(self.merge_row_shapes(a, b, env)))
            }
            (Ty::Option(a), Ty::Option(b)) => {
                Ty::Option(Box::new(self.merge_row_shapes(a, b, env)))
            }
            (Ty::Tuple(xs), Ty::Tuple(ys)) if xs.len() == ys.len() => Ty::Tuple(
                xs.iter()
                    .zip(ys)
                    .map(|(x, y)| self.merge_row_shapes(x, y, env))
                    .collect(),
            ),
            _ => self.unify(&cur, &tgt),
        }
    }

    // Two record layouts can share one slot only when the TLA+ value itself
    // names the variant: their field sets must differ and neither payload may
    // reach the other shape (that would make the sum infinitely nested).
    fn record_rows_are_distinct(&self, a: &str, b: &str, env: &TypeEnv) -> bool {
        let (Some(sa), Some(sb)) = (env.structs.get(a), env.structs.get(b)) else {
            return false;
        };
        let keys = |sd: &StructDef| -> BTreeSet<String> {
            sd.fields.iter().map(|(k, _)| k.clone()).collect()
        };
        if keys(sa) == keys(sb) {
            return false;
        }
        // A projection over the sum must return one type from every variant.
        // Shared fields may leave a hole (`{}` / `<<>>`) for a sibling to
        // fill, but two different concrete storages (`Set` vs `Seq`) cannot
        // be joined and the sum would be unprojectable.
        for (name, ta) in &sa.fields {
            let Some((_, tb)) = sb.fields.iter().find(|(k, _)| k == name) else { continue };
            let ra = self.resolve(ta);
            let rb = self.resolve(tb);
            if ra == rb {
                continue;
            }
            let empty_a = matches!(&ra, Ty::Set(e) | Ty::Seq(e)
                if matches!(self.resolve_head(e), Ty::Var(_)));
            let empty_b = matches!(&rb, Ty::Set(e) | Ty::Seq(e)
                if matches!(self.resolve_head(e), Ty::Var(_)));
            if !empty_a && !empty_b {
                return false;
            }
        }
        !self.reaches_struct(sa, b, env) && !self.reaches_struct(sb, a, env)
    }

    fn reaches_struct(&self, from: &StructDef, target: &str, env: &TypeEnv) -> bool {
        let mut pending: Vec<Ty> = from.fields.iter().map(|(_, t)| t.clone()).collect();
        let mut seen = HashSet::new();
        while let Some(ty) = pending.pop() {
            match self.resolve_head(&ty) {
                Ty::Struct(n) => {
                    if n == target {
                        return true;
                    }
                    if seen.insert(n.clone())
                        && let Some(sd) = env.structs.get(&n)
                    {
                        pending.extend(sd.fields.iter().map(|(_, t)| t.clone()));
                    }
                }
                Ty::Set(t) | Ty::Seq(t) | Ty::Option(t) => pending.push((*t).clone()),
                Ty::Map(k, v) => {
                    pending.push((*k).clone());
                    pending.push((*v).clone());
                }
                Ty::Tuple(ts) => pending.extend(ts),
                _ => {}
            }
        }
        false
    }

    // Rows of one table can leave a shared field unconstrained (`kids |-> {}`)
    // while a sibling row supplies its element type. Fill only those holes;
    // distinct concrete field types keep their own storage.
    fn join_sum_row_fields(&mut self, sum_name: &str, env: &mut TypeEnv) {
        let Some(sd) = env.sums.get(sum_name) else { return };
        let mut rows: Vec<(String, Vec<(String, Ty)>)> = Vec::new();
        for (_, vt) in &sd.variants {
            let Ty::Struct(n) = vt else { return };
            let Some(st) = env.structs.get(n) else { return };
            rows.push((n.clone(), st.fields.clone()));
        }
        let Some((_, first)) = rows.first() else { return };
        let mut updates: Vec<(String, String, Ty)> = Vec::new();
        for (name, _) in first {
            let mut slots = Vec::new();
            for (_, fields) in &rows {
                let Some((_, t)) = fields.iter().find(|(k, _)| k == name) else {
                    slots.clear();
                    break;
                };
                slots.push(self.resolve(t));
            }
            if slots.is_empty() || slots.iter().all(|t| t == &slots[0]) {
                continue;
            }
            // `<<>>` is both the empty sequence and the empty function. One
            // configured row may write it in a slot where its siblings write
            // `{}` (or the reverse); the empty literal takes the sibling shape.
            let shape = |t: &Ty| -> Option<(bool, Ty)> {
                match t {
                    Ty::Set(e) if !matches!(self.resolve_head(e), Ty::Var(_)) => {
                        Some((false, (**e).clone()))
                    }
                    Ty::Seq(e) if !matches!(self.resolve_head(e), Ty::Var(_)) => {
                        Some((true, (**e).clone()))
                    }
                    _ => None,
                }
            };
            let concrete: Vec<(bool, Ty)> = slots.iter().filter_map(shape).collect();
            let empty_literal = |t: &Ty| -> bool {
                matches!(t, Ty::Set(e) | Ty::Seq(e) if matches!(self.resolve_head(e), Ty::Var(_)))
            };
            if let Some((seq, elem)) = concrete.first()
                && concrete.iter().all(|(s, e)| s == seq && e == elem)
                && slots.iter().any(empty_literal)
            {
                let target = if *seq {
                    Ty::Seq(Box::new(elem.clone()))
                } else {
                    Ty::Set(Box::new(elem.clone()))
                };
                for ((sn, _), slot) in rows.iter().zip(slots.iter()) {
                    if empty_literal(slot) {
                        updates.push((sn.clone(), name.clone(), target.clone()));
                    }
                }
                continue;
            }
            let concrete: Vec<&Ty> = slots.iter().filter(|t| !ty_has_var(t)).collect();
            let Some(first_concrete) = concrete.first() else { continue };
            if !concrete.iter().all(|t| t == first_concrete) {
                continue;
            }
            for ((sn, _), slot) in rows.iter().zip(slots.iter()) {
                if ty_has_var(slot) {
                    updates.push((sn.clone(), name.clone(), (*first_concrete).clone()));
                }
            }
        }
        for (sn, name, ty) in updates {
            if let Some(st) = env.structs.get_mut(&sn)
                && let Some((_, slot)) = st.fields.iter_mut().find(|(k, _)| k == &name)
            {
                // An unconstrained empty literal (`<<>>` or `{}`) adopts the
                // shape its sibling rows use; this is the TLA+ convention that
                // `<<>>` is also the empty function, kept local to one table.
                let empty_literal = matches!(slot, Ty::Set(e) | Ty::Seq(e)
                    if matches!(self.resolve_head(e), Ty::Var(_)));
                if empty_literal && matches!(ty, Ty::Set(_) | Ty::Seq(_)) {
                    *slot = ty;
                } else {
                    self.unify(slot, &ty);
                }
            }
        }
    }

    fn splits_string_sequence(&self, strs: &[String]) -> bool {
        self.seq_string_sets.iter().any(|seq| {
            strs.iter().any(|s| seq.contains(s)) && !seq.iter().all(|s| strs.contains(s))
        })
    }

    fn record_sum_supersets(&mut self, sum_ty: &Ty, env: &TypeEnv) {
        let Ty::Sum(name) = sum_ty else { return };
        let Some(sd) = env.sums.get(name) else { return };
        for (other_name, other_sd) in &env.sums {
            if other_name == name {
                continue;
            }
            if other_sd.variants.len() < sd.variants.len()
                && other_sd.variants.iter().all(|(_, vt)| env.find_sum_variant(name, vt).is_some())
            {
                self.sum_supersets.entry(other_name.clone()).or_default().insert(name.clone());
            } else if sd.variants.len() < other_sd.variants.len()
                && sd.variants.iter().all(|(_, vt)| env.find_sum_variant(other_name, vt).is_some())
            {
                self.sum_supersets.entry(name.clone()).or_default().insert(other_name.clone());
            }
        }
    }

    fn field_widens(&self, from: &str, to: &str) -> bool {
        self.field_supersets.get(from).is_some_and(|s| s.contains(to))
            || self.sum_supersets.get(from).is_some_and(|s| s.contains(to))
    }

    fn unify(&mut self, a_in: &Ty, b_in: &Ty) -> Ty {
        let a_var = match a_in {
            Ty::Var(id) => Some(*id),
            _ => None,
        };
        let b_var = match b_in {
            Ty::Var(id) => Some(*id),
            _ => None,
        };
        let a = self.resolve_head(a_in);
        let b = self.resolve_head(b_in);
        if a == b {
            return a;
        }
        let res = match (&a, &b) {
            (Ty::Var(id), _) => {
                self.bind(*id, b.clone());
                return b;
            }
            (_, Ty::Var(id)) => {
                self.bind(*id, a.clone());
                return a;
            }
            // More specific types beat generic Int/Str, while two distinct integer ranges widen
            // to their convex hull (or Int if non-literal) so subset tests never narrow a domain!
            (
                Ty::Range { lo: lo1, hi: hi1, inclusive: inc1 },
                Ty::Range { lo: lo2, hi: hi2, inclusive: inc2 },
            ) => {
                let eff_hi = |hi: &str, inc: bool| -> Option<i64> {
                    let n = hi.parse::<i64>().ok()?;
                    Some(if inc { n } else { n - 1 })
                };
                match (
                    lo1.parse::<i64>().ok(),
                    eff_hi(hi1, *inc1),
                    lo2.parse::<i64>().ok(),
                    eff_hi(hi2, *inc2),
                ) {
                    (Some(l1), Some(h1), Some(l2), Some(h2)) => Ty::Range {
                        lo: l1.min(l2).to_string(),
                        hi: h1.max(h2).to_string(),
                        inclusive: true,
                    },
                    _ => Ty::Int,
                }
            }
            (Ty::Int, Ty::Range { .. } | Ty::Alias(_) | Ty::Nat) => b.clone(),
            (Ty::Range { .. } | Ty::Alias(_) | Ty::Nat, Ty::Int) => a.clone(),
            (Ty::Str, Ty::Enum(_)) => b.clone(),
            (Ty::Enum(_), Ty::Str) => a.clone(),
            (Ty::Option(x), Ty::Option(y)) => Ty::Option(Box::new(self.unify(x, y))),
            (Ty::Option(inner), other) if **inner == *other => a.clone(),
            (other, Ty::Option(inner)) if **inner == *other => b.clone(),
            (Ty::Option(inner), other) => Ty::Option(Box::new(self.unify(inner, other))),
            (other, Ty::Option(inner)) => Ty::Option(Box::new(self.unify(other, inner))),
            (Ty::TaggedEnum(_), Ty::Struct(_)) => a.clone(),
            (Ty::Struct(a), Ty::Struct(b)) if a != b => {
                self.struct_clashes.push((a.clone(), b.clone()));
                Ty::Struct(a.clone())
            }
            (Ty::Atom(a), Ty::Set(inner)) | (Ty::Set(inner), Ty::Atom(a)) if matches!(self.resolve_head(inner), Ty::Atom(b) if b == *a) =>
            {
                let v = Ty::Atom(a.clone());
                let s = Ty::Set(Box::new(v.clone()));
                self.value_set_clashes.push((v.clone(), s));
                v
            }
            (Ty::Struct(_), Ty::TaggedEnum(_)) => b.clone(),
            (Ty::Sum(x), Ty::Sum(y)) if self.field_widens(x, y) => b.clone(),
            (Ty::Sum(_), _) => a.clone(),
            (_, Ty::Sum(_)) => b.clone(),
            (Ty::Set(x), Ty::Set(y)) => Ty::Set(Box::new(self.unify(x, y))),
            (Ty::Unknown(u), other) | (other, Ty::Unknown(u)) if u == "empty_seq" => other.clone(),
            (Ty::Seq(x), Ty::Seq(y)) => Ty::Seq(Box::new(self.unify(x, y))),
            // In TLA+, `<<>>` (`Ty::Seq(Var(_))`) is BOTH the empty sequence AND the empty
            // function! Never revert a non-1-indexed `Map<K, V>` back to `Seq` when unified with
            // `<<>>`, EXCEPT `[1..n -> T]` / `Map<Int, T>` (which IS a sequence of length `n`,
            // e.g. `Array(T, len)` in braf and `InitPending` in MultiPaxos)!
            (Ty::Seq(x), Ty::Map(k, y)) | (Ty::Map(k, y), Ty::Seq(x))
                if matches!(self.resolve_head(x), Ty::Var(_))
                    && !matches!(k.as_ref(), Ty::Int)
                    && !matches!(k.as_ref(), Ty::Range { lo, .. } if lo == "1") =>
            {
                let nk = if matches!(k.as_ref(), Ty::Range { lo, hi, .. } if lo == "0" && hi == "__zseq__")
                {
                    Ty::Int
                } else {
                    (**k).clone()
                };
                Ty::Map(Box::new(nk), y.clone())
            }
            // In TLA+, `[1..n -> T]` is a sequence of length `n`. When unified with `Seq<T>`,
            // prefer `Seq<T>`! Conversely, `[0..n-1 -> T]` (0-indexed ZSequences) or non-Int keys
            // (e.g. `Nodes` when `<<>>` is the empty function in ReachabilityTest) stay `Map<K, T>`.
            (Ty::Seq(x), Ty::Map(k, y)) | (Ty::Map(k, y), Ty::Seq(x)) if matches!(k.as_ref(), Ty::Range { lo, .. } if lo == "0") => {
                Ty::Map(Box::new(Ty::Int), Box::new(self.unify(x, y)))
            }
            (Ty::Seq(x), Ty::Map(k, y)) | (Ty::Map(k, y), Ty::Seq(x))
                if matches!(
                    k.as_ref(),
                    Ty::Atom(_) | Ty::Enum(_) | Ty::Struct(_) | Ty::Tuple(_) | Ty::Bool | Ty::Str
                ) =>
            {
                Ty::Map(k.clone(), Box::new(self.unify(x, y)))
            }
            (Ty::Seq(x), Ty::Map(k, y)) | (Ty::Map(k, y), Ty::Seq(x))
                if matches!(k.as_ref(), Ty::Int | Ty::Var(_) | Ty::Alias(_))
                    || matches!(k.as_ref(), Ty::Range { lo, .. } if lo == "1") =>
            {
                Ty::Seq(Box::new(self.unify(x, y)))
            }
            (Ty::Map(k1, v1), Ty::Map(k2, v2)) => {
                // Keep map key types unwrapped when one side is concrete `K` and the other is
                // `Option<K>` (e.g. `send(inbox, p, parent[p], ...)` in Echo): the emitter
                // auto-unwraps `Option<K>` at the call site!
                let kr1 = self.resolve_head(k1);
                let kr2 = self.resolve_head(k2);
                let k = match (&kr1, &kr2) {
                    (Ty::Option(in1), other)
                        if !matches!(other, Ty::Option(_) | Ty::Var(_) | Ty::Unknown(_)) =>
                    {
                        let u = self.unify(in1, k2);
                        if let Ty::Var(id) = k1.as_ref() {
                            self.bind(*id, u.clone());
                        }
                        u
                    }
                    (other, Ty::Option(in2))
                        if !matches!(other, Ty::Option(_) | Ty::Var(_) | Ty::Unknown(_)) =>
                    {
                        let u = self.unify(k1, in2);
                        if let Ty::Var(id) = k2.as_ref() {
                            self.bind(*id, u.clone());
                        }
                        u
                    }
                    _ => self.unify(k1, k2),
                };
                Ty::Map(Box::new(k), Box::new(self.unify(v1, v2)))
            }
            // In TLA+, a tuple `<<a, b>>` is a function `[1..2 -> ...]`: if a parameter got
            // inferred as `Map<Int, _>` from `p[1]`/`p[2]` before unifying with a concrete
            // `Tuple(ts)`, always prefer the concrete `Tuple(ts)`!
            (Ty::Map(k, _), Ty::Tuple(ts)) | (Ty::Tuple(ts), Ty::Map(k, _))
                if matches!(k.as_ref(), Ty::Int | Ty::Nat | Ty::Var(_)) =>
            {
                Ty::Tuple(ts.clone())
            }
            (Ty::Tuple(xs), Ty::Tuple(ys)) if xs.len() == ys.len() => Ty::Tuple(
                xs.iter()
                    .zip(ys)
                    .map(|(x, y)| {
                        // On retry, let calls supply the key type across the
                        // pass-1 reset before accepting a string default.
                        if !self.string_enums
                            && self.pass < 2
                            && matches!(
                                (self.resolve_head(x), self.resolve_head(y)),
                                (Ty::Var(_), Ty::Str) | (Ty::Str, Ty::Var(_))
                            )
                        {
                            x.clone()
                        } else {
                            self.unify(x, y)
                        }
                    })
                    .collect(),
            ),
            // In TLA+, tuples of different lengths (e.g. `<<TRUE, FALSE>>` and `<<TRUE, FALSE, TRUE>>`)
            // or a tuple unified with `Seq<T>` are homogeneous sequences `Seq<T>`!
            (Ty::Tuple(xs), Ty::Tuple(ys)) if !xs.is_empty() && !ys.is_empty() => {
                let mut et = xs[0].clone();
                for t in xs.iter().skip(1).chain(ys.iter()) {
                    et = self.unify(&et, t);
                }
                Ty::Seq(Box::new(et))
            }
            (Ty::Seq(x), Ty::Tuple(ys)) | (Ty::Tuple(ys), Ty::Seq(x)) => {
                // Never collapse a heterogeneous tuple like `(N, Int)` into `Seq<N>` when
                // unified with an empty sequence `<<>>` (`Seq<Var>`): keep `Tuple(ys)`!
                // A sequence of sequences may have both fixed-length rows
                // and empty or variable-length rows. A tuple of T is a valid
                // row of Seq<T>, even though their Rust variants differ.
                let nested_rows = if let Ty::Seq(elem) = self.resolve(x) {
                    ys.iter().all(|row| match self.resolve(row) {
                        Ty::Seq(t) => t == elem || matches!(*t, Ty::Var(_)),
                        Ty::Tuple(ts) => ts.iter().all(|t| t == elem.as_ref()),
                        _ => false,
                    })
                } else {
                    false
                };
                let is_hetero = !nested_rows && ys.len() >= 2 && {
                    let r0 = self.resolve(&ys[0]);
                    ys.iter().skip(1).any(|y| {
                        let ry = self.resolve(y);
                        !matches!((&r0, &ry), (Ty::Var(_), _) | (_, Ty::Var(_)))
                            && std::mem::discriminant(&r0) != std::mem::discriminant(&ry)
                            && !matches!(
                                (&r0, &ry),
                                (
                                    Ty::Int | Ty::Nat | Ty::Range { .. } | Ty::Alias(_),
                                    Ty::Int | Ty::Nat | Ty::Range { .. } | Ty::Alias(_)
                                )
                            )
                    })
                };
                if is_hetero {
                    Ty::Tuple(ys.clone())
                } else {
                    let mut et = (**x).clone();
                    for t in ys {
                        et = self.unify(&et, t);
                    }
                    Ty::Seq(Box::new(et))
                }
            }
            // Prefer concrete over Unknown
            (Ty::Unknown(_), _) => b.clone(),
            (_, Ty::Unknown(_)) => a.clone(),
            _ => a.clone(),
        };
        // Only propagate known representation upgrades through a previously resolved Var.
        // In particular, joining sums must preserve every original payload.
        fn is_type_upgrade(solver: &Solver, old: &Ty, new: &Ty) -> bool {
            match (old, new) {
                (Ty::Unknown(_), other) if !matches!(other, Ty::Unknown(_) | Ty::Var(_)) => true,
                (Ty::Map(..) | Ty::Tuple(..), Ty::Seq(..)) => true,
                (Ty::Map(k, _), Ty::Tuple(..))
                    if matches!(k.as_ref(), Ty::Int | Ty::Nat | Ty::Var(_)) =>
                {
                    true
                }
                (Ty::Seq(..), Ty::Map(..)) => true,
                (Ty::Struct(_), Ty::TaggedEnum(_)) => true,
                (Ty::Sum(x), Ty::Sum(y)) => solver.field_widens(x, y),
                (o, Ty::Sum(_)) if !matches!(o, Ty::Sum(_)) => true,
                (o, Ty::Option(_)) if !matches!(o, Ty::Option(_)) => true,
                (Ty::Option(o), Ty::Option(n))
                | (Ty::Set(o), Ty::Set(n))
                | (Ty::Seq(o), Ty::Seq(n)) => is_type_upgrade(solver, o, n),
                (Ty::Map(k1, v1), Ty::Map(k2, v2)) => {
                    is_type_upgrade(solver, k1, k2) || is_type_upgrade(solver, v1, v2)
                }
                (Ty::Tuple(ts1), Ty::Tuple(ts2)) if ts1.len() == ts2.len() => {
                    ts1.iter().zip(ts2).any(|(a, b)| is_type_upgrade(solver, a, b))
                }
                _ => false,
            }
        }
        let a_seq_up = a_var.is_some()
            && matches!(
                (self.resolve(&a), self.resolve(&res)),
                (Ty::Seq(o), Ty::Seq(n))
                    if matches!((o.as_ref(), n.as_ref()), (Ty::Tuple(_), Ty::Tuple(_)))
                        && is_type_upgrade(self, &o, &n)
            );
        let b_seq_up = b_var.is_some()
            && matches!(
                (self.resolve(&b), self.resolve(&res)),
                (Ty::Seq(o), Ty::Seq(n))
                    if matches!((o.as_ref(), n.as_ref()), (Ty::Tuple(_), Ty::Tuple(_)))
                        && is_type_upgrade(self, &o, &n)
            );
        if let Some(id) = a_var
            && (is_type_upgrade(self, &a, &res) || a_seq_up)
        {
            let target = if a_seq_up { self.resolve(&res) } else { res.clone() };
            self.bind(id, target);
        }
        if let Some(id) = b_var
            && (is_type_upgrade(self, &b, &res) || b_seq_up)
        {
            let target = if b_seq_up { self.resolve(&res) } else { res.clone() };
            self.bind(id, target);
        }
        res
    }
}

pub fn infer_module(module: &TlaModule, cfg: &TlcConfig) -> TypeEnv {
    infer_with_string_enums(module, cfg, true)
}

pub(super) fn infer_with_string_enums(
    module: &TlaModule,
    cfg: &TlcConfig,
    string_enums: bool,
) -> TypeEnv {
    infer_layout(module, cfg, string_enums, false, &BTreeSet::new(), false, false)
}

// After specializing configured branches, the dead code that revealed a
// shared domain may be gone. Give model values one carrier, preserving the
// explicitly configured subsets and leaving sentinels to Option lowering.
pub(super) fn infer_specialized(module: &TlaModule, cfg: &TlcConfig) -> TypeEnv {
    infer_layout(module, cfg, false, true, &BTreeSet::new(), false, false)
}

pub(super) fn infer_without_hints(
    module: &TlaModule,
    cfg: &TlcConfig,
    ignored: &BTreeSet<usize>,
) -> TypeEnv {
    infer_layout(module, cfg, true, false, ignored, false, false)
}

pub(super) fn infer_record_scope(module: &TlaModule, cfg: &TlcConfig) -> TypeEnv {
    infer_layout(module, cfg, false, false, &BTreeSet::new(), true, false)
}

pub(super) fn infer_message_tags(module: &TlaModule, cfg: &TlcConfig) -> TypeEnv {
    infer_layout(module, cfg, true, false, &BTreeSet::new(), false, true)
}

fn infer_layout(
    module: &TlaModule,
    cfg: &TlcConfig,
    string_enums: bool,
    shared_atoms: bool,
    ignored: &BTreeSet<usize>,
    record_scope: bool,
    model_value_tags: bool,
) -> TypeEnv {
    let mut env = TypeEnv { model_value_tags, ..Default::default() };
    let defs_by_name: HashMap<String, &OpDef> =
        module.defs.iter().map(|d| (d.name.clone(), d)).collect();
    let string_enums = string_enums && quoted_domains::compatible(cfg, &defs_by_name);
    let mut solver = Solver::new(string_enums);
    solver.join_fields = shared_atoms;
    for d in &module.defs {
        if d.params.is_empty()
            && let ExprKind::Str(s) = &d.body.kind
        {
            env.str_const_ops.insert(d.name.clone(), s.clone());
        }
    }
    for d in &module.defs {
        if d.params.is_empty()
            && let ExprKind::TupleLit(items) = &d.body.kind
            && items.len() >= 2
        {
            let mut strs = BTreeSet::new();
            let all_strings = items.iter().all(|it| match &it.kind {
                ExprKind::Str(s) => {
                    strs.insert(s.clone());
                    true
                }
                ExprKind::Ident(n) => {
                    if let Some(s) = env.str_const_ops.get(n) {
                        strs.insert(s.clone());
                        true
                    } else {
                        false
                    }
                }
                _ => false,
            });
            if all_strings && strs.len() >= 2 {
                solver.seq_string_sets.push(strs);
            }
        }
    }
    let var_set: HashSet<String> = module.variables.iter().cloned().collect();

    // 1. Record `.cfg` overrides (`C <- MCOp`).
    for assign in &cfg.constants {
        if assign.module.is_none()
            && let AssignKind::Override(target) = &assign.kind
        {
            env.cfg_overrides.insert(assign.name.clone(), target.clone());
        }
    }

    // 2. Detect sentinels: `None == CHOOSE v : v \notin Value` or `CONSTANT None = None`.
    for def in &module.defs {
        if def.params.is_empty()
            && let ExprKind::Choose { pat: BoundPat::Ident(v), domain: None, body } = &def.body.kind
            && let ExprKind::Infix(InfixOp::NotIn, lhs, rhs) = &body.kind
            && matches!(&lhs.kind, ExprKind::Ident(n) if n == v)
            && matches!(&rhs.kind, ExprKind::Ident(_))
        {
            env.sentinels.insert(
                def.name.clone(),
                SentinelInfo { tla_name: def.name.clone(), base_ty: solver.fresh() },
            );
        }
    }
    // Empty-tuple sentinels like `NotAnEdge == <<>>` unioned with tuple sets (`Edges \cup {NotAnEdge}`).
    for def in &module.defs {
        if def.params.is_empty()
            && matches!(&def.body.kind, ExprKind::TupleLit(xs) if xs.is_empty())
            && (def.name.starts_with("NotA") || def.name.starts_with("NoEdge"))
        {
            env.sentinels
                .entry(def.name.clone())
                .or_insert(SentinelInfo { tla_name: def.name.clone(), base_ty: solver.fresh() });
        }
    }
    for assign in &cfg.constants {
        if let AssignKind::Value(CfgVal::ModelValue(mv)) = &assign.kind
            && mv.eq_ignore_ascii_case(&assign.name)
            && matches!(
                assign.name.as_str(),
                "None"
                    | "NONE"
                    | "none"
                    | "Nil"
                    | "NIL"
                    | "NoVal"
                    | "NoValue"
                    | "NoData"
                    | "NoNode"
                    | "NoPrnt"
                    | "NoParent"
                    | "NoColor"
                    | "NoMessage"
                    | "NoLeader"
                    | "defaultInitValue"
                    | "DefaultInitValue"
                    | "NULL"
                    | "Null"
                    | "null"
                    | "UNDEFINED"
                    | "Undefined"
            )
        {
            env.sentinels
                .entry(assign.name.clone())
                .or_insert(SentinelInfo { tla_name: assign.name.clone(), base_ty: solver.fresh() });
        }
    }
    // PlusCal declares `CONSTANT defaultInitValue` without listing it in `.cfg` (TLC synthesizes a model value).
    for c in &module.constants {
        if c.name == "defaultInitValue"
            && !cfg.constants.iter().any(|a| a.name == "defaultInitValue")
        {
            env.sentinels
                .entry(c.name.clone())
                .or_insert(SentinelInfo { tla_name: c.name.clone(), base_ty: solver.fresh() });
        }
    }

    // Also detect 1-field record sentinels unioned with a disjoint RecordSet in `TypeOK`
    // (e.g. `top == [top |-> "top"]` in `s \in {top} \cup [id : {"l1"}, ctxt : {1, 2}, val : 1..2]`
    // in LockHS / Stuttering.tla)!
    for def in &module.defs {
        if def.params.is_empty()
            && let ExprKind::RecordLit(fs) = &def.body.kind
            && fs.len() == 1
            && matches!(fs[0].1.kind, ExprKind::Str(_))
        {
            let sf = &fs[0].0;
            let is_disjoint_sentinel = module.defs.iter().any(|d| {
                fn has_disjoint_cup(e: &Expr, op: &str, sf: &str) -> bool {
                    match &e.kind {
                        ExprKind::Infix(InfixOp::Cup, a, b) => {
                            let is_op = |x: &Expr| {
                                matches!(&x.kind, ExprKind::SetLit(xs) if xs.len() == 1 && matches!(&xs[0].kind, ExprKind::Ident(n) if n == op))
                            };
                            let is_disjoint_rec = |x: &Expr| {
                                matches!(&x.kind, ExprKind::RecordSet(rfs) if !rfs.iter().any(|(k, _)| k == sf))
                            };
                            (is_op(a) && is_disjoint_rec(b))
                                || (is_op(b) && is_disjoint_rec(a))
                                || has_disjoint_cup(a, op, sf)
                                || has_disjoint_cup(b, op, sf)
                        }
                        ExprKind::ConjList(xs) => xs.iter().any(|x| has_disjoint_cup(x, op, sf)),
                        ExprKind::Infix(_, a, b) => {
                            has_disjoint_cup(a, op, sf) || has_disjoint_cup(b, op, sf)
                        }
                        _ => false,
                    }
                }
                has_disjoint_cup(&d.body, &def.name, sf)
            });
            if is_disjoint_sentinel {
                let base_ty = solver.fresh();
                env.sentinels
                    .insert(def.name.clone(), SentinelInfo { tla_name: def.name.clone(), base_ty });
            }
        }
    }

    // 3. Classify `.cfg` constants (atom types vs scalar/set constants).
    classify_constants(module, cfg, &defs_by_name, &mut env, &mut solver);

    // 3a. Group bare `.cfg` model-value constants (`A = A`, `yes = yes`, `Other = other`)
    //     that appear in set literals or atom unions into proper `AtomType`s!
    collect_bare_model_value_atoms(module, cfg, &mut env, shared_atoms);

    // 3b. Merge disjoint atom sets that are unioned in the spec (e.g., `Cannibals \cup Missionaries`
    //     -> unified `type Person;` + `const CANNIBALS: Set<Person>`, `const MISSIONARIES: Set<Person>`).
    merge_unioned_atom_types(module, cfg, &mut env, shared_atoms);

    // 3b2. Collect string literals unioned into an AtomType set (e.g. PlusCal single-process
    //      `{"ClientRequest"}` in `ProcSet == SlushQueryProcess \cup SlushLoopProcess \cup {"ClientRequest"}`).
    let mut reserved_atoms = allocate_atom_names(cfg, &mut env);
    collect_string_atoms_unioned_with_atoms(module, &mut env, &mut reserved_atoms);

    // 3c. Merge disjoint string-set enums that are unioned in the spec (e.g., SingleLaneBridge's
    //     `CarsRight \cup CarsLeft` -> unified `enum Car` + `const CARS_RIGHT: Set<Car>`).
    merge_unioned_enums(module, &mut env);
    // Resolve override references only once all generated constants and atom
    // literals have their final names. A literal and a reference can otherwise
    // share the same spelling in different model expressions.
    disambiguate_atom_constants(&mut env);
    // Range bounds are Spock expressions too. Resolve them against the
    // final constant names, including for Nat and forward references.
    let ranges: Vec<_> = env
        .consts
        .iter()
        .filter_map(|(name, ci)| {
            let ExprKind::Infix(InfixOp::Range, lo, hi) = &ci.derived_expr.as_ref()?.kind else {
                return None;
            };
            let lo = try_render_const_int_expr(lo, &defs_by_name, &env)?;
            let hi = try_render_const_int_expr(hi, &defs_by_name, &env)?;
            Some((name.clone(), Ty::Range { lo, hi, inclusive: true }))
        })
        .collect();
    for (name, range) in ranges {
        env.consts.remove(&name);
        if name == "Nat" {
            env.nat_override = Some(range);
        } else {
            let alias = to_pascal(&name);
            env.aliases.insert(alias.clone(), range);
            env.set_def_types.insert(name, Ty::Alias(alias));
        }
    }
    let overrides: Vec<_> = env
        .consts
        .iter()
        .filter_map(|(name, ci)| {
            let expr = ci.derived_expr.as_ref()?;
            Some((name.clone(), render_simple_tla_const(expr, &defs_by_name, &env)))
        })
        .collect();
    for (name, value) in overrides {
        if let Some(ci) = env.consts.get_mut(&name) {
            ci.model_value = Some(value);
        }
    }

    // 4. Discover named set definitions (`Node == 0..N-1`, `Color == {"white","black"}`,
    //    `Message == [type: ...] \cup ...`, `Ballot == Nat` overridden by `0..MCMaxBallot`).
    discover_named_types(module, &defs_by_name, &mut env, &mut solver);

    // 5. Initialize state variables with fresh type variables.
    for v in &module.variables {
        env.vars.insert(v.clone(), solver.fresh());
    }

    // 6. Seed from `ASSUME` predicates (e.g. `Quorum \subseteq SUBSET Acceptor` / `\A Q \in Quorum : Q \subseteq Acceptor`).
    for a in &module.assumes {
        extract_assume_constraints(&a.expr, &mut env, &mut solver);
    }

    // 7. Seed from `TypeOK` / `TypeInv` / `TypeInvariant` (and `Init` if used as an INVARIANT like HourClock's HCini).
    //    Run `.cfg`-listed invariants FIRST so extended type invariants (like `ACP_NB`'s `TypeInvNB`
    //    adding a `forward` field to `Participant`) define the struct before any inherited base `TypeInv`,
    //    while still letting `INSTANCE`d module `TypeOK`s (like `VoucherLifeCycle`'s `VLC!TypeOK`) contribute.
    let mut type_inv_defs: Vec<&OpDef> = Vec::new();
    for def in &module.defs {
        if def.params.is_empty()
            && cfg.invariants.contains(&def.name)
            && (is_type_invariant_name(&def.name)
                || cfg.init.as_deref() == Some(&def.name)
                || def.name.ends_with("ini")
                || def.name.ends_with("Init"))
        {
            type_inv_defs.push(def);
        }
    }
    for def in module.defs.iter().rev() {
        if def.params.is_empty()
            && !cfg.invariants.contains(&def.name)
            && is_type_invariant_name(&def.name)
        {
            type_inv_defs.push(def);
        }
    }
    for def in type_inv_defs {
        // An induction candidate can be both INIT and INVARIANT. Its
        // bounds enumerate initial states, but an escaping successor must
        // fail the named candidate, not a synthetic storage range.
        solver.unchecked_record_hint = !cfg.invariants.contains(&def.name);
        extract_typeok_constraints(
            &def.body,
            &defs_by_name,
            &var_set,
            &mut env,
            &mut solver,
            ignored,
            // Field bounds run before user invariants. Bounds from a
            // later invariant must stay inside that predicate so they
            // cannot hide an earlier failure or evaluation error.
            cfg.invariants.first() == Some(&def.name)
                && (cfg.init.as_deref() != Some(&def.name) || is_type_invariant_name(&def.name)),
        );
    }

    solver.unchecked_record_hint = false;

    // An alias of an entire atom carrier still has that exact domain.
    // Do not let a union at one use site widen the alias at its other uses.
    for def in &module.defs {
        if def.params.is_empty()
            && let ExprKind::Ident(base) = &def.body.kind
            && let Some(Ty::Atom(atom)) = env.set_def_types.get(base)
            && env.atom_types.contains_key(base)
            && !env.consts.contains_key(base)
            && !env.set_def_types.contains_key(&def.name)
            && !env.cfg_overrides.contains_key(&def.name)
        {
            env.set_def_types.insert(def.name.clone(), Ty::Atom(atom.clone()));
        }
    }

    // 8. Initialize operator signatures and detect action/temporal/state-usage classification.
    let mut op_raw_sigs: HashMap<String, (Vec<(String, Ty)>, Ty)> = HashMap::new();
    for def in &module.defs {
        let params: Vec<(String, Ty)> =
            def.params.iter().map(|p| (p.name.clone(), solver.fresh())).collect();
        let ret = if is_type_invariant_name(&def.name) {
            Ty::Bool
        } else if def.params.is_empty()
            && let Some(st) = env.set_def_types.get(&def.name)
        {
            Ty::Set(Box::new(st.clone()))
        } else {
            solver.fresh()
        };
        op_raw_sigs.insert(def.name.clone(), (params, ret));
    }

    // 9. Multi-pass constraint propagation over `Init`, actions, invariants, and all defs.
    // Snapshot `env.vars` and `solver.subst` so if polymorphic structural-subtyping ops are
    // discovered on pass 0/1, we reset stale monomorphic pass-0 pollution cleanly!
    // Pre-mark pure key-remapping wrappers `F(fcn) == [i \in D |-> fcn[g(i)]]` (e.g. `Node2Nat` in
    // `EWD998ChanID`) as polymorphic BEFORE pass 0 so calling them on maps of different value types
    // (`Map<Node, Bool>`, `Map<Node, Color>`, `Map<Node, Int>`) never pollutes their value types!
    for d in &module.defs {
        if d.params.len() == 1
            && !d.is_recursive
            && !crate::action::expr_has_prime(&d.body)
            && let Some(body) = match &d.body.kind {
                ExprKind::FuncLit { body, .. } => Some(body.as_ref()),
                ExprKind::SetMap { expr, .. } => Some(expr.as_ref()),
                _ => None,
            }
            && let ExprKind::FuncApply { base, .. } = &body.kind
            && matches!(&base.kind, ExprKind::Ident(p) if p == &d.params[0].name)
        {
            env.polymorphic_ops.insert(d.name.clone());
        }
    }

    let saved_vars = env.vars.clone();
    let saved_subst = solver.subst.clone();
    // A widened field can reach an enclosing record and its consumers
    // several passes after the pass-1 reset. Keep the ordinary bound when
    // there are no widened sums to propagate.
    let mut inferred_tags = HashSet::new();
    // `Init` states each state variable's concrete shape (`mlog = [n \in
    // Node |-> <<>>]`). Probe it first in a sandboxed copy so a helper that
    // indexes the same map with a different atom (`mtxnSnapshots[tid]` in a
    // conflict check) cannot fix the domain to the wrong set before `Init`
    // anchors it. Only the key domains are kept; the value shapes and record
    // numbering are left to the ordinary pass order.
    let mut anchored_keys: Vec<(String, Ty)> = Vec::new();
    if let Some(init) = cfg.init.as_deref() {
        let mut names = HashSet::new();
        names.insert(init.to_string());
        let mut pending = vec![init.to_string()];
        while let Some(name) = pending.pop() {
            if let Some(def) = defs_by_name.get(&name) {
                let mut deps = HashSet::new();
                crate::action::free_idents(&def.body, &mut deps);
                pending.extend(deps.into_iter().filter(|dep| names.insert(dep.clone())));
            }
        }
        let mut probe_env = env.clone();
        let mut probe_solver = solver.clone();
        probe_solver.pass = 0;
        for def in &module.defs {
            if !names.contains(&def.name)
                || probe_env.set_def_types.contains_key(&def.name)
                || probe_env.sentinels.contains_key(&def.name)
                || is_type_invariant_name(&def.name)
            {
                continue;
            }
            let (params, _) = op_raw_sigs[&def.name].clone();
            let mut locals: HashMap<String, Ty> = params.iter().cloned().collect();
            let _ = infer_expr(
                &def.body,
                &mut locals,
                &defs_by_name,
                &op_raw_sigs,
                &var_set,
                &mut probe_env,
                &mut probe_solver,
            );
        }
        for v in &module.variables {
            let Some(probe_ty) = probe_env.vars.get(v) else { continue };
            let Ty::Map(key, _) = probe_solver.resolve(probe_ty) else { continue };
            let key = probe_solver.resolve(&key);
            if matches!(key, Ty::Var(_) | Ty::Unknown(_) | Ty::Int | Ty::Nat | Ty::Range { .. }) {
                continue;
            }
            let Some(real) = env.vars.get(v).cloned() else { continue };
            let fresh_value = solver.fresh();
            solver.unify(&real, &Ty::Map(Box::new(key.clone()), Box::new(fresh_value)));
            anchored_keys.push((v.clone(), key));
        }
    }
    for pass in 0..8 {
        if pass >= 5 && solver.field_supersets.is_empty() {
            break;
        }
        solver.pass = pass;
        for def in &module.defs {
            if env.set_def_types.contains_key(&def.name) || env.sentinels.contains_key(&def.name) {
                continue;
            }
            if is_type_invariant_name(&def.name) {
                // On pass >= 1 (after Init/Next establish Seq vs Map types), still infer
                // non-membership conjuncts inside TypeOK (e.g. `LET M == Sum(msgs, Procs) IN ...`
                // in Huang!) so helper operator parameters get typed from TypeOK call sites.
                if pass >= 1 {
                    let mut locals: HashMap<String, Ty> = HashMap::new();
                    for c in split_conjuncts(&def.body) {
                        if !matches!(&c.kind, ExprKind::Infix(InfixOp::In, lhs, _) if matches!(&lhs.kind, ExprKind::Ident(v) if var_set.contains(v)))
                        {
                            infer_expr(
                                c,
                                &mut locals,
                                &defs_by_name,
                                &op_raw_sigs,
                                &var_set,
                                &mut env,
                                &mut solver,
                            );
                        }
                    }
                }
                continue;
            }
            let (params, ret) = op_raw_sigs[&def.name].clone();
            let mut locals: HashMap<String, Ty> = params.iter().cloned().collect();
            let inferred = infer_expr(
                &def.body,
                &mut locals,
                &defs_by_name,
                &op_raw_sigs,
                &var_set,
                &mut env,
                &mut solver,
            );
            solver.unify(&ret, &inferred);
            for (n, t) in &params {
                if let Some(lt) = locals.get(n) {
                    solver.unify(t, lt);
                }
            }
        }
        for assume in &module.assumes {
            let mut locals = HashMap::new();
            let _ = infer_expr(
                &assume.expr,
                &mut locals,
                &defs_by_name,
                &op_raw_sigs,
                &var_set,
                &mut env,
                &mut solver,
            );
        }
        // After pass 0: if two distinct `Ty::Struct`s sharing a tag field (`type`/`kind`/`tag`/
        // `mtype`) were unified (e.g. `[type |-> "tok", q |-> 0, color |-> "black"]` &
        // `[type |-> "pl"]` in EWD998PCal), synthesize a `Ty::TaggedEnum` and re-infer cleanly!
        let mut reset_needed = false;
        let mut synthesized_sums: Vec<(Ty, Ty, String)> = Vec::new();
        let mut struct_sum_upgrades = BTreeMap::new();
        if (pass == 0 || pass == 1) && !solver.struct_clashes.is_empty() {
            let clashes = std::mem::take(&mut solver.struct_clashes);
            // Tag-consistent shapes become one tagged enum; the shapes that
            // could not join it stay plain structs and are handled by the
            // structural-sum fallback below. Deciding per component (rather
            // than all-or-nothing per pass) keeps a carrier choice from
            // leaving another clash component unrepresented.
            // Which record shapes provably feed each state variable, and which
            // pairs reach the same variable. A shape left out of a tagged enum
            // may stay a plain struct only if it never feeds the same carrier
            // variable as the enum members.
            let mut feeds: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
            {
                // The scan infers expressions to find producers, so run it on
                // clones: it must observe the solver without mutating it.
                let mut scan_env = env.clone();
                let mut scan_solver = solver.clone();
                let mut seen = HashSet::new();
                for (sa, sb) in &clashes {
                    if !seen.insert((sa.min(sb), sa.max(sb))) {
                        continue;
                    }
                    for vname in &module.variables {
                        let mut saw_a = false;
                        let mut saw_b = false;
                        for def in &module.defs {
                            check_var_producers_structs(
                                &def.body,
                                vname,
                                sa,
                                sb,
                                &defs_by_name,
                                &op_raw_sigs,
                                &var_set,
                                &mut scan_env,
                                &mut scan_solver,
                                &mut saw_a,
                                &mut saw_b,
                            );
                        }
                        if saw_a {
                            feeds.entry(vname.clone()).or_default().insert(sa.clone());
                        }
                        if saw_b {
                            feeds.entry(vname.clone()).or_default().insert(sb.clone());
                        }
                    }
                }
            }
            let consumed = synthesize_tagged_enums_from_clashes(
                module,
                &clashes,
                &mut env,
                &solver,
                &mut inferred_tags,
                &feeds,
            );
            if !consumed.is_empty() {
                reset_needed = true;
            }
            let remaining: Vec<(String, String)> = clashes
                .into_iter()
                .filter(|(a, b)| !consumed.contains(a) && !consumed.contains(b))
                .collect();
            if !remaining.is_empty() {
                // A message queue can receive more than two record shapes. Gather
                // all proven producers per variable before choosing a sum, or the
                // last pair of clashing shapes will overwrite earlier variants.
                let mut groups: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
                let mut seen = HashSet::new();
                for (sa, sb) in &remaining {
                    if !seen.insert((sa.min(sb), sa.max(sb))) {
                        continue;
                    }
                    for vname in &module.variables {
                        let mut saw_a = false;
                        let mut saw_b = false;
                        for def in &module.defs {
                            check_var_set_rhs_structs(
                                &def.body,
                                vname,
                                sa,
                                sb,
                                &defs_by_name,
                                &op_raw_sigs,
                                &var_set,
                                &mut env,
                                &mut solver,
                                &mut saw_a,
                                &mut saw_b,
                            );
                        }
                        if saw_a && saw_b {
                            groups
                                .entry(vname.clone())
                                .or_default()
                                .extend([sa.clone(), sb.clone()]);
                        }
                    }
                }
                for (vname, records) in groups {
                    let parts = records.into_iter().map(Ty::Struct).collect();
                    let union = find_or_create_sum_from_parts(parts, "DataMsg", &mut env);
                    struct_sum_upgrades.insert(vname, union);
                    reset_needed = true;
                }
            }
        }
        if pass == 0 && !solver.value_set_clashes.is_empty() {
            let vclashes = std::mem::take(&mut solver.value_set_clashes);
            for (vty, sty) in vclashes {
                if let Ty::Sum(sname) = find_or_create_sum_type(&vty, &sty, "TempVal", &mut env) {
                    synthesized_sums.push((vty, sty, sname));
                    reset_needed = true;
                }
            }
        }
        // Detect polymorphic struct ops after passes 0 and 1 (fixed point: e.g. pass 0 finds
        // `pureChannel`, pass 1 then sees `selectNewDataMsg` with `Rec5` and finds `seq2set`!)
        // so later passes inline them instead of polluting caller signatures.
        if pass == 0 || pass == 1 {
            let before = env.polymorphic_ops.len();
            detect_polymorphic_struct_ops(
                module,
                &defs_by_name,
                &var_set,
                &op_raw_sigs,
                &mut env,
                &mut solver,
            );
            if env.polymorphic_ops.len() > before {
                reset_needed = true;
            }
        }
        if reset_needed {
            // Snapshot pass-0 resolved var types before resetting `solver.subst` so we can spot
            // vars whose pass-0 type collided on a synthesized value-vs-Set<value> sum (e.g. `temp`)!
            let pre_reset_vars: HashMap<String, Ty> =
                env.vars.iter().map(|(k, v)| (k.clone(), solver.resolve(v))).collect();
            env.vars = saved_vars.clone();
            solver.subst = saved_subst.clone();
            // If a new struct sentinel was synthesized (e.g. `top == [top |-> "top"]` for
            // `S` in LockHS), refresh any `env.vars` holding `Ty::Struct(base_sn)` (or a
            // removed sentinel struct!) to a fresh var so pass 1 upgrades `s` -> `Option<S>`.
            let sent_bases: Vec<Ty> = env.sentinels.values().map(|si| si.base_ty.clone()).collect();
            for (vname, vty) in env.vars.iter_mut() {
                let resolved = solver.resolve(vty);
                let removed_struct =
                    matches!(&resolved, Ty::Struct(sn) if !env.structs.contains_key(sn));
                if sent_bases.contains(&resolved) || removed_struct {
                    *vty = solver.fresh();
                }
                // Upgrade state variables involved in a synthesized value-vs-Set<value> sum
                // (e.g. `temp: Map<Proc, Option<TempVal>>` in DijkstraMutex)!
                if let Some(pre) = pre_reset_vars.get(vname) {
                    for (vt, st, sname) in &synthesized_sums {
                        match pre {
                            Ty::Map(k, mv) if matches!(mv.as_ref(), Ty::Option(inn) if inn.as_ref() == vt || inn.as_ref() == st) =>
                            {
                                *vty = Ty::Map(
                                    k.clone(),
                                    Box::new(Ty::Option(Box::new(Ty::Sum(sname.clone())))),
                                );
                            }
                            Ty::Option(inn) if inn.as_ref() == vt || inn.as_ref() == st => {
                                *vty = Ty::Option(Box::new(Ty::Sum(sname.clone())));
                            }
                            _ => {}
                        }
                    }
                }
                if let Some(ty) = struct_sum_upgrades.get(vname) {
                    *vty = match pre_reset_vars.get(vname) {
                        Some(Ty::Seq(item)) if matches!(item.as_ref(), Ty::Seq(_)) => {
                            Ty::Seq(Box::new(Ty::Seq(Box::new(ty.clone()))))
                        }
                        Some(Ty::Seq(_)) => Ty::Seq(Box::new(ty.clone())),
                        _ => Ty::Set(Box::new(ty.clone())),
                    };
                }
            }
            for def in &module.defs {
                if !is_type_invariant_name(&def.name) && !env.set_def_types.contains_key(&def.name)
                {
                    let params: Vec<(String, Ty)> =
                        def.params.iter().map(|p| (p.name.clone(), solver.fresh())).collect();
                    let ret = solver.fresh();
                    op_raw_sigs.insert(def.name.clone(), (params, ret));
                }
            }
            // A string sentinel and a structured value share a state slot.
            // Re-assert the tagged sum the assignment proved after the reset.
            let state_sums: Vec<(String, Ty)> =
                solver.state_sums.iter().map(|(v, t)| (v.clone(), t.clone())).collect();
            for (v, sum) in &state_sums {
                if let Some(real) = env.vars.get(v).cloned() {
                    solver.unify(&real, sum);
                }
            }
            // Re-assert the key domains `Init` supplied before the reset.
            for (v, key) in &anchored_keys {
                if let Some(real) = env.vars.get(v).cloned() {
                    let fresh_value = solver.fresh();
                    solver.unify(&real, &Ty::Map(Box::new(key.clone()), Box::new(fresh_value)));
                }
            }
        }
    }
    if record_scope {
        pin_empty_record_elements(module, &env, &mut solver);
    }
    // Resolve final op_raw_sigs after all passes so `Ty::Var` upgrades propagate transitively!
    let raw_keys: Vec<String> = op_raw_sigs.keys().cloned().collect();
    for k in raw_keys {
        if let Some((params, ret)) = op_raw_sigs.remove(&k) {
            let up = params.into_iter().map(|(n, t)| (n, solver.resolve(&t))).collect();
            let ur = solver.resolve(&ret);
            op_raw_sigs.insert(k, (up, ur));
        }
    }

    // 10. Resolve final state variable types, sentinel base types, and constant types.
    // A configured constant bound to an operator (`Drives <- SingletonDrive`)
    // denotes that operator's value, so its declared type follows the
    // operator's inferred result instead of only the uses that mention it.
    let override_types: Vec<(String, Ty)> = env
        .cfg_overrides
        .iter()
        .filter(|(name, _)| env.consts.contains_key(*name))
        .filter_map(|(name, target)| {
            let (params, ret) = op_raw_sigs.get(target)?;
            params.is_empty().then(|| (name.clone(), ret.clone()))
        })
        .collect();
    for (name, target_ty) in override_types {
        let Some(current) = env.consts.get(&name).map(|ci| ci.ty.clone()) else { continue };
        let merged = solver.merge_row_shapes(&current, &target_ty, &mut env);
        if let Some(ci) = env.consts.get_mut(&name) {
            ci.ty = merged;
        }
    }
    let var_names: Vec<_> = env.vars.keys().cloned().collect();
    for v in var_names {
        let resolved = solver.resolve(&env.vars[&v]);
        let mut final_ty = finalize_ty(resolved, &format!("var {v}"), &mut env.diagnostics);
        if !env.typeok_covered_vars.contains(&v) {
            widen_inferred_numbers(&mut final_ty, &env.aliases);
        }
        env.vars.insert(v, final_ty);
    }

    // A message shape inferred before the signature reset may have seen
    // only a concrete destination. Retain a later sentinel in that variant
    // alone. Explicit record domains are still checked as declared.
    for (tag, label, field) in &solver.optional_variant_fields {
        if inferred_tags.contains(tag)
            && let Some(te) = env.tagged_enums.get_mut(tag)
            && let Some(v) = te.variants.iter_mut().find(|v| &v.tla_tag == label)
            && let Some((_, ty)) = v.fields.iter_mut().find(|(k, _)| k == field)
        {
            *ty = Ty::Option(Box::new(ty.clone()));
        }
    }

    // A checked membership on x cannot constrain y just because their
    // constructors share a synthesized tag. Keep the original membership
    // expression and its finite generators, widening only inferred storage.
    inferred_tags.retain(|tag| {
        env.vars.iter().any(|(name, ty)| {
            !env.typeok_covered_vars.contains(name) && matches!(ty, Ty::TaggedEnum(t) if t == tag)
        })
    });
    for tag in &inferred_tags {
        if let Some(te) = env.tagged_enums.get(tag) {
            for variant in &te.variants {
                for (_, field) in &variant.fields {
                    mark_inferred_payload(
                        &solver.resolve(field),
                        &env,
                        &mut solver.literal_structs,
                    );
                }
            }
        }
    }

    let const_names: Vec<_> = env.consts.keys().cloned().collect();
    for c in const_names {
        let mut info = env.consts[&c].clone();
        let mut ty = solver.resolve(&info.ty);
        // A configured tuple can mix populated string sets and empty
        // sets. In the plain-string layout, use that common element type
        // only where no other constraint resolved the empty set's type.
        if !solver.string_enums
            && let Ty::Tuple(fields) = &mut ty
            && let Some(Expr { kind: ExprKind::TupleLit(items), .. }) = &info.derived_expr
            && fields.len() == items.len()
            && fields.iter().any(|t| matches!(t, Ty::Set(item) if **item == Ty::Str))
            && fields.iter().zip(items).all(|(t, x)| {
                let (Ty::Set(item), ExprKind::SetLit(xs)) = (t, &x.kind) else { return false };
                if xs.is_empty() {
                    matches!(**item, Ty::Var(_) | Ty::Str)
                } else {
                    **item == Ty::Str && xs.iter().all(|v| matches!(v.kind, ExprKind::Str(_)))
                }
            })
        {
            fields.fill(Ty::Set(Box::new(Ty::Str)));
        }
        // There is no element to project when a binder ranges over an
        // explicitly empty set. Use a concrete carrier only for this case.
        // Emission pins the empty domain at each use.
        info.ty = if matches!(&ty, Ty::Set(t) if matches!(t.as_ref(), Ty::Var(_)))
            && let Some(target) = env.cfg_overrides.get(&c)
            && !cfg.constants.iter().any(|a| a.name == *target)
            && let Some(d) = defs_by_name.get(target)
            && d.params.is_empty()
            && matches!(&d.body.kind, ExprKind::SetLit(xs) if xs.is_empty())
            && only_quantifier_domain(module, &c)
        {
            env.empty_quantifier_domains.insert(c.clone());
            Ty::Set(Box::new(Ty::Int))
        } else {
            finalize_ty(ty, &format!("const {c}"), &mut env.diagnostics)
        };
        env.consts.insert(c, info);
    }

    // Resolve all Struct & TaggedEnum field types and Sentinel base types (including structs
    // synthesized from ad-hoc RecordLits during pass 9!).
    let struct_names: Vec<_> = env.structs.keys().cloned().collect();
    for sn in struct_names {
        if let Some(mut sd) = env.structs.remove(&sn) {
            for (fk, ft) in &mut sd.fields {
                let resolved = solver.resolve(ft);
                *ft = finalize_ty(resolved, &format!("field {fk} of {sn}"), &mut env.diagnostics);
                if solver.literal_structs.contains(&sn) {
                    widen_inferred_numbers(ft, &env.aliases);
                }
            }
            env.structs.insert(sn, sd);
        }
    }
    let te_names: Vec<_> = env.tagged_enums.keys().cloned().collect();
    for tn in te_names {
        if let Some(mut te) = env.tagged_enums.remove(&tn) {
            for v in &mut te.variants {
                for (fk, ft) in &mut v.fields {
                    let resolved = solver.resolve(ft);
                    *ft = finalize_ty(
                        resolved,
                        &format!("field {fk} of {}::{}", tn, v.ctor_name),
                        &mut env.diagnostics,
                    );
                }
            }
            env.tagged_enums.insert(tn, te);
        }
    }
    let sent_names: Vec<_> = env.sentinels.keys().cloned().collect();
    for sn in sent_names {
        if let Some(mut si) = env.sentinels.remove(&sn) {
            si.base_ty = solver.resolve(&si.base_ty);
            env.sentinels.insert(sn, si);
        }
    }
    let tv_keys: Vec<_> = env.temporal_var_tys.keys().cloned().collect();
    for k in tv_keys {
        if let Some(ty) = env.temporal_var_tys.get(&k).cloned() {
            env.temporal_var_tys.insert(k, solver.resolve(&ty));
        }
    }

    // 10b. Ensure every string literal assigned to or compared with a struct's `Ty::Enum` field
    // (e.g. `EXCEPT !.op = "Free"` in MCInnerSequential, `[type |-> "genesis", ...]` in NanoBlockchain)
    // is registered as a variant of that enum!
    expand_enum_variants_from_struct_uses(module, &mut env);
    // 10c. Detect structurally-polymorphic non-recursive pure operators called with distinct
    // `Ty::Struct` argument types across call sites (e.g. `hasMatchLink`, `pureChannel` in SDP).
    detect_polymorphic_struct_ops(
        module,
        &defs_by_name,
        &var_set,
        &op_raw_sigs,
        &mut env,
        &mut solver,
    );

    // Widen only after all record domains have been matched to their
    // structs. Doing this sooner creates a second struct for the generator.
    for (name, fields) in &solver.updated_fields {
        if let Some(sd) = env.structs.get_mut(name) {
            for (field, ty) in &mut sd.fields {
                if fields.contains(field) {
                    widen_inferred_numbers(ty, &env.aliases);
                }
            }
        }
    }

    // 11. Detect total maps (initialized over full key type & only updated via domain-preserving ops).
    detect_total_maps(module, cfg, &defs_by_name, &mut env);
    // A partial map may use keys outside an unconfigured TypeOK range.
    // Keep finite domains for proven total maps and explicit invariants.
    for (name, ty) in &mut env.vars {
        if !env.typeok_covered_vars.contains(name)
            && !env.total_maps.contains(name)
            && let Ty::Map(key, _) = ty
        {
            widen_inferred_numbers(key, &env.aliases);
        }
    }

    // 12. Classify every operator (action / temporal / step_prop / uses_state) & finalize sigs.
    let classifications = classify_operators(module, &var_set);
    let configured = (cfg.init.is_some() && cfg.next.is_some()) || cfg.specification.is_some();
    // ASSUME alone identifies a closed model only after every declared
    // constant has a top-level binding. With incomplete configuration a
    // helper can still be supplied as an override. Keep its diagnostics.
    let closed_assumptions = module.variables.is_empty()
        && !module.assumes.is_empty()
        && module
            .constants
            .iter()
            .all(|decl| cfg.constants.iter().any(|a| a.module.is_none() && a.name == decl.name));
    // Compute dependencies only when needed for record hints or polymorphic signatures.
    let referenced = std::cell::LazyCell::new(|| {
        let mut names = HashSet::new();
        for assumption in &module.assumes {
            crate::action::free_idents(&assumption.expr, &mut names);
        }
        let mut replaced = HashSet::new();
        for assignment in &cfg.constants {
            names.insert(assignment.name.clone());
            if let AssignKind::Override(target) = &assignment.kind {
                names.insert(target.clone());
                if assignment.module.is_none()
                    && defs_by_name.get(target).is_some_and(|d| !d.params.is_empty())
                {
                    replaced.insert(&assignment.name);
                }
            }
        }
        for root in [
            &cfg.specification,
            &cfg.init,
            &cfg.next,
            &cfg.alias,
            &cfg.symmetry,
            &cfg.view,
            &cfg.postcondition,
        ] {
            names.extend(root.iter().cloned());
        }
        for roots in [&cfg.invariants, &cfg.properties, &cfg.constraints, &cfg.action_constraints] {
            names.extend(roots.iter().cloned());
        }
        // Follow the full syntactic dependency closure, including branches
        // that cannot execute. A recursive helper outside this closure
        // cannot make its own polymorphic signature relevant.
        let mut pending: Vec<_> = names.iter().cloned().collect();
        while let Some(name) = pending.pop() {
            // The target and its dependencies are already roots. Avoid
            // reporting inference holes in the body it replaced.
            if replaced.contains(&name) {
                continue;
            }
            if let Some(def) = defs_by_name.get(&name) {
                let mut deps = HashSet::new();
                crate::action::free_idents(&def.body, &mut deps);
                pending.extend(deps.into_iter().filter(|dep| names.insert(dep.clone())));
            }
        }
        names.retain(|name| !replaced.contains(name));
        names
    });
    // A named set that the model never uses cannot enforce a field bound.
    // Keep the exact type whenever an action or checked predicate needs it.
    if configured {
        for name in &solver.hinted_records {
            if !referenced.contains(name)
                && let Some(Ty::Struct(n)) = env.set_def_types.get(name)
                && let Some(record) = env.structs.get_mut(n)
            {
                for (_, field) in &mut record.fields {
                    widen_inferred_numbers(field, &env.aliases);
                }
            }
        }
    }
    for def in &module.defs {
        let (params, ret) = op_raw_sigs[&def.name].clone();
        let mut class = classifications.get(&def.name).copied().unwrap_or_default();
        if cfg.properties.contains(&def.name) && !class.is_step_prop {
            class.is_temporal = true;
        }
        // Both model hooks are predicates on State, even when the body is constant.
        if cfg.invariants.contains(&def.name) || cfg.constraints.contains(&def.name) {
            class.uses_state = true;
        }
        let is_meta_op = is_type_invariant_name(&def.name)
            || env.set_def_types.contains_key(&def.name)
            || env.sentinels.contains_key(&def.name)
            || cfg.alias.as_deref() == Some(&def.name)
            || cfg.symmetry.as_deref() == Some(&def.name)
            || cfg.specification.as_deref() == Some(&def.name)
            || matches!(def.body.kind, ExprKind::ModuleRef { .. });
        // Map parameters may be forwarded through several operators. Align
        // their keys with the final state type, unless a state map still
        // has the inferred signature and the match would be ambiguous.
        let align_map_key = |ty: Ty| -> Ty {
            if let Ty::Map(k, v) = &ty {
                let key = match k.as_ref() {
                    Ty::Option(inner) => inner.clone(),
                    Ty::Nat => Box::new(Ty::Int),
                    _ => return ty,
                };
                let candidate = Ty::Map(key, v.clone());
                if !env.vars.values().any(|vt| *vt == ty)
                    && env.vars.iter().any(|(name, vt)| {
                        *vt == candidate
                            && (matches!(k.as_ref(), Ty::Option(_))
                                || (!env.typeok_covered_vars.contains(name)
                                    && !env.total_maps.contains(name)))
                    })
                {
                    return candidate;
                }
            }
            ty
        };
        let widen_constructor = matches!(&ret, Ty::TaggedEnum(n) if inferred_tags.contains(n))
            && matches!(def.body.kind, ExprKind::RecordLit(_));
        let mut signature_diags = Vec::new();
        let mut params: Vec<_> = params
            .into_iter()
            .enumerate()
            .map(|(i, (n, t))| {
                let mut ft = finalize_ty(
                    align_map_key(solver.resolve(&t)),
                    &format!("param {n} of {}", def.name),
                    &mut signature_diags,
                );
                if widen_constructor {
                    widen_inferred_numbers(&mut ft, &env.aliases);
                }
                // Unification prefers Nat for state-domain inference. A helper
                // must also accept every signed value supplied by its callers.
                if ft == Ty::Nat
                    && solver.signed_args.get(&def.name).is_some_and(|seen| seen.contains(&i))
                {
                    ft = Ty::Int;
                }
                (n, ft)
            })
            .collect();
        // An override definition containing `{}` or `<<>>` can leave a type
        // variable inside its return type (`NoBlockers == [w \in Works |-> {}]`,
        // `c_SETS == {<<<<>>, 1>>}`). Its configured constant can supply that
        // evidence when distinct uses agree. Never replace a concrete inferred type.
        let mut ret = solver.resolve(&ret);
        // State fields may have widened after their types were propagated
        // into a view (e.g. a partial map with Nat keys now admits Int).
        // A tuple of direct projections has exactly the final field types.
        if def.params.is_empty()
            && let ExprKind::TupleLit(parts) = &def.body.kind
            && let Ty::Tuple(types) = &mut ret
            && parts.len() == types.len()
        {
            for (part, ty) in parts.iter().zip(types) {
                if let ExprKind::Ident(name) = &part.kind
                    && let Some(field) = env.vars.get(name)
                {
                    *ty = field.clone();
                }
            }
        }
        if def.params.is_empty() && ty_has_var(&ret) {
            let mut hints = cfg.constants.iter().filter_map(|assignment| {
                if matches!(&assignment.kind, AssignKind::Override(target) if target == &def.name) {
                    env.consts.get(&assignment.name).map(|c| &c.ty)
                } else {
                    None
                }
            });
            if let Some(hint) = hints.next()
                && hints.all(|other| other == hint)
                && let Some(filled) = fill_override_vars(&ret, hint)
            {
                ret = filled;
            }
        }
        let ret = if class.is_step_prop {
            Ty::Bool
        } else if class.is_temporal {
            Ty::Temporal
        } else if class.is_action {
            Ty::Bool
        } else {
            finalize_ty(
                align_map_key(ret),
                &format!("return of {}", def.name),
                &mut signature_diags,
            )
        };
        // A direct record constructor stores its arguments unchanged.
        // On the raw-string retry, retain both payloads when calls pass
        // integer positions and string labels in either order. A sentinel
        // must likewise reach the field without being unwrapped.
        if !solver.string_enums
            && let Ty::Struct(record) = &ret
            && solver.literal_structs.contains(record)
            && let ExprKind::RecordLit(fields) = &def.body.kind
        {
            for (field, value) in fields {
                let ExprKind::Ident(n) = &value.kind else { continue };
                let Some((i, (_, param))) =
                    params.iter_mut().enumerate().find(|(_, (name, _))| name == n)
                else {
                    continue;
                };
                let mut optional_sum = false;
                if let Ty::Option(base) = param
                    && matches!(**base, Ty::Struct(_))
                    && let Some(atoms) = solver.atom_args.get(&(def.name.clone(), i))
                    && atoms.len() == 1
                    && let Some(atom) = atoms.first()
                {
                    **base =
                        find_or_create_sum_type(base, &Ty::Atom(atom.clone()), "field", &mut env);
                    optional_sum = true;
                }
                let mixed = solver.signed_args.get(&def.name).is_some_and(|args| args.contains(&i))
                    && solver.string_args.get(&def.name).is_some_and(|args| args.contains(&i));
                if mixed && matches!(param, Ty::Int | Ty::Str) {
                    *param = find_or_create_sum_type(&Ty::Int, &Ty::Str, "field", &mut env);
                }
                if let Some((_, slot)) = env
                    .structs
                    .get_mut(record)
                    .and_then(|sd| sd.fields.iter_mut().find(|(key, _)| key == field))
                    && (optional_sum
                        || (mixed
                            && matches!(param, Ty::Sum(_))
                            && matches!(slot, Ty::Int | Ty::Str))
                        || matches!(param, Ty::Option(base) if **base==*slot))
                {
                    *slot = param.clone();
                }
            }
        }
        // With explicit roots, emission drops unreferenced definitions.
        // Preserve diagnostics for every referenced helper, even in dead
        // branches. Inlined polymorphic calls are checked at their uses.
        // An assumption selector demands only its selected operand.
        let roots_known = configured || closed_assumptions;
        if !signature_diags.is_empty()
            && !is_meta_op
            && !env.polymorphic_ops.contains(&def.name)
            && (!roots_known
                || matches!(def.name.as_str(), "Init" | "Next" | "Spec")
                || referenced.contains(&def.name))
        {
            env.diagnostics.extend(signature_diags);
        }
        env.ops.insert(
            def.name.clone(),
            OpSig {
                params,
                ret,
                is_action: class.is_action,
                is_temporal: class.is_temporal,
                is_step_prop: class.is_step_prop,
                uses_state: class.uses_state,
            },
        );
    }

    // Rechecking polymorphic operators can introduce additional string
    // literals. Assign constructor names only after the last inference pass.
    // String enums are a storage optimization for TLA+ String sets. Declare
    // their variants in original TLA+ string order so Set iteration and
    // CHOOSE order match plain String values.
    for ed in env.enums.values_mut() {
        ed.variants.sort_by(|a, b| a.0.cmp(&b.0));
        ed.variants.dedup_by(|a, b| a.0 == b.0);
        // Normalization is lossy: e.g. both "(" and ")" become Empty.
        // Reserve native spellings first, including a literal like "Empty2".
        let mut used: HashSet<_> = ed.variants.iter().map(|(_, v)| v.clone()).collect();
        if used.len() != ed.variants.len() {
            let mut counts = HashMap::new();
            for (_, ctor) in &mut ed.variants {
                let count = counts.entry(ctor.clone()).or_insert(0usize);
                *count += 1;
                if *count > 1 {
                    while !used.insert(format!("{ctor}{count}")) {
                        *count += 1;
                    }
                    ctor.push_str(&count.to_string());
                }
            }
        }
    }

    // 13. Detect duplicate constructor names across enums & tagged enums so emitter qualifies them.
    let mut ctor_counts: HashMap<String, usize> = HashMap::new();
    for ed in env.enums.values() {
        for (_, v) in &ed.variants {
            *ctor_counts.entry(v.clone()).or_default() += 1;
        }
    }
    for te in env.tagged_enums.values() {
        for v in &te.variants {
            *ctor_counts.entry(v.ctor_name.clone()).or_default() += 1;
        }
    }
    for sd in env.sums.values() {
        for (c, _) in &sd.variants {
            *ctor_counts.entry(c.clone()).or_default() += 1;
        }
    }
    let type_names: HashSet<String> = env
        .atom_types
        .values()
        .map(|a| a.spock_name.clone())
        .chain(env.enums.keys().cloned())
        .chain(env.tagged_enums.keys().cloned())
        .chain(env.sums.keys().cloned())
        .chain(env.structs.keys().cloned())
        .chain(env.aliases.keys().cloned())
        .collect();
    for (c, cnt) in ctor_counts {
        if cnt > 1
            || type_names.contains(&c)
            || c == "None"
            || c == "Some"
            || c == "Ok"
            || c == "Err"
            // The model struct is always named `State`, and it is not in
            // `env.structs`. A variant `State` would otherwise be constructed
            // as that struct (`State { refs: .. }`).
            || c == "State"
        {
            env.duplicate_ctors.insert(c);
        }
    }

    env
}

/// A bound discovered in a generator, an initial value or a guard only
/// describes that expression. Emitting it on a field would check it on
/// every state, including inside sets, tuples and sequences. Keep map
/// domains intact for total-map enumeration and widen only their values.
fn widen_inferred_numbers(ty: &mut Ty, aliases: &BTreeMap<String, Ty>) {
    match ty {
        Ty::Range { .. } | Ty::Nat => *ty = Ty::Int,
        Ty::Alias(name) if matches!(aliases.get(name), Some(Ty::Range { .. } | Ty::Nat)) => {
            *ty = Ty::Int;
        }
        Ty::Set(t) | Ty::Seq(t) | Ty::Option(t) | Ty::Map(_, t) => {
            widen_inferred_numbers(t, aliases);
        }
        Ty::Tuple(fields) => {
            for field in fields {
                widen_inferred_numbers(field, aliases);
            }
        }
        _ => {}
    }
}

fn mark_inferred_payload(ty: &Ty, env: &TypeEnv, seen: &mut HashSet<String>) {
    match ty {
        Ty::Struct(name)
            if !env.set_def_types.values().any(|t| t == ty) && seen.insert(name.clone()) =>
        {
            if let Some(record) = env.structs.get(name) {
                for (_, field) in &record.fields {
                    mark_inferred_payload(field, env, seen);
                }
            }
        }
        Ty::Set(t) | Ty::Seq(t) | Ty::Option(t) | Ty::Map(_, t) => {
            mark_inferred_payload(t, env, seen)
        }
        Ty::Tuple(parts) => parts.iter().for_each(|t| mark_inferred_payload(t, env, seen)),
        _ => {}
    }
}

fn ty_has_var(ty: &Ty) -> bool {
    match ty {
        Ty::Var(_) => true,
        Ty::Set(t) | Ty::Seq(t) | Ty::Option(t) => ty_has_var(t),
        Ty::Map(k, v) => ty_has_var(k) || ty_has_var(v),
        Ty::Tuple(ts) => ts.iter().any(ty_has_var),
        _ => false,
    }
}

fn fill_override_vars(ty: &Ty, hint: &Ty) -> Option<Ty> {
    if ty_has_var(hint) || matches!(hint, Ty::Unknown(_)) {
        return None;
    }
    match (ty, hint) {
        (Ty::Var(_), h) => Some(h.clone()),
        (Ty::Set(a), Ty::Set(b)) => Some(Ty::Set(Box::new(fill_override_vars(a, b)?))),
        (Ty::Seq(a), Ty::Seq(b)) => Some(Ty::Seq(Box::new(fill_override_vars(a, b)?))),
        (Ty::Option(a), Ty::Option(b)) => Some(Ty::Option(Box::new(fill_override_vars(a, b)?))),
        (Ty::Map(k1, v1), Ty::Map(k2, v2)) => Some(Ty::Map(
            Box::new(fill_override_vars(k1, k2)?),
            Box::new(fill_override_vars(v1, v2)?),
        )),
        (Ty::Tuple(xs), Ty::Tuple(ys)) if xs.len() == ys.len() => {
            let mut out = Vec::with_capacity(xs.len());
            for (x, y) in xs.iter().zip(ys.iter()) {
                out.push(fill_override_vars(x, y)?);
            }
            Some(Ty::Tuple(out))
        }
        (a, b) if a == b => Some(a.clone()),
        _ => None,
    }
}

// A literal empty payload has no elements to observe. If no consumer
// supplies a type, choose a concrete carrier only after solving all other
// constraints. Distinguish {} from <<>> at every call of the constructor.
fn pin_empty_record_elements(module: &TlaModule, env: &TypeEnv, solver: &mut Solver) {
    fn empty(e: &Expr, seq: bool) -> bool {
        match &e.kind {
            ExprKind::TupleLit(xs) => seq && xs.is_empty(),
            ExprKind::SetLit(xs) => !seq && xs.is_empty(),
            _ => false,
        }
    }
    fn all_empty(e: &Expr, name: &str, index: usize, seq: bool, seen: &mut bool) -> bool {
        if let ExprKind::Apply { callee, args } = &e.kind
            && matches!(&callee.kind,ExprKind::Ident(n) if n==name)
        {
            *seen = true;
            if !args.get(index).is_some_and(|arg| empty(arg, seq)) {
                return false;
            }
        }
        let mut ok = true;
        crate::emit::visit_expr_children(e, &mut |child| {
            ok = ok && all_empty(child, name, index, seq, seen)
        });
        ok
    }
    for def in &module.defs {
        let ExprKind::RecordLit(fields) = &def.body.kind else { continue };
        let Some(record) = env.match_struct(fields) else { continue };
        for (key, value) in fields {
            let Some((_, ty)) = record.fields.iter().find(|(name, _)| name == key) else {
                continue;
            };
            let ty = solver.resolve(ty);
            let (seq, element) = match &ty {
                Ty::Seq(t) => (true, t),
                Ty::Set(t) => (false, t),
                _ => continue,
            };
            if !matches!(**element, Ty::Var(_)) {
                continue;
            }
            if !empty(value, seq) {
                let ExprKind::Ident(n) = &value.kind else { continue };
                let Some(index) = def.params.iter().position(|p| p.name == *n) else { continue };
                let mut seen = false;
                if !module
                    .defs
                    .iter()
                    .map(|d| &d.body)
                    .chain(module.assumes.iter().map(|a| &a.expr))
                    .all(|e| all_empty(e, &def.name, index, seq, &mut seen))
                    || !seen
                {
                    continue;
                }
            }
            solver.unify(element, &Ty::Int);
        }
    }
}

fn finalize_ty(ty: Ty, context: &str, diags: &mut Vec<Diagnostic>) -> Ty {
    match ty {
        Ty::Var(_) => {
            diags.push(Diagnostic {
                message: format!("could not uniquely infer type for {context}; defaulting to Int"),
                span: None,
            });
            Ty::Unknown(context.to_string())
        }
        Ty::Set(t) => Ty::Set(Box::new(finalize_ty(*t, context, diags))),
        Ty::Seq(t) => Ty::Seq(Box::new(finalize_ty(*t, context, diags))),
        Ty::Map(k, v) => Ty::Map(
            Box::new(finalize_ty(*k, context, diags)),
            Box::new(finalize_ty(*v, context, diags)),
        ),
        Ty::Option(t) => Ty::Option(Box::new(finalize_ty(*t, context, diags))),
        Ty::Tuple(ts) => {
            Ty::Tuple(ts.into_iter().map(|t| finalize_ty(t, context, diags)).collect())
        }
        other => other,
    }
}

pub fn is_type_invariant_name(name: &str) -> bool {
    let low = name.to_lowercase();
    low == "typeok"
        || low == "typeinv"
        || low == "typeinvariant"
        || low.starts_with("typeinv")
        || low.starts_with("typeok")
        || low.ends_with("typeok")
        || low.ends_with("typeinv")
        || low.ends_with("typeinvariant")
}

// Keep the actual strings even for overrides whose right-hand side is a
// union of other sets. A generic constant expression cannot represent these.
fn add_string_domain(
    name: &str,
    target: Option<&str>,
    values: Vec<String>,
    env: &mut TypeEnv,
    string_enums: bool,
) {
    if string_enums {
        let ename = to_pascal(name);
        let variants = values
            .into_iter()
            .map(|s| {
                let v = to_variant_name(&s);
                (s, v)
            })
            .collect();
        env.enums.insert(ename.clone(), EnumDef { name: ename.clone(), variants });
        env.closed_domain_enums.insert(ename.clone());
        env.set_def_types.insert(name.into(), Ty::Enum(ename.clone()));
        if let Some(target) = target {
            env.set_def_types.insert(target.into(), Ty::Enum(ename));
        }
    } else {
        let set = CfgVal::Set(values.into_iter().map(CfgVal::Str).collect());
        env.consts.insert(
            name.into(),
            ConstInfo {
                tla_name: name.into(),
                spock_name: to_const_name(name),
                ty: Ty::Set(Box::new(Ty::Str)),
                derived_expr: None,
                model_value: Some(render_cfg_val(&set)),
            },
        );
    }
}

fn classify_constants(
    module: &TlaModule,
    cfg: &TlcConfig,
    defs_by_name: &HashMap<String, &OpDef>,
    env: &mut TypeEnv,
    solver: &mut Solver,
) {
    // CFG assignments may rename model values. A set of named constants
    // denotes the assigned atoms even when the override precedes them.
    let mut standalone_mvs = HashMap::new();
    for a in &cfg.constants {
        if let AssignKind::Value(CfgVal::ModelValue(mv)) = &a.kind
            && a.module.is_none()
        {
            standalone_mvs.insert(a.name.clone(), mv.clone());
        }
    }

    // Process direct cfg assignments first.
    let mut handled: HashSet<String> = HashSet::new();
    for a in &cfg.constants {
        if a.module.is_some() && a.name != "Nat" {
            continue;
        }
        if env.sentinels.contains_key(&a.name) {
            handled.insert(a.name.clone());
            continue;
        }
        match &a.kind {
            AssignKind::Value(CfgVal::Set(items))
                if !items.is_empty() && items.iter().all(|x| matches!(x, CfgVal::Str(_))) =>
            {
                let strs: Vec<String> = items
                    .iter()
                    .filter_map(|x| match x {
                        CfgVal::Str(s) => Some(s.clone()),
                        _ => None,
                    })
                    .collect();
                add_string_domain(&a.name, None, strs, env, solver.string_enums);
                handled.insert(a.name.clone());
            }
            AssignKind::Value(CfgVal::Set(items))
                if !items.is_empty()
                    && items.iter().all(|x| matches!(x, CfgVal::ModelValue(_))) =>
            {
                let atoms: Vec<String> = items
                    .iter()
                    .filter_map(|x| match x {
                        CfgVal::ModelValue(s) => Some(s.clone()),
                        _ => None,
                    })
                    .collect();
                let spock_name = to_pascal(&a.name);
                for atom in &atoms {
                    env.atom_members.insert(atom.clone(), spock_name.clone());
                }
                env.atom_types.insert(
                    a.name.clone(),
                    AtomTypeInfo {
                        tla_name: a.name.clone(),
                        spock_name: spock_name.clone(),
                        model_atoms: atoms,
                    },
                );
                env.set_def_types.insert(a.name.clone(), Ty::Atom(spock_name));
                handled.insert(a.name.clone());
            }
            AssignKind::Value(val) => {
                // Skip bare `a1 = a1` if it will be absorbed as an atom member of an MC set.
                if matches!(val, CfgVal::ModelValue(mv) if mv == &a.name) {
                    continue;
                }
                let ty = ty_of_cfg_val(val, env, solver);
                let spock_name = to_const_name(&a.name);
                env.consts.insert(
                    a.name.clone(),
                    ConstInfo {
                        tla_name: a.name.clone(),
                        spock_name,
                        ty,
                        derived_expr: None,
                        model_value: Some(render_cfg_val(val)),
                    },
                );
                handled.insert(a.name.clone());
            }
            AssignKind::Override(target) => {
                // A stateful override or record set already replaced its
                // operator body before inference. Emitting a second constant
                // would lose the state context or the record field domains.
                if !module.constants.iter().any(|c| c.name == a.name)
                    && defs_by_name.contains_key(&a.name)
                    && let Some(tdef) = defs_by_name.get(target)
                {
                    let mut trefs = HashSet::new();
                    crate::action::free_idents(&tdef.body, &mut trefs);
                    if matches!(tdef.body.kind, ExprKind::RecordSet(_))
                        || trefs.iter().any(|r| module.variables.contains(r))
                    {
                        handled.insert(a.name.clone());
                        continue;
                    }
                }
                // Inspect the target definition in MC wrapper!
                if let Some(def) = defs_by_name.get(target) {
                    if !def.params.is_empty() {
                        // Parameterized operator override (e.g. `Seq <- LimitedSeq`, `Send <- MCSend`):
                        // Do not emit as a `const`; calls to `a.name(args)` redirect to `target(args)`.
                        handled.insert(a.name.clone());
                        continue;
                    }
                    if let Some(atoms) = extract_model_value_set(&def.body, &standalone_mvs) {
                        let spock_name = to_pascal(&a.name);
                        for atom in &atoms {
                            env.atom_members.insert(atom.clone(), spock_name.clone());
                        }
                        env.atom_types.insert(
                            a.name.clone(),
                            AtomTypeInfo {
                                tla_name: a.name.clone(),
                                spock_name: spock_name.clone(),
                                model_atoms: atoms,
                            },
                        );
                        env.set_def_types.insert(a.name.clone(), Ty::Atom(spock_name));
                        handled.insert(a.name.clone());
                        continue;
                    }
                    if let Some(strs) = extract_string_set(&def.body, defs_by_name) {
                        add_string_domain(&a.name, Some(target), strs, env, solver.string_enums);
                        handled.insert(a.name.clone());
                        continue;
                    }
                    // Otherwise treat as a constant whose model value is the evaluated target expr.
                    let ty = infer_const_expr_ty(&def.body, defs_by_name, env, solver);
                    let spock_name = to_const_name(&a.name);
                    env.consts.insert(
                        a.name.clone(),
                        ConstInfo {
                            tla_name: a.name.clone(),
                            spock_name,
                            ty,
                            derived_expr: Some(def.body.clone()),
                            model_value: None,
                        },
                    );
                    handled.insert(a.name.clone());
                }
            }
        }
    }

    // Any remaining CONSTANT declared in the .tla file (not absorbed into an atom set
    // and not shadowed by a zero-arg definition in an extending MC wrapper like `MCChangRoberts`'s `Id`).
    for c in &module.constants {
        if handled.contains(&c.name)
            || env.sentinels.contains_key(&c.name)
            || env.atom_members.contains_key(&c.name)
            || standalone_mvs.contains_key(&c.name)
            || c.arity > 0
            || defs_by_name.get(&c.name).is_some_and(|d| d.params.is_empty())
        {
            continue;
        }
        let spock_name = to_const_name(&c.name);
        env.consts.insert(
            c.name.clone(),
            ConstInfo {
                tla_name: c.name.clone(),
                spock_name,
                ty: solver.fresh(),
                derived_expr: None,
                model_value: None,
            },
        );
    }
}

fn extract_model_value_set(expr: &Expr, mvs: &HashMap<String, String>) -> Option<Vec<String>> {
    if let ExprKind::SetLit(items) = &expr.kind
        && !items.is_empty()
    {
        let mut out = Vec::new();
        for it in items {
            if let ExprKind::Ident(name) = &it.kind
                && let Some(value) = mvs.get(name)
            {
                if !out.contains(value) {
                    out.push(value.clone());
                }
            } else {
                return None;
            }
        }
        return Some(out);
    }
    None
}

fn ty_of_cfg_val(val: &CfgVal, env: &TypeEnv, solver: &mut Solver) -> Ty {
    match val {
        CfgVal::Int(_) => Ty::Int,
        CfgVal::Bool(_) => Ty::Bool,
        CfgVal::Str(_) => Ty::Str,
        CfgVal::ModelValue(mv) => {
            if let Some(at) = env.atom_members.get(mv) {
                Ty::Atom(at.clone())
            } else {
                solver.fresh()
            }
        }
        CfgVal::Set(items) => {
            if let Some(first) = items.first() {
                Ty::Set(Box::new(ty_of_cfg_val(first, env, solver)))
            } else {
                Ty::Set(Box::new(solver.fresh()))
            }
        }
    }
}

pub fn render_cfg_val(val: &CfgVal) -> String {
    render_cfg_value(val, &str::to_owned)
}

fn render_cfg_value(val: &CfgVal, atom: &impl Fn(&str) -> String) -> String {
    match val {
        CfgVal::Int(n) => n.to_string(),
        CfgVal::Bool(b) => b.to_string(),
        CfgVal::Str(s) => format!("{s:?}"),
        CfgVal::ModelValue(s) => atom(s),
        CfgVal::Set(items) => {
            let inner: Vec<_> = items.iter().map(|v| render_cfg_value(v, atom)).collect();
            format!("{{{}}}", inner.join(", "))
        }
    }
}

/// Keep a literal map for distinct atoms with integer or atom-set values.
/// Aliased, computed or repeated keys need the left-biased lowering.
pub(crate) fn literal_atom_map(expr: &Expr, env: &TypeEnv) -> Option<String> {
    // A standalone :> still renders its key as a reference to the
    // configured constant. Only a chain of overrides uses atom literals.
    if !matches!(expr.kind, ExprKind::Infix(InfixOp::FuncOverride, _, _)) {
        return None;
    }
    let mut todo = vec![expr];
    let mut keys = HashSet::new();
    let mut entries = Vec::new();
    while let Some(part) = todo.pop() {
        match &part.kind {
            ExprKind::Infix(InfixOp::FuncOverride, left, right) => {
                todo.push(right);
                todo.push(left);
            }
            ExprKind::Infix(InfixOp::MapTo, k, v)
                if let ExprKind::Ident(key) = &k.kind
                    && env.atom_members.contains_key(key)
                    // A self-named binding still denotes exactly this atom.
                    && env.consts.get(key).is_none_or(|c| {
                        matches!(c.ty, Ty::Atom(_)) && c.model_value.as_deref() == Some(key.as_str())
                    })
                    && !env.cfg_overrides.contains_key(key)
                    && keys.insert(key) =>
            {
                let value = match &v.kind {
                    ExprKind::Int(n) => n.to_string(),
                    ExprKind::SetLit(items) => {
                        // An empty payload needs the declared map value
                        // type. A tuple of separate singleton maps loses it.
                        let mut atoms = Vec::new();
                        for item in items {
                            let ExprKind::Ident(n) = &item.kind else { return None };
                            let c = env.consts.get(n)?;
                            if !matches!(c.ty, Ty::Atom(_))
                                || c.model_value.as_deref() != Some(n.as_str())
                                || !env.atom_members.contains_key(n)
                                || env.cfg_overrides.contains_key(n)
                            {
                                return None;
                            }
                            atoms.push(env.atom_name(n));
                        }
                        format!("{{{}}}", atoms.join(", "))
                    }
                    _ => return None,
                };
                entries.push(format!("{} -> {value}", env.atom_name(key)));
            }
            _ => return None,
        }
    }
    Some(format!("{{{}}}", entries.join(", ")))
}

// <<>> denotes the empty function. In a configured override its spelling
// carries neither an index type nor an element type. Preserve the other
// operand's representation, but never discard an ill-typed scalar.
fn override_identity<'a>(left: &'a Expr, right: &'a Expr) -> Option<&'a Expr> {
    let value = match (&left.kind, &right.kind) {
        (ExprKind::TupleLit(xs), _) if xs.is_empty() => right,
        (_, ExprKind::TupleLit(xs)) if xs.is_empty() => left,
        _ => return None,
    };
    matches!(
        value.kind,
        ExprKind::Infix(InfixOp::MapTo | InfixOp::FuncOverride, _, _)
            | ExprKind::FuncLit { .. }
            | ExprKind::TupleLit(_)
    )
    .then_some(value)
}

fn render_simple_tla_const(expr: &Expr, defs: &HashMap<String, &OpDef>, env: &TypeEnv) -> String {
    match &expr.kind {
        ExprKind::Int(n) => n.to_string(),
        ExprKind::Bool(b) => b.to_string(),
        ExprKind::Str(s) => {
            if let Some((en, ctor)) = env.resolve_enum_lit(s, None) {
                env.format_ctor(&en, &ctor)
            } else {
                format!("{s:?}")
            }
        }
        ExprKind::Ident(s) => {
            if let Some(d) = defs.get(s)
                && d.params.is_empty()
                && s.starts_with("MC")
            {
                return render_simple_tla_const(&d.body, defs, env);
            }
            if let Some(c) = env.consts.get(s) {
                return c.spock_name.clone();
            }
            env.atom_name(s).to_owned()
        }
        ExprKind::SetLit(items) => {
            let inner: Vec<_> =
                items.iter().map(|e| render_simple_tla_const(e, defs, env)).collect();
            format!("{{{}}}", inner.join(", "))
        }
        ExprKind::TupleLit(items) => {
            let inner: Vec<_> =
                items.iter().map(|e| render_simple_tla_const(e, defs, env)).collect();
            if items.len() >= 2 {
                format!("({})", inner.join(", "))
            } else {
                format!("[{}]", inner.join(", "))
            }
        }
        ExprKind::Infix(InfixOp::MapTo, key, value) => format!(
            "{{{} -> {}}}",
            render_simple_tla_const(key, defs, env),
            render_simple_tla_const(value, defs, env),
        ),
        ExprKind::Infix(InfixOp::FuncOverride, left, right) => {
            if let Some(value) = override_identity(left, right) {
                return render_simple_tla_const(value, defs, env);
            }
            if let Some(literal) = literal_atom_map(expr, env) {
                return literal;
            }
            crate::emit::render_function_override(
                &render_simple_tla_const(left, defs, env),
                &render_simple_tla_const(right, defs, env),
                "_override_args",
                "_k",
            )
        }
        ExprKind::Infix(InfixOp::Range, lo, hi) => {
            format!(
                "{}..={}",
                render_simple_tla_const(lo, defs, env),
                render_simple_tla_const(hi, defs, env)
            )
        }
        ExprKind::Infix(InfixOp::Sub, a, b) => {
            format!(
                "{} - {}",
                render_simple_tla_const(a, defs, env),
                render_simple_tla_const(b, defs, env)
            )
        }
        ExprKind::Infix(InfixOp::Add, a, b) => {
            format!(
                "{} + {}",
                render_simple_tla_const(a, defs, env),
                render_simple_tla_const(b, defs, env)
            )
        }
        ExprKind::Infix(InfixOp::Mul, a, b) => {
            format!(
                "{} * {}",
                render_simple_tla_const(a, defs, env),
                render_simple_tla_const(b, defs, env)
            )
        }
        _ => "/* TODO: const expr */ 0".into(),
    }
}

fn infer_const_expr_ty(
    expr: &Expr,
    defs: &HashMap<String, &OpDef>,
    env: &mut TypeEnv,
    solver: &mut Solver,
) -> Ty {
    match &expr.kind {
        ExprKind::Int(_) => Ty::Int,
        ExprKind::Bool(_) => Ty::Bool,
        ExprKind::Str(s) => {
            env.resolve_enum_lit(s, None).map(|(en, _)| Ty::Enum(en)).unwrap_or(Ty::Str)
        }
        ExprKind::RecordLit(fields) => {
            let fkeys: BTreeSet<&str> = fields.iter().map(|(k, _)| k.as_str()).collect();
            if let Some((sn, _)) = env.structs.iter().find(|(_, sd)| {
                let sk: BTreeSet<&str> = sd.fields.iter().map(|(k, _)| k.as_str()).collect();
                sk == fkeys
            }) {
                return Ty::Struct(sn.clone());
            }
            let mut idx = env.structs.len() + 1;
            let mut sname = format!("Rec{idx}");
            while env.structs.contains_key(&sname)
                || env.enums.contains_key(&sname)
                || env.tagged_enums.contains_key(&sname)
            {
                idx += 1;
                sname = format!("Rec{idx}");
            }
            let fts: Vec<(String, Ty)> = fields
                .iter()
                .map(|(k, v)| (k.clone(), infer_const_expr_ty(v, defs, env, solver)))
                .collect();
            env.structs.insert(sname.clone(), StructDef { name: sname.clone(), fields: fts });
            Ty::Struct(sname)
        }
        ExprKind::TupleLit(items) => {
            if items.is_empty() {
                return Ty::Seq(Box::new(Ty::Int));
            }
            if items.len() == 1 {
                return Ty::Seq(Box::new(infer_const_expr_ty(&items[0], defs, env, solver)));
            }
            let ts = items.iter().map(|it| infer_const_expr_ty(it, defs, env, solver)).collect();
            Ty::Tuple(ts)
        }
        ExprKind::Infix(InfixOp::MapTo, k, v) => Ty::Map(
            Box::new(infer_const_expr_ty(k, defs, env, solver)),
            Box::new(infer_const_expr_ty(v, defs, env, solver)),
        ),
        ExprKind::Infix(InfixOp::FuncOverride, l, r) => {
            if let Some(value) = override_identity(l, r) {
                return infer_const_expr_ty(value, defs, env, solver);
            }
            let lt = infer_const_expr_ty(l, defs, env, solver);
            let rt = infer_const_expr_ty(r, defs, env, solver);
            solver.unify(&lt, &rt)
        }
        ExprKind::Prefix(PrefixOp::Powerset, inner) => {
            Ty::Set(Box::new(infer_const_expr_ty(inner, defs, env, solver)))
        }
        ExprKind::FuncSet { domain, codomain } => {
            let dk = match infer_const_expr_ty(domain, defs, env, solver) {
                Ty::Set(e) => *e,
                other => other,
            };
            let dv = match infer_const_expr_ty(codomain, defs, env, solver) {
                Ty::Set(e) => *e,
                other => other,
            };
            Ty::Set(Box::new(Ty::Map(Box::new(dk), Box::new(dv))))
        }
        ExprKind::Ident(s) => {
            if env.atom_types.contains_key(s) {
                return Ty::Set(Box::new(Ty::Atom(s.clone())));
            }
            if let Some(si) = env.sentinels.get(s) {
                return Ty::Option(Box::new(si.base_ty.clone()));
            }
            if let Some(at) = env.atom_members.get(s) {
                Ty::Atom(at.clone())
            } else if let Some(d) = defs.get(s)
                && d.params.is_empty()
            {
                infer_const_expr_ty(&d.body, defs, env, solver)
            } else {
                solver.fresh()
            }
        }
        ExprKind::SetLit(items) => {
            if let Some(first) = items.first() {
                Ty::Set(Box::new(infer_const_expr_ty(first, defs, env, solver)))
            } else {
                Ty::Set(Box::new(solver.fresh()))
            }
        }
        ExprKind::Infix(InfixOp::Range, _, _) => Ty::Set(Box::new(Ty::Int)),
        ExprKind::Infix(InfixOp::Add | InfixOp::Sub | InfixOp::Mul, _, _) => Ty::Int,
        _ => solver.fresh(),
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum ConstIntExpr {
    Int(i64),
    Const(String),
    Add(Box<ConstIntExpr>, Box<ConstIntExpr>),
    Sub(Box<ConstIntExpr>, Box<ConstIntExpr>),
    Mul(Box<ConstIntExpr>, Box<ConstIntExpr>),
}

impl ConstIntExpr {
    fn parse(
        expr: &Expr,
        defs: &HashMap<String, &OpDef>,
        env: &TypeEnv,
        depth: usize,
    ) -> Option<Self> {
        if depth > 32 {
            return None;
        }
        match &expr.kind {
            ExprKind::Int(n) => Some(Self::Int(*n)),
            ExprKind::Ident(s) => {
                if let Some(c) = env.consts.get(s) {
                    // Opaque model values (such as PlusCal process IDs) are not integers.
                    return (!matches!(c.ty, Ty::Atom(_)))
                        .then(|| Self::Const(c.spock_name.clone()));
                }
                if let Some(d) = defs.get(s)
                    && !d.is_recursive
                    && d.params.is_empty()
                {
                    return Self::parse(&d.body, defs, env, depth + 1);
                }
                None
            }
            ExprKind::Infix(InfixOp::Add, a, b) => Some(Self::Add(
                Box::new(Self::parse(a, defs, env, depth + 1)?),
                Box::new(Self::parse(b, defs, env, depth + 1)?),
            )),
            ExprKind::Infix(InfixOp::Sub, a, b) => Some(Self::Sub(
                Box::new(Self::parse(a, defs, env, depth + 1)?),
                Box::new(Self::parse(b, defs, env, depth + 1)?),
            )),
            ExprKind::Infix(InfixOp::Mul, a, b) => Some(Self::Mul(
                Box::new(Self::parse(a, defs, env, depth + 1)?),
                Box::new(Self::parse(b, defs, env, depth + 1)?),
            )),
            _ => None,
        }
    }

    fn eval(&self) -> Option<i64> {
        match self {
            Self::Int(n) => Some(*n),
            Self::Const(_) => None,
            Self::Add(a, b) => a.eval()?.checked_add(b.eval()?),
            Self::Sub(a, b) => a.eval()?.checked_sub(b.eval()?),
            Self::Mul(a, b) => a.eval()?.checked_mul(b.eval()?),
        }
    }

    fn prec(&self) -> u8 {
        match self {
            Self::Int(_) | Self::Const(_) => 3,
            Self::Mul(_, _) => 2,
            Self::Add(_, _) | Self::Sub(_, _) => 1,
        }
    }

    fn render(&self) -> String {
        match self {
            Self::Int(n) => n.to_string(),
            Self::Const(s) => s.clone(),
            Self::Add(a, b) => {
                let rhs = if b.prec() <= 1 { format!("({})", b.render()) } else { b.render() };
                format!("{} + {rhs}", a.render())
            }
            Self::Sub(a, b) => {
                let rhs = if b.prec() <= 1 { format!("({})", b.render()) } else { b.render() };
                format!("{} - {rhs}", a.render())
            }
            Self::Mul(a, b) => {
                let lhs = if a.prec() < 2 { format!("({})", a.render()) } else { a.render() };
                let rhs = if b.prec() <= 2 { format!("({})", b.render()) } else { b.render() };
                format!("{lhs} * {rhs}")
            }
        }
    }

    fn same_value(&self, other: &Self) -> bool {
        match (self.eval(), other.eval()) {
            (Some(a), Some(b)) => a == b,
            (None, None) => self == other,
            _ => false,
        }
    }

    fn plus_one(&self) -> Option<Self> {
        // A symbolic lower bound may be i64::MAX. Leave the set
        // difference intact unless the successor is representable.
        Some(Self::Int(self.eval()?.checked_add(1)?))
    }
}

fn try_render_const_int_expr(
    expr: &Expr,
    defs: &HashMap<String, &OpDef>,
    env: &TypeEnv,
) -> Option<String> {
    ConstIntExpr::parse(expr, defs, env, 0).map(|e| e.render())
}

fn discover_named_types(
    module: &TlaModule,
    defs_by_name: &HashMap<String, &OpDef>,
    env: &mut TypeEnv,
    solver: &mut Solver,
) {
    // First pass: ranges and closed string sets (enums), merging overlapping string sets into a
    // single unified unit Enum (e.g. `Direction = {"Up","Down"}` and
    // `ElevatorDirectionState = {"Up","Down","Stationary"}` -> one enum `ElevatorDirectionState`,
    // with strict-subset defs remaining normal `fn`s returning `Set<ElevatorDirectionState>`!).
    let mut string_set_defs: Vec<(String, Vec<String>)> = Vec::new();
    for def in &module.defs {
        if !def.params.is_empty()
            || def.name.starts_with("MC")
            || env.set_def_types.contains_key(&def.name)
            || env.sentinels.contains_key(&def.name)
        {
            continue;
        }
        if solver.string_enums
            && let Some(strs) = extract_string_set(&def.body, defs_by_name)
        {
            string_set_defs.push((def.name.clone(), strs));
            continue;
        }
        // Range expression: `0 .. N - 1` -> `type Node = 0..N;`, `1..2` -> `type ProcSet = 1..=2;`
        if let Some(range_ty) = try_range_type(&def.body, defs_by_name, env) {
            let mut alias = to_pascal(&def.name);
            // An ordinary TLA+ range such as Seq == 1..N must not shadow
            // Spock's sequence type. Reserve names of later definitions too.
            if matches!(
                alias.as_str(),
                "Bool" | "Int" | "Nat" | "Set" | "Map" | "Seq" | "Option" | "Temporal" | "Fairness"
            ) {
                alias.push_str("Range");
                while env.aliases.contains_key(&alias)
                    || module.defs.iter().any(|d| to_pascal(&d.name) == alias)
                    || env.atom_types.values().any(|a| a.spock_name == alias)
                {
                    alias.push('_');
                }
            }
            env.aliases.insert(alias.clone(), range_ty);
            env.set_def_types.insert(def.name.clone(), Ty::Alias(alias));
            continue;
        }
        // `Ballot == Nat` (if not overridden by cfg — e.g. `Ballot = {0, 1, 2}` in VoteProof) -> `type Ballot = Nat;`
        if matches!(def.body.kind, ExprKind::NatSet)
            && !env.consts.contains_key(&def.name)
            && !env.cfg_overrides.contains_key(&def.name)
        {
            let alias = to_pascal(&def.name);
            env.aliases.insert(alias.clone(), Ty::Nat);
            env.set_def_types.insert(def.name.clone(), Ty::Alias(alias));
            continue;
        }
    }
    // Union-find overlapping string-set definitions.
    let mut ss_groups: Vec<Vec<usize>> = Vec::new();
    for (idx, (_, strs)) in string_set_defs.iter().enumerate() {
        let sset: HashSet<&str> = strs.iter().map(String::as_str).collect();
        let mut overlapping = Vec::new();
        for (gi, g) in ss_groups.iter().enumerate() {
            if g.iter().any(|&j| string_set_defs[j].1.iter().any(|x| sset.contains(x.as_str()))) {
                overlapping.push(gi);
            }
        }
        if overlapping.is_empty() {
            ss_groups.push(vec![idx]);
        } else {
            let first = overlapping[0];
            ss_groups[first].push(idx);
            for &gi in overlapping.iter().skip(1).rev() {
                let other = ss_groups.remove(gi);
                ss_groups[first].extend(other);
            }
        }
    }
    for group in ss_groups {
        // Pick the largest string set in the component to name the unified Enum.
        let rep = *group.iter().max_by_key(|&&i| string_set_defs[i].1.len()).unwrap();
        let mut all_strs: Vec<String> = Vec::new();
        for &i in &group {
            for s in &string_set_defs[i].1 {
                if !all_strs.contains(s) {
                    all_strs.push(s.clone());
                }
            }
        }
        if solver.splits_string_sequence(&all_strs) {
            continue;
        }
        let full_set: BTreeSet<&str> = all_strs.iter().map(String::as_str).collect();
        let existing_enum = env.enums.iter().find_map(|(ename, edef)| {
            let existing: BTreeSet<&str> = edef.variants.iter().map(|(s, _)| s.as_str()).collect();
            (existing == full_set).then(|| ename.clone())
        });
        let ename = if let Some(ex) = existing_enum {
            ex
        } else {
            let en = to_pascal(&string_set_defs[rep].0);
            let variants = all_strs.iter().map(|s| (s.clone(), to_variant_name(s))).collect();
            env.enums.insert(en.clone(), EnumDef { name: en.clone(), variants });
            en
        };
        for &i in &group {
            let dset: BTreeSet<&str> = string_set_defs[i].1.iter().map(String::as_str).collect();
            if dset == full_set {
                env.closed_domain_enums.insert(ename.clone());
                env.set_def_types.insert(string_set_defs[i].0.clone(), Ty::Enum(ename.clone()));
            }
        }
    }

    // Second pass (2a): unions of record sets (`TaggedEnum`), including named `RecordSet` arms
    // (like `Messages == P1aMessage \cup P1bMessage \cup ...`).
    let mut tagged_arm_defs: HashSet<String> = HashSet::new();
    for def in &module.defs {
        if !def.params.is_empty()
            || def.name.starts_with("MC")
            || env.set_def_types.contains_key(&def.name)
        {
            continue;
        }
        let raw_arms = flatten_cup(&def.body);
        if raw_arms.len() < 2 {
            continue;
        }
        let mut arm_names = Vec::new();
        let resolved_arms: Vec<&Expr> = raw_arms
            .iter()
            .map(|e| match &e.kind {
                ExprKind::Ident(n) => {
                    if let Some(d) = defs_by_name.get(n.as_str())
                        && d.params.is_empty()
                        && matches!(d.body.kind, ExprKind::RecordSet(_))
                    {
                        arm_names.push(n.clone());
                        &d.body
                    } else {
                        *e
                    }
                }
                _ => *e,
            })
            .collect();
        // A membership predicate need not describe every value that can
        // inhabit the same storage. An initial record with a sentinel tag,
        // for example, would be lost in a closed enum of the valid tags.
        // Infer storage from the producers. Check each original arm at use.
        if (solver.join_fields || !solver.string_enums)
            && let Some(fields) = uniform_record_union(&raw_arms)
            && predicate_domain_only(
                module,
                &def.name,
                !defs_by_name.contains_key("Seq")
                    && !env.cfg_overrides.contains_key("Seq")
                    && !env.consts.contains_key("Seq")
                    && !module.variables.iter().any(|v| v == "Seq"),
            )
        {
            let name = to_pascal(&def.name);
            let fields = fields.iter().map(|(k, _)| {
                // Reading a field as an index can constrain it to the
                // payload before the constructor sees its absent case.
                let accepts_none = raw_arms.iter().any(|arm| {
                    let ExprKind::RecordSet(fs) = &arm.kind else { return false };
                    fs.iter().any(|(key, domain)| key == k && matches!(
                        &domain.kind, ExprKind::SetLit(items)
                        if items.iter().any(|item| matches!(&item.kind, ExprKind::Ident(n) if env.sentinels.contains_key(n)))
                    ))
                });
                let ty = solver.fresh();
                (k.clone(), if accepts_none {Ty::Option(Box::new(ty))} else {ty})
            }).collect();
            solver.literal_structs.insert(name.clone());
            env.structs.insert(name.clone(), StructDef { name: name.clone(), fields });
            env.set_def_types.insert(def.name.clone(), Ty::Struct(name));
            continue;
        }
        if resolved_arms.iter().all(|e| matches!(e.kind, ExprKind::RecordSet(_)))
            && let Some(te) =
                try_build_tagged_enum(&def.name, &resolved_arms, defs_by_name, env, solver)
        {
            let name = te.name.clone();
            env.tagged_enums.insert(name.clone(), te);
            env.set_def_types.insert(def.name.clone(), Ty::TaggedEnum(name));
            tagged_arm_defs.extend(arm_names);
        }
    }

    // Second pass (2b): standalone single RecordSet -> Struct (skipping defs that became TaggedEnum arms).
    for def in &module.defs {
        if !def.params.is_empty()
            || def.name.starts_with("MC")
            || env.set_def_types.contains_key(&def.name)
            || tagged_arm_defs.contains(&def.name)
        {
            continue;
        }
        if let ExprKind::RecordSet(fields) = &def.body.kind {
            let sname = to_pascal(&def.name);
            let mut sfields = Vec::new();
            for (fname, fset) in fields {
                let fty = type_from_set_expr(fset, fname, defs_by_name, env, solver);
                sfields.push((fname.clone(), fty));
            }
            env.structs.insert(sname.clone(), StructDef { name: sname.clone(), fields: sfields });
            env.set_def_types.insert(def.name.clone(), Ty::Struct(sname));
        }
    }
}

pub(crate) fn try_range_type(
    expr: &Expr,
    defs: &HashMap<String, &OpDef>,
    env: &TypeEnv,
) -> Option<Ty> {
    // Follow references only inside a range difference. A bare alias
    // must not acquire a new type or an independent numeric domain.
    if !matches!(expr.kind, ExprKind::Infix(InfixOp::Range | InfixOp::SetMinus, _, _)) {
        return None;
    }
    let (lo, hi, inclusive) = try_range_expr_rec(expr, defs, env, 0)?;
    Some(Ty::Range { lo: lo.render(), hi: hi.render(), inclusive })
}

fn try_range_expr_rec(
    expr: &Expr,
    defs: &HashMap<String, &OpDef>,
    env: &TypeEnv,
    depth: usize,
) -> Option<(ConstIntExpr, ConstIntExpr, bool)> {
    if depth > 16 {
        return None;
    }
    match &expr.kind {
        ExprKind::NatSet => {
            if let Some(ov) = env.cfg_overrides.get("Nat")
                && let Some(d) = defs.get(ov.as_str())
                && d.params.is_empty()
            {
                return try_range_expr_rec(&d.body, defs, env, depth + 1);
            }
            None
        }
        ExprKind::Ident(name) => {
            if let Some(ov) = env.cfg_overrides.get(name)
                && let Some(d) = defs.get(ov.as_str())
                && d.params.is_empty()
            {
                return try_range_expr_rec(&d.body, defs, env, depth + 1);
            }
            if let Some(d) = defs.get(name.as_str())
                && !d.is_recursive
                && d.params.is_empty()
            {
                return try_range_expr_rec(&d.body, defs, env, depth + 1);
            }
            None
        }
        ExprKind::Infix(InfixOp::Range, lo, hi) => {
            let lo_e = ConstIntExpr::parse(lo, defs, env, 0)?;
            // Idiomatic Spock optimization: `0 .. N - 1` -> `0..N` (half-open)!
            if let ExprKind::Infix(InfixOp::Sub, base, one) = &hi.kind
                && matches!(one.kind, ExprKind::Int(1))
            {
                let hi_e = ConstIntExpr::parse(base, defs, env, 0)?;
                return Some((lo_e, hi_e, false));
            }
            let hi_e = ConstIntExpr::parse(hi, defs, env, 0)?;
            Some((lo_e, hi_e, true))
        }
        ExprKind::Infix(InfixOp::SetMinus, base, removed) => {
            let (lo_e, hi_e, inclusive) = try_range_expr_rec(base, defs, env, depth + 1)?;
            let ExprKind::SetLit(items) = &removed.kind else {
                return None;
            };
            let [item] = items.as_slice() else {
                return None;
            };
            let item_e = ConstIntExpr::parse(item, defs, env, 0)?;
            if !item_e.same_value(&lo_e) {
                return None;
            }
            Some((lo_e.plus_one()?, hi_e, inclusive))
        }
        _ => None,
    }
}

pub(crate) fn extract_string_set(
    expr: &Expr,
    defs: &HashMap<String, &OpDef>,
) -> Option<Vec<String>> {
    fn rec(
        expr: &Expr,
        defs: &HashMap<String, &OpDef>,
        seen: &mut HashSet<String>,
        out: &mut Vec<String>,
    ) -> bool {
        for arm in flatten_cup(expr) {
            match &arm.kind {
                ExprKind::SetLit(items) if !items.is_empty() => {
                    for it in items {
                        if let ExprKind::Str(s) = &it.kind {
                            if !out.contains(s) {
                                out.push(s.clone());
                            }
                        } else if let ExprKind::Ident(n) = &it.kind
                            && let Some(d) = defs.get(n.as_str())
                            && d.params.is_empty()
                            && let ExprKind::Str(s) = &d.body.kind
                        {
                            if !out.contains(s) {
                                out.push(s.clone());
                            }
                        } else {
                            return false;
                        }
                    }
                }
                ExprKind::If { cond, then_br, else_br } => {
                    let ExprKind::Bool(test) = cond.kind else { return false };
                    if !rec(if test { then_br } else { else_br }, defs, seen, out) {
                        return false;
                    }
                }
                ExprKind::Ident(n) => {
                    if !seen.insert(n.clone()) {
                        return false;
                    }
                    let Some(d) = defs.get(n.as_str()) else {
                        return false;
                    };
                    if !d.params.is_empty() || !rec(&d.body, defs, seen, out) {
                        return false;
                    }
                }
                _ => return false,
            }
        }
        !out.is_empty()
    }
    let mut seen = HashSet::new();
    let mut out = Vec::new();
    if rec(expr, defs, &mut seen, &mut out) { Some(out) } else { None }
}

pub(crate) fn mixed_payload(expr: &Expr) -> Option<[String; 3]> {
    let arms = flatten_cup(expr);
    let [values, absent, records] = arms.as_slice() else { return None };
    let (ExprKind::Ident(values), ExprKind::SetLit(items), ExprKind::Ident(records)) =
        (&values.kind, &absent.kind, &records.kind)
    else {
        return None;
    };
    let [Expr { kind: ExprKind::Ident(name), .. }] = items.as_slice() else { return None };
    Some([values.clone(), name.clone(), records.clone()])
}

pub(crate) fn flatten_cup(expr: &Expr) -> Vec<&Expr> {
    match &expr.kind {
        ExprKind::Infix(InfixOp::Cup, a, b) => {
            let mut v = flatten_cup(a);
            v.extend(flatten_cup(b));
            v
        }
        _ => vec![expr],
    }
}

pub(crate) fn uniform_record_union<'a>(arms: &[&'a Expr]) -> Option<&'a [(String, Expr)]> {
    let [first, _, ..] = arms else { return None };
    let ExprKind::RecordSet(fields) = &first.kind else { return None };
    let keys: BTreeSet<_> = fields.iter().map(|(k, _)| k).collect();
    if keys.is_empty() || keys.len() != fields.len() {
        return None;
    }
    arms[1..]
        .iter()
        .all(|a| {
            let ExprKind::RecordSet(fs) = &a.kind else { return false };
            fs.len() == fields.len() && fs.iter().map(|(k, _)| k).collect::<BTreeSet<_>>() == keys
        })
        .then_some(fields)
}

// Keep the ordinary diagnostics when the set also flows through a
// different operation or is never used by a quantifier.
fn only_quantifier_domain(module: &TlaModule, name: &str) -> bool {
    fn valid(e: &Expr, name: &str, found: &mut bool) -> bool {
        if let ExprKind::Ident(n) = &e.kind {
            return n != name;
        }
        if let ExprKind::Quant { bounds, body, .. } = &e.kind
            && let [b] = bounds.as_slice()
            && matches!(&b.domain.kind, ExprKind::Ident(n) if n == name)
        {
            *found = true;
            return valid(body, name, found);
        }
        let mut ok = true;
        crate::parse::map_expr_children_mut(e, &mut |child| {
            ok = ok && valid(child, name, found);
            Expr::new(ExprKind::Bool(false), child.span)
        });
        ok
    }
    let mut found = false;
    module.defs.iter().all(|d| valid(&d.body, name, &mut found))
        && module.assumes.iter().all(|a| valid(&a.expr, name, &mut found))
        && found
}

// Never substitute a storage type for a domain used as a value or
// enumeration. Only structural checks can unfold the exact predicate.
fn predicate_domain_only(module: &TlaModule, name: &str, builtin_seq: bool) -> bool {
    fn valid(e: &Expr, name: &str, domain: bool, builtin_seq: bool) -> bool {
        match &e.kind {
            ExprKind::Ident(n) => return n != name || domain,
            ExprKind::Infix(op @ (InfixOp::In | InfixOp::NotIn | InfixOp::SubsetEq), lhs, rhs) => {
                // A bare variable on the left may be an initial-state choice.
                let binding = matches!(op, InfixOp::In)
                    && matches!(lhs.kind, ExprKind::Ident(_))
                    && matches!(rhs.kind, ExprKind::Ident(_));
                return valid(lhs, name, false, builtin_seq)
                    && valid(
                        rhs,
                        name,
                        !binding && !crate::action::expr_has_prime(lhs),
                        builtin_seq,
                    );
            }
            ExprKind::RecordSet(fs) if domain => {
                return fs.iter().all(|(_, value)| valid(value, name, true, builtin_seq));
            }
            ExprKind::FuncSet { domain: keys, codomain } if domain => {
                return valid(keys, name, false, builtin_seq)
                    && valid(codomain, name, true, builtin_seq);
            }
            ExprKind::Apply { callee, args }
                if domain
                    && builtin_seq
                    && matches!(&callee.kind, ExprKind::Ident(f) if f == "Seq" && f != name)
                    && args.len() == 1 =>
            {
                return valid(&args[0], name, true, builtin_seq);
            }
            _ => {}
        }
        let mut ok = true;
        crate::parse::map_expr_children_mut(e, &mut |child| {
            ok = ok && valid(child, name, false, builtin_seq);
            Expr::new(ExprKind::Bool(false), child.span)
        });
        ok
    }
    module.defs.iter().all(|d| {
        valid(&d.body, name, false, builtin_seq && !d.params.iter().any(|p| p.name == "Seq"))
    }) && module.assumes.iter().all(|a| valid(&a.expr, name, false, builtin_seq))
}

fn try_build_tagged_enum(
    def_name: &str,
    arms: &[&Expr],
    defs: &HashMap<String, &OpDef>,
    env: &mut TypeEnv,
    solver: &mut Solver,
) -> Option<TaggedEnumDef> {
    // Find a common field present in all arms whose domain in every arm is a string-literal set,
    // with pairwise disjoint tags across arms.
    let first_fields = match &arms[0].kind {
        ExprKind::RecordSet(fs) => fs,
        _ => return None,
    };

    let candidate_tag = first_fields.iter().find_map(|(fname, _)| {
        let mut seen: HashSet<(String, Vec<String>)> = HashSet::new();
        for arm in arms {
            let ExprKind::RecordSet(fs) = &arm.kind else {
                return None;
            };
            let (_, fset) = fs.iter().find(|(k, _)| k == fname)?;
            let tags = extract_string_set(fset, defs)?;
            let mut payload_keys: Vec<String> =
                fs.iter().filter(|(k, _)| k != fname).map(|(k, _)| k.clone()).collect();
            payload_keys.sort();
            for t in tags {
                if !seen.insert((t, payload_keys.clone())) {
                    return None;
                }
            }
        }
        Some(fname.clone())
    })?;

    // Count how many arms share each tag string so colliding tags get disambiguated by field name.
    let mut tag_arm_counts: HashMap<String, usize> = HashMap::new();
    for arm in arms {
        if let ExprKind::RecordSet(fs) = &arm.kind
            && let Some((_, tag_set)) = fs.iter().find(|(k, _)| k == &candidate_tag)
            && let Some(tags) = extract_string_set(tag_set, defs)
        {
            for t in tags {
                *tag_arm_counts.entry(t).or_default() += 1;
            }
        }
    }

    let ename = to_pascal(def_name);
    let mut variants = Vec::new();
    for arm in arms {
        let ExprKind::RecordSet(fs) = &arm.kind else {
            continue;
        };
        let (_, tag_set) = fs.iter().find(|(k, _)| k == &candidate_tag)?;
        let tags = extract_string_set(tag_set, defs)?;
        let mut payload = Vec::new();
        for (fname, fset) in fs {
            if fname == &candidate_tag {
                continue;
            }
            let mut fty = type_from_set_expr(fset, fname, defs, env, solver);
            if solver.unchecked_record_hint {
                widen_inferred_numbers(&mut fty, &env.aliases);
            }
            payload.push((fname.clone(), fty));
        }
        for tag in tags {
            let mut ctor_name = to_variant_name(&tag);
            if tag_arm_counts.get(&tag).copied().unwrap_or(0) > 1
                && let Some((first_f, _)) = payload.first()
            {
                ctor_name = format!("{ctor_name}{}", to_pascal(first_f));
            }
            variants.push(TaggedVariant { tla_tag: tag, ctor_name, fields: payload.clone() });
        }
    }

    Some(TaggedEnumDef { name: ename, tag_field: candidate_tag, variants })
}

/// Joining two products with string and numeric alternatives in the same
/// position needs a sum *in that position*. Wrapping the entire tuple would
/// lose ordinary indexing of the common fields. Both membership inference
/// and the expression producing the set need the same representation.
fn heterogeneous_product(
    left: &Ty,
    right: &Ty,
    env: &mut TypeEnv,
    solver: &mut Solver,
) -> Option<Ty> {
    let (Ty::Tuple(xs), Ty::Tuple(ys)) = (left, right) else { return None };
    fn mixed(a: &Ty, b: &Ty, env: &TypeEnv) -> bool {
        let number = |t: &Ty| match t {
            Ty::Alias(name) => {
                matches!(env.aliases.get(name), Some(Ty::Range { .. } | Ty::Int | Ty::Nat))
            }
            _ => t.is_int_like(),
        };
        (number(a) && *b == Ty::Str) || (*a == Ty::Str && number(b))
    }
    if xs.len() != ys.len() || !xs.iter().zip(ys).any(|(x, y)| mixed(x, y, env)) {
        return None;
    }
    let sum = find_or_create_sum_type(&Ty::Int, &Ty::Str, "product", env);
    let fields = xs
        .iter()
        .zip(ys)
        .map(|(x, y)| if mixed(x, y, env) { sum.clone() } else { solver.unify(x, y) });
    let mut merged = Ty::Tuple(fields.collect());
    widen_inferred_numbers(&mut merged, &env.aliases);
    Some(merged)
}

// A named record set may still be used to enumerate values elsewhere.
// Reuse its wider counterpart without changing the set itself.
fn wider_record_shape(fields: &[(String, Ty)], env: &TypeEnv) -> Option<Ty> {
    let mut wide = fields.to_vec();
    for (_, ty) in &mut wide {
        widen_inferred_numbers(ty, &env.aliases);
    }
    if wide == fields {
        return None;
    }
    env.structs.values().find(|s| s.fields == wide).map(|s| Ty::Struct(s.name.clone()))
}

// A tag copied from another record need not select the shape being
// constructed. Preserve the tag as an ordinary string and dispatch on
// field names so that a missing field remains missing.
fn copies_record_tag(te: &TaggedEnumDef, defs: &HashMap<String, &OpDef>) -> bool {
    fn copies(expr: &Expr, te: &TaggedEnumDef) -> bool {
        if let ExprKind::RecordLit(fields) = &expr.kind
            && fields.iter().any(|(name, value)| {
                name == &te.tag_field
                    && matches!(&value.kind, ExprKind::FieldAccess(_, field) if field == name)
            })
            && te.variants.iter().any(|v| {
                v.fields.len() + 1 == fields.len()
                    && v.fields.iter().all(|(key, _)| fields.iter().any(|(name, _)| key == name))
            })
        {
            return true;
        }
        let mut found = false;
        crate::emit::visit_expr_children(expr, &mut |child| found = found || copies(child, te));
        found
    }
    // A field set must uniquely identify the arm even without the tag.
    let shapes: BTreeSet<_> = te
        .variants
        .iter()
        .map(|v| v.fields.iter().map(|(key, _)| key).collect::<BTreeSet<_>>())
        .collect();
    shapes.len() == te.variants.len() && defs.values().any(|d| copies(&d.body, te))
}

/// Interpret a TLA+ set expression (as used on the RHS of `\in` or `\subseteq` in `TypeOK`) as
/// the Spock type of its elements!
fn type_from_set_expr(
    expr: &Expr,
    hint_name: &str,
    defs: &HashMap<String, &OpDef>,
    env: &mut TypeEnv,
    solver: &mut Solver,
) -> Ty {
    type_from_hint(expr, hint_name, defs, env, solver, None)
}

fn type_from_hint(
    expr: &Expr,
    hint_name: &str,
    defs: &HashMap<String, &OpDef>,
    env: &mut TypeEnv,
    solver: &mut Solver,
    field_hints: Option<(usize, &BTreeSet<usize>)>,
) -> Ty {
    match &expr.kind {
        ExprKind::BoolSet => Ty::Bool,
        ExprKind::Infix(InfixOp::SetMinus, domain, _)
            if matches!(domain.kind, ExprKind::NatSet) =>
        {
            env.nat_override.clone().unwrap_or(Ty::Int)
        }
        ExprKind::NatSet => env.nat_override.clone().unwrap_or(Ty::Nat),
        ExprKind::IntSet => Ty::Int,
        ExprKind::StrSet => Ty::Str,
        ExprKind::Ident(name) => {
            if name == "DyadicRationals" {
                return Ty::Tuple(vec![Ty::Int, Ty::Int]);
            }
            if let Some(t) = env.set_def_types.get(name) {
                if solver.unchecked_record_hint
                    && let Ty::Struct(n) = t
                    && let Some(def) = env.structs.get(n)
                {
                    if let Some(wide) = wider_record_shape(&def.fields, env) {
                        return wide;
                    }
                    solver.hinted_records.insert(name.clone());
                }
                return t.clone();
            }
            if let Some(c) = env.consts.get(name)
                && let Ty::Set(inner) = solver.resolve(&c.ty)
            {
                return *inner;
            }
            // Follow zero-arg operator definition if any.
            if let Some(d) = defs.get(name)
                && d.params.is_empty()
            {
                return type_from_set_expr(&d.body, name, defs, env, solver);
            }
            solver.fresh()
        }
        ExprKind::Infix(InfixOp::Range, _, _) => try_range_type(expr, defs, env).unwrap_or(Ty::Int),
        // `Value \cup {None}` -> `Option<Value>`!
        // `Ballot \cup {-1}` -> `-1..=MAX_BALLOT`!
        ExprKind::Infix(InfixOp::Cup, lhs, rhs) => {
            // Pure string-set union (`{"SYN", "SYN,ACK", ...} \cup {"ACKofFIN"}` in MCtcp):
            // synthesize ONE unified enum rather than splitting into Enum + Str!
            if let Some(strs) = extract_string_set(expr, defs)
                && strs.len() >= 2
            {
                if !solver.string_enums || solver.splits_string_sequence(&strs) {
                    return Ty::Str;
                }
                let key_set: BTreeSet<&str> = strs.iter().map(String::as_str).collect();
                for (ename, edef) in &env.enums {
                    let existing: BTreeSet<&str> =
                        edef.variants.iter().map(|(s, _)| s.as_str()).collect();
                    if existing == key_set || key_set.is_subset(&existing) {
                        return Ty::Enum(ename.clone());
                    }
                }
                let overlap_enum = env.enums.iter().find_map(|(ename, edef)| {
                    (!env.closed_domain_enums.contains(ename)
                        && !edef.variants.is_empty()
                        && edef.variants.iter().any(|(s, _)| strs.contains(s)))
                    .then(|| ename.clone())
                });
                if let Some(ename) = overlap_enum {
                    if let Some(edef) = env.enums.get_mut(&ename) {
                        for s in strs {
                            if !edef.variants.iter().any(|(existing, _)| existing == &s) {
                                let v = to_variant_name(&s);
                                edef.variants.push((s, v));
                            }
                        }
                    }
                    return Ty::Enum(ename);
                }
                let ename = to_pascal(hint_name);
                let variants = strs.into_iter().map(|s| (s.clone(), to_variant_name(&s))).collect();
                env.enums.insert(ename.clone(), EnumDef { name: ename.clone(), variants });
                return Ty::Enum(ename);
            }
            if let Some(opt) = try_option_cup(lhs, rhs, hint_name, defs, env, solver) {
                return opt;
            }
            if let Some(opt) = try_option_cup(rhs, lhs, hint_name, defs, env, solver) {
                return opt;
            }
            if let Some(r) = try_range_extend_cup(lhs, rhs, defs, env) {
                return r;
            }
            if let Some(r) = try_range_extend_cup(rhs, lhs, defs, env) {
                return r;
            }
            // Inline tagged record-set union
            let arms = flatten_cup(expr);
            if arms.len() >= 2 && arms.iter().all(|e| matches!(e.kind, ExprKind::RecordSet(_))) {
                let name = to_pascal(hint_name);
                if let Some(te) = try_build_tagged_enum(&name, &arms, defs, env, solver) {
                    if !solver.string_enums && copies_record_tag(&te, defs) {
                        let parts = arms
                            .iter()
                            .map(|arm| type_from_set_expr(arm, hint_name, defs, env, solver))
                            .collect::<Vec<_>>();
                        if parts.iter().all(|ty| matches!(ty, Ty::Struct(name) if
                            env.structs.get(name).is_some_and(|sd|
                                sd.fields.iter().any(|(field, ty)| field == &te.tag_field && *ty == Ty::Str)
                            )
                        ))
                        {
                            return find_or_create_sum_from_parts(parts, hint_name, env);
                        }
                    }
                    let tname = te.name.clone();
                    env.tagged_enums.insert(tname.clone(), te);
                    return Ty::TaggedEnum(tname);
                }
            }
            let lt_raw = type_from_set_expr(lhs, hint_name, defs, env, solver);
            let rt_raw = type_from_set_expr(rhs, hint_name, defs, env, solver);
            let lt = solver.resolve(&lt_raw);
            let rt = solver.resolve(&rt_raw);
            // Inflight \cup {Idle} can use a record with a numeric sentinel
            // outside the range of Inflight. Widen storage only where the
            // singleton demonstrates the range is too small. Both original
            // domains are still checked at every membership site.
            for (record, singleton) in [(&lt, rhs), (&rt, lhs)] {
                let ExprKind::SetLit(items) = &singleton.kind else { continue };
                let [item] = items.as_slice() else { continue };
                let item = match &item.kind {
                    ExprKind::Ident(n)
                        if !env.cfg_overrides.contains_key(n)
                            && let Some(def) = defs.get(n)
                            && def.params.is_empty() =>
                    {
                        &def.body
                    }
                    _ => item,
                };
                let ExprKind::RecordLit(values) = &item.kind else { continue };
                // A singleton tag-only record can extend storage for a
                // named union of record sets. Its original domain is still
                // enumerated from the arms, excluding the extra constructor.
                if let Ty::TaggedEnum(name) = record
                    && let Some(tagged) = env.tagged_enums.get_mut(name)
                    && let [(field, Expr { kind: ExprKind::Str(tag), .. })] = values.as_slice()
                    && field == &tagged.tag_field
                {
                    let ctor = format!("{}{}", to_pascal(field), to_variant_name(tag));
                    if !tagged.variants.iter().any(|v| &v.tla_tag == tag || v.ctor_name == ctor) {
                        tagged.variants.push(TaggedVariant {
                            tla_tag: tag.clone(),
                            ctor_name: ctor,
                            fields: Vec::new(),
                        });
                    }
                }
                let Ty::Struct(sn) = record else { continue };
                let Some(sd) = env.structs.get(sn) else { continue };
                if sd.fields.len() != values.len()
                    || !sd.fields.iter().all(|(k, _)| values.iter().any(|(f, _)| k == f))
                {
                    continue;
                }
                for (k, t) in &sd.fields {
                    let domain = match t {
                        Ty::Alias(name) => env.aliases.get(name),
                        _ => Some(t),
                    };
                    if let Some(Ty::Range { lo, hi, inclusive }) = domain
                        && let Some((_, Expr { kind: ExprKind::Int(n), .. })) =
                            values.iter().find(|(f, _)| f == k)
                        && (lo.parse::<i64>().is_ok_and(|a| *n < a)
                            || hi.parse::<i64>().is_ok_and(|b| *n > b || (!*inclusive && *n == b)))
                    {
                        // Widen after the last record-domain match. Mutating
                        // the definition now would create a fresh struct on
                        // every use of the same narrow generator.
                        solver.updated_fields.entry(sn.clone()).or_default().insert(k.clone());
                    }
                }
            }
            // Peel `Ty::Alias` (e.g. `Seats = 0..COUNT`) before widening unions so
            // `Seats \cup {X}` never collapses to the narrow `Seats` range!
            let peel_alias = |t: &Ty| -> Ty {
                if let Ty::Alias(a) = t {
                    env.aliases.get(a).cloned().unwrap_or_else(|| t.clone())
                } else {
                    t.clone()
                }
            };
            let lp = peel_alias(&lt);
            let rp = peel_alias(&rt);
            match (&lp, &rp) {
                (Ty::Int | Ty::Nat, Ty::Range { .. } | Ty::Int | Ty::Nat)
                | (Ty::Range { .. }, Ty::Int | Ty::Nat) => return Ty::Int,
                // Never collapse a range union with an unresolved arm (e.g. `Seats \cup {expr}`)
                // back down to the narrow range!
                (Ty::Range { .. } | Ty::Nat, Ty::Var(_))
                | (Ty::Var(_), Ty::Range { .. } | Ty::Nat) => return Ty::Int,
                (Ty::Range { .. }, Ty::Range { .. }) if lp != rp => return Ty::Int,
                (Ty::Sum(sn), other) if env.find_sum_variant(sn, other).is_some() => return lt,
                (other, Ty::Sum(sn)) if env.find_sum_variant(sn, other).is_some() => return rt,
                _ => {}
            }
            if let Some(product) = heterogeneous_product(&lp, &rp, env, solver) {
                return product;
            }
            let is_heterogeneous_pair = |a: &Ty, b: &Ty| -> bool {
                if a == b
                    || matches!(a, Ty::Var(_) | Ty::Unknown(_))
                    || matches!(b, Ty::Var(_) | Ty::Unknown(_))
                {
                    return false;
                }
                if a.is_int_like() && b.is_int_like() {
                    return false;
                }
                matches!(
                    (a, b),
                    (
                        Ty::TaggedEnum(_) | Ty::Struct(_) | Ty::Sum(_),
                        Ty::Atom(_)
                            | Ty::Alias(_)
                            | Ty::Range { .. }
                            | Ty::Int
                            | Ty::Nat
                            | Ty::Enum(_)
                            | Ty::TaggedEnum(_)
                            | Ty::Struct(_)
                    ) | (
                        Ty::Atom(_)
                            | Ty::Alias(_)
                            | Ty::Range { .. }
                            | Ty::Int
                            | Ty::Nat
                            | Ty::Enum(_),
                        Ty::TaggedEnum(_) | Ty::Struct(_) | Ty::Sum(_)
                    ) | (Ty::Alias(_) | Ty::Range { .. } | Ty::Int | Ty::Nat, Ty::Atom(_))
                        | (Ty::Atom(_), Ty::Alias(_) | Ty::Range { .. } | Ty::Int | Ty::Nat)
                        | (Ty::Atom(_), Ty::Enum(_) | Ty::Str)
                        | (Ty::Enum(_) | Ty::Str, Ty::Atom(_))
                        | (Ty::Seq(_), Ty::Tuple(_))
                        | (Ty::Tuple(_), Ty::Seq(_))
                        | (Ty::Sum(_), Ty::Seq(_) | Ty::Tuple(_))
                        | (Ty::Seq(_) | Ty::Tuple(_), Ty::Sum(_))
                ) || matches!((a, b), (Ty::Atom(x), Ty::Atom(y)) if x != y)
                    || matches!((a, b), (Ty::Tuple(xs), Ty::Tuple(ys)) if xs.len() != ys.len())
            };
            if is_heterogeneous_pair(&lt, &rt) {
                // The named sum hides its payload from the later storage
                // widening pass. An unchecked TypeOK supplies only its shape.
                let (mut lt, mut rt) = (lt, rt);
                if solver.unchecked_record_hint {
                    widen_inferred_numbers(&mut lt, &env.aliases);
                    widen_inferred_numbers(&mut rt, &env.aliases);
                }
                return find_or_create_sum_type(&lt, &rt, hint_name, env);
            }
            // Unification prefers a specific range over Int or an unresolved
            // arm. In a product union such as (Epochs \X Files) \cup {NoId},
            // that range need not contain the sentinel's epoch. Keep the
            // exact membership check and widen numeric storage for the union.
            let mut merged = solver.unify(&lt, &rt);
            if lt != rt && matches!(merged, Ty::Tuple(_)) {
                widen_inferred_numbers(&mut merged, &env.aliases);
            }
            merged
        }
        ExprKind::FuncSet { domain, codomain } => {
            // A total map needs its exact domain for enumeration.
            let hint = std::mem::take(&mut solver.unchecked_record_hint);
            let kt = type_from_set_expr(domain, &format!("{hint_name}_key"), defs, env, solver);
            solver.unchecked_record_hint = hint;
            let vt = type_from_set_expr(codomain, hint_name, defs, env, solver);
            Ty::Map(Box::new(kt), Box::new(vt))
        }
        ExprKind::Prefix(PrefixOp::Powerset, inner) => {
            let et = type_from_set_expr(inner, hint_name, defs, env, solver);
            Ty::Set(Box::new(et))
        }
        ExprKind::Apply { callee, args } => {
            if let ExprKind::Ident(f) = &callee.kind
                && matches!((f.as_str(), args.len()), ("Seq", 1) | ("BoundedSeq", 2))
                && !defs.contains_key(f)
                && !env.cfg_overrides.contains_key(f)
            {
                let et = type_from_set_expr(&args[0], hint_name, defs, env, solver);
                return Ty::Seq(Box::new(et));
            }
            // Bounded sequence constructors can occur inside products
            // and record-set fields, where no operator signature is available.
            if let ExprKind::Ident(f) = &callee.kind
                && let Some(d) = defs.get(f)
                && !d.is_recursive
                && d.params.len() == args.len()
                && let ExprKind::Prefix(PrefixOp::Union, sets) = &d.body.kind
                && let ExprKind::SetMap { expr: body, bounds } = &sets.kind
                && let [bound] = bounds.as_slice()
                && let [BoundPat::Ident(n)] = bound.pats.as_slice()
                && let ExprKind::FuncSet { domain, codomain } = &body.kind
                && let ExprKind::Infix(InfixOp::Range, lo, hi) = &domain.kind
                && matches!(lo.kind, ExprKind::Int(1))
                && matches!(&hi.kind, ExprKind::Ident(name) if name == n)
            {
                let mut refs = HashSet::new();
                crate::action::free_idents(codomain, &mut refs);
                if !refs.contains(n) {
                    let args = d
                        .params
                        .iter()
                        .zip(args)
                        .map(|(p, arg)| (p.name.clone(), arg.clone()))
                        .collect();
                    let elems = crate::action::subst_expr(codomain, &args);
                    let et = type_from_set_expr(&elems, hint_name, defs, env, solver);
                    return Ty::Seq(Box::new(et));
                }
            }
            // Parameterized RecordSet constructors like `Array(SymbolOrArbitrary, BuffSz)`
            // (`Array(T, len) == [elems : [1..len -> T]]`): substitute args into the body so
            // `Rec.elems` immediately unifies with `Seq<SymbolOrArbitraryVal>`!
            if let ExprKind::Ident(f) = &callee.kind
                && let Some(d) = defs.get(f)
                && !d.is_recursive
                && d.params.len() == args.len()
                && matches!(d.body.kind, ExprKind::RecordSet(_))
            {
                let mut smap = HashMap::new();
                for (p, a) in d.params.iter().zip(args) {
                    smap.insert(p.name.clone(), a.clone());
                }
                let inst_body = crate::action::subst_expr(&d.body, &smap);
                return type_from_set_expr(&inst_body, hint_name, defs, env, solver);
            }
            solver.fresh()
        }
        ExprKind::SetLit(items) => {
            // A singleton product can carry nested records whose declarations
            // must exist before we emit its containing record set. Restrict
            // constant inference to closed literals, never operator calls.
            fn ground(e: &Expr) -> bool {
                match &e.kind {
                    ExprKind::Int(_) | ExprKind::Str(_) | ExprKind::Bool(_) => true,
                    ExprKind::TupleLit(xs) => xs.iter().all(ground),
                    ExprKind::RecordLit(fs) => !fs.is_empty() && fs.iter().all(|(_, v)| ground(v)),
                    _ => false,
                }
            }
            if let [value] = items.as_slice()
                && matches!(&value.kind, ExprKind::TupleLit(_) | ExprKind::RecordLit(_))
                && ground(value)
            {
                return infer_expr(
                    value,
                    &mut HashMap::new(),
                    defs,
                    &HashMap::new(),
                    &HashSet::new(),
                    env,
                    solver,
                );
            }
            if let Some(strs) = extract_string_set(expr, defs) {
                if (!solver.string_enums && strs.len() > 1) || solver.splits_string_sequence(&strs)
                {
                    return Ty::Str;
                }
                // Reuse existing enum with identical or smallest-superset string set if one exists!
                let key_set: BTreeSet<&str> = strs.iter().map(String::as_str).collect();
                let mut best_sup: Option<(String, usize)> = None;
                for (ename, edef) in &env.enums {
                    let existing: BTreeSet<&str> =
                        edef.variants.iter().map(|(s, _)| s.as_str()).collect();
                    if existing == key_set {
                        return Ty::Enum(ename.clone());
                    }
                    if key_set.is_subset(&existing) {
                        let sz = existing.len();
                        if best_sup.as_ref().is_none_or(|(_, bsz)| sz < *bsz) {
                            best_sup = Some((ename.clone(), sz));
                        }
                    }
                }
                if let Some((ename, _)) = best_sup {
                    return Ty::Enum(ename);
                }
                // If an existing enum overlaps `strs` (e.g. `Direction = {"Up","Down"}` followed by
                // `{"Up","Down","Stationary"}`, or GermanData's `CurCmd = {"Empty","ReqS","ReqE"}`
                // followed by `Chan2.cmd = {"Empty","Inv","GntS","GntE"}`), expand it in-place rather
                // than creating a conflicting second enum!
                let overlap_enum = env.enums.iter().find_map(|(ename, edef)| {
                    (!env.closed_domain_enums.contains(ename)
                        && !edef.variants.is_empty()
                        && edef.variants.iter().any(|(s, _)| strs.contains(s)))
                    .then(|| ename.clone())
                });
                if let Some(ename) = overlap_enum {
                    if let Some(edef) = env.enums.get_mut(&ename) {
                        for s in strs {
                            if !edef.variants.iter().any(|(existing, _)| existing == &s) {
                                let v = to_variant_name(&s);
                                edef.variants.push((s, v));
                            }
                        }
                    }
                    return Ty::Enum(ename);
                }
                if strs.len() == 1 {
                    if let Some((at, _)) = env.str_atom_members.get(&strs[0]) {
                        return Ty::Atom(at.clone());
                    }
                    return Ty::Str;
                }
                let ename = to_pascal(hint_name);
                let variants = strs.into_iter().map(|s| (s.clone(), to_variant_name(&s))).collect();
                env.enums.insert(ename.clone(), EnumDef { name: ename.clone(), variants });
                return Ty::Enum(ename);
            }
            if items.iter().all(|e| matches!(e.kind, ExprKind::Int(_))) && !items.is_empty() {
                let ints: BTreeSet<i64> = items
                    .iter()
                    .filter_map(|e| match e.kind {
                        ExprKind::Int(n) => Some(n),
                        _ => None,
                    })
                    .collect();
                let min = *ints.first().unwrap();
                let max = *ints.last().unwrap();
                let span = (max as i128) - (min as i128) + 1;
                if ints.len() >= 2 && span == ints.len() as i128 {
                    return Ty::Range { lo: min.to_string(), hi: max.to_string(), inclusive: true };
                }
                return Ty::Int;
            }
            if !items.is_empty()
                && items.iter().all(|e| {
                    matches!(
                        &e.kind,
                        ExprKind::Int(_)
                            | ExprKind::Prefix(PrefixOp::Neg, _)
                            | ExprKind::Infix(
                                InfixOp::Add
                                    | InfixOp::Sub
                                    | InfixOp::Mul
                                    | InfixOp::Div
                                    | InfixOp::Mod,
                                _,
                                _
                            )
                    ) || try_render_const_int_expr(e, defs, env).is_some()
                })
            {
                return Ty::Int;
            }
            if let Some(first) = items.first()
                && matches!(first.kind, ExprKind::Bool(_))
            {
                return Ty::Bool;
            }
            if let Some(ExprKind::Ident(n)) = items.first().map(|e| &e.kind)
                && let Some(ci) = env.consts.get(n)
                && !matches!(ci.ty, Ty::Var(_) | Ty::Unknown(_))
            {
                return ci.ty.clone();
            }
            solver.fresh()
        }
        ExprKind::RecordSet(fields) => {
            // If this RecordSet matches a variant of an existing `TaggedEnum` (e.g.
            // `TerminationMessage == [type : {TerminationMessageType}, pid : SlushLoopProcess]`
            // which is an arm of `Message` in SlushProtocol!), return `Ty::TaggedEnum` instead of
            // creating a duplicate `Rec*` struct!
            let rec_keys: BTreeSet<&str> = fields.iter().map(|(k, _)| k.as_str()).collect();
            for te in env.tagged_enums.values() {
                if let Some((_, fdom)) = fields.iter().find(|(k, _)| k == &te.tag_field)
                    && let Some(tags) = extract_string_set(fdom, defs)
                    && tags.len() == 1
                    && te.variants.iter().any(|v| {
                        v.tla_tag == tags[0]
                            && v.fields.len() + 1 == rec_keys.len()
                            && v.fields.iter().all(|(fk, _)| rec_keys.contains(fk.as_str()))
                    })
                {
                    return Ty::TaggedEnum(te.name.clone());
                }
            }
            let mut sfields = Vec::new();
            for (index, (fname, fset)) in fields.iter().enumerate() {
                let fty = if field_hints
                    .is_some_and(|(base, ignored)| ignored.contains(&(base + index)))
                {
                    solver.fresh()
                } else {
                    type_from_set_expr(fset, fname, defs, env, solver)
                };
                sfields.push((fname.clone(), fty));
            }
            if solver.unchecked_record_hint
                && let Some(wide) = wider_record_shape(&sfields, env)
            {
                return wide;
            }
            // Reuse an existing struct if its field names & types match (or share exact field
            // names where one side still has an unresolved `Ty::Var` or `Map(1..n, T)` vs `Seq(T)`).
            fn row_matches(a: &Ty, b: &Ty) -> bool {
                match (a, b) {
                    (Ty::Var(_), _) | (_, Ty::Var(_)) => true,
                    (Ty::Seq(x), Ty::Seq(y)) => row_matches(x, y),
                    (Ty::Tuple(xs), Ty::Tuple(ys)) if xs.len() == ys.len() => {
                        xs.iter().zip(ys).all(|(x, y)| row_matches(x, y))
                    }
                    (Ty::Seq(x), Ty::Tuple(ys)) | (Ty::Tuple(ys), Ty::Seq(x)) => {
                        ys.iter().all(|y| row_matches(x, y))
                    }
                    _ => a == b,
                }
            }
            let existing_match = env.structs.iter().find_map(|(existing_name, existing_def)| {
                if existing_def.fields == sfields {
                    return Some((existing_name.clone(), false));
                }
                if existing_def.fields.len() == sfields.len()
                    && existing_def.fields.iter().zip(&sfields).all(|((k1, t1), (k2, t2))| {
                        let r1 = solver.resolve(t1);
                        let r2 = solver.resolve(t2);
                        k1 == k2
                            && (row_matches(&r1, &r2)
                                || matches!(
                                    (&r1, &r2),
                                    (Ty::Seq(_), Ty::Map(_, _))
                                        | (Ty::Map(_, _), Ty::Seq(_))
                                        | (Ty::Seq(_), Ty::Seq(_))
                                        | (Ty::Map(_, _), Ty::Map(_, _))
                                ))
                    })
                {
                    return Some((existing_name.clone(), true));
                }
                None
            });
            if let Some((existing_name, needs_unify)) = existing_match {
                if needs_unify && let Some(ed) = env.structs.get(&existing_name).cloned() {
                    let unified_fields: Vec<(String, Ty)> = ed
                        .fields
                        .iter()
                        .zip(&sfields)
                        .map(|((k, t1), (_, t2))| (k.clone(), solver.unify(t1, t2)))
                        .collect();
                    if let Some(ed_mut) = env.structs.get_mut(&existing_name) {
                        ed_mut.fields = unified_fields;
                    }
                }
                return Ty::Struct(existing_name);
            }
            let base_name = to_pascal(hint_name);
            let mut sname = base_name.clone();
            let mut idx = 2usize;
            while env.structs.contains_key(&sname)
                || env.enums.contains_key(&sname)
                || env.tagged_enums.contains_key(&sname)
                || env.aliases.contains_key(&sname)
                || env.atom_types.values().any(|a| a.spock_name == sname)
            {
                sname = format!("{base_name}Rec{idx}");
                idx += 1;
            }
            // A filtered record set can be revisited by a binder in the
            // polymorphism pass. Keep its exact shape until then, as for EXCEPT.
            if solver.unchecked_record_hint {
                solver
                    .updated_fields
                    .entry(sname.clone())
                    .or_default()
                    .extend(sfields.iter().map(|(name, _)| name.clone()));
            }
            env.structs.insert(sname.clone(), StructDef { name: sname.clone(), fields: sfields });
            Ty::Struct(sname)
        }
        ExprKind::SetFilter { bound, .. } => {
            type_from_set_expr(&bound.domain, hint_name, defs, env, solver)
        }
        ExprKind::SetMap { expr: body, bounds } => {
            let mut bmap: HashMap<String, Ty> = HashMap::new();
            for b in bounds {
                let bt = type_from_set_expr(&b.domain, hint_name, defs, env, solver);
                for p in &b.pats {
                    bind_pat(p, &bt, &mut bmap, solver);
                }
            }
            // Tuple literals in an image can be payloads of a named sum.
            // Fresh variables for fixed components would create a different
            // payload on each inference pass, before the sum is interned.
            let mut component = |e: &Expr| match &e.kind {
                ExprKind::Ident(n) => bmap.get(n).cloned().unwrap_or_else(|| solver.fresh()),
                ExprKind::Str(s) => env.quoted_type(s),
                ExprKind::Int(_) => Ty::Int,
                ExprKind::Bool(_) => Ty::Bool,
                _ => solver.fresh(),
            };
            match &body.kind {
                ExprKind::TupleLit(items) if items.len() == 1 => {
                    Ty::Seq(Box::new(component(&items[0])))
                }
                ExprKind::TupleLit(items) if items.len() >= 2 => {
                    Ty::Tuple(items.iter().map(component).collect())
                }
                ExprKind::Ident(n) => bmap.get(n).cloned().unwrap_or_else(|| solver.fresh()),
                _ => solver.fresh(),
            }
        }
        ExprKind::Infix(InfixOp::CartProd | InfixOp::GroupedCartProd, a, b) => {
            let mut elems = Vec::new();
            collect_cart_prod(a, hint_name, defs, env, solver, &mut elems);
            collect_cart_prod(b, hint_name, defs, env, solver, &mut elems);
            Ty::Tuple(elems)
        }
        _ => solver.fresh(),
    }
}

fn collect_cart_prod(
    e: &Expr,
    hint: &str,
    defs: &HashMap<String, &OpDef>,
    env: &mut TypeEnv,
    solver: &mut Solver,
    out: &mut Vec<Ty>,
) {
    if let ExprKind::Infix(InfixOp::CartProd, a, b) = &e.kind {
        collect_cart_prod(a, hint, defs, env, solver, out);
        collect_cart_prod(b, hint, defs, env, solver, out);
    } else {
        out.push(type_from_set_expr(e, hint, defs, env, solver));
    }
}

fn try_option_cup(
    base: &Expr,
    singleton: &Expr,
    hint_name: &str,
    defs: &HashMap<String, &OpDef>,
    env: &mut TypeEnv,
    solver: &mut Solver,
) -> Option<Ty> {
    if let ExprKind::SetLit(items) = &singleton.kind
        && !items.is_empty()
    {
        let mut sentinel_name: Option<String> = None;
        let mut non_sentinels: Vec<&Expr> = Vec::new();
        for it in items {
            if let ExprKind::Ident(sname) = &it.kind {
                if env.sentinels.contains_key(sname) {
                    sentinel_name = Some(sname.clone());
                    continue;
                }
                // Follow 0-arg sentinel alias defs (e.g. `N_NoBlock == NoBlockVal` in MCNano)!
                if let Some(d) = defs.get(sname.as_str())
                    && d.params.is_empty()
                    && let ExprKind::Ident(inner) = &d.body.kind
                    && env.sentinels.contains_key(inner)
                {
                    sentinel_name = Some(inner.clone());
                    continue;
                }
            }
            non_sentinels.push(it);
        }
        if let Some(sname) = sentinel_name {
            let mut inner = type_from_set_expr(base, hint_name, defs, env, solver);
            if !non_sentinels.is_empty() {
                let mut extra_strs: Vec<String> = Vec::new();
                for ns in &non_sentinels {
                    if let ExprKind::Str(sv) = &ns.kind {
                        if !extra_strs.contains(sv) {
                            extra_strs.push(sv.clone());
                        }
                    } else if let ExprKind::Ident(kn) = &ns.kind
                        && let Some(ci_ty) = env.consts.get(kn).map(|c| c.ty.clone())
                    {
                        let resolved_in = solver.resolve(&inner);
                        let resolved_ci = solver.resolve(&ci_ty);
                        if matches!(
                            (&resolved_in, &resolved_ci),
                            (Ty::Atom(a), Ty::Atom(b)) if a != b
                        ) || matches!(
                            (&resolved_in, &resolved_ci),
                            (Ty::Sum(_), _)
                                | (_, Ty::Sum(_))
                                | (Ty::Atom(_), Ty::Str | Ty::Enum(_))
                                | (Ty::Str | Ty::Enum(_), Ty::Atom(_))
                        ) {
                            inner =
                                find_or_create_sum_type(&resolved_in, &resolved_ci, hint_name, env);
                        } else {
                            inner = solver.unify(&inner, &resolved_ci);
                        }
                    }
                }
                if !extra_strs.is_empty() {
                    let key_set: BTreeSet<&str> = extra_strs.iter().map(String::as_str).collect();
                    let enum_ty = env
                        .enums
                        .iter()
                        .find_map(|(en, ed)| {
                            let ex: BTreeSet<&str> =
                                ed.variants.iter().map(|(s, _)| s.as_str()).collect();
                            (ex == key_set || key_set.is_subset(&ex)).then(|| Ty::Enum(en.clone()))
                        })
                        .unwrap_or_else(|| {
                            if !solver.string_enums {
                                return Ty::Str;
                            }
                            let ename = to_pascal(&format!("{hint_name}_status"));
                            let variants = extra_strs
                                .iter()
                                .map(|s| (s.clone(), to_variant_name(s)))
                                .collect();
                            env.enums
                                .entry(ename.clone())
                                .or_insert(EnumDef { name: ename.clone(), variants });
                            Ty::Enum(ename)
                        });
                    let resolved_in = solver.resolve(&inner);
                    if matches!(resolved_in, Ty::Var(_)) {
                        inner = enum_ty;
                    } else if resolved_in != enum_ty {
                        inner = find_or_create_sum_type(&resolved_in, &enum_ty, hint_name, env);
                    }
                }
            }
            // Only record `sinfo.base_ty` if still unresolved so polymorphic sentinels like `NIL`
            // (shared across `op`, `args`, `ret`, `focus`) never cross-pollinate unrelated vars!
            if let Some(sinfo) = env.sentinels.get_mut(&sname) {
                let resolved_old = solver.resolve(&sinfo.base_ty);
                if matches!(resolved_old, Ty::Var(_)) {
                    sinfo.base_ty = solver.resolve(&inner);
                }
            }
            return Some(Ty::Option(Box::new(inner)));
        }
    }
    None
}

pub(crate) fn eval_const_int_str(s: &str, env: &TypeEnv) -> Option<i64> {
    let s = s.trim();
    if let Ok(n) = s.parse::<i64>() {
        return Some(n);
    }
    if let Some((a, b)) = s.rsplit_once(" - ") {
        return Some(eval_const_int_str(a, env)? - eval_const_int_str(b, env)?);
    }
    if let Some((a, b)) = s.rsplit_once(" + ") {
        return Some(eval_const_int_str(a, env)? + eval_const_int_str(b, env)?);
    }
    if let Some((a, b)) = s.rsplit_once(" * ") {
        return Some(eval_const_int_str(a, env)? * eval_const_int_str(b, env)?);
    }
    env.consts
        .values()
        .find(|ci| ci.spock_name == s)
        .and_then(|ci| ci.model_value.as_deref())
        .and_then(|mv| mv.trim().parse::<i64>().ok())
}

pub(crate) fn try_range_extend_cup(
    base: &Expr,
    singleton: &Expr,
    defs: &HashMap<String, &OpDef>,
    env: &TypeEnv,
) -> Option<Ty> {
    let ExprKind::SetLit(items) = &singleton.kind else {
        return None;
    };
    if items.len() != 1 {
        return None;
    }
    let elem = &items[0];
    let elem_s = try_render_const_int_expr(elem, defs, env)?;
    let base_range = match &base.kind {
        ExprKind::NatSet => env.nat_override.clone(),
        ExprKind::Infix(InfixOp::Range, _, _) => try_range_type(base, defs, env),
        ExprKind::Ident(name) => env
            .set_def_types
            .get(name)
            .and_then(|t| match t {
                Ty::Alias(a) => env.aliases.get(a).cloned(),
                other => Some(other.clone()),
            })
            .or_else(|| {
                defs.get(name.as_str())
                    .filter(|d| d.params.is_empty())
                    .and_then(|d| try_range_type(&d.body, defs, env))
            }),
        _ => None,
    };
    let Some(Ty::Range { lo, hi, inclusive }) = base_range else {
        return None;
    };
    let nonempty_if_known = |new_lo: &str, new_hi: &str, new_inc: bool| -> bool {
        match (eval_const_int_str(new_lo, env), eval_const_int_str(new_hi, env)) {
            (Some(l), Some(h)) => {
                let eff_h = if new_inc { h } else { h - 1 };
                l <= eff_h
            }
            _ => true,
        }
    };
    // 1. Lower bound extension by 1 (literal or symbolic): `{-1} \cup 0..N`, `{X - 1} \cup X..hi`.
    if let (Ok(n), Ok(lo_n)) = (elem_s.parse::<i64>(), lo.parse::<i64>())
        && n == lo_n - 1
    {
        let new_lo = n.to_string();
        if nonempty_if_known(&new_lo, &hi, inclusive) {
            return Some(Ty::Range { lo: new_lo, hi, inclusive });
        }
    }
    if (lo == format!("{elem_s} + 1") || elem_s == format!("{lo} - 1"))
        && nonempty_if_known(&elem_s, &hi, inclusive)
    {
        return Some(Ty::Range { lo: elem_s, hi, inclusive });
    }
    // 2. Upper bound extension of half-open range: `0..COUNT \cup {COUNT}` -> `0..=COUNT`!
    if !inclusive && elem_s == hi && nonempty_if_known(&lo, &hi, true) {
        return Some(Ty::Range { lo, hi, inclusive: true });
    }
    // 3. Upper bound extension of inclusive range by 1 (literal or symbolic):
    //    `0..=2 \cup {3}` -> `0..=3`, `0..=(N - 1) \cup {N}` -> `0..=N`.
    if inclusive {
        if let (Ok(n), Ok(hi_n)) = (elem_s.parse::<i64>(), hi.parse::<i64>())
            && n == hi_n + 1
        {
            let new_hi = n.to_string();
            if nonempty_if_known(&lo, &new_hi, true) {
                return Some(Ty::Range { lo, hi: new_hi, inclusive: true });
            }
        }
        if (hi == format!("{elem_s} - 1") || elem_s == format!("{hi} + 1"))
            && nonempty_if_known(&lo, &elem_s, true)
        {
            return Some(Ty::Range { lo, hi: elem_s, inclusive: true });
        }
    }
    // 4. Singleton already strictly inside concrete numeric range: `0..=5 \cup {2}` -> `0..=5`.
    if let (Ok(n), Ok(lo_n), Ok(hi_n)) =
        (elem_s.parse::<i64>(), lo.parse::<i64>(), hi.parse::<i64>())
    {
        let eff_hi = if inclusive { hi_n } else { hi_n - 1 };
        if lo_n <= n && n <= eff_hi {
            return Some(Ty::Range { lo, hi, inclusive });
        }
    }
    None
}

fn extract_assume_constraints(expr: &Expr, env: &mut TypeEnv, solver: &mut Solver) {
    for c in split_conjuncts(expr) {
        match &c.kind {
            // `N \in Nat \ {0}` or `N \in Nat`
            ExprKind::Infix(InfixOp::In, lhs, rhs) => {
                if let ExprKind::Ident(name) = &lhs.kind
                    && let Some(ci) = env.consts.get_mut(name)
                {
                    let rhs_is_nat = matches!(rhs.kind, ExprKind::NatSet)
                        || matches!(&rhs.kind, ExprKind::Infix(InfixOp::SetMinus, a, _) if matches!(a.kind, ExprKind::NatSet));
                    if rhs_is_nat {
                        ci.ty = solver.unify(&ci.ty, &Ty::Int);
                    }
                }
            }
            // `\A Q \in Quorum : Q \subseteq Acceptor` -> `Quorum: Set<Set<Acceptor>>`
            ExprKind::Quant { kind: QuantKind::Forall, bounds, body } if bounds.len() == 1 => {
                if let ExprKind::Ident(qset_name) = &bounds[0].domain.kind
                    && let Some(BoundPat::Ident(qvar)) = bounds[0].pats.first()
                    && let ExprKind::Infix(InfixOp::SubsetEq, lhs, rhs) = &body.kind
                    && matches!(&lhs.kind, ExprKind::Ident(n) if n == qvar)
                    && let ExprKind::Ident(acc) = &rhs.kind
                    && let Some(acc_ty) = env.set_def_types.get(acc).cloned()
                    && let Some(ci) = env.consts.get_mut(qset_name)
                {
                    let wanted = Ty::Set(Box::new(Ty::Set(Box::new(acc_ty))));
                    ci.ty = solver.unify(&ci.ty, &wanted);
                }
            }
            _ => {}
        }
    }
}

fn extract_typeok_constraints(
    expr: &Expr,
    defs: &HashMap<String, &OpDef>,
    var_set: &HashSet<String>,
    env: &mut TypeEnv,
    solver: &mut Solver,
    ignored: &BTreeSet<usize>,
    checked: bool,
) {
    for c in split_conjuncts(expr) {
        // Number candidates even on retries so ignoring one never renumbers
        // the rest. A configured invariant is never optional, even when its
        // bounds cannot be stored on the state (checked == false).
        let mut field_hints = None;
        if solver.unchecked_record_hint
            && let ExprKind::Infix(InfixOp::In | InfixOp::SubsetEq, lhs, rhs) = &c.kind
            && matches!(&lhs.kind, ExprKind::Ident(v) if var_set.contains(v))
        {
            // The retry greedily accepts improvements. Try individual
            // fields first, since dropping the entire record may lose
            // the only element type for an empty set in a sibling field.
            if let ExprKind::RecordSet(fields) = &rhs.kind
                && fields.len() > 1
            {
                field_hints = Some((env.unchecked_hints, ignored));
                env.unchecked_hints += fields.len();
            }
            let hint = env.unchecked_hints;
            env.unchecked_hints += 1;
            if ignored.contains(&hint) {
                continue;
            }
        }
        match &c.kind {
            // Recursively expand sub-type-invariants (e.g. `InChan_TypeInvariant` in `InnerFIFO`).
            ExprKind::Ident(name) if is_type_invariant_name(name) => {
                if let Some(sub_def) = defs.get(name)
                    && sub_def.params.is_empty()
                {
                    extract_typeok_constraints(
                        &sub_def.body,
                        defs,
                        var_set,
                        env,
                        solver,
                        ignored,
                        checked,
                    );
                }
            }
            ExprKind::Infix(InfixOp::In, lhs, rhs) => {
                if let ExprKind::Ident(v) = &lhs.kind
                    && var_set.contains(v)
                {
                    let ty = type_from_hint(rhs, v, defs, env, solver, field_hints);
                    if let Some(vt) = env.vars.get(v).cloned() {
                        let u = solver.unify(&vt, &ty);
                        // [DOMAIN x -> S] constrains x's values, but its keys
                        // could still be the positions of a sequence. Retain
                        // the solver variable so Append/Len can refine it.
                        let own_domain = matches!(&rhs.kind,
                            ExprKind::FuncSet { domain, .. }
                            if matches!(&domain.kind, ExprKind::Prefix(PrefixOp::Domain, inner)
                                if matches!(&inner.kind, ExprKind::Ident(name) if name == v)));
                        if !own_domain {
                            env.vars.insert(v.clone(), u);
                        }
                        // A dynamic domain needs a runtime check, including
                        // its codomain. Do not narrow the stored element type.
                        if checked && !own_domain {
                            env.typeok_covered_vars.insert(v.clone());
                        }
                    }
                }
            }
            ExprKind::Infix(InfixOp::SubsetEq, lhs, rhs) => {
                if let ExprKind::Ident(v) = &lhs.kind
                    && var_set.contains(v)
                {
                    let elem_ty = type_from_hint(rhs, v, defs, env, solver, field_hints);
                    let set_ty = Ty::Set(Box::new(elem_ty));
                    if let Some(vt) = env.vars.get(v).cloned() {
                        let u = solver.unify(&vt, &set_ty);
                        env.vars.insert(v.clone(), u);
                        if checked {
                            env.typeok_covered_vars.insert(v.clone());
                        }
                    }
                }
            }
            _ => {}
        }
    }
}

type RawOpSigs = HashMap<String, (Vec<(String, Ty)>, Ty)>;

// The two spellings select the same field. Callers still check
// whether this is TLC's operator or a user definition.
pub(super) fn tlc_config_field(expr: &Expr) -> Option<&str> {
    let (base, name) = match &expr.kind {
        ExprKind::FieldAccess(base, name) => (base, name),
        ExprKind::FuncApply { base, args } => {
            let [key] = args.as_slice() else { return None };
            let ExprKind::Str(name) = &key.kind else { return None };
            (base, name)
        }
        _ => return None,
    };
    let ExprKind::Apply { callee, args } = &base.kind else { return None };
    let [arg] = args.as_slice() else { return None };
    (matches!(&callee.kind, ExprKind::Ident(n) if n == "TLCGet")
        && matches!(&arg.kind, ExprKind::Str(s) if s == "config"))
    .then_some(name)
}

// A bare chain of lookups (including m[k][Max(DOMAIN m[k])])
// evaluates each key unconditionally. Do not narrow a parameter used
// in a conditional, an equality test, or an ordinary copy instead.
fn lookup_key(def: &OpDef, index: usize) -> bool {
    let Some(param) = def.params.get(index) else { return false };
    let mut expr = &def.body;
    while let ExprKind::FuncApply { base, args } = &expr.kind {
        if let [arg] = args.as_slice()
            && matches!(&arg.kind, ExprKind::Ident(name) if *name == param.name)
        {
            return true;
        }
        expr = base;
    }
    false
}

fn infer_expr(
    expr: &Expr,
    locals: &mut HashMap<String, Ty>,
    defs: &HashMap<String, &OpDef>,
    op_sigs: &RawOpSigs,
    var_set: &HashSet<String>,
    env: &mut TypeEnv,
    solver: &mut Solver,
) -> Ty {
    if tlc_config_field(expr) == Some("deadlock")
        && !defs.contains_key("TLCGet")
        && !locals.contains_key("TLCGet")
        && !env.cfg_overrides.contains_key("TLCGet")
        && !env.consts.contains_key("TLCGet")
        && !var_set.contains("TLCGet")
    {
        return Ty::Bool;
    }
    match &expr.kind {
        ExprKind::Bool(_) => Ty::Bool,
        ExprKind::Int(_) => Ty::Int,
        ExprKind::Str(s) => env.quoted_type(s),
        ExprKind::NatSet => Ty::Set(Box::new(Ty::Nat)),
        ExprKind::IntSet => Ty::Set(Box::new(Ty::Int)),
        ExprKind::BoolSet => Ty::Set(Box::new(Ty::Bool)),
        ExprKind::StrSet => Ty::Set(Box::new(Ty::Str)),
        ExprKind::Ident(name) => {
            if name == "EmptyBag" {
                return Ty::Map(Box::new(solver.fresh()), Box::new(Ty::Int));
            }
            if let Some(t) = locals.get(name) {
                return t.clone();
            }
            if let Some(t) = env.vars.get(name) {
                return t.clone();
            }
            if env.sentinels.contains_key(name) {
                return Ty::Option(Box::new(solver.fresh()));
            }
            if let Some(at) = env.atom_members.get(name) {
                return Ty::Atom(at.clone());
            }
            if let Some(st) = env.set_def_types.get(name) {
                return Ty::Set(Box::new(st.clone()));
            }
            if let Some(ci) = env.consts.get(name) {
                return solver.resolve(&ci.ty);
            }
            if let Some((_, ret)) = op_sigs.get(name) {
                return ret.clone();
            }
            // DyadicRationals zero-arg constants `Zero` / `One` / `DyadicRationals`
            if matches!(name.as_str(), "Zero" | "One") {
                return Ty::Tuple(vec![Ty::Int, Ty::Int]);
            }
            if name == "DyadicRationals" {
                return Ty::Set(Box::new(Ty::Tuple(vec![Ty::Int, Ty::Int])));
            }
            solver.fresh()
        }
        ExprKind::Postfix(PostfixOp::Prime, inner) => {
            infer_expr(inner, locals, defs, op_sigs, var_set, env, solver)
        }
        ExprKind::Prefix(op, rhs) => {
            let rt = infer_expr(rhs, locals, defs, op_sigs, var_set, env, solver);
            match op {
                PrefixOp::Not => {
                    solver.unify(&rt, &Ty::Bool);
                    Ty::Bool
                }
                PrefixOp::Neg => {
                    solver.unify(&rt, &Ty::Int);
                    Ty::Int
                }
                PrefixOp::Domain => {
                    let r_res = solver.resolve(&rt);
                    if matches!(r_res, Ty::Struct(_) | Ty::TaggedEnum(_))
                        || matches!(&r_res, Ty::Sum(n) if env.record_sum(n).is_some())
                    {
                        Ty::Set(Box::new(Ty::Str))
                    } else if matches!(&rhs.kind, ExprKind::TupleLit(items) if items.is_empty())
                        || matches!(&r_res, Ty::Seq(item) if !matches!(item.as_ref(), Ty::Var(_)))
                    {
                        // An empty tuple can also initialize a sparse map.
                        // Do not freeze its key type before an update reveals it.
                        Ty::Set(Box::new(Ty::Int))
                    } else if matches!(r_res, Ty::Var(_)) && solver.pass < 4 {
                        // Give Init and call sites a chance to supply the record
                        // shape before committing an unknown operand to a map.
                        Ty::Set(Box::new(solver.fresh()))
                    } else if let Ty::Tuple(ref ts) = r_res
                        && ts.len() >= 3
                        && ts.iter().all(|x| x == &ts[0])
                    {
                        solver.unify(&rt, &Ty::Seq(Box::new(ts[0].clone())));
                        Ty::Set(Box::new(Ty::Int))
                    } else {
                        let k = solver.fresh();
                        let v = solver.fresh();
                        solver.unify(&rt, &Ty::Map(Box::new(k.clone()), Box::new(v)));
                        Ty::Set(Box::new(solver.resolve(&k)))
                    }
                }
                PrefixOp::Powerset => Ty::Set(Box::new(rt)),
                PrefixOp::Union => {
                    // Detect bounded-sequence union: `UNION { [1..n -> S] : n \in lo..hi }` -> `Set<Seq<ElemTy>>`!
                    // Keep 0-indexed `[0..n -> S]` (ZSequences) as `Set<Map<Int, ElemTy>>`.
                    if let ExprKind::SetMap { expr: body, bounds } = &rhs.kind
                        && bounds.len() == 1
                        && let ExprKind::FuncSet { domain, codomain } = &body.kind
                        && matches!(
                            &domain.kind,
                            ExprKind::Infix(InfixOp::Range, lo, _) if matches!(lo.kind, ExprKind::Int(1))
                        )
                    {
                        let cod_ty =
                            infer_expr(codomain, locals, defs, op_sigs, var_set, env, solver);
                        let elem = solver.fresh();
                        solver.unify(&cod_ty, &Ty::Set(Box::new(elem.clone())));
                        return Ty::Set(Box::new(Ty::Seq(Box::new(solver.resolve(&elem)))));
                    }
                    let e = solver.fresh();
                    solver.unify(&rt, &Ty::Set(Box::new(Ty::Set(Box::new(e.clone())))));
                    Ty::Set(Box::new(solver.resolve(&e)))
                }
                PrefixOp::Unchanged | PrefixOp::Enabled => Ty::Bool,
                PrefixOp::Always | PrefixOp::Eventually => Ty::Temporal,
            }
        }
        ExprKind::ConjList(items) | ExprKind::DisjList(items) => {
            for it in items {
                infer_expr(it, locals, defs, op_sigs, var_set, env, solver);
            }
            Ty::Bool
        }
        ExprKind::Infix(op, lhs, rhs) => {
            let lt = infer_expr(lhs, locals, defs, op_sigs, var_set, env, solver);
            // Structural membership in a record set validates an existing
            // value. Inferring a fresh struct for this predicate can displace
            // the producer's layout. Primed choices still need a domain type.
            if solver.join_fields
                && matches!(op, InfixOp::In | InfixOp::NotIn)
                && matches!(rhs.kind, ExprKind::RecordSet(_))
                && !crate::action::expr_has_prime(lhs)
            {
                return Ty::Bool;
            }
            let rt = infer_expr(rhs, locals, defs, op_sigs, var_set, env, solver);
            match op {
                InfixOp::And | InfixOp::Or | InfixOp::Implies | InfixOp::Iff => {
                    solver.unify(&lt, &Ty::Bool);
                    solver.unify(&rt, &Ty::Bool);
                    Ty::Bool
                }
                InfixOp::Eq | InfixOp::Neq => {
                    let lr = solver.resolve(&lt);
                    let rr = solver.resolve(&rt);
                    // Assigning one variant must not widen its producer.
                    if !solver.string_enums
                        && let Ty::Sum(name) = &lr
                        && matches!(&rr, Ty::Tuple(_))
                        && env.find_sum_variant(name, &rr).is_some()
                    {
                        return Ty::Bool;
                    }
                    // A string and an atom in the same tuple position prove
                    // the two representations are disjoint, even for equal spellings.
                    if !solver.string_enums
                        && matches!(op, InfixOp::Eq)
                        && let ExprKind::Postfix(PostfixOp::Prime, inner) = &lhs.kind
                        && let ExprKind::Ident(n) = &inner.kind
                        && var_set.contains(n.as_str())
                        && !locals.contains_key(n)
                        && !env.typeok_covered_vars.contains(n)
                        && let Ty::Var(id) = &lt
                        && let (Ty::Tuple(xs), Ty::Tuple(ys)) = (&lr, &rr)
                        && xs.len() == ys.len()
                        && !ty_has_var(&lr)
                        && !ty_has_var(&rr)
                        && xs.iter().zip(ys).any(|(x, y)| {
                            matches!((x, y), (Ty::Str, Ty::Atom(_)) | (Ty::Atom(_), Ty::Str))
                        })
                    {
                        let sum = find_or_create_sum_type(&lr, &rr, "state", env);
                        solver.bind(*id, sum);
                        return Ty::Bool;
                    }
                    // A helper can produce an optional model value even when
                    // TypeOK requires a plain value. Keep the sentinel in the
                    // successor map so the invariant can reject it.
                    if matches!(op, InfixOp::Eq)
                        && let ExprKind::Postfix(PostfixOp::Prime, inner) = &lhs.kind
                        && let ExprKind::Ident(name) = &inner.kind
                        && var_set.contains(name)
                        && !locals.contains_key(name)
                        && let (Ty::Map(k, v), Ty::Map(other_key, other_value)) = (&lr, &rr)
                        && k == other_key
                        && matches!(v.as_ref(), Ty::Atom(_))
                        && matches!(other_value.as_ref(), Ty::Option(inner) if inner == v)
                    {
                        env.vars.insert(name.clone(), rr.clone());
                    }
                    // On the retry a formal may acquire its model-value type
                    // from a later call. Do not bind it to a string sentinel on
                    // the first pass merely because the state starts there.
                    if !solver.string_enums
                        && solver.pass == 0
                        && !env.atom_types.is_empty()
                        && matches!((&lr, &rr), (Ty::Str, Ty::Var(_)))
                        && matches!(&rhs.kind,ExprKind::Ident(n) if locals.contains_key(n))
                    {
                        return Ty::Bool;
                    }
                    // A state slot can start as a string sentinel, receive a
                    // record or model value, and later return to the string.
                    // Keep the tags distinct even if the spellings coincide.
                    if matches!(op, InfixOp::Eq)
                        && let ExprKind::Postfix(PostfixOp::Prime, inner) = &lhs.kind
                        && let ExprKind::Ident(n) = &inner.kind
                        && var_set.contains(n.as_str())
                        && !locals.contains_key(n)
                        && !env.typeok_covered_vars.contains(n)
                        && let Ty::Var(id) = &lt
                        && matches!(
                            (&lr, &rr),
                            (Ty::Str, Ty::Struct(_) | Ty::Atom(_) | Ty::Seq(_) | Ty::Set(_))
                                | (Ty::Struct(_) | Ty::Atom(_) | Ty::Seq(_) | Ty::Set(_), Ty::Str)
                        )
                    {
                        let sum = find_or_create_sum_type(&lr, &rr, "state", env);
                        solver.bind(*id, sum.clone());
                        solver.state_sums.insert(n.clone(), sum);
                        return Ty::Bool;
                    }
                    match (&lr, &rr) {
                        // In TLA+, comparing `opt = v` where `v` is an unbound parameter (and the
                        // `Option` side is NOT a sentinel literal like `null` / `None`!) means `v`
                        // has the inner type `T`, NOT `Option<T>`!
                        (Ty::Option(inner), Ty::Var(_))
                            if !matches!(&lhs.kind, ExprKind::Ident(n) if env.sentinels.contains_key(n))
                                && !matches!(&rhs.kind, ExprKind::Ident(n) if env.sentinels.contains_key(n)) =>
                        {
                            solver.unify(inner, &rr);
                        }
                        (Ty::Var(_), Ty::Option(inner))
                            if !matches!(&lhs.kind, ExprKind::Ident(n) if env.sentinels.contains_key(n))
                                && !matches!(&rhs.kind, ExprKind::Ident(n) if env.sentinels.contains_key(n)) =>
                        {
                            solver.unify(&lr, inner);
                        }
                        // `v = <<>>` or `S = {<<>>}` where `v: Option<Tuple>` (or an unbound `Var`
                        // in a spec with an empty-tuple sentinel like `NoEdge == <<>>`) compares
                        // against `<<>>`: don't eagerly unify with `Seq<Var>`!
                        (Ty::Option(_), _)
                            if matches!(&rhs.kind, ExprKind::TupleLit(xs) if xs.is_empty()) => {}
                        (_, Ty::Option(_))
                            if matches!(&lhs.kind, ExprKind::TupleLit(xs) if xs.is_empty()) => {}
                        (Ty::Var(_), _)
                            if matches!(&rhs.kind, ExprKind::TupleLit(xs) if xs.is_empty())
                                && env.sentinels.keys().any(|s| {
                                    defs.get(s).is_some_and(|d| {
                                        matches!(&d.body.kind, ExprKind::TupleLit(ys) if ys.is_empty())
                                    })
                                }) => {}
                        (_, Ty::Var(_))
                            if matches!(&lhs.kind, ExprKind::TupleLit(xs) if xs.is_empty())
                                && env.sentinels.keys().any(|s| {
                                    defs.get(s).is_some_and(|d| {
                                        matches!(&d.body.kind, ExprKind::TupleLit(ys) if ys.is_empty())
                                    })
                                }) => {}
                        (Ty::Set(inner), _)
                            if matches!(inner.as_ref(), Ty::Option(_))
                                && matches!(
                                    &rhs.kind,
                                    ExprKind::SetLit(xs)
                                        if xs.len() == 1
                                            && matches!(&xs[0].kind, ExprKind::TupleLit(ys) if ys.is_empty())
                                ) => {}
                        (_, Ty::Set(inner))
                            if matches!(inner.as_ref(), Ty::Option(_))
                                && matches!(
                                    &lhs.kind,
                                    ExprKind::SetLit(xs)
                                        if xs.len() == 1
                                            && matches!(&xs[0].kind, ExprKind::TupleLit(ys) if ys.is_empty())
                                ) => {}
                        _ => {
                            // A primed slot that holds a tagged sum accepts one
                            // of its variants without widening the producer.
                            let lhs_slot = matches!(&lhs.kind, ExprKind::Postfix(PostfixOp::Prime, _))
                                || matches!(&lhs.kind, ExprKind::Ident(v) if var_set.contains(v));
                            if lhs_slot
                                && let Ty::Sum(name) = &lr
                                && env.find_sum_variant(name, &rr).is_some()
                            {
                                return Ty::Bool;
                            }
                            if lhs_slot {
                                solver.unify(&lt, &rt);
                            } else {
                                solver.unify(&lr, &rr);
                            }
                        }
                    }
                    Ty::Bool
                }
                InfixOp::Lt | InfixOp::Le | InfixOp::Gt | InfixOp::Ge => {
                    solver.unify(&lt, &Ty::Int);
                    solver.unify(&rt, &Ty::Int);
                    Ty::Bool
                }
                InfixOp::Add
                | InfixOp::Sub
                | InfixOp::Mul
                | InfixOp::Div
                | InfixOp::Mod
                | InfixOp::Pow => {
                    solver.unify(&lt, &Ty::Int);
                    solver.unify(&rt, &Ty::Int);
                    Ty::Int
                }
                InfixOp::Range => {
                    solver.unify(&lt, &Ty::Int);
                    solver.unify(&rt, &Ty::Int);
                    Ty::Set(Box::new(Ty::Int))
                }
                InfixOp::In | InfixOp::NotIn => {
                    // A membership test may reject a sequence because
                    // its keys differ. It cannot turn it into a map.
                    if matches!(rhs.kind, ExprKind::FuncSet { .. })
                        && let Ty::Seq(element) = solver.resolve_head(&lt)
                        && let Ty::Set(member) = solver.resolve_head(&rt)
                        && let Ty::Map(_, value) = solver.resolve_head(&member)
                    {
                        solver.unify(&element, &value);
                        return Ty::Bool;
                    }
                    // If lhs is an unshadowed state var (NOT a local parameter!) and rhs is a
                    // structural set expression (like `[Node -> Color]` or a record/enum set),
                    // propagate that structure. Never narrow a state variable to a sub-range from
                    // a general membership guard like `IF i \in {0, 1, 2, 3}` or `\notin`:
                    // integer range bounds come from `TypeOK` / `Init`, not arbitrary guards!
                    if matches!(op, InfixOp::In)
                        && let ExprKind::Ident(v) = &lhs.kind
                        && var_set.contains(v)
                        && !locals.contains_key(v)
                    {
                        let rich = type_from_set_expr(rhs, v, defs, env, solver);
                        let is_int_range_alias = matches!(
                            &rich,
                            Ty::Alias(a)
                                if env.aliases.get(a).is_some_and(|t| matches!(t, Ty::Range { .. } | Ty::Nat))
                        );
                        if !matches!(rich, Ty::Var(_) | Ty::Range { .. } | Ty::Nat)
                            && !is_int_range_alias
                        {
                            // A smaller function space can restrict Init or a
                            // guard. It cannot replace an invariant's numeric
                            // codomain, even after repeated inference passes.
                            if env.typeok_covered_vars.contains(v)
                                && let (Ty::Map(_, current), Ty::Map(_, proposed)) =
                                    (solver.resolve_head(&lt), &rich)
                                && matches!(&*current, Ty::Range { .. } | Ty::Int | Ty::Nat)
                                && matches!(&**proposed, Ty::Range { .. } | Ty::Nat)
                            {
                                return Ty::Bool;
                            }
                            let u = solver.unify(&lt, &rich);
                            // Membership can constrain a named set's unresolved
                            // payload, including the element carried by None.
                            if matches!(&rhs.kind, ExprKind::Ident(name) if op_sigs.contains_key(name))
                                && let Ty::Set(element) = solver.resolve(&rt)
                                && ty_has_var(&element)
                                && let Some(filled) =
                                    fill_override_vars(&element, &solver.resolve(&u))
                            {
                                solver.unify(&element, &filled);
                            }
                            env.vars.insert(v.clone(), u);
                            return Ty::Bool;
                        }
                    }
                    if !solver.string_enums
                        && let (Ty::Sum(name), Ty::Set(et)) =
                            (solver.resolve_head(&lt), solver.resolve(&rt))
                        && matches!(et.as_ref(), Ty::Tuple(_))
                        && env.find_sum_variant(&name, &et).is_some()
                    {
                        return Ty::Bool;
                    }
                    // Testing an optional value for membership in a set
                    // of its payloads does not make that set optional.
                    if let (Ty::Option(inner), Ty::Set(element)) =
                        (solver.resolve_head(&lt), solver.resolve_head(&rt))
                        && solver.resolve(&inner) == solver.resolve(&element)
                    {
                        return Ty::Bool;
                    }
                    solver.unify(&rt, &Ty::Set(Box::new(lt)));
                    Ty::Bool
                }
                InfixOp::SetMinus => {
                    let elem = solver.fresh();
                    let s = Ty::Set(Box::new(elem));
                    let lu = solver.unify(&lt, &s);
                    let lr = solver.resolve(&lu);
                    let rr = solver.resolve(&rt);
                    // Subtracting `Set<Option<T>>` from `Set<T>` (e.g. `NODE \ exclude` in FlashProtocol)
                    // preserves `Set<T>` rather than widening the result to `Set<Option<T>>`!
                    if let (Ty::Set(le), Ty::Set(re)) = (&lr, &rr)
                        && let Ty::Option(re_in) = re.as_ref()
                        && !matches!(le.as_ref(), Ty::Option(_) | Ty::Var(_))
                    {
                        solver.unify(le, re_in);
                        return solver.resolve(&lu);
                    }
                    solver.unify(&rt, &lu)
                }
                InfixOp::SubsetEq | InfixOp::Cup | InfixOp::Cap => {
                    if matches!(op, InfixOp::Cup) {
                        let lr = solver.resolve(&lt);
                        let rr = solver.resolve(&rt);
                        if let (Ty::Set(le), Ty::Set(re)) = (&lr, &rr) {
                            let peel = |t: &Ty| -> Ty {
                                if let Ty::Alias(a) = t {
                                    env.aliases.get(a).cloned().unwrap_or_else(|| t.clone())
                                } else {
                                    t.clone()
                                }
                            };
                            let lp = peel(le);
                            let rp = peel(re);
                            if lp != rp
                                && matches!(lp, Ty::Int | Ty::Nat | Ty::Range { .. })
                                && matches!(rp, Ty::Int | Ty::Nat | Ty::Range { .. })
                            {
                                return Ty::Set(Box::new(Ty::Int));
                            }
                            if let Some(product) = heterogeneous_product(&lp, &rp, env, solver) {
                                return Ty::Set(Box::new(product));
                            }
                            // Two equal domains are already homogeneous. An unrelated
                            // sum elsewhere in the module cannot change their union.
                            if lp != rp
                                && !(le.is_int_like() && re.is_int_like())
                                && let Some((sn, _)) = env.sums.iter().find(|(sn, _)| {
                                    (matches!(le.as_ref(), Ty::Sum(s) if s == *sn)
                                        || env.find_sum_variant(sn, le).is_some())
                                        && (matches!(re.as_ref(), Ty::Sum(s) if s == *sn)
                                            || env.find_sum_variant(sn, re).is_some())
                                })
                            {
                                return Ty::Set(Box::new(Ty::Sum(sn.clone())));
                            }
                            if (matches!((&lp, &rp), (Ty::Tuple(xs), Ty::Tuple(ys)) if tuples_need_sum(xs, ys, solver)))
                                || matches!(
                                    (&lp, &rp),
                                    (Ty::Sum(_), Ty::Tuple(_)) | (Ty::Tuple(_), Ty::Sum(_))
                                )
                            {
                                let sum_ty = find_or_create_sum_type(le, re, "union", env);
                                return Ty::Set(Box::new(sum_ty));
                            }
                        }
                    }
                    let elem = solver.fresh();
                    let s = Ty::Set(Box::new(elem));
                    let u = solver.unify(&lt, &s);
                    let u = solver.unify(&rt, &u);
                    if matches!(op, InfixOp::SubsetEq) { Ty::Bool } else { u }
                }
                InfixOp::Concat => {
                    let elem = solver.fresh();
                    let s = Ty::Seq(Box::new(elem));
                    let u = solver.unify(&lt, &s);
                    solver.unify(&rt, &u)
                }
                InfixOp::CartProd | InfixOp::GroupedCartProd => {
                    // Match the flat tuple emitted for a product chain. A
                    // set whose elements are tuples remains a single factor.
                    let mut fields = Vec::new();
                    for (factor, ty) in [(lhs, lt), (rhs, rt)] {
                        let elem = solver.fresh();
                        solver.unify(&ty, &Ty::Set(Box::new(elem.clone())));
                        let value = solver.resolve(&elem);
                        if matches!(factor.kind, ExprKind::Infix(InfixOp::CartProd, _, _))
                            && let Ty::Tuple(items) = value
                        {
                            fields.extend(items);
                        } else {
                            fields.push(value);
                        }
                    }
                    Ty::Set(Box::new(Ty::Tuple(fields)))
                }
                InfixOp::LeadsTo | InfixOp::Guarantees => Ty::Temporal,
                InfixOp::MapTo => Ty::Map(Box::new(lt), Box::new(rt)),
                InfixOp::FuncOverride => {
                    // Adding a key to a sequence can produce a sparse function.
                    // A standalone result must keep all keys, even 0 or n + 2.
                    if let (Ty::Map(key, value), Ty::Seq(elem))
                    | (Ty::Seq(elem), Ty::Map(key, value)) =
                        (solver.resolve(&lt), solver.resolve(&rt))
                        && matches!(*key, Ty::Int)
                        && !matches!(&lhs.kind, ExprKind::TupleLit(xs) if xs.is_empty())
                        && !matches!(&rhs.kind, ExprKind::TupleLit(xs) if xs.is_empty())
                    {
                        return Ty::Map(key, Box::new(solver.unify(&value, &elem)));
                    }
                    // Override combines keys but payloads can belong to
                    // disjoint scalar families. Keep both for the selected value.
                    if let (Ty::Map(lk, lv), Ty::Map(rk, rv)) =
                        (solver.resolve(&lt), solver.resolve(&rt))
                        && matches!(
                            (lv.as_ref(), rv.as_ref()),
                            (Ty::Int, Ty::Str) | (Ty::Str, Ty::Int)
                        )
                    {
                        let key = solver.unify(&lk, &rk);
                        let value = find_or_create_sum_type(&lv, &rv, "override_value", env);
                        return Ty::Map(Box::new(key), Box::new(value));
                    }
                    // Override selects between record rows of different shapes
                    // (`(0 :> [.., N |-> 3]) @@ [d \in 1..2 |-> [..]]`).
                    if let (Ty::Map(lk, lv), Ty::Map(rk, rv)) =
                        (solver.resolve(&lt), solver.resolve(&rt))
                        && let (Ty::Struct(a), Ty::Struct(b)) = (lv.as_ref(), rv.as_ref())
                        && a != b
                        && solver.record_rows_are_distinct(a, b, env)
                        && !has_tagged_discriminant(a, b, env, solver)
                    {
                        // `f @@ g` keeps every key of both operands, so the key
                        // type is their union, not one operand's declared range.
                        let lkr = solver.resolve(&lk);
                        let rkr = solver.resolve(&rk);
                        let key = if lkr == rkr {
                            solver.unify(&lk, &rk)
                        } else if lkr.is_int_like() && rkr.is_int_like() {
                            Ty::Int
                        } else {
                            solver.unify(&lk, &rk)
                        };
                        let value = find_or_create_sum_type(&lv, &rv, "override_value", env);
                        solver.record_sum_supersets(&value, env);
                        if let Ty::Sum(name) = &value {
                            solver.join_sum_row_fields(name, env);
                        }
                        return Ty::Map(Box::new(key), Box::new(value));
                    }
                    // `f @@ g` keeps every key of both operands. When one row
                    // literal supplies a key outside the other's declared
                    // range (`0 :> row @@ [d \in 1..2 |-> row]`), unifying the
                    // keys would narrow to `1..=2` and drop key `0`.
                    if let (Ty::Map(lk, lv), Ty::Map(rk, rv)) =
                        (solver.resolve(&lt), solver.resolve(&rt))
                    {
                        let lkr = solver.resolve(&lk);
                        let rkr = solver.resolve(&rk);
                        let key = if lkr.is_int_like() && rkr.is_int_like() && lkr != rkr {
                            Ty::Int
                        } else {
                            solver.unify(&lk, &rk)
                        };
                        let value = solver.unify(&lv, &rv);
                        return Ty::Map(Box::new(key), Box::new(value));
                    }
                    solver.unify(&lt, &rt)
                }
                _ => solver.fresh(),
            }
        }
        ExprKind::Apply { callee, args } => {
            let arg_tys: Vec<Ty> = args
                .iter()
                .map(|a| infer_expr(a, locals, defs, op_sigs, var_set, env, solver))
                .collect();
            if let ExprKind::Ident(fname) = &callee.kind {
                let fname = env
                    .cfg_overrides
                    .get(fname)
                    .filter(|target| {
                        crate::parse::collection_owner(target).is_some()
                            && !defs.contains_key(*target)
                            && !env.cfg_overrides.contains_key(*target)
                    })
                    .unwrap_or(fname);
                let builtin = !defs.contains_key(fname)
                    && !env.cfg_overrides.contains_key(fname)
                    && !locals.contains_key(fname)
                    && !env.consts.contains_key(fname)
                    && !env.vars.contains_key(fname);
                match fname.as_str() {
                    "MapThenFoldSet" if builtin && arg_tys.len() == 5 => return arg_tys[1].clone(),
                    "kSubset" if builtin && arg_tys.len() == 2 => {
                        solver.unify(&arg_tys[0], &Ty::Int);
                        return Ty::Set(Box::new(arg_tys[1].clone()));
                    }
                    "Quantify" if builtin && arg_tys.len() == 2 => return Ty::Int,
                    "SumSet" if builtin && arg_tys.len() == 1 => {
                        solver.unify(&arg_tys[0], &Ty::Set(Box::new(Ty::Int)));
                        return Ty::Int;
                    }
                    "SumFunction" if builtin && arg_tys.len() == 1 => return Ty::Int,
                    "Len" | "Cardinality" if builtin => {
                        if fname == "Len" && arg_tys.len() == 1 {
                            let e = solver.fresh();
                            solver.unify(&arg_tys[0], &Ty::Seq(Box::new(e)));
                        } else if fname == "Cardinality"
                            && arg_tys.len() == 1
                            && !defs.contains_key(fname.as_str())
                        {
                            // `0..Cardinality(N)` is a set. Without this, `N`
                            // stays unbound, defaults to Int, and emit writes
                            // `n.len()`.
                            let elem = solver.fresh();
                            solver.unify(&arg_tys[0], &Ty::Set(Box::new(elem)));
                        }
                        return Ty::Int;
                    }
                    "Permutations"
                        if arg_tys.len() == 1
                            && !defs.contains_key(fname.as_str())
                            && !locals.contains_key(fname)
                            && !env.cfg_overrides.contains_key(fname) =>
                    {
                        // Each permutation is a bijection from the set onto itself.
                        // The .cfg SYMMETRY directive is optional. A model can still
                        // declare helpers for use by other configurations.
                        let elem = solver.fresh();
                        solver.unify(&arg_tys[0], &Ty::Set(Box::new(elem.clone())));
                        let elem = Box::new(solver.resolve(&elem));
                        return Ty::Set(Box::new(Ty::Map(elem.clone(), elem)));
                    }
                    "RandomElement" | "Max" | "Min"
                        if arg_tys.len() == 1 && !defs.contains_key(fname.as_str()) =>
                    {
                        let e = solver.fresh();
                        let s = solver.unify(&arg_tys[0], &Ty::Set(Box::new(e.clone())));
                        return match solver.resolve(&s) {
                            Ty::Set(inner) => *inner,
                            _ => solver.resolve(&e),
                        };
                    }
                    "IsIrreflexive" | "IsReflexive" | "IsSymmetric" | "IsTransitive"
                    | "IsConnected"
                        if arg_tys.len() == 2 =>
                    {
                        let e = solver.fresh();
                        let s = solver.unify(&arg_tys[1], &Ty::Set(Box::new(e.clone())));
                        let elem = match solver.resolve(&s) {
                            Ty::Set(inner) => *inner,
                            _ => solver.resolve(&e),
                        };
                        let rel_ty = Ty::Map(
                            Box::new(Ty::Tuple(vec![elem.clone(), elem])),
                            Box::new(Ty::Bool),
                        );
                        solver.unify(&arg_tys[0], &rel_ty);
                        return Ty::Bool;
                    }
                    "LongestCommonPrefix" if builtin && arg_tys.len() == 1 => {
                        let e = solver.fresh();
                        let s = solver
                            .unify(&arg_tys[0], &Ty::Set(Box::new(Ty::Seq(Box::new(e.clone())))));
                        return match solver.resolve(&s) {
                            Ty::Set(inner) => *inner,
                            _ => Ty::Seq(Box::new(solver.resolve(&e))),
                        };
                    }
                    "TransitiveClosure" if arg_tys.len() == 2 => {
                        let e = solver.fresh();
                        let s = solver.unify(&arg_tys[1], &Ty::Set(Box::new(e.clone())));
                        let elem = match solver.resolve(&s) {
                            Ty::Set(inner) => *inner,
                            _ => solver.resolve(&e),
                        };
                        let rel_ty = Ty::Map(
                            Box::new(Ty::Tuple(vec![elem.clone(), elem])),
                            Box::new(Ty::Bool),
                        );
                        return solver.unify(&arg_tys[0], &rel_ty);
                    }
                    "Transpose" if builtin && arg_tys.len() == 1 => {
                        return arg_tys[0].clone();
                    }
                    "op_powpow" if arg_tys.len() == 2 && !defs.contains_key("op_powpow") => {
                        solver.unify(&arg_tys[0], &Ty::Int);
                        solver.unify(&arg_tys[1], &Ty::Int);
                        return Ty::Int;
                    }
                    "IsStrictPrefix" | "IsPrefix" | "IsSuffix" if builtin && arg_tys.len() == 2 => {
                        let e = solver.fresh();
                        let s0 = solver.unify(&arg_tys[0], &Ty::Seq(Box::new(e)));
                        solver.unify(&arg_tys[1], &s0);
                        return Ty::Bool;
                    }
                    "IsTreeWithRoot" if builtin && arg_tys.len() == 2 => {
                        return Ty::Bool;
                    }
                    "$bag_sum" | "$bag_difference" | "$subbag" if arg_tys.len() == 2 => {
                        let bag = Ty::Map(Box::new(solver.fresh()), Box::new(Ty::Int));
                        let left = solver.unify(&arg_tys[0], &bag);
                        let both = solver.unify(&arg_tys[1], &left);
                        return if fname == "$subbag" { Ty::Bool } else { both };
                    }
                    "IsABag" if arg_tys.len() == 1 && !defs.contains_key(fname.as_str()) => {
                        return Ty::Bool;
                    }
                    "SetToBag" if builtin && arg_tys.len() == 1 => {
                        let e = solver.fresh();
                        let s = solver.unify(&arg_tys[0], &Ty::Set(Box::new(e.clone())));
                        let elem = match solver.resolve(&s) {
                            Ty::Set(inner) => *inner,
                            _ => solver.resolve(&e),
                        };
                        return Ty::Map(Box::new(elem), Box::new(Ty::Int));
                    }
                    "BagToSet" if builtin && arg_tys.len() == 1 => {
                        let e = solver.fresh();
                        let m = solver
                            .unify(&arg_tys[0], &Ty::Map(Box::new(e.clone()), Box::new(Ty::Int)));
                        let elem = match solver.resolve(&m) {
                            Ty::Map(k, _) => *k,
                            _ => solver.resolve(&e),
                        };
                        return Ty::Set(Box::new(elem));
                    }
                    "BagIn" if builtin && arg_tys.len() == 2 => {
                        solver.unify(
                            &arg_tys[1],
                            &Ty::Map(Box::new(arg_tys[0].clone()), Box::new(Ty::Int)),
                        );
                        return Ty::Bool;
                    }
                    "CopiesIn" if builtin && arg_tys.len() == 2 => {
                        solver.unify(
                            &arg_tys[1],
                            &Ty::Map(Box::new(arg_tys[0].clone()), Box::new(Ty::Int)),
                        );
                        return Ty::Int;
                    }
                    "BagAdd" | "BagRemove" if builtin && arg_tys.len() == 2 => {
                        return solver.unify(
                            &arg_tys[0],
                            &Ty::Map(Box::new(arg_tys[1].clone()), Box::new(Ty::Int)),
                        );
                    }
                    "BagCardinality"
                        if arg_tys.len() == 1 && !defs.contains_key(fname.as_str()) =>
                    {
                        let bag = Ty::Map(Box::new(solver.fresh()), Box::new(Ty::Int));
                        solver.unify(&arg_tys[0], &bag);
                        return Ty::Int;
                    }
                    "BagOfAll" if arg_tys.len() == 2 && !defs.contains_key(fname.as_str()) => {
                        let item = solver.fresh();
                        let bag = Ty::Map(Box::new(item.clone()), Box::new(Ty::Int));
                        solver.unify(&arg_tys[1], &bag);
                        let mapped = match &args[0].kind {
                            ExprKind::Lambda { params, body } if params.len() == 1 => {
                                let mut inner = locals.clone();
                                inner.insert(params[0].clone(), solver.resolve(&item));
                                infer_expr(body, &mut inner, defs, op_sigs, var_set, env, solver)
                            }
                            ExprKind::Ident(name)
                                if let Some((params, ret)) = op_sigs.get(name)
                                    && params.len() == 1 =>
                            {
                                solver.unify(&params[0].1, &item);
                                solver.resolve(ret)
                            }
                            _ => solver.fresh(),
                        };
                        return Ty::Map(Box::new(mapped), Box::new(Ty::Int));
                    }
                    "BagUnion" if arg_tys.len() == 1 => {
                        let e = solver.fresh();
                        let bag = Ty::Map(Box::new(e), Box::new(Ty::Int));
                        let s = solver.unify(&arg_tys[0], &Ty::Set(Box::new(bag.clone())));
                        return match solver.resolve(&s) {
                            Ty::Set(inner) => *inner,
                            _ => bag,
                        };
                    }
                    "SubBag" if builtin && arg_tys.len() == 1 => {
                        let bag = Ty::Map(Box::new(solver.fresh()), Box::new(Ty::Int));
                        return Ty::Set(Box::new(solver.unify(&arg_tys[0], &bag)));
                    }
                    "SubBag" if arg_tys.len() == 2 => {
                        let e = solver.fresh();
                        let bag = Ty::Map(Box::new(e), Box::new(Ty::Int));
                        let b0 = solver.unify(&arg_tys[0], &bag);
                        solver.unify(&arg_tys[1], &b0);
                        return Ty::Bool;
                    }
                    "Head" | "Last" if builtin && arg_tys.len() == 1 => {
                        let e = solver.fresh();
                        solver.unify(&arg_tys[0], &Ty::Seq(Box::new(e.clone())));
                        return solver.resolve(&e);
                    }
                    "Tail" | "Front" | "Reverse" if builtin && arg_tys.len() == 1 => {
                        let e = solver.fresh();
                        let s = Ty::Seq(Box::new(e));
                        return solver.unify(&arg_tys[0], &s);
                    }
                    "Snoc" | "Cons" if builtin && arg_tys.len() == 2 => {
                        let s = Ty::Seq(Box::new(arg_tys[0].clone()));
                        return solver.unify(&arg_tys[1], &s);
                    }
                    "Contains" if builtin && arg_tys.len() == 2 => {
                        solver.unify(&arg_tys[0], &Ty::Seq(Box::new(arg_tys[1].clone())));
                        return Ty::Bool;
                    }
                    "InsertAt" if builtin && arg_tys.len() == 3 => {
                        solver.unify(&arg_tys[1], &Ty::Int);
                        return solver.unify(&arg_tys[0], &Ty::Seq(Box::new(arg_tys[2].clone())));
                    }
                    "Append" if builtin && arg_tys.len() == 2 => {
                        let s = Ty::Seq(Box::new(arg_tys[1].clone()));
                        return solver.unify(&arg_tys[0], &s);
                    }
                    "SubSeq" if builtin && arg_tys.len() == 3 => {
                        let e = solver.fresh();
                        solver.unify(&arg_tys[1], &Ty::Int);
                        solver.unify(&arg_tys[2], &Ty::Int);
                        return solver.unify(&arg_tys[0], &Ty::Seq(Box::new(e)));
                    }
                    "SetToSortSeq" | "SortSeq" if builtin && arg_tys.len() == 2 => {
                        let item = solver.fresh();
                        let collection = if fname == "SortSeq" {
                            Ty::Seq(Box::new(item.clone()))
                        } else {
                            Ty::Set(Box::new(item.clone()))
                        };
                        let ty = solver.unify(&arg_tys[0], &collection);
                        let item = match solver.resolve(&ty) {
                            Ty::Set(ty) | Ty::Seq(ty) => *ty,
                            _ => solver.resolve(&item),
                        };
                        if let ExprKind::Lambda { params, body } = &args[1].kind
                            && params.len() == 2
                        {
                            let mut inner = locals.clone();
                            for param in params {
                                inner.insert(param.clone(), item.clone());
                            }
                            let result =
                                infer_expr(body, &mut inner, defs, op_sigs, var_set, env, solver);
                            solver.unify(&result, &Ty::Bool);
                        }
                        if let ExprKind::Ident(name) = &args[1].kind
                            && let Some((params, ret)) = op_sigs.get(name)
                            && params.len() == 2
                        {
                            for (_, ty) in params {
                                solver.unify(ty, &item);
                            }
                            solver.unify(ret, &Ty::Bool);
                        }
                        return Ty::Seq(Box::new(item));
                    }
                    "SelectSeq" | "SelectInSeq" | "SelectLastInSeq"
                        if builtin && arg_tys.len() == 2 =>
                    {
                        let return_index = fname != "SelectSeq";
                        let e = solver.fresh();
                        let seq_ty = solver.unify(&arg_tys[0], &Ty::Seq(Box::new(e.clone())));
                        let elem = match solver.resolve(&seq_ty) {
                            Ty::Seq(inner) => *inner,
                            _ => solver.resolve(&e),
                        };
                        // If 2nd arg is a LAMBDA `LAMBDA p: ...`, bind `p` to `elem` and infer body!
                        if let ExprKind::Lambda { params, body } = &args[1].kind
                            && params.len() == 1
                        {
                            let mut inner = locals.clone();
                            inner.insert(params[0].clone(), elem.clone());
                            let bt =
                                infer_expr(body, &mut inner, defs, op_sigs, var_set, env, solver);
                            solver.unify(&bt, &Ty::Bool);
                        }
                        // If 2nd arg is a predicate operator name (`read`), unify its param with elem!
                        if let ExprKind::Ident(pred_name) = &args[1].kind
                            && let Some((params, ret)) = op_sigs.get(pred_name)
                        {
                            if let Some((_, pt)) = params.first() {
                                solver.unify(pt, &elem);
                            }
                            solver.unify(ret, &Ty::Bool);
                        }
                        if return_index {
                            return Ty::Int;
                        }
                        return seq_ty;
                    }
                    "Seq" | "BoundedSeq"
                        if builtin
                            && matches!(
                                (fname.as_str(), arg_tys.len()),
                                ("Seq", 1) | ("BoundedSeq", 2)
                            ) =>
                    {
                        if let Some(bound) = arg_tys.get(1) {
                            solver.unify(bound, &Ty::Int);
                        }
                        let e = solver.fresh();
                        solver.unify(&arg_tys[0], &Ty::Set(Box::new(e.clone())));
                        return Ty::Set(Box::new(Ty::Seq(Box::new(solver.resolve(&e)))));
                    }
                    "TLCEval" if arg_tys.len() == 1 => return arg_tys[0].clone(),
                    "Assert" if arg_tys.len() == 2 => {
                        solver.unify(&arg_tys[0], &Ty::Bool);
                        return Ty::Bool;
                    }
                    "IsFiniteSet"
                    | "PrintT"
                    | "IsDyadicRational"
                    | "JsonSerialize"
                    | "TLCSet"
                    | "IsInjective"
                    | "IsStrictlyTotallyOrderedUnder" => {
                        return Ty::Bool;
                    }
                    "Restrict" if builtin && arg_tys.len() == 2 => {
                        if let Some(elem) = solver.resolve(&arg_tys[0]).indexed_element() {
                            return Ty::Map(Box::new(Ty::Int), Box::new(elem));
                        }
                        return arg_tys[0].clone();
                    }
                    "IsRestriction" if builtin && arg_tys.len() == 2 => return Ty::Bool,
                    "AntiFunction" | "Inverse"
                        if builtin
                            && ((fname == "AntiFunction" && arg_tys.len() == 1)
                                || (fname == "Inverse" && arg_tys.len() == 3)) =>
                    {
                        if let Some(elem) = solver.resolve(&arg_tys[0]).indexed_element() {
                            return Ty::Map(Box::new(elem), Box::new(Ty::Int));
                        }
                        let k = solver.fresh();
                        let v = solver.fresh();
                        solver
                            .unify(&arg_tys[0], &Ty::Map(Box::new(k.clone()), Box::new(v.clone())));
                        return Ty::Map(Box::new(solver.resolve(&v)), Box::new(solver.resolve(&k)));
                    }
                    "ToString" if arg_tys.len() == 1 && !defs.contains_key("ToString") => {
                        return Ty::Str;
                    }
                    "Print" if arg_tys.len() == 2 => return arg_tys[1].clone(),
                    "Half" if builtin && arg_tys.len() == 1 => {
                        let dr = Ty::Tuple(vec![Ty::Int, Ty::Int]);
                        solver.unify(&arg_tys[0], &dr);
                        return dr;
                    }
                    "Add" if builtin && arg_tys.len() == 2 => {
                        let dr = Ty::Tuple(vec![Ty::Int, Ty::Int]);
                        solver.unify(&arg_tys[0], &dr);
                        solver.unify(&arg_tys[1], &dr);
                        return dr;
                    }
                    "RemoveAt" if arg_tys.len() == 2 && !defs.contains_key("RemoveAt") => {
                        let e = solver.fresh();
                        let st = solver.unify(&arg_tys[0], &Ty::Seq(Box::new(e)));
                        solver.unify(&arg_tys[1], &Ty::Int);
                        return st;
                    }
                    "FoldFunction" | "FoldSeq" | "FoldLeft" | "FoldRight"
                        if builtin && arg_tys.len() == 3 && !defs.contains_key(fname.as_str()) =>
                    {
                        // FoldLeft(op, base, seq) calls op(acc, elem); the others
                        // call op(elem, acc). FoldRight takes its sequence second.
                        let (base_idx, seq_idx) =
                            if fname == "FoldRight" { (2, 1) } else { (1, 2) };
                        let acc_ty = solver.resolve(&arg_tys[base_idx]);
                        if let ExprKind::Lambda { params, body } = &args[0].kind
                            && params.len() == 2
                        {
                            let elem_ty = match solver.resolve(&arg_tys[seq_idx]) {
                                Ty::Seq(et) => *et,
                                Ty::Map(_, vt) => *vt,
                                _ => solver.fresh(),
                            };
                            let (acc_param, elem_param) = if fname == "FoldLeft" {
                                (&params[0], &params[1])
                            } else {
                                (&params[1], &params[0])
                            };
                            let mut inner = locals.clone();
                            inner.insert(elem_param.clone(), elem_ty);
                            inner.insert(acc_param.clone(), acc_ty.clone());
                            let bt =
                                infer_expr(body, &mut inner, defs, op_sigs, var_set, env, solver);
                            return solver.unify(&acc_ty, &bt);
                        }
                        return acc_ty;
                    }
                    _ => {
                        let eff_name = env.cfg_overrides.get(fname).unwrap_or(fname).clone();
                        // For polymorphic structural-subtyping helpers (`pureChannel`, `seq2set`,
                        // `hasMatchLink`), inline with the actual argument types rather than
                        // unifying into one monomorphic signature!
                        if env.polymorphic_ops.contains(&eff_name)
                            && let Some(d) = defs.get(&eff_name)
                            && d.params.len() == args.len()
                        {
                            let mut poly_locals: HashMap<String, Ty> = d
                                .params
                                .iter()
                                .zip(arg_tys.iter())
                                .map(|(p, at)| (p.name.clone(), at.clone()))
                                .collect();
                            return infer_expr(
                                &d.body,
                                &mut poly_locals,
                                defs,
                                op_sigs,
                                var_set,
                                env,
                                solver,
                            );
                        }
                        if let Some((params, ret)) = op_sigs.get(&eff_name) {
                            for (i, ((_, pt), at)) in params.iter().zip(&arg_tys).enumerate() {
                                if let Ty::Var(id) = pt
                                    && let ExprKind::Ident(name) = &args[i].kind
                                    && env.sentinels.contains_key(name)
                                    && !locals.contains_key(name)
                                {
                                    solver.sentinel_params.insert(*id);
                                }
                                if matches!(solver.resolve_head(at), Ty::Int) {
                                    solver
                                        .signed_args
                                        .entry(eff_name.clone())
                                        .or_default()
                                        .insert(i);
                                }
                                let rpt = solver.resolve(pt);
                                let rat = solver.resolve(at);
                                if !solver.string_enums
                                    && let Ty::Atom(atom) = &rat
                                    && defs.get(&eff_name).is_some_and(|d| {
                                        matches!(d.body.kind, ExprKind::RecordLit(_))
                                    })
                                {
                                    solver
                                        .atom_args
                                        .entry((eff_name.clone(), i))
                                        .or_default()
                                        .insert(atom.clone());
                                }
                                if !solver.string_enums && rat == Ty::Str {
                                    solver
                                        .string_args
                                        .entry(eff_name.clone())
                                        .or_default()
                                        .insert(i);
                                }
                                // If the callee's parameter is already a concrete tuple variant of
                                // a caller's mixed-arity tuple sum (e.g. MCBoundedCollection's
                                // Insert(x) guarded by Len(x) # 2), keep the narrower tuple type so
                                // the emitter unwraps at the guarded call site without widening
                                // state collections like databaseResult. Do not apply this to
                                // record/scalar sums (e.g. DurableHandles' ReplyMsg(k.echo.pid)),
                                // where an unguarded caller passes the whole sum and unwrapping at
                                // the call site aborts on other variants at runtime.
                                if let Ty::Sum(sn) = &rat
                                    && matches!(rpt, Ty::Tuple(_))
                                    && env.find_sum_variant(sn, &rpt).is_some()
                                {
                                    continue;
                                }
                                // A lookup helper demands a concrete key. Project a mixed
                                // field at this call, not when copying the field to storage.
                                if let (Ty::Atom(_), Ty::Sum(sum)) = (&rpt, &rat)
                                    && env.find_sum_variant(sum, &rpt).is_some()
                                    && env.find_sum_variant(sum, &Ty::Str).is_some()
                                    && defs.get(&eff_name).is_some_and(|d| lookup_key(d, i))
                                {
                                    continue;
                                }
                                let unified = solver.unify(pt, at);
                                // A lookup like m[slot.owner] can infer an
                                // optional key before a call supplies m. Keep
                                // the caller's concrete domain and unwrap at
                                // the lookup, where a missing owner is an error.
                                if let Ty::Var(id) = pt
                                    && let Ty::Map(key, value) = solver.resolve_head(pt)
                                    && let Ty::Option(inner) = key.as_ref()
                                    && let Ty::Map(actual, _) = &unified
                                    && inner == actual
                                {
                                    solver.bind(*id, Ty::Map(actual.clone(), value));
                                }
                            }
                            return ret.clone();
                        }
                    }
                }
            }
            solver.fresh()
        }
        ExprKind::Quant { bounds, body, .. } => {
            let mut inner_locals = locals.clone();
            bind_quant_bounds(bounds, &mut inner_locals, defs, op_sigs, var_set, env, solver);
            infer_expr(body, &mut inner_locals, defs, op_sigs, var_set, env, solver);
            Ty::Bool
        }
        ExprKind::UnboundedQuant { vars, body, .. } => {
            let mut inner_locals = locals.clone();
            for v in vars {
                inner_locals.insert(v.clone(), solver.fresh());
            }
            infer_expr(body, &mut inner_locals, defs, op_sigs, var_set, env, solver);
            Ty::Bool
        }
        ExprKind::TemporalQuant { vars, body, .. } => {
            let mut inner_locals = locals.clone();
            let mut domain_tys: HashMap<String, Ty> = HashMap::new();
            collect_temporal_var_domains(body, vars, defs, env, solver, &mut domain_tys, 0);
            for v in vars {
                let ty = domain_tys.remove(v).unwrap_or_else(|| solver.fresh());
                inner_locals.insert(v.clone(), ty);
            }
            infer_expr(body, &mut inner_locals, defs, op_sigs, var_set, env, solver);
            for v in vars {
                let resolved = solver.resolve(&inner_locals[v]);
                let key = (expr.span.start, v.clone());
                let merged = if let Some(prev) = env.temporal_var_tys.get(&key).cloned() {
                    solver.unify(&prev, &resolved)
                } else {
                    resolved
                };
                env.temporal_var_tys.insert(key, merged);
            }
            Ty::Temporal
        }
        ExprKind::Choose { pat, domain, body } => {
            let mut inner_locals = locals.clone();
            let elem_ty = if let Some(d) = domain {
                if matches!(d.kind, ExprKind::FuncSet { .. }) {
                    let s = infer_expr(d, locals, defs, op_sigs, var_set, env, solver);
                    let e = solver.fresh();
                    solver.unify(&s, &Ty::Set(Box::new(e.clone())));
                    solver.resolve(&e)
                } else {
                    let dt = type_from_set_expr(d, "choose", defs, env, solver);
                    if matches!(dt, Ty::Var(_)) {
                        let s = infer_expr(d, locals, defs, op_sigs, var_set, env, solver);
                        let e = solver.fresh();
                        solver.unify(&s, &Ty::Set(Box::new(e.clone())));
                        solver.resolve(&e)
                    } else {
                        dt
                    }
                }
            } else {
                solver.fresh()
            };
            bind_pat(pat, &elem_ty, &mut inner_locals, solver);
            infer_expr(body, &mut inner_locals, defs, op_sigs, var_set, env, solver);
            solver.resolve(&elem_ty)
        }
        ExprKind::If { cond, then_br, else_br } => {
            let ct = infer_expr(cond, locals, defs, op_sigs, var_set, env, solver);
            solver.unify(&ct, &Ty::Bool);
            let tt = infer_expr(then_br, locals, defs, op_sigs, var_set, env, solver);
            let et = infer_expr(else_br, locals, defs, op_sigs, var_set, env, solver);
            let r1 = solver.resolve(&tt);
            let r2 = solver.resolve(&et);
            if matches!(
                (&r1, &r2),
                (Ty::Struct(_), Ty::Bool | Ty::Int) | (Ty::Bool | Ty::Int, Ty::Struct(_))
            ) {
                let sum = find_or_create_sum_type(&r1, &r2, "conditional", env);
                solver.record_sum_supersets(&sum, env);
                return sum;
            }
            // A condition can select between two record layouts (configured
            // drive trees, tables whose rows carry different fields). Their
            // field names decide the variant, so keep both shapes in a sum
            // instead of silently dropping the second one. A string tag is
            // still lowered to a tagged enum by the clash pass.
            if let (Ty::Struct(a), Ty::Struct(b)) = (&r1, &r2)
                && a != b
                && solver.record_rows_are_distinct(a, b, env)
                && !has_tagged_discriminant(a, b, env, solver)
            {
                let sum = find_or_create_sum_type(&r1, &r2, "conditional", env);
                solver.record_sum_supersets(&sum, env);
                if let Ty::Sum(name) = &sum {
                    solver.join_sum_row_fields(name, env);
                }
                return sum;
            }
            if let (Ty::Sum(s1), Ty::Sum(s2)) = (&r1, &r2)
                && s1 != s2
            {
                let sum = find_or_create_sum_type(&r1, &r2, "conditional", env);
                solver.record_sum_supersets(&sum, env);
                return sum;
            }
            // Joining `Option<A>` with an incompatible non-Option branch `B` (e.g.
            // `IF t.slot = global THEN t.node ELSE t.slot` where `t.node: Option<Node>` and
            // `t.slot: SlotVal`) needs `Option<Sum(A, B)>` so neither payload is dropped.
            if let Some((opt_in, other)) = match (&r1, &r2) {
                (Ty::Option(a), b) if !matches!(b, Ty::Option(_) | Ty::Var(_) | Ty::Unknown(_)) => {
                    Some((a.as_ref(), b))
                }
                (a, Ty::Option(b)) if !matches!(a, Ty::Option(_) | Ty::Var(_) | Ty::Unknown(_)) => {
                    Some((b.as_ref(), a))
                }
                _ => None,
            } {
                let disjoint = !matches!(opt_in, Ty::Var(_) | Ty::Unknown(_))
                    && opt_in != other
                    && !(opt_in.is_int_like() && other.is_int_like())
                    && !matches!(other, Ty::Sum(sn) if env.find_sum_variant(sn, opt_in).is_some())
                    && !matches!(opt_in, Ty::Sum(sn) if env.find_sum_variant(sn, other).is_some())
                    && matches!(
                        (opt_in, other),
                        (
                            Ty::Atom(_),
                            Ty::Sum(_)
                                | Ty::Atom(_)
                                | Ty::Alias(_)
                                | Ty::Int
                                | Ty::Nat
                                | Ty::Range { .. }
                                | Ty::Struct(_)
                        ) | (
                            Ty::Sum(_)
                                | Ty::Alias(_)
                                | Ty::Int
                                | Ty::Nat
                                | Ty::Range { .. }
                                | Ty::Struct(_),
                            Ty::Atom(_)
                        )
                    );
                if disjoint {
                    let sum = find_or_create_sum_type(opt_in, other, "conditional", env);
                    solver.record_sum_supersets(&sum, env);
                    return Ty::Option(Box::new(sum));
                }
            }
            // Joining `Set<A>` with `Set<B>` where `A` and `B` are disjoint concrete domains
            // (e.g. `IF IsReplicated(sid) THEN Slot \ VSlotsOf(sid) ELSE Node \ VSlotsOf(sid)`)
            // needs `Set<Sum(A, B)>` rather than dropping the second domain.
            if let (Ty::Set(a), Ty::Set(b)) = (&r1, &r2)
                && a != b
                && !matches!(a.as_ref(), Ty::Var(_) | Ty::Unknown(_))
                && !matches!(b.as_ref(), Ty::Var(_) | Ty::Unknown(_))
                && !(a.is_int_like() && b.is_int_like())
                && matches!(
                    (a.as_ref(), b.as_ref()),
                    (
                        Ty::Atom(_),
                        Ty::Atom(_)
                            | Ty::Alias(_)
                            | Ty::Int
                            | Ty::Nat
                            | Ty::Range { .. }
                            | Ty::Struct(_)
                            | Ty::Sum(_)
                    ) | (
                        Ty::Alias(_)
                            | Ty::Int
                            | Ty::Nat
                            | Ty::Range { .. }
                            | Ty::Struct(_)
                            | Ty::Sum(_),
                        Ty::Atom(_)
                    )
                )
            {
                let sum = find_or_create_sum_type(a, b, "conditional", env);
                solver.record_sum_supersets(&sum, env);
                return Ty::Set(Box::new(sum));
            }
            // An unbound parameter may be a model value at its call
            // sites. Avoid fixing it to the other arm before those calls
            // have been seen. Keep the result independent until then.
            let payload = |t: &Ty| t.is_int_like() || matches!(t, Ty::Struct(_));
            for (branch, ty, other) in [(then_br, &r1, &r2), (else_br, &r2, &r1)] {
                if matches!(ty, Ty::Atom(_)) && payload(other) {
                    let mut left = r1.clone();
                    let mut right = r2.clone();
                    widen_inferred_numbers(&mut left, &env.aliases);
                    widen_inferred_numbers(&mut right, &env.aliases);
                    return find_or_create_sum_type(&left, &right, "conditional", env);
                }
                if solver.pass == 0
                    && !env.atom_types.is_empty()
                    && matches!(ty, Ty::Var(_))
                    && matches!(&branch.kind, ExprKind::Ident(n) if locals.contains_key(n))
                    && payload(other)
                {
                    return solver.fresh();
                }
            }
            // `IF r > 0 THEN <<Leader(r), r>> ELSE <<>>` -> `Option<(N, Int)>`!
            let has_empty_tuple_sentinel = env.sentinels.keys().any(|s| {
                defs.get(s).is_some_and(
                    |d| matches!(&d.body.kind, ExprKind::TupleLit(ys) if ys.is_empty()),
                )
            });
            if matches!(&else_br.kind, ExprKind::TupleLit(xs) if xs.is_empty()) {
                if matches!(&r1, Ty::Tuple(ts) if ts.len() >= 2) {
                    return Ty::Option(Box::new(r1));
                }
                if has_empty_tuple_sentinel && matches!(&r1, Ty::Option(_) | Ty::Var(_)) {
                    return r1;
                }
            }
            if matches!(&then_br.kind, ExprKind::TupleLit(xs) if xs.is_empty()) {
                if matches!(&r2, Ty::Tuple(ts) if ts.len() >= 2) {
                    return Ty::Option(Box::new(r2));
                }
                if has_empty_tuple_sentinel && matches!(&r2, Ty::Option(_) | Ty::Var(_)) {
                    return r2;
                }
            }
            // Record-projection fallback: `IF m.type = "tok" THEN [type |-> "tok", ...] ELSE m`
            // (e.g. `EWD998ChanInbox` stripping `src`/`vc` fields from `m`): don't unify the
            // input `m` with the narrower `TaggedEnum` output!
            if let ExprKind::Infix(InfixOp::Eq, lhs_c, rhs_c) = &cond.kind
                && let ExprKind::FieldAccess(base_c, _) = &lhs_c.kind
                && matches!(rhs_c.kind, ExprKind::Str(_))
                && matches!(else_br.kind, ExprKind::Ident(_) | ExprKind::FuncApply { .. })
                && matches!(base_c.kind, ExprKind::Ident(_) | ExprKind::FuncApply { .. })
                && matches!(&r1, Ty::TaggedEnum(_))
            {
                return r1;
            }
            solver.unify(&tt, &et)
        }
        ExprKind::Case { arms, other } => {
            let mut res = solver.fresh();
            for (g, v) in arms {
                let gt = infer_expr(g, locals, defs, op_sigs, var_set, env, solver);
                solver.unify(&gt, &Ty::Bool);
                let vt = infer_expr(v, locals, defs, op_sigs, var_set, env, solver);
                res = solver.unify(&res, &vt);
            }
            if let Some(o) = other {
                let ot = infer_expr(o, locals, defs, op_sigs, var_set, env, solver);
                res = solver.unify(&res, &ot);
            }
            res
        }
        ExprKind::Let { defs: ldefs, body } => {
            let mut inner_locals = locals.clone();
            for ld in ldefs {
                if ld.params.is_empty() {
                    let lt = infer_expr(
                        &ld.body,
                        &mut inner_locals,
                        defs,
                        op_sigs,
                        var_set,
                        env,
                        solver,
                    );
                    inner_locals.insert(ld.name.clone(), lt);
                }
            }
            infer_expr(body, &mut inner_locals, defs, op_sigs, var_set, env, solver)
        }
        ExprKind::SetLit(items) => {
            let mut elem = solver.fresh();
            for it in items {
                let t = infer_expr(it, locals, defs, op_sigs, var_set, env, solver);
                elem = solver.unify(&elem, &t);
            }
            Ty::Set(Box::new(solver.resolve(&elem)))
        }
        ExprKind::SetFilter { bound, filter } => {
            let mut inner = locals.clone();
            let elem_ty = bind_one_bound(bound, &mut inner, defs, op_sigs, var_set, env, solver);
            infer_expr(filter, &mut inner, defs, op_sigs, var_set, env, solver);
            Ty::Set(Box::new(elem_ty))
        }
        ExprKind::SetMap { expr: body, bounds } => {
            let mut inner = locals.clone();
            bind_quant_bounds(bounds, &mut inner, defs, op_sigs, var_set, env, solver);
            let et = infer_expr(body, &mut inner, defs, op_sigs, var_set, env, solver);
            Ty::Set(Box::new(et))
        }
        ExprKind::FuncLit { bounds, body } => {
            let mut inner = locals.clone();
            let mut key_tys = Vec::new();
            for b in bounds {
                let kt = bind_one_bound(b, &mut inner, defs, op_sigs, var_set, env, solver);
                for _ in &b.pats {
                    key_tys.push(kt.clone());
                }
            }
            let kty = if key_tys.len() == 1 { key_tys.remove(0) } else { Ty::Tuple(key_tys) };
            // `[x \in {} |-> {}]` is the empty function with an empty set body:
            // TLC never evaluates the body, so `{}` states no element type for
            // the range either. Let each consumer supply the range, as it
            // already supplies the empty key domain.
            let empty_domain = matches!(
                bounds.as_slice(),
                [b] if matches!(&b.domain.kind, ExprKind::SetLit(xs) if xs.is_empty())
            );
            if empty_domain && matches!(&body.kind, ExprKind::SetLit(xs) if xs.is_empty()) {
                return Ty::Map(Box::new(kty), Box::new(solver.fresh()));
            }
            let vt = infer_expr(body, &mut inner, defs, op_sigs, var_set, env, solver);
            Ty::Map(Box::new(kty), Box::new(vt))
        }
        ExprKind::FuncSet { domain, codomain } => {
            let k = if matches!(
                &domain.kind,
                ExprKind::Infix(InfixOp::Range, lo, _) if matches!(lo.kind, ExprKind::Int(0))
            ) {
                Ty::Range { lo: "0".into(), hi: "__zseq__".into(), inclusive: true }
            } else if let ExprKind::Ident(p) = &domain.kind
                && let Some(lt) = locals.get(p)
            {
                let elem = solver.fresh();
                solver.unify(lt, &Ty::Set(Box::new(elem.clone())));
                solver.resolve(&elem)
            } else {
                type_from_set_expr(domain, "key", defs, env, solver)
            };
            let v = if let ExprKind::Ident(p) = &codomain.kind
                && let Some(lt) = locals.get(p)
            {
                let elem = solver.fresh();
                solver.unify(lt, &Ty::Set(Box::new(elem.clone())));
                solver.resolve(&elem)
            } else {
                type_from_set_expr(codomain, "val", defs, env, solver)
            };
            // `[1..Cardinality(S) -> S]` / `[1..Len(s) -> S]` is a TLA+ sequence set!
            if matches!(
                &domain.kind,
                ExprKind::Infix(InfixOp::Range, lo, hi)
                    if matches!(lo.kind, ExprKind::Int(1))
                        && matches!(
                            &hi.kind,
                            ExprKind::Apply { callee, .. }
                                if matches!(&callee.kind, ExprKind::Ident(f) if matches!(f.as_str(), "Cardinality" | "Len") && !defs.contains_key(f) && !env.cfg_overrides.contains_key(f))
                        )
            ) {
                return Ty::Set(Box::new(Ty::Seq(Box::new(v))));
            }
            Ty::Set(Box::new(Ty::Map(Box::new(k), Box::new(v))))
        }
        ExprKind::FuncApply { base, args } => {
            let bt = infer_expr(base, locals, defs, op_sigs, var_set, env, solver);
            let ats: Vec<Ty> = args
                .iter()
                .map(|a| infer_expr(a, locals, defs, op_sigs, var_set, env, solver))
                .collect();
            let resolved_base = solver.resolve(&bt);
            match resolved_base {
                Ty::Seq(et) => *et,
                Ty::Struct(sname)
                    if args.len() == 1 && matches!(&args[0].kind, ExprKind::Str(_)) =>
                {
                    if let ExprKind::Str(field) = &args[0].kind
                        && let Some(sd) = env.structs.get(&sname)
                        && let Some((_, fty)) = sd.fields.iter().find(|(k, _)| k == field)
                    {
                        return fty.clone();
                    }
                    solver.fresh()
                }
                Ty::Struct(sname) if args.len() == 1 => {
                    let Some(mut sd) = env.structs.get(&sname).cloned() else {
                        return solver.fresh();
                    };
                    for (_, t) in &mut sd.fields {
                        *t = solver.resolve(t);
                    }
                    // A computed key can select any field. If all fields are
                    // sets and their concrete element types agree, use that
                    // common type for any empty siblings in the record.
                    if let Some(known) = sd.fields.iter().find_map(|(_, t)| match t {
                        Ty::Set(elem) if !ty_has_var(elem) => Some(t),
                        _ => None,
                    }) && sd.fields.iter().all(|(_, t)| {
                        t == known || matches!(t, Ty::Set(elem) if matches!(**elem, Ty::Var(_)))
                    }) {
                        for (_, field) in &sd.fields {
                            solver.unify(field, known);
                        }
                        return known.clone();
                    }
                    sd.projected_type().unwrap_or_else(|| solver.fresh())
                }
                Ty::Tuple(ts) => {
                    if args.len() == 1
                        && let ExprKind::Int(idx) = args[0].kind
                        && idx >= 1
                        && (idx as usize) <= ts.len()
                    {
                        return ts[(idx - 1) as usize].clone();
                    }
                    if args.len() == 1 && !ts.is_empty() && ts.iter().all(|t| t == &ts[0]) {
                        return ts[0].clone();
                    }
                    // A computed index into rows of unequal length still
                    // selects a sequence if every row has the same element
                    // type. Empty rows take that type from their siblings.
                    if args.len() == 1
                        && let Some(elem) =
                            ts.iter().filter_map(Ty::indexed_element).find(|t| !ty_has_var(t))
                        && ts.iter().all(|row| {
                            row.indexed_element()
                                .is_some_and(|t| t == elem || matches!(t, Ty::Var(_)))
                        })
                    {
                        let row = Ty::Seq(Box::new(elem));
                        solver.unify(&bt, &Ty::Seq(Box::new(row.clone())));
                        return row;
                    }
                    solver.fresh()
                }
                Ty::Sum(sn)
                    if args.len() == 1
                        && let ExprKind::Int(idx) = args[0].kind
                        && idx >= 1 =>
                {
                    let i = (idx - 1) as usize;
                    let mut found: Option<Ty> = None;
                    let mut conflict = false;
                    if let Some(sd) = env.sums.get(&sn) {
                        for (_, vty) in &sd.variants {
                            let elem = match vty {
                                Ty::Tuple(ts) => ts.get(i).cloned(),
                                Ty::Seq(et) if i == 0 => Some((**et).clone()),
                                _ => None,
                            };
                            if let Some(et) = elem {
                                match &found {
                                    None => found = Some(et),
                                    Some(prev) if prev == &et => {}
                                    Some(_) => {
                                        conflict = true;
                                        break;
                                    }
                                }
                            }
                        }
                    }
                    if conflict { solver.fresh() } else { found.unwrap_or_else(|| solver.fresh()) }
                }
                Ty::Option(inner) => match inner.as_ref() {
                    Ty::Tuple(ts)
                        if args.len() == 1
                            && let ExprKind::Int(idx) = args[0].kind
                            && idx >= 1
                            && (idx as usize) <= ts.len() =>
                    {
                        ts[(idx - 1) as usize].clone()
                    }
                    Ty::Seq(et) => (**et).clone(),
                    Ty::Sum(sn)
                        if args.len() == 1
                            && let ExprKind::Int(idx) = args[0].kind
                            && idx >= 1 =>
                    {
                        let i = (idx - 1) as usize;
                        env.sums
                            .get(sn)
                            .and_then(|sd| {
                                sd.variants.iter().find_map(|(_, vty)| match vty {
                                    Ty::Tuple(ts) => ts.get(i).cloned(),
                                    Ty::Seq(et) if i == 0 => Some((**et).clone()),
                                    _ => None,
                                })
                            })
                            .unwrap_or_else(|| solver.fresh())
                    }
                    _ => solver.fresh(),
                },
                // A record projection can copy a field before its source
                // parameter is known. Let the first pass discover call-site
                // types before interpreting a dynamic index as map evidence.
                Ty::Var(_)
                    if solver.pass == 0
                        && args.len() == 1
                        && matches!(base.kind, ExprKind::FieldAccess(..)) =>
                {
                    solver.fresh()
                }
                // Defer assuming `Map` when `base` is an unresolved parameter indexed by a small
                // integer literal (`p[1]`, `p[2]`) on early passes so call-site `Tuple` wins!
                Ty::Var(_)
                    if solver.pass < 4
                        && args.len() == 1
                        && matches!(args[0].kind, ExprKind::Int(1..=4)) =>
                {
                    solver.fresh()
                }
                // `r["field"]` reads a record field just as `r.field` does. When the
                // base is still unresolved, defer assuming a string-keyed map so a
                // record literal discovered later in the pass can supply its layout.
                Ty::Var(_) if args.len() == 1 && matches!(args[0].kind, ExprKind::Str(_)) => {
                    solver.fresh()
                }
                Ty::Map(mk, mv) => {
                    let kty = if ats.len() == 1 { ats[0].clone() } else { Ty::Tuple(ats) };
                    let rk = solver.resolve(&kty);
                    let rmk = solver.resolve(&mk);
                    let has_sum_over_non_sum = match (&rk, &rmk) {
                        (Ty::Sum(_), other) if !matches!(other, Ty::Sum(_) | Ty::Var(_)) => true,
                        (Ty::Tuple(xs), Ty::Tuple(ys)) if xs.len() == ys.len() => {
                            xs.iter().zip(ys).any(|(x, y)| {
                                matches!(solver.resolve(x), Ty::Sum(_))
                                    && !matches!(solver.resolve(y), Ty::Sum(_) | Ty::Var(_))
                            })
                        }
                        _ => false,
                    };
                    if !has_sum_over_non_sum && !solver.atom_key_variant(env, &rmk, &rk) {
                        solver.unify(&mk, &kty);
                    }
                    *mv
                }
                _ => {
                    let kty = if ats.len() == 1 { ats[0].clone() } else { Ty::Tuple(ats) };
                    let vty = solver.fresh();
                    solver.unify(&bt, &Ty::Map(Box::new(kty), Box::new(vty.clone())));
                    solver.resolve(&vty)
                }
            }
        }
        ExprKind::RecordLit(fields) => {
            let field_tys: Vec<(String, Ty)> = fields
                .iter()
                .map(|(k, v)| {
                    (k.clone(), infer_expr(v, locals, defs, op_sigs, var_set, env, solver))
                })
                .collect();
            if let Some((te, variant)) = env.match_tagged_record(fields) {
                // A constructor used only through inlined calls can still
                // have unconstrained formal parameters. The matched variant
                // supplies the field type, just as a struct literal does, so
                // a parameter seen only inside `[type |-> "t", dst |-> dst]`
                // is typed by the variant it was promoted into.
                let ename = te.name.clone();
                let vtag = variant.tla_tag.clone();
                let vfields = variant.fields.clone();
                for (fk, ft) in &vfields {
                    // Another enum may reuse this tag with a different payload
                    // domain (e.g. two conflict records both tagged "delta").
                    // Unifying would pick one domain arbitrarily.
                    let ambiguous = env.tagged_enums.values().any(|other| {
                        other.name != ename
                            && other.variants.iter().any(|v| {
                                v.tla_tag == vtag
                                    && v.fields.iter().any(|(k, t)| k == fk && t != ft)
                            })
                    });
                    if ambiguous {
                        continue;
                    }
                    if let Some((_, et)) = field_tys.iter().find(|(k, _)| k == fk) {
                        solver.unify_field(ft, et, env);
                    }
                }
                let te = &env.tagged_enums[&ename];
                let variant = te
                    .variants
                    .iter()
                    .find(|v| v.tla_tag == vtag)
                    .expect("matched variant remains");
                // A constructor used only through inlined calls can still
                // have unconstrained formal parameters. The matched variant
                // supplies the element type for set expressions such as x \ y.
                if solver.pass >= 2 {
                    for (key, expected) in &variant.fields {
                        let Some((_, actual)) = field_tys.iter().find(|(k, _)| k == key) else {
                            continue;
                        };
                        let resolved = solver.resolve(actual);
                        if let Ty::Var(id) = actual
                            && solver.sentinel_params.contains(id)
                            && let Ty::Option(base) = &resolved
                            && matches!(**base, Ty::Atom(_))
                            && **base == solver.resolve(expected)
                        {
                            solver.optional_variant_fields.insert((
                                te.name.clone(),
                                variant.tla_tag.clone(),
                                key.clone(),
                            ));
                        }
                        if let Ty::Set(element) = resolved
                            && matches!(*element, Ty::Var(_))
                            && let Ty::Set(hint) = solver.resolve(expected)
                            && matches!(*hint, Ty::Atom(_))
                            // Do not choose between incompatible nominal domains.
                            && !env.tagged_enums.values().any(|other|
                                other.name != te.name && other.variants.iter().any(|v| v.tla_tag == variant.tla_tag))
                        {
                            solver.unify(&element, &hint);
                        }
                    }
                }
                return Ty::TaggedEnum(te.name.clone());
            }
            if let Some(sd) = env.match_struct(fields) {
                let sname = sd.name.clone();
                let sfields = sd.fields.clone();
                for (fk, ft) in &sfields {
                    let literal_scalar =
                        fields.iter().find(|(k, _)| k == fk).is_some_and(|(_, v)| {
                            matches!(v.kind, ExprKind::Int(_) | ExprKind::Str(_))
                        });
                    if let Some((_, et)) = field_tys.iter().find(|(k, _)| k == fk) {
                        if !solver.string_enums
                            && matches!(ft, Ty::Atom(_))
                            && matches!(solver.resolve_head(et), Ty::Str)
                        {
                            let joint = find_or_create_sum_type(ft, &Ty::Str, "field", env);
                            if let Some(slot) = env
                                .structs
                                .get_mut(&sname)
                                .and_then(|r| r.fields.iter_mut().find(|(n, _)| n == fk))
                            {
                                slot.1 = joint;
                            }
                        } else {
                            let before = solver.resolve(ft);
                            let next = solver.resolve_head(et);
                            // A literal record field that receives both an
                            // integer literal and a string literal keeps both
                            // payloads instead of letting the first one win.
                            let scalar_widened = literal_scalar
                                && matches!(
                                    (&before, &next),
                                    (Ty::Int, Ty::Str) | (Ty::Str, Ty::Int)
                                );
                            let merged = if scalar_widened {
                                find_or_create_sum_type(&Ty::Int, &Ty::Str, "field", env)
                            } else {
                                solver.unify_field(ft, et, env)
                            };
                            // Joining an unconstrained empty literal (`<<>>` or
                            // `{}`) with a concrete sibling produces a fresh
                            // composite type instead of binding a variable in
                            // place, so the struct slot keeps its stale shape.
                            // Write it back only for that empty-literal case: a
                            // free `Var` slot stays free so later rows can still
                            // widen it (`field_join`).
                            let empty_literal = matches!(&before, Ty::Set(e) | Ty::Seq(e)
                                if matches!(solver.resolve_head(e), Ty::Var(_)));
                            let widened_scalar = scalar_widened && matches!(merged, Ty::Sum(_));
                            if let Some(slot) = env
                                .structs
                                .get_mut(&sname)
                                .and_then(|r| r.fields.iter_mut().find(|(n, _)| n == fk))
                                && (widened_scalar
                                    || (empty_literal && matches!(merged, Ty::Set(_) | Ty::Seq(_))))
                            {
                                slot.1 = merged;
                            }
                        }
                    }
                }
                return Ty::Struct(sname);
            }
            if !fields.is_empty() {
                let mut idx = 1usize;
                let mut sname = format!("Rec{idx}");
                while env.structs.contains_key(&sname)
                    || env.enums.contains_key(&sname)
                    || env.tagged_enums.contains_key(&sname)
                    || env.aliases.contains_key(&sname)
                    || env.atom_types.contains_key(&sname)
                {
                    idx += 1;
                    sname = format!("Rec{idx}");
                }
                let sfields: Vec<(String, Ty)> =
                    fields.iter().map(|(k, _)| (k.clone(), solver.fresh())).collect();
                for ((_, ft), (_, et)) in sfields.iter().zip(field_tys.iter()) {
                    solver.unify(ft, et);
                }
                solver.literal_structs.insert(sname.clone());
                env.structs
                    .insert(sname.clone(), StructDef { name: sname.clone(), fields: sfields });
                return Ty::Struct(sname);
            }
            solver.fresh()
        }
        ExprKind::RecordSet(fields) => {
            let ty = type_from_set_expr(expr, "rec", defs, env, solver);
            // In UNION {[proc : {p}, ...] : p \in Proc}, a static domain
            // lookup cannot see p. Propagate the surrounding binder type
            // without replacing the singleton domain by all of Proc.
            if let Ty::Struct(name) = &ty
                && let Some(record) = env.structs.get(name)
            {
                for (field, domain) in fields {
                    if let ExprKind::SetLit(items) = &domain.kind
                        && let [item] = items.as_slice()
                        && let ExprKind::Ident(local) = &item.kind
                        && let Some(binding) = locals.get(local)
                        && let Some((_, target)) = record.fields.iter().find(|(k, _)| k == field)
                        && matches!(solver.resolve(target), Ty::Var(_))
                    {
                        solver.unify(target, binding);
                    }
                }
            }
            Ty::Set(Box::new(ty))
        }
        ExprKind::FieldAccess(base, field) => {
            let bt = infer_expr(base, locals, defs, op_sigs, var_set, env, solver);
            match solver.resolve(&bt) {
                Ty::Map(key, value) if matches!(*key, Ty::Str | Ty::Enum(_)) => return *value,
                Ty::Struct(sname) => {
                    if let Some(sd) = env.structs.get(&sname)
                        && let Some((_, fty)) = sd.fields.iter().find(|(k, _)| k == field)
                    {
                        return fty.clone();
                    }
                }
                Ty::TaggedEnum(tname) => {
                    if let Some(te) = env.tagged_enums.get(&tname) {
                        if field == &te.tag_field {
                            return Ty::Str;
                        }
                        if let Some(ty) = te.shared_optional_field(field) {
                            return ty.clone();
                        }
                        for v in &te.variants {
                            if let Some((_, fty)) = v.fields.iter().find(|(k, _)| k == field) {
                                return fty.clone();
                            }
                        }
                    }
                }
                Ty::Sum(sname) => {
                    if !solver.string_enums
                        && let Some(sum) = env.record_sum(&sname)
                        && let [(_, Ty::Struct(a)), (_, Ty::Struct(b))] = sum.variants.as_slice()
                    {
                        let ty = |r: &str| {
                            env.structs
                                .get(r)?
                                .fields
                                .iter()
                                .find(|(k, _)| k == field)
                                .map(|(_, t)| solver.resolve_head(t))
                        };
                        if let (Some(left), Some(right)) = (ty(a), ty(b))
                            && matches!(
                                (&left, &right),
                                (Ty::Bool, Ty::Atom(_)) | (Ty::Atom(_), Ty::Bool)
                            )
                            && let Ty::Sum(tag) = find_or_create_sum_type(&left, &right, "tag", env)
                        {
                            env.sum_fields
                                .entry(sname.clone())
                                .or_default()
                                .insert(field.clone(), tag.clone());
                            return Ty::Sum(tag);
                        }
                    }
                    if let Some(sd) = env.sums.get(&sname) {
                        for (_, vt) in &sd.variants {
                            match vt {
                                Ty::TaggedEnum(tname) => {
                                    if let Some(te) = env.tagged_enums.get(tname) {
                                        if field == &te.tag_field {
                                            return Ty::Str;
                                        }
                                        for v in &te.variants {
                                            if let Some((_, fty)) =
                                                v.fields.iter().find(|(k, _)| k == field)
                                            {
                                                return fty.clone();
                                            }
                                        }
                                    }
                                }
                                Ty::Struct(st) => {
                                    if let Some(stdef) = env.structs.get(st)
                                        && let Some((_, fty)) =
                                            stdef.fields.iter().find(|(k, _)| k == field)
                                    {
                                        return fty.clone();
                                    }
                                }
                                _ => {}
                            }
                        }
                    }
                }
                Ty::Option(inner) => {
                    // Projection on an absent record fails. A successful
                    // projection has exactly the declared type of the field.
                    if let Ty::Struct(name) = inner.as_ref()
                        && let Some(record) = env.structs.get(name)
                        && let Some((_, field_ty)) = record.fields.iter().find(|(k, _)| k == field)
                    {
                        return field_ty.clone();
                    }
                    if let Ty::Sum(sname) = inner.as_ref()
                        && let Some(sd) = env.sums.get(sname)
                    {
                        for (_, vt) in &sd.variants {
                            if let Ty::TaggedEnum(tname) = vt
                                && let Some(te) = env.tagged_enums.get(tname)
                            {
                                if field == &te.tag_field {
                                    return Ty::Str;
                                }
                                for v in &te.variants {
                                    if let Some((_, fty)) =
                                        v.fields.iter().find(|(k, _)| k == field)
                                    {
                                        return fty.clone();
                                    }
                                }
                            }
                        }
                    }
                }
                // Record literals are discovered during the first pass. A
                // single owner seen so far need not be unique: a message
                // consumer can appear before any producer in the module.
                Ty::Var(_) if solver.pass > 0 => {
                    let mut matching: Vec<(Ty, Ty)> = env
                        .structs
                        .values()
                        .filter_map(|sd| {
                            sd.fields
                                .iter()
                                .find(|(k, _)| k == field)
                                .map(|(_, ft)| (Ty::Struct(sd.name.clone()), ft.clone()))
                        })
                        .collect();
                    for te in env.tagged_enums.values() {
                        if let Some((_, ft)) = te
                            .variants
                            .iter()
                            .find_map(|v| v.fields.iter().find(|(k, _)| k == field))
                        {
                            matching.push((Ty::TaggedEnum(te.name.clone()), ft.clone()));
                        }
                    }
                    if matching.len() == 1 {
                        let (owner_ty, fty) = matching.into_iter().next().unwrap();
                        solver.unify(&bt, &owner_ty);
                        return fty;
                    }
                }
                _ => {}
            }
            solver.fresh()
        }
        ExprKind::TupleLit(items) => {
            if items.is_empty() {
                return Ty::Seq(Box::new(solver.fresh()));
            }
            if items.len() == 1 {
                let et = infer_expr(&items[0], locals, defs, op_sigs, var_set, env, solver);
                return Ty::Seq(Box::new(et));
            }
            let ts: Vec<Ty> = items
                .iter()
                .map(|it| infer_expr(it, locals, defs, op_sigs, var_set, env, solver))
                .collect();
            Ty::Tuple(ts)
        }
        ExprKind::PrevFuncVal => solver.previous_value.clone().unwrap_or_else(|| solver.fresh()),
        ExprKind::Except { base, updates } => {
            let bt = infer_expr(base, locals, defs, op_sigs, var_set, env, solver);
            for upd in updates {
                let mut cur = solver.resolve(&bt);
                let mut field_update = false;
                for (index, step) in upd.path.iter().enumerate() {
                    // A record field can itself be a type variable bound
                    // to a record. Follow that binding on the next path step.
                    cur = solver.resolve_head(&cur);
                    // On a record, !["name"] and !.name select the same
                    // field. Keep its type variable for mixed updates and @.
                    // A map with a string key still needs map inference.
                    let named_field;
                    let step = if let ExceptStep::Index(args) = step
                        && let [arg] = args.as_slice()
                        && let ExprKind::Str(name) = &arg.kind
                        && matches!(&cur, Ty::Struct(_))
                    {
                        named_field = ExceptStep::Field(name.clone());
                        &named_field
                    } else {
                        step
                    };
                    field_update = matches!(step, ExceptStep::Field(_));
                    if let Ty::Option(inner) = &cur
                        && matches!(step, ExceptStep::Field(_))
                        && matches!(inner.as_ref(), Ty::Struct(_))
                    {
                        cur = (**inner).clone();
                    }
                    match step {
                        ExceptStep::Index(args) => {
                            let ats: Vec<_> = args
                                .iter()
                                .map(|a| infer_expr(a, locals, defs, op_sigs, var_set, env, solver))
                                .collect();
                            let k = if ats.len() == 1 { ats[0].clone() } else { Ty::Tuple(ats) };
                            // EXCEPT consumes an index. Inferring its domain
                            // must not narrow an optional state variable used
                            // as the index to a permanently present value.
                            // A bound key still needs its domain constraint,
                            // even when a call site can also supply a sentinel.
                            let k = if let [arg] = args.as_slice()
                                && let ExprKind::Ident(name) = &arg.kind
                                && var_set.contains(name)
                                && !locals.contains_key(name)
                                && let opt @ Ty::Option(_) = solver.resolve_head(&k)
                            {
                                opt
                            } else {
                                k
                            };
                            let v = solver.fresh();
                            if let Ty::Seq(inner) = cur {
                                cur = *inner;
                            } else if let Ty::Struct(sn) = &cur
                                && args.len() == 1
                                && let Some(sd) = env.structs.get(sn)
                                && let Some(ty) = sd.projected_type()
                            {
                                // Like !.field, a computed update may move its
                                // destination outside the initializer's range.
                                if index + 1 == upd.path.len() {
                                    let fields =
                                        solver.updated_fields.entry(sn.clone()).or_default();
                                    for (field, _) in &sd.fields {
                                        if !matches!(&args[0].kind, ExprKind::Str(name) if name != field)
                                        {
                                            fields.insert(field.clone());
                                        }
                                    }
                                }
                                cur = ty;
                            } else if let Ty::Tuple(fields) = &cur
                                && args.len() == 1
                                && !fields.is_empty()
                                && fields.iter().all(|ty| ty == &fields[0])
                            {
                                cur = fields[0].clone();
                            } else if let Ty::Map(key, value) = &cur
                                && solver.atom_key_variant(env, key, &k)
                            {
                                cur = (**value).clone();
                            } else if matches!(solver.resolve_head(&cur), Ty::Var(_))
                                && args.len() == 1
                                && matches!(args[0].kind, ExprKind::Str(_))
                            {
                                // `r["field"]` may update a record field. An
                                // unresolved base supplies no map layout yet, so
                                // keep the value's type without pinning the base
                                // to a string-keyed map.
                                cur = v;
                            } else {
                                solver.unify(&cur, &Ty::Map(Box::new(k), Box::new(v.clone())));
                                cur = solver.resolve(&v);
                            }
                        }
                        ExceptStep::Field(f) => {
                            if let Ty::Sum(name) = &cur
                                && let Some(sum) = env.sums.get(name)
                            {
                                let mut records = sum.variants.iter().filter_map(|(_, ty)| {
                                    if let Ty::Struct(record) = ty
                                        && env
                                            .structs
                                            .get(record)
                                            .is_some_and(|sd| sd.fields.iter().any(|(k, _)| k == f))
                                    {
                                        Some(ty)
                                    } else {
                                        None
                                    }
                                });
                                if let Some(owner) = records.next()
                                    && records.next().is_none()
                                {
                                    cur = owner.clone();
                                }
                            }
                            if let Ty::Struct(sn) = &cur
                                && let Some(sd) = env.structs.get(sn)
                                && let Some((_, ft)) = sd.fields.iter().find(|(k, _)| k == f)
                            {
                                if index + 1 == upd.path.len() {
                                    solver
                                        .updated_fields
                                        .entry(sn.clone())
                                        .or_default()
                                        .insert(f.clone());
                                }
                                cur = ft.clone();
                            } else {
                                cur = solver.fresh();
                            }
                        }
                    }
                }
                let outer = solver.previous_value.replace(cur.clone());
                let vt = infer_expr(&upd.value, locals, defs, op_sigs, var_set, env, solver);
                solver.previous_value = outer;
                let unified_v = if field_update {
                    solver.unify_field(&cur, &vt, env)
                } else if !solver.string_enums
                    && match &cur {
                        // On the first pass the source collection may still be
                        // empty. Do not force its element type to be the same as
                        // the placeholder record at the receiving index.
                        Ty::Struct(_) => {
                            solver.pass == 0
                                && upd.path.len() == 1
                                && matches!(solver.resolve_head(&bt), Ty::Map(_, _))
                                && matches!(solver.resolve_head(&vt), Ty::Var(_))
                        }
                        // Inject a variant without widening a source parameter
                        // used elsewhere as a map key or a set element.
                        Ty::Sum(name) => env.find_sum_variant(name, &solver.resolve(&vt)).is_some(),
                        _ => false,
                    }
                {
                    cur
                } else {
                    solver.unify(&cur, &vt)
                };
                if upd.path.len() == 1
                    && matches!(upd.path[0], ExceptStep::Index(_))
                    && let Ty::Map(mk, old) = solver.resolve(&bt)
                {
                    // A map initialized with a string or integer sentinel can
                    // later store model values. Tag the disjoint domains on
                    // the layout retry, including identically spelled atoms.
                    if !solver.string_enums
                        && solver.pass > 0
                        && let ExprKind::Ident(name) = &base.kind
                        && var_set.contains(name)
                        && !locals.contains_key(name)
                        && !env.typeok_covered_vars.contains(name)
                        && let Ty::Var(id) = &bt
                        && let next = solver.resolve_head(&vt)
                        && match (&*old, &next) {
                            (Ty::Str | Ty::Int, Ty::Atom(_)) | (Ty::Atom(_), Ty::Str | Ty::Int) => {
                                true
                            }
                            (Ty::Struct(a), Ty::Struct(b)) if a != b => {
                                // The variant must be determined by the TLA+
                                // value itself, independent of its source.
                                let fields = |n: &str| {
                                    env.structs.get(n).map(|s| {
                                        s.fields.iter().map(|(k, _)| k).collect::<BTreeSet<_>>()
                                    })
                                };
                                fields(a) != fields(b)
                                    && solver.nonrecursive_payload(
                                        &bt,
                                        &[(*old).clone(), next.clone()],
                                        env,
                                    )
                            }
                            _ => false,
                        }
                    {
                        let ty = find_or_create_sum_type(&old, &next, "entry", env);
                        solver.bind(*id, Ty::Map(mk, Box::new(ty)));
                    } else {
                        solver.unify(&bt, &Ty::Map(mk, Box::new(unified_v)));
                    }
                }
            }
            // EXCEPT preserves a function's domain, but replacement values
            // need not belong to the range inferred from its generator. Widen
            // only the result, leaving the source and explicit TypeOK intact.
            let mut result = solver.resolve(&bt);
            if let Ty::Map(_, value) = &mut result {
                widen_inferred_numbers(value, &env.aliases);
            }
            result
        }
        ExprKind::Fairness { action, .. } => {
            // A quantified fairness clause may be the only call that
            // constrains the argument type of a disabled action.
            infer_expr(action, locals, defs, op_sigs, var_set, env, solver);
            Ty::Temporal
        }
        ExprKind::Stutter { .. } => Ty::Temporal,
        ExprKind::ModuleRef { prefix, op } => {
            if let Some(sub) = resolve_subexpr_ref(prefix, op, defs) {
                return infer_expr(sub, locals, defs, op_sigs, var_set, env, solver);
            }
            solver.fresh()
        }
        _ => solver.fresh(),
    }
}

fn bind_quant_bounds(
    bounds: &[QuantBound],
    locals: &mut HashMap<String, Ty>,
    defs: &HashMap<String, &OpDef>,
    op_sigs: &RawOpSigs,
    var_set: &HashSet<String>,
    env: &mut TypeEnv,
    solver: &mut Solver,
) {
    for b in bounds {
        bind_one_bound(b, locals, defs, op_sigs, var_set, env, solver);
    }
}

fn bind_one_bound(
    b: &QuantBound,
    locals: &mut HashMap<String, Ty>,
    defs: &HashMap<String, &OpDef>,
    op_sigs: &RawOpSigs,
    var_set: &HashSet<String>,
    env: &mut TypeEnv,
    solver: &mut Solver,
) -> Ty {
    let rich = type_from_set_expr(&b.domain, "elem", defs, env, solver);
    let elem_ty = if !matches!(rich, Ty::Var(_)) {
        // The computed element type does not constrain operator parameters.
        // Walk calls in every arm of a domain union, without unifying unlike
        // arms of a heterogeneous union into the same operator signature.
        let mut pending = vec![&b.domain];
        while let Some(domain) = pending.pop() {
            match &domain.kind {
                ExprKind::Infix(InfixOp::Cup, left, right) => {
                    pending.push(right);
                    pending.push(left);
                }
                ExprKind::Apply { .. } | ExprKind::Infix(InfixOp::Range, _, _) => {
                    infer_expr(domain, locals, defs, op_sigs, var_set, env, solver);
                }
                _ => {}
            }
        }
        rich
    } else {
        let dt = infer_expr(&b.domain, locals, defs, op_sigs, var_set, env, solver);
        let e = solver.fresh();
        solver.unify(&dt, &Ty::Set(Box::new(e.clone())));
        solver.resolve(&e)
    };
    for p in &b.pats {
        bind_pat(p, &elem_ty, locals, solver);
    }
    elem_ty
}

fn bind_pat(pat: &BoundPat, ty: &Ty, locals: &mut HashMap<String, Ty>, solver: &mut Solver) {
    match pat {
        BoundPat::Ident(n) => {
            locals.insert(n.clone(), ty.clone());
        }
        BoundPat::Tuple(ns) => {
            if let Ty::Tuple(ts) = ty
                && ts.len() == ns.len()
            {
                for (n, t) in ns.iter().zip(ts) {
                    locals.insert(n.clone(), t.clone());
                }
            } else {
                for n in ns {
                    locals.insert(n.clone(), solver.fresh());
                }
            }
        }
    }
}

fn detect_total_maps(
    module: &TlaModule,
    cfg: &TlcConfig,
    defs: &HashMap<String, &OpDef>,
    env: &mut TypeEnv,
) {
    let spec = crate::action::unpack_spec(module, cfg);
    let init = spec
        .init_op
        .as_deref()
        .map(|n| env.cfg_overrides.get(n).map(String::as_str).unwrap_or(n))
        .and_then(|n| defs.get(n).copied())
        .or_else(|| {
            defs.values()
                .find(|d| d.params.is_empty() && (d.name == "Init" || d.name.ends_with("Init")))
                .copied()
        });
    let Some(init) = init else {
        return;
    };

    fn is_full_domain(dom: &Expr, k: &Ty, defs: &HashMap<String, &OpDef>, env: &TypeEnv) -> bool {
        match (&dom.kind, k) {
            (ExprKind::Ident(dn), _) => {
                if env.set_def_types.get(dn).is_some_and(|t| t == k)
                    || env
                        .atom_types
                        .get(dn)
                        .is_some_and(|ai| matches!(k, Ty::Atom(an) if an == &ai.spock_name))
                {
                    return true;
                }
                if let Some(d) = defs.get(dn)
                    && d.params.is_empty()
                {
                    return is_full_domain(&d.body, k, defs, env);
                }
                false
            }
            (ExprKind::BoolSet, Ty::Bool) => true,
            (ExprKind::Infix(InfixOp::Range, _, _), Ty::Range { .. }) => {
                try_range_type(dom, defs, env).as_ref() == Some(k)
            }
            (ExprKind::Infix(InfixOp::Range, _, _), Ty::Alias(a)) => env
                .aliases
                .get(a)
                .is_some_and(|at| try_range_type(dom, defs, env).as_ref() == Some(at)),
            (ExprKind::Infix(InfixOp::CartProd, _, _), Ty::Tuple(ts)) => {
                fn flat_cp<'a>(e: &'a Expr, out: &mut Vec<&'a Expr>) {
                    if let ExprKind::Infix(InfixOp::CartProd, a, b) = &e.kind {
                        flat_cp(a, out);
                        flat_cp(b, out);
                    } else {
                        out.push(e);
                    }
                }
                let mut parts = Vec::new();
                flat_cp(dom, &mut parts);
                parts.len() == ts.len()
                    && parts.iter().zip(ts).all(|(p, t)| is_full_domain(p, t, defs, env))
            }
            _ => false,
        }
    }

    fn bounds_match_full_domain(
        bounds: &[QuantBound],
        k: &Ty,
        defs: &HashMap<String, &OpDef>,
        env: &TypeEnv,
    ) -> bool {
        if bounds.len() == 1 && bounds[0].pats.len() == 1 {
            return is_full_domain(&bounds[0].domain, k, defs, env);
        }
        // Multi-binder FuncLit `[x \in A, y \in B |-> ...]` has Tuple key `(A, B)`.
        if let Ty::Tuple(ts) = k {
            let mut doms = Vec::new();
            for b in bounds {
                for _ in &b.pats {
                    doms.push(&b.domain);
                }
            }
            return doms.len() == ts.len()
                && doms.iter().zip(ts).all(|(d, t)| is_full_domain(d, t, defs, env));
        }
        false
    }

    fn rhs_preserves_domain(
        rhs: &Expr,
        var: &str,
        k: &Ty,
        defs: &HashMap<String, &OpDef>,
        env: &TypeEnv,
        depth: usize,
    ) -> bool {
        if depth > 12 {
            return false;
        }
        match &rhs.kind {
            ExprKind::Ident(n) => n == var,
            ExprKind::Except { base, .. } => {
                rhs_preserves_domain(base, var, k, defs, env, depth + 1)
            }
            ExprKind::FuncLit { bounds, .. } => bounds_match_full_domain(bounds, k, defs, env),
            ExprKind::If { then_br, else_br, .. } => {
                rhs_preserves_domain(then_br, var, k, defs, env, depth + 1)
                    && rhs_preserves_domain(else_br, var, k, defs, env, depth + 1)
            }
            ExprKind::Case { arms, other } => {
                arms.iter().all(|(_, e)| rhs_preserves_domain(e, var, k, defs, env, depth + 1))
                    && other
                        .as_ref()
                        .is_none_or(|o| rhs_preserves_domain(o, var, k, defs, env, depth + 1))
            }
            ExprKind::Let { body, .. } => rhs_preserves_domain(body, var, k, defs, env, depth + 1),
            _ => false,
        }
    }

    fn init_binds_full_domain(
        expr: &Expr,
        var: &str,
        k: &Ty,
        defs: &HashMap<String, &OpDef>,
        env: &TypeEnv,
        depth: usize,
    ) -> bool {
        if depth > 12 {
            return false;
        }
        match &expr.kind {
            ExprKind::ConjList(_) | ExprKind::Infix(InfixOp::And, _, _) => split_conjuncts(expr)
                .into_iter()
                .any(|c| init_binds_full_domain(c, var, k, defs, env, depth + 1)),
            ExprKind::DisjList(_) | ExprKind::Infix(InfixOp::Or, _, _) => {
                let ds = split_disjuncts(expr);
                !ds.is_empty()
                    && ds
                        .into_iter()
                        .all(|d| init_binds_full_domain(d, var, k, defs, env, depth + 1))
            }
            ExprKind::Quant { kind: QuantKind::Exists, body, .. } | ExprKind::Let { body, .. } => {
                init_binds_full_domain(body, var, k, defs, env, depth + 1)
            }
            ExprKind::Ident(name) => defs
                .get(name)
                .filter(|d| d.params.is_empty())
                .is_some_and(|d| init_binds_full_domain(&d.body, var, k, defs, env, depth + 1)),
            ExprKind::Infix(InfixOp::Eq, lhs, rhs) => {
                matches!(&lhs.kind, ExprKind::Ident(v) if v == var)
                    && match &rhs.kind {
                        ExprKind::FuncLit { bounds, .. } => {
                            bounds_match_full_domain(bounds, k, defs, env)
                        }
                        ExprKind::If { then_br, else_br, .. } => {
                            rhs_preserves_domain(then_br, var, k, defs, env, 0)
                                && rhs_preserves_domain(else_br, var, k, defs, env, 0)
                        }
                        _ => false,
                    }
            }
            ExprKind::Infix(InfixOp::In, lhs, rhs) => {
                matches!(&lhs.kind, ExprKind::Ident(v) if v == var)
                    && matches!(&rhs.kind, ExprKind::FuncSet { domain, .. } if is_full_domain(domain, k, defs, env))
            }
            _ => false,
        }
    }

    fn expr_only_domain_preserving_primes(
        expr: &Expr,
        var: &str,
        k: &Ty,
        defs: &HashMap<String, &OpDef>,
        env: &TypeEnv,
    ) -> bool {
        match &expr.kind {
            ExprKind::Postfix(PostfixOp::Prime, inner) => {
                // Any bare `v'` outside an explicitly checked `v' = ...` / `v' \in ...` is unsafe.
                !matches!(&inner.kind, ExprKind::Ident(v) if v == var)
            }
            ExprKind::Infix(InfixOp::Eq, lhs, rhs) if matches!(&lhs.kind, ExprKind::Postfix(PostfixOp::Prime, inner) if matches!(&inner.kind, ExprKind::Ident(v) if v == var)) => {
                rhs_preserves_domain(rhs, var, k, defs, env, 0)
                    && expr_only_domain_preserving_primes(rhs, var, k, defs, env)
            }
            ExprKind::Infix(InfixOp::In, lhs, rhs) if matches!(&lhs.kind, ExprKind::Postfix(PostfixOp::Prime, inner) if matches!(&inner.kind, ExprKind::Ident(v) if v == var)) => {
                matches!(&rhs.kind, ExprKind::FuncSet { domain, .. } if is_full_domain(domain, k, defs, env))
                    && expr_only_domain_preserving_primes(rhs, var, k, defs, env)
            }
            ExprKind::Prefix(_, e) => expr_only_domain_preserving_primes(e, var, k, defs, env),
            ExprKind::Infix(_, a, b) => {
                expr_only_domain_preserving_primes(a, var, k, defs, env)
                    && expr_only_domain_preserving_primes(b, var, k, defs, env)
            }
            ExprKind::ConjList(xs)
            | ExprKind::DisjList(xs)
            | ExprKind::SetLit(xs)
            | ExprKind::TupleLit(xs) => {
                xs.iter().all(|x| expr_only_domain_preserving_primes(x, var, k, defs, env))
            }
            ExprKind::Apply { callee, args } => {
                expr_only_domain_preserving_primes(callee, var, k, defs, env)
                    && args.iter().all(|a| expr_only_domain_preserving_primes(a, var, k, defs, env))
            }
            ExprKind::ModuleRef { op, .. } => {
                expr_only_domain_preserving_primes(op, var, k, defs, env)
            }
            ExprKind::Quant { bounds, body, .. }
            | ExprKind::FuncLit { bounds, body }
            | ExprKind::SetMap { expr: body, bounds } => {
                bounds
                    .iter()
                    .all(|b| expr_only_domain_preserving_primes(&b.domain, var, k, defs, env))
                    && expr_only_domain_preserving_primes(body, var, k, defs, env)
            }
            ExprKind::UnboundedQuant { body, .. } => {
                expr_only_domain_preserving_primes(body, var, k, defs, env)
            }
            ExprKind::Choose { domain, body, .. } => {
                domain
                    .as_ref()
                    .is_none_or(|d| expr_only_domain_preserving_primes(d, var, k, defs, env))
                    && expr_only_domain_preserving_primes(body, var, k, defs, env)
            }
            ExprKind::If { cond, then_br, else_br } => {
                expr_only_domain_preserving_primes(cond, var, k, defs, env)
                    && expr_only_domain_preserving_primes(then_br, var, k, defs, env)
                    && expr_only_domain_preserving_primes(else_br, var, k, defs, env)
            }
            ExprKind::Case { arms, other } => {
                arms.iter().all(|(c, e)| {
                    expr_only_domain_preserving_primes(c, var, k, defs, env)
                        && expr_only_domain_preserving_primes(e, var, k, defs, env)
                }) && other
                    .as_ref()
                    .is_none_or(|o| expr_only_domain_preserving_primes(o, var, k, defs, env))
            }
            ExprKind::Let { defs: ldefs, body } => {
                ldefs.iter().all(|d| expr_only_domain_preserving_primes(&d.body, var, k, defs, env))
                    && expr_only_domain_preserving_primes(body, var, k, defs, env)
            }
            ExprKind::SetFilter { bound, filter } => {
                expr_only_domain_preserving_primes(&bound.domain, var, k, defs, env)
                    && expr_only_domain_preserving_primes(filter, var, k, defs, env)
            }
            ExprKind::FuncSet { domain, codomain } => {
                expr_only_domain_preserving_primes(domain, var, k, defs, env)
                    && expr_only_domain_preserving_primes(codomain, var, k, defs, env)
            }
            ExprKind::FuncApply { base, args } => {
                expr_only_domain_preserving_primes(base, var, k, defs, env)
                    && args.iter().all(|a| expr_only_domain_preserving_primes(a, var, k, defs, env))
            }
            ExprKind::RecordLit(fs) | ExprKind::RecordSet(fs) => {
                fs.iter().all(|(_, e)| expr_only_domain_preserving_primes(e, var, k, defs, env))
            }
            ExprKind::FieldAccess(e, _) => expr_only_domain_preserving_primes(e, var, k, defs, env),
            ExprKind::Except { base, updates } => {
                expr_only_domain_preserving_primes(base, var, k, defs, env)
                    && updates.iter().all(|u| {
                        u.path.iter().all(|s| match s {
                            ExceptStep::Index(es) => es
                                .iter()
                                .all(|e| expr_only_domain_preserving_primes(e, var, k, defs, env)),
                            ExceptStep::Field(_) => true,
                        }) && expr_only_domain_preserving_primes(&u.value, var, k, defs, env)
                    })
            }
            ExprKind::Fairness { vars, action, .. } | ExprKind::Stutter { action, vars, .. } => {
                expr_only_domain_preserving_primes(vars, var, k, defs, env)
                    && expr_only_domain_preserving_primes(action, var, k, defs, env)
            }
            ExprKind::Lambda { body, .. } => {
                expr_only_domain_preserving_primes(body, var, k, defs, env)
            }
            _ => true,
        }
    }

    let candidates: Vec<(String, Ty)> = env
        .vars
        .iter()
        .filter_map(|(v, ty)| match ty {
            Ty::Map(k, _) if k.is_finite_type(env) => Some((v.clone(), (**k).clone())),
            _ => None,
        })
        .collect();
    for (v, k) in candidates {
        if init_binds_full_domain(&init.body, &v, &k, defs, env, 0)
            && module
                .defs
                .iter()
                .all(|d| expr_only_domain_preserving_primes(&d.body, &v, &k, defs, env))
        {
            env.total_maps.insert(v);
        }
    }
}

#[derive(Clone, Copy, Default)]
struct OpClass {
    is_action: bool,
    is_temporal: bool,
    is_step_prop: bool,
    uses_state: bool,
}

/// A name can hide a successor binding from the syntactic prime check.
/// Keep ENABLED local to its own witness, as during signature inference.
pub(super) fn action_argument(module: &TlaModule) -> impl Fn(&Expr) -> bool + use<> {
    let known = classify_operators(module, &module.variables.iter().cloned().collect());
    move |expr| {
        if crate::action::expr_has_prime(expr) {
            return true;
        }
        let mut class = OpClass::default();
        propagate_calls(expr, &known, &mut class);
        class.is_action
    }
}

fn classify_operators(module: &TlaModule, var_set: &HashSet<String>) -> HashMap<String, OpClass> {
    let mut map: HashMap<String, OpClass> = HashMap::new();
    for def in &module.defs {
        let mut c = OpClass::default();
        // Top-level `[][A]_v` (even wrapped in a 1-item ConjList) is a step property
        // (`fn(self, next: State) -> Bool`), not a temporal formula or action!
        let unwrapped = match &def.body.kind {
            ExprKind::ConjList(xs) if xs.len() == 1 => &xs[0],
            ExprKind::DisjList(xs) if xs.len() == 1 => &xs[0],
            _ => &def.body,
        };
        if let ExprKind::Prefix(PrefixOp::Always, inner) = &unwrapped.kind
            && matches!(inner.kind, ExprKind::Stutter { .. })
        {
            c.is_step_prop = true;
            c.uses_state = true;
        } else {
            let mut bound: HashSet<String> = def.params.iter().map(|p| p.name.clone()).collect();
            scan_expr_class(&def.body, var_set, &mut bound, &mut c);
        }
        map.insert(def.name.clone(), c);
    }
    // Fixed-point propagation through operator calls.
    for _ in 0..8 {
        let mut changed = false;
        let prev = map.clone();
        for def in &module.defs {
            let mut c = map[&def.name];
            propagate_calls(&def.body, &prev, &mut c);
            if c.is_temporal {
                c.is_action = false;
                c.is_step_prop = false;
            } else if c.is_step_prop {
                c.is_action = false;
                c.is_temporal = false;
            }
            let old = map[&def.name];
            if (old.is_action, old.is_temporal, old.is_step_prop, old.uses_state)
                != (c.is_action, c.is_temporal, c.is_step_prop, c.uses_state)
            {
                map.insert(def.name.clone(), c);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    map
}

fn scan_expr_class(
    expr: &Expr,
    vars: &HashSet<String>,
    bound: &mut HashSet<String>,
    c: &mut OpClass,
) {
    fn collect_pat_names(pat: &BoundPat, out: &mut Vec<String>) {
        match pat {
            BoundPat::Ident(n) => out.push(n.clone()),
            BoundPat::Tuple(ns) => out.extend(ns.iter().cloned()),
        }
    }
    match &expr.kind {
        ExprKind::Lambda { params, body } => {
            let mut inner = bound.clone();
            inner.extend(params.iter().cloned());
            scan_expr_class(body, vars, &mut inner, c);
        }
        ExprKind::Ident(n) => {
            if vars.contains(n) && !bound.contains(n) {
                c.uses_state = true;
            }
        }
        ExprKind::Postfix(PostfixOp::Prime, inner) => {
            c.is_action = true;
            c.uses_state = true;
            scan_expr_class(inner, vars, bound, c);
        }
        // The successor inside ENABLED is existentially bound. As for
        // calls in propagate_calls, only the state dependency escapes.
        ExprKind::Prefix(PrefixOp::Enabled, inner) => {
            let mut inner_class = OpClass::default();
            scan_expr_class(inner, vars, bound, &mut inner_class);
            c.uses_state |= inner_class.uses_state;
        }
        ExprKind::Prefix(PrefixOp::Unchanged, inner) => {
            c.is_action = true;
            c.uses_state = true;
            scan_expr_class(inner, vars, bound, c);
        }
        ExprKind::Prefix(PrefixOp::Always, inner) => {
            c.is_temporal = true;
            scan_expr_class(inner, vars, bound, c);
        }
        ExprKind::Prefix(PrefixOp::Eventually, inner) => {
            c.is_temporal = true;
            scan_expr_class(inner, vars, bound, c);
        }
        ExprKind::Prefix(_, inner) => scan_expr_class(inner, vars, bound, c),
        ExprKind::Fairness { vars: v, action, .. } => {
            c.is_temporal = true;
            scan_expr_class(v, vars, bound, c);
            scan_expr_class(action, vars, bound, c);
        }
        ExprKind::Stutter { action, vars: v, .. } => {
            c.is_temporal = true;
            scan_expr_class(action, vars, bound, c);
            scan_expr_class(v, vars, bound, c);
        }
        ExprKind::Infix(InfixOp::LeadsTo | InfixOp::Guarantees, a, b) => {
            c.is_temporal = true;
            scan_expr_class(a, vars, bound, c);
            scan_expr_class(b, vars, bound, c);
        }
        ExprKind::Infix(_, a, b) => {
            scan_expr_class(a, vars, bound, c);
            scan_expr_class(b, vars, bound, c);
        }
        ExprKind::ConjList(xs)
        | ExprKind::DisjList(xs)
        | ExprKind::SetLit(xs)
        | ExprKind::TupleLit(xs) => {
            for x in xs {
                scan_expr_class(x, vars, bound, c);
            }
        }
        ExprKind::Apply { callee, args } => {
            scan_expr_class(callee, vars, bound, c);
            for a in args {
                scan_expr_class(a, vars, bound, c);
            }
        }
        ExprKind::Quant { bounds, body, .. } => {
            let mut inner = bound.clone();
            for b in bounds {
                scan_expr_class(&b.domain, vars, &mut inner, c);
                let mut names = Vec::new();
                for p in &b.pats {
                    collect_pat_names(p, &mut names);
                }
                inner.extend(names);
            }
            scan_expr_class(body, vars, &mut inner, c);
        }
        ExprKind::UnboundedQuant { vars: qvars, body, .. } => {
            let mut inner = bound.clone();
            inner.extend(qvars.iter().cloned());
            scan_expr_class(body, vars, &mut inner, c);
        }
        ExprKind::TemporalQuant { vars: qvars, body, .. } => {
            c.is_temporal = true;
            let mut inner = bound.clone();
            inner.extend(qvars.iter().cloned());
            scan_expr_class(body, vars, &mut inner, c);
        }
        ExprKind::Choose { pat, domain, body } => {
            if let Some(d) = domain {
                scan_expr_class(d, vars, bound, c);
            }
            let mut inner = bound.clone();
            let mut names = Vec::new();
            collect_pat_names(pat, &mut names);
            inner.extend(names);
            scan_expr_class(body, vars, &mut inner, c);
        }
        ExprKind::If { cond, then_br, else_br } => {
            scan_expr_class(cond, vars, bound, c);
            scan_expr_class(then_br, vars, bound, c);
            scan_expr_class(else_br, vars, bound, c);
        }
        ExprKind::Case { arms, other } => {
            for (g, v) in arms {
                scan_expr_class(g, vars, bound, c);
                scan_expr_class(v, vars, bound, c);
            }
            if let Some(o) = other {
                scan_expr_class(o, vars, bound, c);
            }
        }
        ExprKind::Let { defs, body } => {
            let mut inner = bound.clone();
            for d in defs {
                let mut dbound = inner.clone();
                for p in &d.params {
                    dbound.insert(p.name.clone());
                }
                scan_expr_class(&d.body, vars, &mut dbound, c);
                inner.insert(d.name.clone());
            }
            scan_expr_class(body, vars, &mut inner, c);
        }
        ExprKind::SetFilter { bound: qbound, filter } => {
            scan_expr_class(&qbound.domain, vars, bound, c);
            let mut inner = bound.clone();
            let mut names = Vec::new();
            for p in &qbound.pats {
                collect_pat_names(p, &mut names);
            }
            inner.extend(names);
            scan_expr_class(filter, vars, &mut inner, c);
        }
        ExprKind::SetMap { expr, bounds } | ExprKind::FuncLit { bounds, body: expr } => {
            let mut inner = bound.clone();
            for b in bounds {
                scan_expr_class(&b.domain, vars, &mut inner, c);
                let mut names = Vec::new();
                for p in &b.pats {
                    collect_pat_names(p, &mut names);
                }
                inner.extend(names);
            }
            scan_expr_class(expr, vars, &mut inner, c);
        }
        ExprKind::FuncSet { domain, codomain } => {
            scan_expr_class(domain, vars, bound, c);
            scan_expr_class(codomain, vars, bound, c);
        }
        ExprKind::FuncApply { base, args } => {
            scan_expr_class(base, vars, bound, c);
            for a in args {
                scan_expr_class(a, vars, bound, c);
            }
        }
        ExprKind::RecordLit(fs) | ExprKind::RecordSet(fs) => {
            for (_, v) in fs {
                scan_expr_class(v, vars, bound, c);
            }
        }
        ExprKind::FieldAccess(b, _) => scan_expr_class(b, vars, bound, c),
        ExprKind::Except { base, updates } => {
            scan_expr_class(base, vars, bound, c);
            for u in updates {
                for s in &u.path {
                    if let ExceptStep::Index(args) = s {
                        for a in args {
                            scan_expr_class(a, vars, bound, c);
                        }
                    }
                }
                scan_expr_class(&u.value, vars, bound, c);
            }
        }
        _ => {}
    }
}

fn propagate_calls(expr: &Expr, known: &HashMap<String, OpClass>, c: &mut OpClass) {
    match &expr.kind {
        ExprKind::Lambda { params, body } => {
            // The predicate can call a state-dependent operator through its
            // closure. Lambda parameters shadow names from the outer scope.
            if params.iter().any(|p| known.contains_key(p)) {
                let mut inner = known.clone();
                for p in params {
                    inner.remove(p);
                }
                propagate_calls(body, &inner, c);
            } else {
                propagate_calls(body, known, c);
            }
        }
        ExprKind::Ident(n) => {
            if let Some(kc) = known.get(n) {
                c.is_action |= kc.is_action;
                c.is_temporal |= kc.is_temporal;
                c.uses_state |= kc.uses_state;
            }
        }
        ExprKind::Apply { callee, args } => {
            propagate_calls(callee, known, c);
            for a in args {
                propagate_calls(a, known, c);
            }
        }
        ExprKind::Prefix(PrefixOp::Enabled, inner) => {
            // `ENABLED A` is a state predicate, not an action!
            let mut tmp = OpClass::default();
            propagate_calls(inner, known, &mut tmp);
            c.uses_state |= tmp.uses_state;
        }
        ExprKind::Prefix(_, inner)
        | ExprKind::Postfix(_, inner)
        | ExprKind::FieldAccess(inner, _) => {
            propagate_calls(inner, known, c);
        }
        ExprKind::Infix(_, a, b) => {
            propagate_calls(a, known, c);
            propagate_calls(b, known, c);
        }
        ExprKind::ConjList(xs)
        | ExprKind::DisjList(xs)
        | ExprKind::SetLit(xs)
        | ExprKind::TupleLit(xs) => {
            for x in xs {
                propagate_calls(x, known, c);
            }
        }
        ExprKind::Quant { bounds, body, .. } => {
            for b in bounds {
                propagate_calls(&b.domain, known, c);
            }
            propagate_calls(body, known, c);
        }
        ExprKind::UnboundedQuant { body, .. } | ExprKind::TemporalQuant { body, .. } => {
            propagate_calls(body, known, c)
        }
        ExprKind::Choose { domain, body, .. } => {
            if let Some(d) = domain {
                propagate_calls(d, known, c);
            }
            propagate_calls(body, known, c);
        }
        ExprKind::If { cond, then_br, else_br } => {
            propagate_calls(cond, known, c);
            propagate_calls(then_br, known, c);
            propagate_calls(else_br, known, c);
        }
        ExprKind::Case { arms, other } => {
            for (g, v) in arms {
                propagate_calls(g, known, c);
                propagate_calls(v, known, c);
            }
            if let Some(o) = other {
                propagate_calls(o, known, c);
            }
        }
        ExprKind::Let { defs, body } => {
            for d in defs {
                propagate_calls(&d.body, known, c);
            }
            propagate_calls(body, known, c);
        }
        ExprKind::SetFilter { bound, filter } => {
            propagate_calls(&bound.domain, known, c);
            propagate_calls(filter, known, c);
        }
        ExprKind::SetMap { expr, bounds } | ExprKind::FuncLit { bounds, body: expr } => {
            for b in bounds {
                propagate_calls(&b.domain, known, c);
            }
            propagate_calls(expr, known, c);
        }
        ExprKind::FuncApply { base, args } => {
            propagate_calls(base, known, c);
            for a in args {
                propagate_calls(a, known, c);
            }
        }
        ExprKind::RecordLit(fs) => {
            for (_, v) in fs {
                propagate_calls(v, known, c);
            }
        }
        ExprKind::Except { base, updates } => {
            propagate_calls(base, known, c);
            for u in updates {
                for s in &u.path {
                    if let ExceptStep::Index(args) = s {
                        for a in args {
                            propagate_calls(a, known, c);
                        }
                    }
                }
                propagate_calls(&u.value, known, c);
            }
        }
        ExprKind::ModuleRef { prefix, .. } => {
            // `Inv!2` references the 2nd conjunct of `Inv` (same module).
            if prefix.len() == 1
                && let Some(kc) = known.get(&prefix[0])
            {
                c.is_action |= kc.is_action;
                c.is_temporal |= kc.is_temporal;
                c.uses_state |= kc.uses_state;
            }
        }
        _ => {}
    }
}

/// Resolve a positional subexpression reference like `Inv!2` (1-indexed conjunct of `Inv`).
pub fn resolve_subexpr_ref<'a>(
    prefix: &[String],
    op: &Expr,
    defs: &'a HashMap<String, &'a OpDef>,
) -> Option<&'a Expr> {
    if prefix.len() != 1 {
        return None;
    }
    let idx: usize = match &op.kind {
        ExprKind::Int(n) if *n >= 1 => *n as usize,
        ExprKind::Ident(s) => s.parse::<usize>().ok().filter(|&n| n >= 1)?,
        _ => return None,
    };
    let def = defs.get(&prefix[0])?;
    let conjs = split_conjuncts(&def.body);
    conjs.get(idx - 1).copied()
}

/// Detect disjoint atom sets that are unioned anywhere in the module (e.g.,
/// `Cannibals \cup Missionaries` in `MissionariesAndCannibals.tla`).
/// In Spock, two distinct `type A;` and `type B;` cannot be unioned into one `Set`, so we merge
/// them into a single unified atom type (`type Element;`) and expose each original set as a
/// `const A: Set<Element>;` / `const B: Set<Element>;`.
/// Group bare `.cfg` model-value constants (e.g. `A = A, B = B, C = C` in `MCMajority`,
/// `yes = yes, no = no, commit = commit, ...` in `ACP_*`, or `Other = other` in `NODE \cup {Other}`
/// in `MCGermanCMPWithMutex`) into typed Spock `AtomType`s.
fn collect_bare_model_value_atoms(
    module: &TlaModule,
    cfg: &TlcConfig,
    env: &mut TypeEnv,
    shared_atoms: bool,
) {
    // Scalar aliases and set members must refer to the same source atom.
    // Allocate any escaped Spock names only once all carriers are known.
    let mut handled_mvs: HashSet<String> = HashSet::new();
    let mut sentinel_member = false;
    for a in &cfg.constants {
        if a.module.is_none()
            && let AssignKind::Value(CfgVal::ModelValue(mv)) = &a.kind
            && let Some(atom_ty) = env.atom_members.get(mv)
        {
            // In Vals = {a, None}, a union with {None, NoValue} still
            // needs two distinct atoms even after we bind None here.
            sentinel_member |= env.sentinels.remove(&a.name).is_some();
            handled_mvs.insert(a.name.clone());
            env.consts.insert(
                a.name.clone(),
                ConstInfo {
                    tla_name: a.name.clone(),
                    spock_name: to_const_name(&a.name),
                    ty: Ty::Atom(atom_ty.clone()),
                    derived_expr: None,
                    model_value: Some(mv.clone()),
                },
            );
        }
    }

    let mut bare_mvs: HashMap<String, String> = HashMap::new(); // tla_name -> mv_ident
    for a in &cfg.constants {
        if a.module.is_some() || handled_mvs.contains(&a.name) {
            continue;
        }
        if let AssignKind::Value(CfgVal::ModelValue(mv)) = &a.kind {
            let t = mv.trim();
            if !t.is_empty()
                && t.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
                && t.chars().next().is_some_and(|c| c.is_ascii_alphabetic())
                && t != "true"
                && t != "false"
                && !env.atom_members.contains_key(t)
            {
                bare_mvs.insert(a.name.clone(), t.to_string());
            }
        }
    }
    for (tla_name, ci) in &env.consts {
        if env.sentinels.contains_key(tla_name)
            || handled_mvs.contains(tla_name)
            || bare_mvs.contains_key(tla_name)
        {
            continue;
        }
        if let Some(mv) = &ci.model_value {
            let t = mv.trim();
            if !t.is_empty()
                && t.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
                && t.chars().next().is_some_and(|c| c.is_ascii_alphabetic())
                && t != "true"
                && t != "false"
                && !env.atom_members.contains_key(t)
            {
                bare_mvs.insert(tla_name.clone(), t.to_string());
            }
        }
    }
    if bare_mvs.is_empty() {
        return;
    }

    // Collect (a) SetLits of bare model values, and (b) unions of an existing AtomType with bare model values.
    let mut mv_sets: Vec<BTreeSet<String>> = Vec::new();
    let mut atom_attachments: HashMap<String, BTreeSet<String>> = HashMap::new(); // atom_tla_name -> {bare_mv_tla_names}

    fn walk_mv(
        expr: &Expr,
        bare_mvs: &HashMap<String, String>,
        env: &TypeEnv,
        mv_sets: &mut Vec<BTreeSet<String>>,
        atom_attachments: &mut HashMap<String, BTreeSet<String>>,
    ) {
        match &expr.kind {
            ExprKind::SetLit(items) if !items.is_empty() => {
                let mut found = BTreeSet::new();
                let mut all_mv_or_sentinel = true;
                for it in items {
                    if let ExprKind::Ident(n) = &it.kind {
                        if bare_mvs.contains_key(n) {
                            found.insert(n.clone());
                        } else if !env.sentinels.contains_key(n) {
                            all_mv_or_sentinel = false;
                        }
                    } else {
                        all_mv_or_sentinel = false;
                    }
                }
                if all_mv_or_sentinel && !found.is_empty() {
                    mv_sets.push(found);
                }
                for it in items {
                    walk_mv(it, bare_mvs, env, mv_sets, atom_attachments);
                }
            }
            ExprKind::Infix(InfixOp::Cup, a, b) => {
                let check_pair =
                    |atom_e: &Expr, set_e: &Expr, att: &mut HashMap<String, BTreeSet<String>>| {
                        if let ExprKind::Ident(an) = &atom_e.kind
                            && env.atom_types.contains_key(an)
                            && let ExprKind::SetLit(items) = &set_e.kind
                        {
                            for it in items {
                                if let ExprKind::Ident(mn) = &it.kind
                                    && bare_mvs.contains_key(mn)
                                {
                                    att.entry(an.clone()).or_default().insert(mn.clone());
                                }
                            }
                        }
                    };
                check_pair(a, b, atom_attachments);
                check_pair(b, a, atom_attachments);
                walk_mv(a, bare_mvs, env, mv_sets, atom_attachments);
                walk_mv(b, bare_mvs, env, mv_sets, atom_attachments);
            }
            ExprKind::Infix(_, a, b) => {
                walk_mv(a, bare_mvs, env, mv_sets, atom_attachments);
                walk_mv(b, bare_mvs, env, mv_sets, atom_attachments);
            }
            ExprKind::Prefix(_, e) | ExprKind::Postfix(_, e) | ExprKind::FieldAccess(e, _) => {
                walk_mv(e, bare_mvs, env, mv_sets, atom_attachments);
            }
            ExprKind::ConjList(xs) | ExprKind::DisjList(xs) | ExprKind::TupleLit(xs) => {
                for x in xs {
                    walk_mv(x, bare_mvs, env, mv_sets, atom_attachments);
                }
            }
            ExprKind::Apply { callee, args } => {
                walk_mv(callee, bare_mvs, env, mv_sets, atom_attachments);
                for a in args {
                    walk_mv(a, bare_mvs, env, mv_sets, atom_attachments);
                }
            }
            ExprKind::Quant { bounds, body, .. } => {
                for b in bounds {
                    walk_mv(&b.domain, bare_mvs, env, mv_sets, atom_attachments);
                }
                walk_mv(body, bare_mvs, env, mv_sets, atom_attachments);
            }
            ExprKind::UnboundedQuant { body, .. } | ExprKind::TemporalQuant { body, .. } => {
                walk_mv(body, bare_mvs, env, mv_sets, atom_attachments);
            }
            ExprKind::Choose { domain, body, .. } => {
                if let Some(d) = domain {
                    walk_mv(d, bare_mvs, env, mv_sets, atom_attachments);
                }
                walk_mv(body, bare_mvs, env, mv_sets, atom_attachments);
            }
            ExprKind::If { cond, then_br, else_br } => {
                walk_mv(cond, bare_mvs, env, mv_sets, atom_attachments);
                walk_mv(then_br, bare_mvs, env, mv_sets, atom_attachments);
                walk_mv(else_br, bare_mvs, env, mv_sets, atom_attachments);
            }
            ExprKind::Case { arms, other } => {
                for (g, v) in arms {
                    walk_mv(g, bare_mvs, env, mv_sets, atom_attachments);
                    walk_mv(v, bare_mvs, env, mv_sets, atom_attachments);
                }
                if let Some(o) = other {
                    walk_mv(o, bare_mvs, env, mv_sets, atom_attachments);
                }
            }
            ExprKind::Let { defs, body } => {
                for d in defs {
                    walk_mv(&d.body, bare_mvs, env, mv_sets, atom_attachments);
                }
                walk_mv(body, bare_mvs, env, mv_sets, atom_attachments);
            }
            ExprKind::SetFilter { bound, filter } => {
                walk_mv(&bound.domain, bare_mvs, env, mv_sets, atom_attachments);
                walk_mv(filter, bare_mvs, env, mv_sets, atom_attachments);
            }
            ExprKind::SetMap { expr: e, bounds } | ExprKind::FuncLit { bounds, body: e } => {
                for b in bounds {
                    walk_mv(&b.domain, bare_mvs, env, mv_sets, atom_attachments);
                }
                walk_mv(e, bare_mvs, env, mv_sets, atom_attachments);
            }
            ExprKind::FuncSet { domain, codomain } => {
                walk_mv(domain, bare_mvs, env, mv_sets, atom_attachments);
                walk_mv(codomain, bare_mvs, env, mv_sets, atom_attachments);
            }
            ExprKind::FuncApply { base, args } => {
                walk_mv(base, bare_mvs, env, mv_sets, atom_attachments);
                for a in args {
                    walk_mv(a, bare_mvs, env, mv_sets, atom_attachments);
                }
            }
            ExprKind::RecordLit(fs) | ExprKind::RecordSet(fs) => {
                for (_, v) in fs {
                    walk_mv(v, bare_mvs, env, mv_sets, atom_attachments);
                }
            }
            ExprKind::Except { base, updates } => {
                walk_mv(base, bare_mvs, env, mv_sets, atom_attachments);
                for u in updates {
                    walk_mv(&u.value, bare_mvs, env, mv_sets, atom_attachments);
                }
            }
            _ => {}
        }
    }

    for d in &module.defs {
        walk_mv(&d.body, &bare_mvs, env, &mut mv_sets, &mut atom_attachments);
    }
    for a in &module.assumes {
        walk_mv(&a.expr, &bare_mvs, env, &mut mv_sets, &mut atom_attachments);
    }

    // A fixed model value compared with a configured domain may also
    // flow through the same state variable without ever occurring in a
    // literal set. Share storage but keep the declared set exact. Restrict
    // this evidence to global conjuncts with no intervening binders.
    fn domain_tests<'a>(expr: &'a Expr, out: &mut Vec<(&'a str, &'a str)>) {
        match &expr.kind {
            ExprKind::ConjList(xs) => {
                for x in xs {
                    domain_tests(x, out);
                }
            }
            ExprKind::Infix(InfixOp::And, a, b) => {
                domain_tests(a, out);
                domain_tests(b, out);
            }
            ExprKind::Infix(InfixOp::In | InfixOp::NotIn, a, b) => {
                if let (ExprKind::Ident(value), ExprKind::Ident(domain)) = (&a.kind, &b.kind) {
                    out.push((value, domain));
                }
            }
            _ => {}
        }
    }
    let mut tests = Vec::new();
    for a in &module.assumes {
        domain_tests(&a.expr, &mut tests);
    }
    for (value, domain) in tests {
        if let Some(atom) = bare_mvs.get(value)
            && env.atom_types.contains_key(domain)
            && !env.sentinels.contains_key(value)
        {
            for (alias, other) in &bare_mvs {
                if other == atom && !atom_attachments.values().any(|names| names.contains(alias)) {
                    atom_attachments.entry(domain.to_string()).or_default().insert(alias.clone());
                }
            }
        }
    }

    // An integer domain, an opaque configured absence and a record
    // already need distinct sum arms. Use an atom for this absence so
    // it cannot alias the None of an unrelated optional field.
    if env.sentinels.len() > 1
        && env.sentinels.keys().all(|n| {
            bare_mvs.get(n) == Some(n) && bare_mvs.values().filter(|v| *v == n).count() == 1
        })
    {
        for d in &module.defs {
            let ExprKind::RecordSet(fields) = &d.body.kind else { continue };
            if !d.params.is_empty() {
                continue;
            }
            for (_, domain) in fields {
                let Some([values, name, records]) = mixed_payload(domain) else { continue };
                if env.sentinels.contains_key(&name)
                    && cfg.constants.iter().any(|c| {
                        c.module.is_none()
                            && c.name == values
                            && matches!(&c.kind,AssignKind::Value(CfgVal::Set(xs))
                            if !xs.is_empty() && xs.iter().all(|x|matches!(x,CfgVal::Int(_))))
                    })
                    && !cfg.constants.iter().any(|c| c.name == records)
                    && module.defs.iter().any(|r| {
                        r.name == records
                            && r.params.is_empty()
                            && matches!(r.body.kind, ExprKind::RecordSet(_))
                    })
                {
                    env.mixed_payloads.insert([values, name, records]);
                }
            }
        }
        for [_, name, _] in &env.mixed_payloads {
            env.sentinels.remove(name);
        }
    }

    // Even singleton extensions of separate domains may be compared or
    // exchanged later. A shared atom carrier preserves their identities.
    // Only promote values in configured atom unions. Keep Option for
    // a lone absence or an extension of a non-atom domain.
    if sentinel_member || env.sentinels.len() > 1 {
        let fixed: BTreeSet<_> = atom_attachments
            .values()
            .flatten()
            .filter(|name| env.sentinels.contains_key(*name))
            .cloned()
            .collect();
        if fixed.len() > 1 || (sentinel_member && !fixed.is_empty()) {
            for name in &fixed {
                env.sentinels.remove(name);
            }
            for extras in atom_attachments.values_mut() {
                if !extras.is_disjoint(&fixed) {
                    extras.extend(fixed.iter().cloned());
                }
            }
        }
    }

    // Names like None are only a hint. In a literal such as {Main, Stopper, None}
    // each configured model value denotes an atom of the same domain. Keep the
    // Option encoding for a standalone sentinel, e.g. (1..N) \cup {None}.
    for group in &mv_sets {
        if group.len() > 1 {
            for name in group {
                env.sentinels.remove(name);
            }
        }
    }
    for group in &mut mv_sets {
        group.retain(|name| !env.sentinels.contains_key(name));
    }
    atom_attachments.retain(|_, extras| {
        extras.retain(|name| !env.sentinels.contains_key(name));
        !extras.is_empty()
    });

    // Collect atom-set names declared symmetric in `.cfg` (`SYMMETRY Symmetry == Permutations(NODE)`):
    // NEVER merge fixed sentinel model values (like `Other` or `any`) into a symmetric atom type,
    // because Spock's `symmetry = [T]` permutes all atoms of `T`! Instead keep `T` pure (preserving
    // `symmetry = [T]`) and put the extra fixed model values in a separate non-symmetric `AtomType`
    // (`{T}Extra`), so `T \cup {Other}` lowers to a disjoint `Ty::Sum(T | TExtra)`.
    let mut sym_tla_sets: HashSet<String> = HashSet::new();
    if let Some(sym_op) = &cfg.symmetry
        && let Some(sdef) = module.defs.iter().find(|d| d.name == *sym_op)
    {
        fn collect_perm_args(e: &Expr, env: &TypeEnv, out: &mut HashSet<String>) {
            match &e.kind {
                ExprKind::Apply { callee, args } => {
                    if let ExprKind::Ident(f) = &callee.kind
                        && f == "Permutations"
                        && args.len() == 1
                        && let ExprKind::Ident(arg) = &args[0].kind
                    {
                        let base = env
                            .cfg_overrides
                            .iter()
                            .find_map(|(k, v)| if v == arg { Some(k.as_str()) } else { None })
                            .unwrap_or(arg.as_str());
                        out.insert(base.to_string());
                    }
                }
                ExprKind::Infix(InfixOp::Cup, a, b) => {
                    collect_perm_args(a, env, out);
                    collect_perm_args(b, env, out);
                }
                _ => {}
            }
        }
        collect_perm_args(&sdef.body, env, &mut sym_tla_sets);
    }

    // 1. Handle bare model values unioned with an existing AtomType (e.g. `NODE \cup {Other}`):
    //    For symmetric atom types, keep the symmetric type pure and give the extras their own
    //    non-symmetric `{Name}Extra` atom type; otherwise promote to a unified `{Name}Atom`.
    let mut attached_mvs: HashSet<String> = HashSet::new();
    for (atom_tla, extras) in atom_attachments {
        if sym_tla_sets.contains(&atom_tla)
            && let Some(orig_info) = env.atom_types.get(&atom_tla).cloned()
        {
            let extra_name = format!("{}Extra", orig_info.spock_name);
            let mut extra_atoms = Vec::new();
            for ex in &extras {
                attached_mvs.insert(ex.clone());
                if let Some(mv) = bare_mvs.get(ex) {
                    let spock_const = to_const_name(ex);
                    let atom_ident = mv.clone();
                    if !extra_atoms.contains(&atom_ident) {
                        extra_atoms.push(atom_ident.clone());
                    }
                    env.atom_members.insert(atom_ident.clone(), extra_name.clone());
                    env.consts.insert(
                        ex.clone(),
                        ConstInfo {
                            tla_name: ex.clone(),
                            spock_name: spock_const,
                            ty: Ty::Atom(extra_name.clone()),
                            derived_expr: None,
                            model_value: Some(atom_ident),
                        },
                    );
                }
            }
            if !extra_atoms.is_empty() {
                env.atom_types.insert(
                    extra_name.clone(),
                    AtomTypeInfo {
                        tla_name: extra_name.clone(),
                        spock_name: extra_name,
                        model_atoms: extra_atoms,
                    },
                );
            }
            continue;
        }
        let Some(orig_info) = env.atom_types.remove(&atom_tla) else { continue };
        let unified_name = format!("{}Atom", orig_info.spock_name);
        let mut all_atoms = orig_info.model_atoms.clone();
        for ex in &extras {
            attached_mvs.insert(ex.clone());
            if let Some(mv) = bare_mvs.get(ex) {
                let spock_const = to_const_name(ex);
                let atom_ident = mv.clone();
                if !all_atoms.contains(&atom_ident) {
                    all_atoms.push(atom_ident.clone());
                }
                env.atom_members.insert(atom_ident.clone(), unified_name.clone());
                env.consts.insert(
                    ex.clone(),
                    ConstInfo {
                        tla_name: ex.clone(),
                        spock_name: spock_const,
                        ty: Ty::Atom(unified_name.clone()),
                        derived_expr: None,
                        model_value: Some(atom_ident),
                    },
                );
            }
        }
        for a in &orig_info.model_atoms {
            env.atom_members.insert(a.clone(), unified_name.clone());
        }
        env.set_def_types.remove(&atom_tla);
        let orig_set_val = format!("{{{}}}", orig_info.model_atoms.join(", "));
        env.consts.insert(
            atom_tla.clone(),
            ConstInfo {
                tla_name: atom_tla.clone(),
                spock_name: to_const_name(&atom_tla),
                ty: Ty::Set(Box::new(Ty::Atom(unified_name.clone()))),
                derived_expr: None,
                model_value: Some(orig_set_val),
            },
        );
        env.atom_types.insert(
            unified_name.clone(),
            AtomTypeInfo {
                tla_name: unified_name.clone(),
                spock_name: unified_name.clone(),
                model_atoms: all_atoms,
            },
        );
        rewrite_atom_references(
            env,
            &HashSet::from([orig_info.spock_name, atom_tla]),
            &unified_name,
        );
    }

    // A scalar model value needs a carrier even when no set literal
    // mentions it. Preserve existing domains, including named sets whose
    // cardinality matters. A standalone sentinel still lowers to Option.
    if shared_atoms {
        mv_sets
            .push(bare_mvs.keys().filter(|k| !env.sentinels.contains_key(*k)).cloned().collect());
    } else {
        let grouped: HashSet<_> = mv_sets.iter().flatten().collect();
        let mut standalone = BTreeSet::new();
        let mut first_name = HashMap::new();
        let mut aliases = Vec::new();
        for a in &cfg.constants {
            if let AssignKind::Value(CfgVal::ModelValue(value)) = &a.kind
                && a.module.is_none()
                && bare_mvs.contains_key(&a.name)
                && !env.sentinels.contains_key(&a.name)
                && !attached_mvs.contains(&a.name)
            {
                if !grouped.contains(&a.name) {
                    standalone.insert(a.name.clone());
                }
                if let Some(prev) = first_name.insert(value, a.name.clone()) {
                    aliases.push(BTreeSet::from([prev, a.name.clone()]));
                }
            }
        }
        mv_sets.push(standalone);
        mv_sets.extend(aliases);
    }
    // A failed transition can write a value outside a declared type
    // invariant. Record each map's stored atoms independently of that
    // invariant so membership is checked against the original literal.
    fn map_updates(
        expr: &Expr,
        bare: &HashMap<String, String>,
        env: &TypeEnv,
        by_map: &mut BTreeMap<String, BTreeSet<String>>,
    ) {
        if let ExprKind::Except { base, updates } = &expr.kind
            && let ExprKind::Ident(map) = &base.kind
        {
            for update in updates {
                if matches!(update.path.as_slice(), [ExceptStep::Index(_)])
                    && let ExprKind::Ident(value) = &update.value.kind
                    && bare.contains_key(value)
                    && !env.sentinels.contains_key(value)
                {
                    by_map.entry(map.clone()).or_default().insert(value.clone());
                }
            }
        }
        crate::emit::visit_expr_children(expr, &mut |child| map_updates(child, bare, env, by_map));
    }
    let mut by_map = BTreeMap::new();
    for def in &module.defs {
        map_updates(&def.body, &bare_mvs, env, &mut by_map);
    }
    // Two record literals that fill the same field with different bare
    // model values must share one carrier: the field has a single type.
    fn field_atoms(
        expr: &Expr,
        bare: &HashMap<String, String>,
        env: &TypeEnv,
        by_field: &mut BTreeMap<String, BTreeSet<String>>,
    ) {
        if let ExprKind::RecordLit(fs) = &expr.kind {
            for (field, value) in fs {
                if let ExprKind::Ident(v) = &value.kind
                    && bare.contains_key(v)
                    && !env.sentinels.contains_key(v)
                {
                    by_field.entry(field.clone()).or_default().insert(v.clone());
                }
            }
        }
        crate::emit::visit_expr_children(expr, &mut |child| {
            field_atoms(child, bare, env, by_field)
        });
    }
    let mut by_field = BTreeMap::new();
    for def in &module.defs {
        field_atoms(&def.body, &bare_mvs, env, &mut by_field);
    }
    for (_, values) in by_field {
        if values.len() > 1 {
            mv_sets.push(values);
        }
    }
    for (map, values) in by_map {
        if values.len() > 1 && module.variables.contains(&map) {
            mv_sets.push(values);
        }
    }
    // 2. Union-find overlapping bare-MV sets (excluding already attached MVs).
    let mut groups: Vec<BTreeSet<String>> = Vec::new();
    for s in mv_sets {
        let filtered: BTreeSet<String> =
            s.into_iter().filter(|k| !attached_mvs.contains(k)).collect();
        if filtered.is_empty() {
            continue;
        }
        let mut overlapping = Vec::new();
        for (idx, g) in groups.iter().enumerate() {
            if g.intersection(&filtered).next().is_some() {
                overlapping.push(idx);
            }
        }
        if overlapping.is_empty() {
            groups.push(filtered);
        } else {
            let first = overlapping[0];
            groups[first].extend(filtered);
            for &idx in overlapping.iter().skip(1).rev() {
                let other = groups.remove(idx);
                groups[first].extend(other);
            }
        }
    }

    for (idx, group) in groups.into_iter().enumerate() {
        // Prefer naming the atom type after an `OpDef` `Name == {m1, m2, ...}` that equals this group.
        let matching_def = module.defs.iter().find(|d| {
            d.params.is_empty()
                && if let ExprKind::SetLit(items) = &d.body.kind {
                    let s: BTreeSet<String> = items
                        .iter()
                        .filter_map(|it| match &it.kind {
                            ExprKind::Ident(n) => Some(n.clone()),
                            _ => None,
                        })
                        .collect();
                    s == group
                } else {
                    false
                }
        });
        let mut type_name = if let Some(d) = matching_def {
            to_pascal(&d.name)
        } else {
            format!("ModelVal{}", idx + 1)
        };
        while env.atom_types.contains_key(&type_name)
            || env.enums.contains_key(&type_name)
            || env.structs.contains_key(&type_name)
            || env.tagged_enums.contains_key(&type_name)
        {
            type_name.push_str("Val");
        }
        let mut model_atoms = Vec::new();
        for k in &group {
            if let Some(mv) = bare_mvs.get(k) {
                let spock_const = to_const_name(k);
                let atom_ident = mv.clone();
                if !model_atoms.contains(&atom_ident) {
                    model_atoms.push(atom_ident.clone());
                }
                env.atom_members.insert(atom_ident.clone(), type_name.clone());
                env.consts.insert(
                    k.clone(),
                    ConstInfo {
                        tla_name: k.clone(),
                        spock_name: spock_const,
                        ty: Ty::Atom(type_name.clone()),
                        derived_expr: None,
                        model_value: Some(atom_ident),
                    },
                );
            }
        }
        env.atom_types.insert(
            type_name.clone(),
            AtomTypeInfo {
                tla_name: matching_def.map(|d| d.name.clone()).unwrap_or_else(|| type_name.clone()),
                spock_name: type_name.clone(),
                model_atoms,
            },
        );
        if let Some(d) = matching_def {
            env.set_def_types.insert(d.name.clone(), Ty::Atom(type_name));
        }
    }
}

/// Update all types classified before an atom domain was promoted or merged,
/// including nested types such as Set<Set<Node>>.
fn rewrite_atom_references(
    env: &mut TypeEnv,
    old_spock_names: &HashSet<String>,
    unified_name: &str,
) {
    fn rewrite_atom(ty: &mut Ty, olds: &HashSet<String>, new_name: &str) {
        match ty {
            Ty::Atom(n) if olds.contains(n) => *n = new_name.to_string(),
            Ty::Set(a) | Ty::Seq(a) | Ty::Option(a) => rewrite_atom(a, olds, new_name),
            Ty::Map(k, v) => {
                rewrite_atom(k, olds, new_name);
                rewrite_atom(v, olds, new_name);
            }
            Ty::Tuple(ts) => {
                for t in ts {
                    rewrite_atom(t, olds, new_name);
                }
            }
            _ => {}
        }
    }
    for ci in env.consts.values_mut() {
        rewrite_atom(&mut ci.ty, old_spock_names, unified_name);
    }
    for si in env.sentinels.values_mut() {
        rewrite_atom(&mut si.base_ty, old_spock_names, unified_name);
    }
    for t in env.set_def_types.values_mut().chain(env.aliases.values_mut()) {
        rewrite_atom(t, old_spock_names, unified_name);
    }
    let fields = env.structs.values_mut().flat_map(|s| &mut s.fields);
    let payloads =
        env.tagged_enums.values_mut().flat_map(|e| &mut e.variants).flat_map(|v| &mut v.fields);
    let variants = env.sums.values_mut().flat_map(|s| &mut s.variants);
    for (_, t) in fields.chain(payloads).chain(variants) {
        rewrite_atom(t, old_spock_names, unified_name);
    }
}

fn merge_unioned_atom_types(
    module: &TlaModule,
    cfg: &TlcConfig,
    env: &mut TypeEnv,
    shared_atoms: bool,
) {
    if env.atom_types.len() < 2 {
        return;
    }
    let mut pairs: Vec<(String, String)> = Vec::new();
    if shared_atoms {
        let mut names = env.atom_types.keys();
        if let Some(first) = names.next() {
            pairs.extend(names.map(|name| (first.clone(), name.clone())));
        }
    }
    // A model value has a single identity across all configured sets.
    // atom_members keeps only its last owner, so discover overlaps directly
    // from the complete domains, including equal sets with different names.
    let mut owner = HashMap::new();
    for (name, info) in &env.atom_types {
        for atom in &info.model_atoms {
            if let Some(prev) = owner.insert(atom, name)
                && prev != name
            {
                pairs.push((prev.clone(), name.clone()));
            }
        }
    }
    for def in &module.defs {
        find_atom_unions(&def.body, env, &mut pairs);
    }
    for a in &module.assumes {
        find_atom_unions(&a.expr, env, &mut pairs);
    }
    // Also detect `.cfg` set literals that mix atoms from different atom types
    // (e.g. SlushProtocol's `HostMapping = {{n1, l1, q1}, {n2, l2, q2}, {n3, l3, q3}}`).
    fn collect_cfg_atom_mixes(v: &CfgVal, env: &TypeEnv, out: &mut Vec<(String, String)>) {
        if let CfgVal::Set(items) = v {
            let mut atom_tlas: Vec<String> = Vec::new();
            for it in items {
                if let CfgVal::ModelValue(mv) = it
                    && let Some(spock_ty) = env.atom_members.get(mv)
                    && let Some((tla_name, _)) =
                        env.atom_types.iter().find(|(_, info)| info.spock_name == *spock_ty)
                    && !atom_tlas.contains(tla_name)
                {
                    atom_tlas.push(tla_name.clone());
                }
                collect_cfg_atom_mixes(it, env, out);
            }
            for w in atom_tlas.windows(2) {
                out.push((w[0].clone(), w[1].clone()));
            }
        }
    }
    for a in &cfg.constants {
        if let AssignKind::Value(v) = &a.kind {
            collect_cfg_atom_mixes(v, env, &mut pairs);
        }
    }
    if pairs.is_empty() {
        return;
    }

    // Group connected atom types into equivalence classes.
    let mut groups: Vec<BTreeSet<String>> = Vec::new();
    for (a, b) in pairs {
        let ia = groups.iter().position(|g| g.contains(&a));
        let ib = groups.iter().position(|g| g.contains(&b));
        match (ia, ib) {
            (Some(i), Some(j)) if i == j => {}
            (Some(i), Some(j)) => {
                let (lo, hi) = if i < j { (i, j) } else { (j, i) };
                let other = groups.remove(hi);
                groups[lo].extend(other);
            }
            (Some(i), None) => {
                groups[i].insert(b);
            }
            (None, Some(j)) => {
                groups[j].insert(a);
            }
            (None, None) => {
                let mut g = BTreeSet::new();
                g.insert(a);
                g.insert(b);
                groups.push(g);
            }
        }
    }

    let mut next = 1;
    for group in groups {
        let unified_name = loop {
            let ty = if next == 1 { "Atom".to_string() } else { format!("Atom{next}") };
            next += 1;
            if !env.atom_types.values().any(|at| at.spock_name == ty)
                && !env.enums.contains_key(&ty)
                && !env.consts.contains_key(&ty)
                && !env.set_def_types.contains_key(&ty)
            {
                break ty;
            }
        };
        let mut all_atoms = Vec::new();
        let mut old_spock_names: HashSet<String> = HashSet::new();
        for name in &group {
            if let Some(info) = env.atom_types.remove(name) {
                old_spock_names.insert(info.spock_name.clone());
                for a in &info.model_atoms {
                    if !all_atoms.contains(a) {
                        all_atoms.push(a.clone());
                    }
                    env.atom_members.insert(a.clone(), unified_name.clone());
                }
                env.set_def_types.remove(name);
                let spock_const = to_const_name(name);
                let model_val = format!("{{{}}}", info.model_atoms.join(", "));
                env.consts.insert(
                    name.clone(),
                    ConstInfo {
                        tla_name: name.clone(),
                        spock_name: spock_const,
                        ty: Ty::Set(Box::new(Ty::Atom(unified_name.clone()))),
                        derived_expr: None,
                        model_value: Some(model_val),
                    },
                );
            }
        }
        // Rewrite any already-classified consts, sentinels, or set_def_types referencing merged atom names
        // (e.g. SlushProtocol's `HOST_MAPPING: Set<Set<Node>>` -> `Set<Set<Atom>>`).
        rewrite_atom_references(env, &old_spock_names, &unified_name);
        env.atom_types.insert(
            unified_name.clone(),
            AtomTypeInfo {
                tla_name: unified_name.clone(),
                spock_name: unified_name.clone(),
                model_atoms: all_atoms,
            },
        );
    }
}

fn merge_unioned_enums(module: &TlaModule, env: &mut TypeEnv) {
    if env.enums.len() < 2 {
        return;
    }
    let mut pairs: Vec<(String, String)> = Vec::new();
    fn find_enum_unions(expr: &Expr, env: &TypeEnv, out: &mut Vec<(String, String)>) {
        match &expr.kind {
            ExprKind::Infix(InfixOp::Cup, lhs, rhs) => {
                let parts = flatten_cup(expr);
                let mut enames: Vec<String> = Vec::new();
                for p in &parts {
                    if let ExprKind::Ident(n) = &p.kind
                        && let Some(Ty::Enum(en)) = env.set_def_types.get(n)
                        && !enames.contains(en)
                    {
                        enames.push(en.clone());
                    }
                }
                for w in enames.windows(2) {
                    out.push((w[0].clone(), w[1].clone()));
                }
                find_enum_unions(lhs, env, out);
                find_enum_unions(rhs, env, out);
            }
            ExprKind::Infix(_, a, b) => {
                find_enum_unions(a, env, out);
                find_enum_unions(b, env, out);
            }
            ExprKind::Prefix(_, e) | ExprKind::Postfix(_, e) | ExprKind::FieldAccess(e, _) => {
                find_enum_unions(e, env, out);
            }
            ExprKind::ConjList(xs)
            | ExprKind::DisjList(xs)
            | ExprKind::SetLit(xs)
            | ExprKind::TupleLit(xs) => {
                for x in xs {
                    find_enum_unions(x, env, out);
                }
            }
            ExprKind::Apply { callee, args } => {
                find_enum_unions(callee, env, out);
                for a in args {
                    find_enum_unions(a, env, out);
                }
            }
            ExprKind::Quant { bounds, body, .. } => {
                for b in bounds {
                    find_enum_unions(&b.domain, env, out);
                }
                find_enum_unions(body, env, out);
            }
            ExprKind::If { cond, then_br, else_br } => {
                find_enum_unions(cond, env, out);
                find_enum_unions(then_br, env, out);
                find_enum_unions(else_br, env, out);
            }
            ExprKind::Let { defs, body } => {
                for d in defs {
                    find_enum_unions(&d.body, env, out);
                }
                find_enum_unions(body, env, out);
            }
            ExprKind::SetFilter { bound, filter } => {
                find_enum_unions(&bound.domain, env, out);
                find_enum_unions(filter, env, out);
            }
            ExprKind::SetMap { expr: e, bounds } | ExprKind::FuncLit { bounds, body: e } => {
                for b in bounds {
                    find_enum_unions(&b.domain, env, out);
                }
                find_enum_unions(e, env, out);
            }
            ExprKind::FuncSet { domain, codomain } => {
                find_enum_unions(domain, env, out);
                find_enum_unions(codomain, env, out);
            }
            ExprKind::RecordSet(fs) | ExprKind::RecordLit(fs) => {
                for (_, v) in fs {
                    find_enum_unions(v, env, out);
                }
            }
            _ => {}
        }
    }
    for d in &module.defs {
        find_enum_unions(&d.body, env, &mut pairs);
    }
    if pairs.is_empty() {
        return;
    }
    let mut groups: Vec<BTreeSet<String>> = Vec::new();
    for (a, b) in pairs {
        let ia = groups.iter().position(|g| g.contains(&a));
        let ib = groups.iter().position(|g| g.contains(&b));
        match (ia, ib) {
            (Some(i), Some(j)) if i == j => {}
            (Some(i), Some(j)) => {
                let (lo, hi) = if i < j { (i, j) } else { (j, i) };
                let other = groups.remove(hi);
                groups[lo].extend(other);
            }
            (Some(i), None) => {
                groups[i].insert(b);
            }
            (None, Some(j)) => {
                groups[j].insert(a);
            }
            (None, None) => {
                let mut g = BTreeSet::new();
                g.insert(a);
                g.insert(b);
                groups.push(g);
            }
        }
    }
    for (idx, group) in groups.into_iter().enumerate() {
        let mut unified_name =
            if idx == 0 { "EnumVal".to_string() } else { format!("EnumVal{}", idx + 1) };
        while env.enums.contains_key(&unified_name) || env.atom_types.contains_key(&unified_name) {
            unified_name.push('_');
        }
        let mut all_variants: Vec<(String, String)> = Vec::new();
        let mut member_variants: HashMap<String, Vec<String>> = HashMap::new();
        for en in &group {
            if let Some(edef) = env.enums.remove(en) {
                let mut ctors = Vec::new();
                for (s, c) in edef.variants {
                    ctors.push(c.clone());
                    if !all_variants.iter().any(|(es, _)| es == &s) {
                        all_variants.push((s, c));
                    }
                }
                member_variants.insert(en.clone(), ctors);
            }
        }
        env.enums.insert(
            unified_name.clone(),
            EnumDef { name: unified_name.clone(), variants: all_variants },
        );
        // Convert each merged enum's `set_def_types` entries into `const`s of `Set<UnifiedEnum>`!
        let old_set_defs: Vec<(String, String)> = env
            .set_def_types
            .iter()
            .filter_map(|(tla, ty)| match ty {
                Ty::Enum(en) if group.contains(en) => Some((tla.clone(), en.clone())),
                _ => None,
            })
            .collect();
        for (tla, en) in old_set_defs {
            env.set_def_types.remove(&tla);
            if let Some(ctors) = member_variants.get(&en) {
                let vals: Vec<String> =
                    ctors.iter().map(|c| env.format_ctor(&unified_name, c)).collect();
                env.consts.insert(
                    tla.clone(),
                    ConstInfo {
                        tla_name: tla.clone(),
                        spock_name: to_const_name(&tla),
                        ty: Ty::Set(Box::new(Ty::Enum(unified_name.clone()))),
                        derived_expr: None,
                        model_value: Some(format!("{{{}}}", vals.join(", "))),
                    },
                );
            }
        }
    }
}

fn find_atom_unions(expr: &Expr, env: &TypeEnv, out: &mut Vec<(String, String)>) {
    match &expr.kind {
        ExprKind::Infix(InfixOp::Cup, lhs, rhs) => {
            // Handle n-way chained unions `A \cup B \cup C`!
            let parts = flatten_cup(expr);
            let mut atom_names: Vec<String> = Vec::new();
            // A singleton may be the only reference to a configured
            // process in a chain such as {Main} \cup Workers \cup {Scheduler}.
            // Group by the owning atom domain, keeping the original sets as
            // explicit constants when several domains share storage.
            let mut include = |name: &str, member: bool| {
                let owner = if !member && env.atom_types.contains_key(name) {
                    name
                } else {
                    let Some(info) = env.consts.get(name) else { return };
                    let ty = match (&info.ty, member) {
                        (Ty::Atom(t), true) => t,
                        (Ty::Set(elem), false) if let Ty::Atom(t) = elem.as_ref() => t,
                        _ => return,
                    };
                    let Some((key, _)) = env.atom_types.iter().find(|(_, v)| &v.spock_name == ty)
                    else {
                        return;
                    };
                    key
                };
                if !atom_names.iter().any(|s| s == owner) {
                    atom_names.push(owner.to_owned());
                }
            };
            for p in &parts {
                match &p.kind {
                    ExprKind::Ident(n) => include(n, false),
                    ExprKind::SetLit(items) => {
                        for item in items {
                            if let ExprKind::Ident(n) = &item.kind {
                                include(n, true);
                            }
                        }
                    }
                    _ => {}
                }
            }
            for w in atom_names.windows(2) {
                out.push((w[0].clone(), w[1].clone()));
            }
            find_atom_unions(lhs, env, out);
            find_atom_unions(rhs, env, out);
        }
        ExprKind::Infix(_, a, b) => {
            find_atom_unions(a, env, out);
            find_atom_unions(b, env, out);
        }
        ExprKind::Prefix(_, e) | ExprKind::Postfix(_, e) | ExprKind::FieldAccess(e, _) => {
            find_atom_unions(e, env, out);
        }
        ExprKind::ConjList(xs)
        | ExprKind::DisjList(xs)
        | ExprKind::SetLit(xs)
        | ExprKind::TupleLit(xs) => {
            for x in xs {
                find_atom_unions(x, env, out);
            }
        }
        ExprKind::Apply { callee, args } => {
            find_atom_unions(callee, env, out);
            for a in args {
                find_atom_unions(a, env, out);
            }
        }
        ExprKind::Quant { bounds, body, .. } => {
            for b in bounds {
                find_atom_unions(&b.domain, env, out);
            }
            find_atom_unions(body, env, out);
        }
        ExprKind::If { cond, then_br, else_br } => {
            find_atom_unions(cond, env, out);
            find_atom_unions(then_br, env, out);
            find_atom_unions(else_br, env, out);
        }
        ExprKind::Let { defs, body } => {
            for d in defs {
                find_atom_unions(&d.body, env, out);
            }
            find_atom_unions(body, env, out);
        }
        ExprKind::SetFilter { bound, filter } => {
            find_atom_unions(&bound.domain, env, out);
            find_atom_unions(filter, env, out);
        }
        ExprKind::SetMap { expr: e, bounds } | ExprKind::FuncLit { bounds, body: e } => {
            for b in bounds {
                find_atom_unions(&b.domain, env, out);
            }
            find_atom_unions(e, env, out);
        }
        ExprKind::FuncSet { domain, codomain } => {
            find_atom_unions(domain, env, out);
            find_atom_unions(codomain, env, out);
        }
        ExprKind::FuncApply { base, args } => {
            find_atom_unions(base, env, out);
            for a in args {
                find_atom_unions(a, env, out);
            }
        }
        ExprKind::RecordLit(fs) | ExprKind::RecordSet(fs) => {
            for (_, v) in fs {
                find_atom_unions(v, env, out);
            }
        }
        ExprKind::Except { base, updates } => {
            find_atom_unions(base, env, out);
            for u in updates {
                find_atom_unions(&u.value, env, out);
            }
        }
        _ => {}
    }
}

pub fn split_conjuncts(expr: &Expr) -> Vec<&Expr> {
    match &expr.kind {
        ExprKind::ConjList(xs) => xs.iter().flat_map(|e| split_conjuncts(e)).collect(),
        ExprKind::DisjList(xs) if xs.len() == 1 => split_conjuncts(&xs[0]),
        ExprKind::Infix(InfixOp::And, a, b) => {
            let mut v = split_conjuncts(a);
            v.extend(split_conjuncts(b));
            v
        }
        _ => vec![expr],
    }
}

pub fn split_disjuncts(expr: &Expr) -> Vec<&Expr> {
    match &expr.kind {
        ExprKind::DisjList(xs) => xs.iter().flat_map(|e| split_disjuncts(e)).collect(),
        ExprKind::Infix(InfixOp::Or, a, b) => {
            let mut v = split_disjuncts(a);
            v.extend(split_disjuncts(b));
            v
        }
        _ => vec![expr],
    }
}

/// Naming helpers (idiomatic Spock conventions).
pub fn to_pascal(s: &str) -> String {
    // Keep already-uppercase short acronyms like RM intact.
    if s.len() <= 3 && s.chars().all(|c| c.is_ascii_uppercase()) {
        return s.to_string();
    }
    let mut out = String::new();
    let mut cap_next = true;
    for ch in s.chars() {
        if ch == '_' || ch == '-' || ch == ' ' {
            cap_next = true;
        } else if cap_next {
            out.push(ch.to_ascii_uppercase());
            cap_next = false;
        } else {
            out.push(ch);
        }
    }
    let res = if out.is_empty() || out.chars().next().is_some_and(|c| c.is_ascii_digit()) {
        format!("T{out}")
    } else {
        out
    };
    if res == "State" { "StateKind".into() } else { res }
}

pub fn to_variant_name(s: &str) -> String {
    let mut out = String::new();
    let mut cap_next = true;
    for ch in s.chars() {
        if !ch.is_ascii_alphanumeric() {
            cap_next = true;
        } else if cap_next {
            out.push(ch.to_ascii_uppercase());
            cap_next = false;
        } else {
            out.push(ch);
        }
    }
    if out.is_empty() {
        "Empty".into()
    } else if out.chars().next().is_some_and(|c| c.is_ascii_digit()) {
        format!("M{out}")
    } else {
        out
    }
}

pub fn to_const_name(s: &str) -> String {
    to_snake(s).to_ascii_uppercase()
}

pub fn to_snake(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 4);
    let chars: Vec<char> = s.chars().collect();
    for (i, &ch) in chars.iter().enumerate() {
        if ch == '-' {
            out.push('_');
        } else if ch.is_ascii_uppercase() {
            let prev_lower = i > 0 && chars[i - 1].is_ascii_lowercase();
            let next_lower = i + 1 < chars.len() && chars[i + 1].is_ascii_lowercase();
            if i > 0
                && chars[i - 1] != '_'
                && (prev_lower || (chars[i - 1].is_ascii_uppercase() && next_lower))
            {
                out.push('_');
            }
            out.push(ch.to_ascii_lowercase());
        } else {
            out.push(ch);
        }
    }
    if out.chars().next().is_some_and(|c| c.is_ascii_digit()) {
        format!("m_{out}")
    } else {
        escape_spock_keyword(&out)
    }
}

pub fn escape_spock_keyword(s: &str) -> String {
    match s {
        "in" => "input".into(),
        "as" => "as_v".into(),
        "self" => "p".into(),
        "type" => "kind".into(),
        "match" => "matched".into(),
        "let" => "let_v".into(),
        "fn" => "fn_v".into(),
        "action" => "act".into(),
        "model" => "mdl".into(),
        "spec" => "spc".into(),
        "struct" => "strct".into(),
        "impl" => "imp".into(),
        "trait" => "trt".into(),
        "const" => "cst".into(),
        "use" => "used".into(),
        "any" => "any_v".into(),
        "all" => "all_v".into(),
        "exists" => "exists_v".into(),
        "choose" => "chosen".into(),
        "require" => "req".into(),
        "if" => "if_v".into(),
        "else" => "else_v".into(),
        "for" => "for_v".into(),
        "true" => "true_v".into(),
        "false" => "false_v".into(),
        "init" => "init_v".into(),
        _ => s.to_string(),
    }
}

fn sum_variant_name(ty: &Ty) -> String {
    match ty {
        Ty::Atom(n) | Ty::Alias(n) | Ty::Enum(n) | Ty::TaggedEnum(n) | Ty::Struct(n) => {
            format!("V{n}")
        }
        Ty::Int | Ty::Nat | Ty::Range { .. } => "VInt".into(),
        Ty::Bool => "VBool".into(),
        Ty::Str => "VStr".into(),
        Ty::Set(_) => "VSet".into(),
        Ty::Seq(_) => "VSeq".into(),
        _ => "VOther".into(),
    }
}

fn tuples_need_sum(xs: &[Ty], ys: &[Ty], solver: &Solver) -> bool {
    if xs.is_empty() || ys.is_empty() || xs.len() == ys.len() {
        return false;
    }
    let resolved: Vec<Ty> = xs
        .iter()
        .chain(ys.iter())
        .map(|t| solver.resolve(t))
        .filter(|t| !matches!(t, Ty::Var(_) | Ty::Unknown(_)))
        .collect();
    let Some(first) = resolved.first() else {
        return false;
    };
    resolved.iter().skip(1).any(|t| {
        if t == first {
            return false;
        }
        if first.is_int_like() && t.is_int_like() {
            return false;
        }
        if matches!((first, t), (Ty::Str, Ty::Enum(_)) | (Ty::Enum(_), Ty::Str)) {
            return false;
        }
        true
    })
}

fn sum_parts(a: &Ty, b: &Ty, env: &TypeEnv) -> Vec<Ty> {
    let mut parts: Vec<Ty> = Vec::new();
    for t in [a, b] {
        if let Ty::Sum(sn) = t
            && let Some(sd) = env.sums.get(sn)
        {
            for (_, vt) in &sd.variants {
                if !parts.contains(vt) {
                    parts.push(vt.clone());
                }
            }
        } else if !parts.contains(t) {
            parts.push(t.clone());
        }
    }
    parts
}

fn find_or_create_sum_type(a: &Ty, b: &Ty, hint_name: &str, env: &mut TypeEnv) -> Ty {
    find_or_create_sum_from_parts(sum_parts(a, b, env), hint_name, env)
}

/// A shared string field the clash pass lowers to a tagged enum keeps its
/// own representation, so the record-row sum must not take it over.
fn has_tagged_discriminant(a: &str, b: &str, env: &TypeEnv, solver: &Solver) -> bool {
    let candidates = ["type", "kind", "tag", "mtype", "op", "procedure", "t"];
    let (Some(sa), Some(sb)) = (env.structs.get(a), env.structs.get(b)) else { return false };
    candidates.iter().any(|name| {
        let lookup = |sd: &StructDef| {
            sd.fields
                .iter()
                .find(|(k, _)| k == name)
                .map(|(_, t)| solver.resolve(t))
        };
        match (lookup(sa), lookup(sb)) {
            (Some(x), Some(y)) => {
                matches!(x, Ty::Str | Ty::Enum(_)) && matches!(y, Ty::Str | Ty::Enum(_))
            }
            _ => false,
        }
    })
}

fn find_or_create_sum_from_parts(parts: Vec<Ty>, hint_name: &str, env: &mut TypeEnv) -> Ty {
    // Reuse an existing SumDef with the exact same set of variant payload types.
    for (name, sd) in &env.sums {
        if sd.variants.len() == parts.len()
            && parts.iter().all(|p| sd.variants.iter().any(|(_, v)| v == p))
        {
            return Ty::Sum(name.clone());
        }
    }
    let mut sname = {
        let base = to_pascal(hint_name);
        if base.is_empty() { "UnionVal".to_string() } else { format!("{base}Val") }
    };
    let mut idx = 2usize;
    while env.sums.contains_key(&sname)
        || env.enums.contains_key(&sname)
        || env.tagged_enums.contains_key(&sname)
        || env.structs.contains_key(&sname)
        || env.aliases.contains_key(&sname)
        || env.atom_types.values().any(|a| a.spock_name == sname)
    {
        sname = format!("UnionVal{idx}");
        idx += 1;
    }
    let mut variants: Vec<(String, Ty)> = Vec::new();
    for p in parts {
        let mut vn = sum_variant_name(&p);
        let mut vi = 2usize;
        while variants.iter().any(|(c, _)| c == &vn) {
            vn = format!("{}{vi}", sum_variant_name(&p));
            vi += 1;
        }
        variants.push((vn, p));
    }
    env.sums.insert(sname.clone(), SumDef { name: sname.clone(), variants });
    Ty::Sum(sname)
}

impl TypeEnv {
    pub(crate) fn atom_name<'a>(&'a self, source: &'a str) -> &'a str {
        self.atom_names.get(source).map_or(source, String::as_str)
    }

    pub(crate) fn render_atom_set(&self, atoms: &[String]) -> String {
        let names: Vec<_> = atoms.iter().map(|a| self.atom_name(a)).collect();
        format!("{{{}}}", names.join(", "))
    }
}

fn fresh_atom_name(mut candidate: String, reserved: &mut HashSet<String>) -> String {
    while !reserved.insert(candidate.clone()) {
        candidate.push('_');
    }
    candidate
}

/// Reserve every source spelling before allocating any generated one. The
/// sorted traversal also makes colliding case folds independent of cfg order.
fn allocate_atom_names(cfg: &TlcConfig, env: &mut TypeEnv) -> HashSet<String> {
    fn collect(v: &CfgVal, atoms: &mut BTreeSet<String>) {
        match v {
            CfgVal::ModelValue(mv) => {
                atoms.insert(mv.clone());
            }
            CfgVal::Set(items) => {
                for item in items {
                    collect(item, atoms);
                }
            }
            _ => {}
        }
    }
    let mut atoms: BTreeSet<_> = env
        .atom_members
        .keys()
        .chain(env.atom_types.values().flat_map(|t| &t.model_atoms))
        .cloned()
        .collect();
    let mut named = HashSet::new();
    for a in &cfg.constants {
        if let AssignKind::Value(v) = &a.kind {
            collect(v, &mut atoms);
            if let CfgVal::ModelValue(mv) = v {
                named.insert(mv);
            }
        }
    }
    let mut reserved: HashSet<_> = atoms
        .iter()
        .cloned()
        .chain(env.consts.values().filter_map(|ci| ci.model_value.clone()))
        .collect();
    for atom in atoms {
        let candidate = match atom.as_str() {
            "any" | "all" | "exists" | "in" | "let" | "fn" | "type" | "struct" | "impl"
            | "model" | "action" | "require" | "choose" | "one_of" | "match" | "if" | "else"
            | "self" | "Self" | "true" | "false" | "return" | "const" | "for" | "where" | "use"
            | "test" | "assert" | "assume" | "property" | "invariant" | "as" | "spec" | "trait" => {
                format!("{atom}_v")
            }
            _ if named.contains(&atom) && atom.starts_with(|c: char| c.is_ascii_uppercase()) => {
                format!("{}_atom", atom.to_ascii_lowercase())
            }
            _ => continue,
        };
        env.atom_names.insert(atom, fresh_atom_name(candidate, &mut reserved));
    }
    // Promoted domains were previously rendered as flat sets during
    // inference. Resolve those identifiers with the final names too.
    for ci in env.consts.values_mut() {
        if matches!(&ci.ty, Ty::Set(t) if matches!(**t, Ty::Atom(_)))
            && let Some(mv) = &ci.model_value
            && let Some(items) = mv.strip_prefix('{').and_then(|v| v.strip_suffix('}'))
        {
            let names: Vec<_> = items
                .split(", ")
                .map(|atom| env.atom_names.get(atom).map_or(atom, String::as_str))
                .collect();
            ci.model_value = Some(format!("{{{}}}", names.join(", ")));
        }
    }
    // A nested cfg literal is still structured here. Render only its model
    // values through the same mapping, leaving text and numbers unchanged.
    for a in &cfg.constants {
        if a.module.is_none()
            && let AssignKind::Value(v @ CfgVal::Set(_)) = &a.kind
            && env.consts.contains_key(&a.name)
        {
            let value = render_cfg_value(v, &|name| env.atom_name(name).to_owned());
            if let Some(ci) = env.consts.get_mut(&a.name) {
                ci.model_value = Some(value);
            }
        }
    }
    reserved
}

/// Any model constant can shadow an atom, even in another constant's set literal.
fn disambiguate_atom_constants(env: &mut TypeEnv) {
    let mut taken = HashSet::new();
    for atom in env.atom_members.keys().chain(env.atom_types.values().flat_map(|t| &t.model_atoms))
    {
        // Only the emitted name can shadow a constant. Keep the source constant
        // name when possible so TLC graph replay can resolve its model value.
        taken.insert(env.atom_name(atom).to_owned());
    }
    for c in env.consts.values_mut() {
        while !taken.insert(c.spock_name.clone()) {
            c.spock_name.push('_');
        }
    }
    for (_, name) in env.str_atom_members.values_mut() {
        if let Some(ci) = env.consts.get(name) {
            name.clone_from(&ci.spock_name);
        }
    }
}

fn expand_enum_variants_from_struct_uses(module: &TlaModule, env: &mut TypeEnv) {
    // Map field name -> unique enum name if every struct containing that field gives it that enum.
    let mut field_enum: HashMap<String, Option<String>> = HashMap::new();
    for sd in env.structs.values() {
        for (fk, ft) in &sd.fields {
            if let Ty::Enum(en) = ft {
                field_enum
                    .entry(fk.clone())
                    .and_modify(|cur| {
                        if cur.as_deref() != Some(en.as_str()) {
                            *cur = None;
                        }
                    })
                    .or_insert_with(|| Some(en.clone()));
            } else {
                field_enum.insert(fk.clone(), None);
            }
        }
    }
    let unique_field_enum: HashMap<String, String> =
        field_enum.into_iter().filter_map(|(k, v)| v.map(|en| (k, en))).collect();
    let var_enum: HashMap<String, String> = env
        .vars
        .iter()
        .filter_map(|(vn, vt)| match vt {
            Ty::Enum(en) => Some((vn.clone(), en.clone())),
            Ty::Option(inner) => match inner.as_ref() {
                Ty::Enum(en) => Some((vn.clone(), en.clone())),
                _ => None,
            },
            _ => None,
        })
        .collect();
    if unique_field_enum.is_empty() && var_enum.is_empty() {
        return;
    }

    let mut additions: Vec<(String, String)> = Vec::new();
    fn record_str_or_set(en: &str, expr: &Expr, out: &mut Vec<(String, String)>) {
        match &expr.kind {
            ExprKind::Str(s) => out.push((en.to_string(), s.clone())),
            ExprKind::SetLit(xs) => {
                for x in xs {
                    if let ExprKind::Str(s) = &x.kind {
                        out.push((en.to_string(), s.clone()));
                    }
                }
            }
            ExprKind::If { then_br, else_br, .. } => {
                record_str_or_set(en, then_br, out);
                record_str_or_set(en, else_br, out);
            }
            _ => {}
        }
    }
    fn walk(expr: &Expr, ufe: &HashMap<String, String>, out: &mut Vec<(String, String)>) {
        match &expr.kind {
            ExprKind::RecordLit(fs) | ExprKind::RecordSet(fs) => {
                for (fk, fv) in fs {
                    if let Some(en) = ufe.get(fk) {
                        record_str_or_set(en, fv, out);
                    }
                    walk(fv, ufe, out);
                }
            }
            ExprKind::Except { base, updates } => {
                walk(base, ufe, out);
                for u in updates {
                    if let Some(ExceptStep::Field(f)) = u.path.last()
                        && let Some(en) = ufe.get(f)
                    {
                        record_str_or_set(en, &u.value, out);
                    }
                    for s in &u.path {
                        if let ExceptStep::Index(args) = s {
                            for a in args {
                                walk(a, ufe, out);
                            }
                        }
                    }
                    walk(&u.value, ufe, out);
                }
            }
            ExprKind::Infix(InfixOp::Eq | InfixOp::Neq | InfixOp::In | InfixOp::NotIn, a, b) => {
                if let ExprKind::FieldAccess(_, f) = &a.kind
                    && let Some(en) = ufe.get(f)
                {
                    record_str_or_set(en, b, out);
                }
                if let ExprKind::FieldAccess(_, f) = &b.kind
                    && let Some(en) = ufe.get(f)
                {
                    record_str_or_set(en, a, out);
                }
                fn var_name(e: &Expr) -> Option<&str> {
                    match &e.kind {
                        ExprKind::Ident(n) => Some(n.as_str()),
                        ExprKind::Postfix(PostfixOp::Prime, inner) => match &inner.kind {
                            ExprKind::Ident(n) => Some(n.as_str()),
                            _ => None,
                        },
                        _ => None,
                    }
                }
                if let Some(vn) = var_name(a)
                    && let Some(en) = ufe.get(&format!("__var__{vn}"))
                {
                    record_str_or_set(en, b, out);
                }
                if let Some(vn) = var_name(b)
                    && let Some(en) = ufe.get(&format!("__var__{vn}"))
                {
                    record_str_or_set(en, a, out);
                }
                walk(a, ufe, out);
                walk(b, ufe, out);
            }
            ExprKind::Infix(_, a, b) => {
                walk(a, ufe, out);
                walk(b, ufe, out);
            }
            ExprKind::Prefix(_, e) | ExprKind::Postfix(_, e) | ExprKind::FieldAccess(e, _) => {
                walk(e, ufe, out);
            }
            ExprKind::ConjList(xs)
            | ExprKind::DisjList(xs)
            | ExprKind::SetLit(xs)
            | ExprKind::TupleLit(xs) => {
                for x in xs {
                    walk(x, ufe, out);
                }
            }
            ExprKind::Apply { callee, args } | ExprKind::FuncApply { base: callee, args } => {
                walk(callee, ufe, out);
                for a in args {
                    walk(a, ufe, out);
                }
            }
            ExprKind::Quant { bounds, body, .. }
            | ExprKind::SetMap { bounds, expr: body }
            | ExprKind::FuncLit { bounds, body } => {
                for b in bounds {
                    walk(&b.domain, ufe, out);
                }
                walk(body, ufe, out);
            }
            ExprKind::UnboundedQuant { body, .. } | ExprKind::TemporalQuant { body, .. } => {
                walk(body, ufe, out)
            }
            ExprKind::SetFilter { bound, filter } => {
                walk(&bound.domain, ufe, out);
                walk(filter, ufe, out);
            }
            ExprKind::Choose { domain, body, .. } => {
                if let Some(d) = domain {
                    walk(d, ufe, out);
                }
                walk(body, ufe, out);
            }
            ExprKind::If { cond, then_br, else_br } => {
                walk(cond, ufe, out);
                walk(then_br, ufe, out);
                walk(else_br, ufe, out);
            }
            ExprKind::Case { arms, other } => {
                for (g, v) in arms {
                    walk(g, ufe, out);
                    walk(v, ufe, out);
                }
                if let Some(o) = other {
                    walk(o, ufe, out);
                }
            }
            ExprKind::Let { defs, body } => {
                for d in defs {
                    walk(&d.body, ufe, out);
                }
                walk(body, ufe, out);
            }
            ExprKind::FuncSet { domain, codomain } => {
                walk(domain, ufe, out);
                walk(codomain, ufe, out);
            }
            _ => {}
        }
    }
    let mut combined_enum = unique_field_enum;
    for (vn, en) in var_enum {
        combined_enum.insert(format!("__var__{vn}"), en);
    }
    for d in &module.defs {
        walk(&d.body, &combined_enum, &mut additions);
    }
    for a in &module.assumes {
        walk(&a.expr, &combined_enum, &mut additions);
    }
    for (en, raw) in additions {
        if !env.closed_domain_enums.contains(&en)
            && let Some(ed) = env.enums.get_mut(&en)
            && !ed.variants.iter().any(|(r, _)| r == &raw)
        {
            let vname = to_variant_name(&raw);
            ed.variants.push((raw, vname));
        }
    }
}

type OpRawSigs = HashMap<String, (Vec<(String, Ty)>, Ty)>;

fn detect_polymorphic_struct_ops(
    module: &TlaModule,
    defs_by_name: &HashMap<String, &OpDef>,
    var_set: &HashSet<String>,
    op_raw_sigs: &OpRawSigs,
    env: &mut TypeEnv,
    solver: &mut Solver,
) {
    fn extract_struct_name(ty: &Ty) -> Option<String> {
        match ty {
            Ty::Struct(s) => Some(format!("S:{s}")),
            Ty::Set(t) | Ty::Seq(t) | Ty::Option(t) => match t.as_ref() {
                Ty::Struct(s) => Some(format!("S:{s}")),
                Ty::TaggedEnum(s) => Some(format!("T:{s}")),
                Ty::Atom(s) => Some(format!("A:{s}")),
                Ty::Enum(s) => Some(format!("E:{s}")),
                Ty::Int | Ty::Nat | Ty::Range { .. } => Some("I:Int".into()),
                Ty::Tuple(ts) => Some(format!("Tup:{}", ts.len())),
                _ => extract_struct_name(t),
            },
            Ty::Map(k, v)
                if matches!(k.as_ref(), Ty::Int | Ty::Nat)
                    || matches!(k.as_ref(), Ty::Range { lo, .. } if lo == "1") =>
            {
                match v.as_ref() {
                    Ty::Struct(s) => Some(s.clone()),
                    Ty::TaggedEnum(s) => Some(format!("T:{s}")),
                    Ty::Atom(s) => Some(format!("A:{s}")),
                    Ty::Enum(s) => Some(format!("E:{s}")),
                    Ty::Int | Ty::Nat | Ty::Range { .. } => Some("I:Int".into()),
                    Ty::Tuple(ts) => Some(format!("Tup:{}", ts.len())),
                    _ => extract_struct_name(v),
                }
            }
            Ty::Map(_, v) => match v.as_ref() {
                Ty::Bool => Some("M:Bool".into()),
                Ty::Int | Ty::Nat | Ty::Range { .. } => Some("M:Int".into()),
                Ty::Str => Some("M:Str".into()),
                Ty::Enum(s) => Some(format!("M:E:{s}")),
                Ty::Atom(s) => Some(format!("M:A:{s}")),
                Ty::Seq(_) => Some("M:Seq".into()),
                _ => extract_struct_name(v),
            },
            _ => None,
        }
    }
    #[derive(Default)]
    struct CallTypes {
        shapes: HashSet<String>,
        differs_from_parameter: bool,
    }
    let mut seen: HashMap<(String, usize), CallTypes> = HashMap::new();
    #[allow(clippy::too_many_arguments)]
    fn walk_calls(
        expr: &Expr,
        locals: &mut HashMap<String, Ty>,
        defs: &HashMap<String, &OpDef>,
        var_set: &HashSet<String>,
        op_sigs: &OpRawSigs,
        env: &mut TypeEnv,
        solver: &mut Solver,
        seen: &mut HashMap<(String, usize), CallTypes>,
    ) {
        match &expr.kind {
            ExprKind::Apply { callee, args } => {
                if let ExprKind::Ident(fname) = &callee.kind
                    && let Some(d) = defs.get(fname)
                    && !d.is_recursive
                    && !d.params.is_empty()
                    && !crate::action::expr_has_prime(&d.body)
                {
                    for (i, a) in args.iter().enumerate() {
                        let at = infer_expr(a, locals, defs, op_sigs, var_set, env, solver);
                        let resolved = solver.resolve(&at);
                        let used = seen.entry((fname.clone(), i)).or_default();
                        // Scalar element types distinguish actual calls, e.g.
                        // Set<Node> versus Set<Ballot>. They are not evidence
                        // that a helper with a single sequence parameter is
                        // structurally polymorphic: inlining such a wrapper
                        // can lose the expected type of nested empty tuples.
                        let shape = match &resolved {
                            Ty::Set(t) | Ty::Seq(t) | Ty::Option(t)
                                if matches!(t.as_ref(), Ty::Alias(_) | Ty::Bool | Ty::Str) =>
                            {
                                Some(format!("scalar:{t:?}"))
                            }
                            _ => extract_struct_name(&resolved),
                        };
                        if let Some(sn) = shape {
                            used.shapes.insert(sn);
                        }
                        if args.len() == 1 {
                            let formal = op_sigs.get(fname).and_then(|(ps, _)| ps.first());
                            used.differs_from_parameter |=
                                formal.is_none_or(|(_, ty)| solver.resolve(ty) != resolved);
                        }
                    }
                }
                for a in args {
                    walk_calls(a, locals, defs, var_set, op_sigs, env, solver, seen);
                }
            }
            ExprKind::Prefix(_, e) | ExprKind::Postfix(_, e) | ExprKind::FieldAccess(e, _) => {
                walk_calls(e, locals, defs, var_set, op_sigs, env, solver, seen);
            }
            ExprKind::Infix(_, a, b) => {
                walk_calls(a, locals, defs, var_set, op_sigs, env, solver, seen);
                walk_calls(b, locals, defs, var_set, op_sigs, env, solver, seen);
            }
            ExprKind::ConjList(xs)
            | ExprKind::DisjList(xs)
            | ExprKind::SetLit(xs)
            | ExprKind::TupleLit(xs) => {
                for x in xs {
                    walk_calls(x, locals, defs, var_set, op_sigs, env, solver, seen);
                }
            }
            ExprKind::FuncApply { base, args } => {
                walk_calls(base, locals, defs, var_set, op_sigs, env, solver, seen);
                for a in args {
                    walk_calls(a, locals, defs, var_set, op_sigs, env, solver, seen);
                }
            }
            ExprKind::Quant { bounds, body, .. }
            | ExprKind::SetMap { bounds, expr: body }
            | ExprKind::FuncLit { bounds, body } => {
                let mut inner = locals.clone();
                for b in bounds {
                    walk_calls(&b.domain, &mut inner, defs, var_set, op_sigs, env, solver, seen);
                    bind_one_bound(b, &mut inner, defs, op_sigs, var_set, env, solver);
                }
                walk_calls(body, &mut inner, defs, var_set, op_sigs, env, solver, seen);
            }
            ExprKind::UnboundedQuant { body, .. } | ExprKind::TemporalQuant { body, .. } => {
                walk_calls(body, locals, defs, var_set, op_sigs, env, solver, seen);
            }
            ExprKind::SetFilter { bound, filter } => {
                let mut inner = locals.clone();
                walk_calls(&bound.domain, &mut inner, defs, var_set, op_sigs, env, solver, seen);
                bind_one_bound(bound, &mut inner, defs, op_sigs, var_set, env, solver);
                walk_calls(filter, &mut inner, defs, var_set, op_sigs, env, solver, seen);
            }
            ExprKind::Choose { domain, body, .. } => {
                if let Some(d) = domain {
                    walk_calls(d, locals, defs, var_set, op_sigs, env, solver, seen);
                }
                walk_calls(body, locals, defs, var_set, op_sigs, env, solver, seen);
            }
            ExprKind::If { cond, then_br, else_br } => {
                walk_calls(cond, locals, defs, var_set, op_sigs, env, solver, seen);
                walk_calls(then_br, locals, defs, var_set, op_sigs, env, solver, seen);
                walk_calls(else_br, locals, defs, var_set, op_sigs, env, solver, seen);
            }
            ExprKind::Case { arms, other } => {
                for (g, v) in arms {
                    walk_calls(g, locals, defs, var_set, op_sigs, env, solver, seen);
                    walk_calls(v, locals, defs, var_set, op_sigs, env, solver, seen);
                }
                if let Some(o) = other {
                    walk_calls(o, locals, defs, var_set, op_sigs, env, solver, seen);
                }
            }
            ExprKind::Let { defs: lds, body } => {
                let mut inner = locals.clone();
                for d in lds {
                    walk_calls(&d.body, &mut inner, defs, var_set, op_sigs, env, solver, seen);
                    if d.params.is_empty() {
                        let dt =
                            infer_expr(&d.body, &mut inner, defs, op_sigs, var_set, env, solver);
                        inner.insert(d.name.clone(), dt);
                    }
                }
                walk_calls(body, &mut inner, defs, var_set, op_sigs, env, solver, seen);
            }
            ExprKind::RecordLit(fs) | ExprKind::RecordSet(fs) => {
                for (_, v) in fs {
                    walk_calls(v, locals, defs, var_set, op_sigs, env, solver, seen);
                }
            }
            ExprKind::Except { base, updates } => {
                walk_calls(base, locals, defs, var_set, op_sigs, env, solver, seen);
                for u in updates {
                    walk_calls(&u.value, locals, defs, var_set, op_sigs, env, solver, seen);
                }
            }
            _ => {}
        }
    }
    for d in &module.defs {
        let mut locals: HashMap<String, Ty> = op_raw_sigs
            .get(&d.name)
            .map(|(ps, _)| ps.iter().map(|(n, t)| (n.clone(), solver.resolve(t))).collect())
            .unwrap_or_default();
        walk_calls(
            &d.body,
            &mut locals,
            defs_by_name,
            var_set,
            op_raw_sigs,
            env,
            solver,
            &mut seen,
        );
    }
    let mut uniform = HashSet::new();
    for ((fname, _), used) in seen {
        if used.shapes.len() == 1 && !used.differs_from_parameter {
            uniform.insert(fname.clone());
        }
        if used.shapes.len() >= 2
            && let Some(d) = defs_by_name.get(&fname)
            && !crate::action::expr_has_prime(&d.body)
        {
            let mut ids = HashSet::new();
            crate::action::free_idents(&d.body, &mut ids);
            // Never mark self- or mutually-recursive ops (e.g. `TLC/TestGraphs`) polymorphic!
            let is_rec = ids.contains(&fname)
                || ids.iter().any(|cal| {
                    defs_by_name.get(cal).is_some_and(|cd| {
                        let mut cids = HashSet::new();
                        crate::action::free_idents(&cd.body, &mut cids);
                        cids.contains(&fname)
                    })
                });
            if !is_rec {
                env.polymorphic_ops.insert(fname);
            }
        }
    }
    // Also mark generic 1-param pure container helpers (e.g. `Seq2Set(s) == {s[i] : i \in 1..Len(s)}`)
    // as polymorphic when the spec has >= 2 distinct struct types so calling `Seq2Set` from two
    // different struct-typed helpers doesn't pollute one helper's struct type into the other!
    if env.structs.len() >= 2 {
        fn has_concrete_struct_or_field(e: &Expr) -> bool {
            match &e.kind {
                ExprKind::RecordLit(_) | ExprKind::RecordSet(_) | ExprKind::FieldAccess(_, _) => {
                    true
                }
                ExprKind::Prefix(_, x) | ExprKind::Postfix(_, x) => has_concrete_struct_or_field(x),
                ExprKind::Infix(_, a, b) => {
                    has_concrete_struct_or_field(a) || has_concrete_struct_or_field(b)
                }
                ExprKind::Apply { callee, args } => {
                    has_concrete_struct_or_field(callee)
                        || args.iter().any(has_concrete_struct_or_field)
                }
                ExprKind::FuncApply { base, args } => {
                    has_concrete_struct_or_field(base)
                        || args.iter().any(has_concrete_struct_or_field)
                }
                ExprKind::SetMap { bounds, expr } | ExprKind::Quant { bounds, body: expr, .. } => {
                    bounds.iter().any(|b| has_concrete_struct_or_field(&b.domain))
                        || has_concrete_struct_or_field(expr)
                }
                ExprKind::SetFilter { bound, filter } => {
                    has_concrete_struct_or_field(&bound.domain)
                        || has_concrete_struct_or_field(filter)
                }
                _ => false,
            }
        }
        for d in &module.defs {
            if d.params.len() == 1
                && !d.is_recursive
                && !crate::action::expr_has_prime(&d.body)
                // Unrelated record types elsewhere in the module do not
                // make a helper polymorphic. Preserve its inferred signature
                // when every observed argument already matches it exactly.
                && !uniform.contains(&d.name)
                && !has_concrete_struct_or_field(&d.body)
                && let Some((ps, ret)) = op_raw_sigs.get(&d.name)
                && extract_struct_name(&solver.resolve(ret)).is_some()
                && ps.iter().any(|(_, pt)| extract_struct_name(&solver.resolve(pt)).is_some())
            {
                let mut ids = HashSet::new();
                crate::action::free_idents(&d.body, &mut ids);
                if !ids.contains(&d.name) {
                    env.polymorphic_ops.insert(d.name.clone());
                }
            }
        }
    }
}

/// Detect string literals unioned with an `AtomType` set (e.g. PlusCal single-process
/// `{"ClientRequest"}` in `ProcSet == (SlushQueryProcess) \cup (SlushLoopProcess) \cup {"ClientRequest"}`)
/// and register them as atom members of that `AtomType`!
fn collect_string_atoms_unioned_with_atoms(
    module: &TlaModule,
    env: &mut TypeEnv,
    reserved: &mut HashSet<String>,
) {
    let defs: HashMap<String, &OpDef> = module.defs.iter().map(|d| (d.name.clone(), d)).collect();
    fn atom_type_of_expr(
        e: &Expr,
        defs: &HashMap<String, &OpDef>,
        env: &TypeEnv,
        depth: usize,
    ) -> Option<String> {
        if depth > 4 {
            return None;
        }
        match &e.kind {
            ExprKind::Ident(n) => {
                if env.atom_types.contains_key(n) {
                    return Some(n.clone());
                }
                if let Some(c) = env.consts.get(n)
                    && let Ty::Set(inner) = &c.ty
                    && let Ty::Atom(at) = inner.as_ref()
                {
                    return Some(at.clone());
                }
                if let Some(d) = defs.get(n)
                    && d.params.is_empty()
                {
                    return atom_type_of_expr(&d.body, defs, env, depth + 1);
                }
                None
            }
            ExprKind::Infix(InfixOp::Cup, a, b) => atom_type_of_expr(a, defs, env, depth + 1)
                .or_else(|| atom_type_of_expr(b, defs, env, depth + 1)),
            _ => None,
        }
    }
    fn collect_unioned_strs(
        e: &Expr,
        defs: &HashMap<String, &OpDef>,
        env: &TypeEnv,
        out: &mut Vec<(String, String)>,
    ) {
        match &e.kind {
            ExprKind::Infix(InfixOp::Cup, a, b) => {
                if let Some(at) = atom_type_of_expr(a, defs, env, 0)
                    && let ExprKind::SetLit(items) = &b.kind
                    && !items.is_empty()
                    && items.iter().all(|it| matches!(it.kind, ExprKind::Str(_)))
                {
                    for it in items {
                        if let ExprKind::Str(s) = &it.kind {
                            out.push((at.clone(), s.clone()));
                        }
                    }
                } else if let Some(at) = atom_type_of_expr(b, defs, env, 0)
                    && let ExprKind::SetLit(items) = &a.kind
                    && !items.is_empty()
                    && items.iter().all(|it| matches!(it.kind, ExprKind::Str(_)))
                {
                    for it in items {
                        if let ExprKind::Str(s) = &it.kind {
                            out.push((at.clone(), s.clone()));
                        }
                    }
                }
                collect_unioned_strs(a, defs, env, out);
                collect_unioned_strs(b, defs, env, out);
            }
            ExprKind::RecordSet(fs) | ExprKind::RecordLit(fs) => {
                for (_, v) in fs {
                    collect_unioned_strs(v, defs, env, out);
                }
            }
            ExprKind::FuncSet { domain, codomain } => {
                collect_unioned_strs(domain, defs, env, out);
                collect_unioned_strs(codomain, defs, env, out);
            }
            ExprKind::Prefix(_, x) | ExprKind::Postfix(_, x) | ExprKind::FieldAccess(x, _) => {
                collect_unioned_strs(x, defs, env, out);
            }
            ExprKind::Infix(_, a, b) => {
                collect_unioned_strs(a, defs, env, out);
                collect_unioned_strs(b, defs, env, out);
            }
            ExprKind::ConjList(xs)
            | ExprKind::DisjList(xs)
            | ExprKind::SetLit(xs)
            | ExprKind::TupleLit(xs) => {
                for x in xs {
                    collect_unioned_strs(x, defs, env, out);
                }
            }
            ExprKind::Let { defs: ldefs, body } => {
                for d in ldefs {
                    collect_unioned_strs(&d.body, defs, env, out);
                }
                collect_unioned_strs(body, defs, env, out);
            }
            _ => {}
        }
    }
    let mut found: Vec<(String, String)> = Vec::new();
    for d in &module.defs {
        collect_unioned_strs(&d.body, &defs, env, &mut found);
    }
    for (at_name, raw_str) in found {
        if env.str_atom_members.contains_key(&raw_str) {
            continue;
        }
        let mut const_name = raw_str.to_ascii_uppercase();
        while env.consts.contains_key(&const_name) {
            const_name.push('_');
        }
        let mv_ident = fresh_atom_name(format!("{}_atom", raw_str.to_ascii_lowercase()), reserved);
        if let Some(at) = env.atom_types.get(&at_name).cloned() {
            // If `at_name` is a standalone atom type (like `Replicas = {s1, s2, s3}` where
            // `any p: Replicas` enumerates ALL atoms of the type!), NEVER pollute `Replicas`
            // with the string sentinel `"none"`! Put `"none"` into a separate `ReplicasExtra`
            // atom type so `{"none"} \cup Replicas` becomes a disjoint `Ty::Sum` and `Replicas`
            // stays pure & symmetric.
            if env.set_def_types.contains_key(&at_name) {
                let extra_name = format!("{}Extra", at.spock_name);
                let extra_at =
                    env.atom_types.entry(extra_name.clone()).or_insert_with(|| AtomTypeInfo {
                        tla_name: extra_name.clone(),
                        spock_name: extra_name.clone(),
                        model_atoms: Vec::new(),
                    });
                if !extra_at.model_atoms.contains(&mv_ident) {
                    extra_at.model_atoms.push(mv_ident.clone());
                }
                env.atom_members.insert(mv_ident.clone(), extra_name.clone());
                env.consts.insert(
                    const_name.clone(),
                    ConstInfo {
                        tla_name: const_name.clone(),
                        spock_name: const_name.clone(),
                        ty: Ty::Atom(extra_name.clone()),
                        derived_expr: None,
                        model_value: Some(mv_ident),
                    },
                );
                env.str_atom_members.insert(raw_str, (extra_name, const_name));
            } else if let Some(at_mut) = env.atom_types.get_mut(&at_name) {
                if !at_mut.model_atoms.contains(&mv_ident) {
                    at_mut.model_atoms.push(mv_ident.clone());
                }
                let at_spock = at_mut.spock_name.clone();
                env.consts.insert(
                    const_name.clone(),
                    ConstInfo {
                        tla_name: const_name.clone(),
                        spock_name: const_name.clone(),
                        ty: Ty::Atom(at_spock.clone()),
                        derived_expr: None,
                        model_value: Some(mv_ident),
                    },
                );
                env.str_atom_members.insert(raw_str, (at_spock, const_name));
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn check_var_set_rhs_structs(
    e: &Expr,
    vname: &str,
    sa: &str,
    sb: &str,
    defs: &HashMap<String, &OpDef>,
    op_sigs: &RawOpSigs,
    var_set: &HashSet<String>,
    env: &mut TypeEnv,
    solver: &mut Solver,
    saw_a: &mut bool,
    saw_b: &mut bool,
) {
    check_var_set_rhs_structs_impl(
        e, vname, sa, sb, defs, op_sigs, var_set, env, solver, saw_a, saw_b, false,
    )
}

/// Like `check_var_set_rhs_structs`, but never counts a bare reference to the
/// variable being assigned (`msgs` in `msgs \cup {X}`) as a producer: the
/// previous value resolves to whichever struct the solver happened to pick,
/// which would make every shape look like it feeds the variable.
#[allow(clippy::too_many_arguments)]
fn check_var_producers_structs(
    e: &Expr,
    vname: &str,
    sa: &str,
    sb: &str,
    defs: &HashMap<String, &OpDef>,
    op_sigs: &RawOpSigs,
    var_set: &HashSet<String>,
    env: &mut TypeEnv,
    solver: &mut Solver,
    saw_a: &mut bool,
    saw_b: &mut bool,
) {
    check_var_set_rhs_structs_impl(
        e, vname, sa, sb, defs, op_sigs, var_set, env, solver, saw_a, saw_b, true,
    )
}

#[allow(clippy::too_many_arguments)]
fn check_var_set_rhs_structs_impl(
    e: &Expr,
    vname: &str,
    sa: &str,
    sb: &str,
    defs: &HashMap<String, &OpDef>,
    op_sigs: &RawOpSigs,
    var_set: &HashSet<String>,
    env: &mut TypeEnv,
    solver: &mut Solver,
    saw_a: &mut bool,
    saw_b: &mut bool,
    ignore_bare_var: bool,
) {
    fn check_rhs_ty(
        rhs: &Expr,
        sa: &str,
        sb: &str,
        defs: &HashMap<String, &OpDef>,
        op_sigs: &RawOpSigs,
        var_set: &HashSet<String>,
        env: &mut TypeEnv,
        solver: &mut Solver,
        saw_a: &mut bool,
        saw_b: &mut bool,
        ignore_bare_var: bool,
    ) {
        fn appended_record<'a>(
            expr: &'a Expr,
            env: &'a TypeEnv,
            defs: &HashMap<String, &OpDef>,
        ) -> Option<(&'a ExprKind, &'a str)> {
            let ExprKind::Apply { callee, args } = &expr.kind else { return None };
            let ExprKind::Ident(n) = &callee.kind else { return None };
            if n != "Append" || defs.contains_key(n) {
                return None;
            }
            let [source, value] = args.as_slice() else { return None };
            let ExprKind::RecordLit(fields) = &value.kind else { return None };
            Some((&source.kind, &env.match_struct(fields)?.name))
        }
        if solver.join_fields
            && let Some((_, rec)) = appended_record(rhs, env, defs)
        {
            *saw_a |= rec == sa;
            *saw_b |= rec == sb;
            return;
        }
        match &rhs.kind {
            ExprKind::Infix(InfixOp::Cup | InfixOp::SetMinus | InfixOp::Cap, l, r) => {
                check_rhs_ty(
                    l,
                    sa,
                    sb,
                    defs,
                    op_sigs,
                    var_set,
                    env,
                    solver,
                    saw_a,
                    saw_b,
                    ignore_bare_var,
                );
                check_rhs_ty(
                    r,
                    sa,
                    sb,
                    defs,
                    op_sigs,
                    var_set,
                    env,
                    solver,
                    saw_a,
                    saw_b,
                    ignore_bare_var,
                );
            }
            // Preserve the element produced by Append before unifying it
            // with the old sequence. This also covers a branch stored in a
            // sequence of branches via EXCEPT ![branch] = Append(@, event).
            ExprKind::Except { updates, .. } if solver.join_fields => {
                for update in updates {
                    if matches!(update.path.as_slice(), [ExceptStep::Index(_)])
                        && let Some((ExprKind::PrevFuncVal, rec)) =
                            appended_record(&update.value, env, defs)
                    {
                        *saw_a |= rec == sa;
                        *saw_b |= rec == sb;
                    }
                }
            }
            ExprKind::Apply { callee, .. } => {
                if let ExprKind::Ident(fn_n) = &callee.kind
                    && let Some((params, ret)) = op_sigs.get(fn_n)
                {
                    let mut check_ty = |t: &Ty| {
                        let resolved = solver.resolve(t);
                        let inner_sn = match &resolved {
                            Ty::Set(inn) | Ty::Seq(inn) => match inn.as_ref() {
                                Ty::Struct(sn) => Some(sn.as_str()),
                                _ => None,
                            },
                            Ty::Struct(sn) => Some(sn.as_str()),
                            _ => None,
                        };
                        if let Some(sn) = inner_sn {
                            if sn == sa {
                                *saw_a = true;
                            }
                            if sn == sb {
                                *saw_b = true;
                            }
                        }
                    };
                    check_ty(ret);
                    for (_, pt) in params {
                        check_ty(pt);
                    }
                }
            }
            _ => {
                if ignore_bare_var
                    && let ExprKind::Ident(n) = &rhs.kind
                    && var_set.contains(n)
                {
                    return;
                }
                let mut locals = HashMap::new();
                let ty = infer_expr(rhs, &mut locals, defs, op_sigs, var_set, env, solver);
                let resolved = solver.resolve(&ty);
                if let Ty::Set(inner) = resolved
                    && let Ty::Struct(sn) = inner.as_ref()
                {
                    if sn == sa {
                        *saw_a = true;
                    }
                    if sn == sb {
                        *saw_b = true;
                    }
                }
            }
        }
    }
    match &e.kind {
        ExprKind::Infix(InfixOp::Eq, lhs, rhs) => {
            if let ExprKind::Postfix(PostfixOp::Prime, inner) = &lhs.kind
                && let ExprKind::Ident(vn) = &inner.kind
                && vn == vname
            {
                check_rhs_ty(
                    rhs,
                    sa,
                    sb,
                    defs,
                    op_sigs,
                    var_set,
                    env,
                    solver,
                    saw_a,
                    saw_b,
                    ignore_bare_var,
                );
            }
        }
        ExprKind::ConjList(xs) | ExprKind::DisjList(xs) => {
            for x in xs {
                check_var_set_rhs_structs_impl(
                    x,
                    vname,
                    sa,
                    sb,
                    defs,
                    op_sigs,
                    var_set,
                    env,
                    solver,
                    saw_a,
                    saw_b,
                    ignore_bare_var,
                );
            }
        }
        ExprKind::Infix(_, l, r) => {
            check_var_set_rhs_structs_impl(
                l,
                vname,
                sa,
                sb,
                defs,
                op_sigs,
                var_set,
                env,
                solver,
                saw_a,
                saw_b,
                ignore_bare_var,
            );
            check_var_set_rhs_structs_impl(
                r,
                vname,
                sa,
                sb,
                defs,
                op_sigs,
                var_set,
                env,
                solver,
                saw_a,
                saw_b,
                ignore_bare_var,
            );
        }
        ExprKind::Let { defs: local, body } => {
            // Inspect the producers behind LET names assigned directly to a set.
            // Inferring the union first would erase one of the record layouts.
            let items = match &body.kind {
                ExprKind::ConjList(xs) => xs.as_slice(),
                _ => std::slice::from_ref(body.as_ref()),
            };
            for item in items {
                if let ExprKind::Infix(InfixOp::Eq, l, r) = &item.kind
                    && let ExprKind::Postfix(PostfixOp::Prime, v) = &l.kind
                    && matches!(&v.kind, ExprKind::Ident(n) if n == vname)
                    && let ExprKind::Ident(rhs) = &r.kind
                    && let Some(d) = local.iter().find(|d| d.name == *rhs && d.params.is_empty())
                    && matches!(&d.body.kind, ExprKind::Infix(InfixOp::Cup, _, _))
                {
                    check_rhs_ty(
                        &d.body,
                        sa,
                        sb,
                        defs,
                        op_sigs,
                        var_set,
                        env,
                        solver,
                        saw_a,
                        saw_b,
                        ignore_bare_var,
                    );
                }
            }
            check_var_set_rhs_structs_impl(
                body,
                vname,
                sa,
                sb,
                defs,
                op_sigs,
                var_set,
                env,
                solver,
                saw_a,
                saw_b,
                ignore_bare_var,
            );
        }
        ExprKind::Quant { body, .. } => {
            check_var_set_rhs_structs_impl(
                body,
                vname,
                sa,
                sb,
                defs,
                op_sigs,
                var_set,
                env,
                solver,
                saw_a,
                saw_b,
                ignore_bare_var,
            );
        }
        ExprKind::If { then_br, else_br, .. } => {
            check_var_set_rhs_structs_impl(
                then_br,
                vname,
                sa,
                sb,
                defs,
                op_sigs,
                var_set,
                env,
                solver,
                saw_a,
                saw_b,
                ignore_bare_var,
            );
            check_var_set_rhs_structs_impl(
                else_br,
                vname,
                sa,
                sb,
                defs,
                op_sigs,
                var_set,
                env,
                solver,
                saw_a,
                saw_b,
                ignore_bare_var,
            );
        }
        _ => {}
    }
}

/// Synthesize a `TaggedEnum` when two or more distinct `Ty::Struct` types sharing a tag field
/// (`type`, `kind`, `tag`, `mtype`, `op`) are unified (e.g. `[type |-> "tok", q |-> 0, color |-> "black"]`
/// and `[type |-> "pl"]` in `EWD998PCal` without an explicit `TypeOK` record-set union!).
/// Returns the struct names this pass consumed (promoted into a tagged enum
/// or a sentinel), so the caller can restrict the structural-sum fallback to
/// the clash components that were left as plain structs.
fn synthesize_tagged_enums_from_clashes(
    module: &TlaModule,
    clashes: &[(String, String)],
    env: &mut TypeEnv,
    solver: &Solver,
    inferred_tags: &mut HashSet<String>,
    feeds: &BTreeMap<String, BTreeSet<String>>,
) -> HashSet<String> {
    let mut rec_tags: HashMap<(Vec<String>, String), BTreeSet<String>> = HashMap::new();
    fn walk_rec_lits(e: &Expr, out: &mut HashMap<(Vec<String>, String), BTreeSet<String>>) {
        match &e.kind {
            ExprKind::RecordLit(fs) => {
                let mut fnames: Vec<String> = fs.iter().map(|(k, _)| k.clone()).collect();
                fnames.sort();
                for (k, v) in fs {
                    if let ExprKind::Str(sv) = &v.kind {
                        out.entry((fnames.clone(), k.clone())).or_default().insert(sv.clone());
                    }
                    walk_rec_lits(v, out);
                }
            }
            ExprKind::Prefix(_, x) | ExprKind::Postfix(_, x) | ExprKind::FieldAccess(x, _) => {
                walk_rec_lits(x, out);
            }
            ExprKind::Infix(_, a, b) => {
                walk_rec_lits(a, out);
                walk_rec_lits(b, out);
            }
            ExprKind::Apply { callee, args } => {
                walk_rec_lits(callee, out);
                for a in args {
                    walk_rec_lits(a, out);
                }
            }
            ExprKind::FuncApply { base, args } => {
                walk_rec_lits(base, out);
                for a in args {
                    walk_rec_lits(a, out);
                }
            }
            ExprKind::ConjList(xs)
            | ExprKind::DisjList(xs)
            | ExprKind::SetLit(xs)
            | ExprKind::TupleLit(xs) => {
                for x in xs {
                    walk_rec_lits(x, out);
                }
            }
            ExprKind::Quant { bounds, body, .. }
            | ExprKind::SetMap { bounds, expr: body }
            | ExprKind::FuncLit { bounds, body } => {
                for b in bounds {
                    walk_rec_lits(&b.domain, out);
                }
                walk_rec_lits(body, out);
            }
            ExprKind::SetFilter { bound, filter } => {
                walk_rec_lits(&bound.domain, out);
                walk_rec_lits(filter, out);
            }
            ExprKind::Choose { domain, body, .. } => {
                if let Some(d) = domain {
                    walk_rec_lits(d, out);
                }
                walk_rec_lits(body, out);
            }
            ExprKind::If { cond, then_br, else_br } => {
                walk_rec_lits(cond, out);
                walk_rec_lits(then_br, out);
                walk_rec_lits(else_br, out);
            }
            ExprKind::Case { arms, other } => {
                for (g, v) in arms {
                    walk_rec_lits(g, out);
                    walk_rec_lits(v, out);
                }
                if let Some(o) = other {
                    walk_rec_lits(o, out);
                }
            }
            ExprKind::Let { defs, body } => {
                for d in defs {
                    walk_rec_lits(&d.body, out);
                }
                walk_rec_lits(body, out);
            }
            ExprKind::Except { base, updates } => {
                walk_rec_lits(base, out);
                for u in updates {
                    walk_rec_lits(&u.value, out);
                }
            }
            _ => {}
        }
    }
    for d in &module.defs {
        walk_rec_lits(&d.body, &mut rec_tags);
    }

    // Component traversal determines both the generated type names and
    // variant order. Keep it stable across processes and hash seeds.
    let mut adj: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for (a, b) in clashes {
        adj.entry(a.clone()).or_default().insert(b.clone());
        adj.entry(b.clone()).or_default().insert(a.clone());
    }
    let mut visited: HashSet<String> = HashSet::new();
    let mut consumed: HashSet<String> = HashSet::new();
    let keys: Vec<String> = adj.keys().cloned().collect();
    for start in keys {
        if !visited.insert(start.clone()) {
            continue;
        }
        let mut comp = vec![start.clone()];
        let mut q = vec![start];
        while let Some(u) = q.pop() {
            if let Some(ns) = adj.get(&u) {
                for v in ns {
                    if visited.insert(v.clone()) {
                        comp.push(v.clone());
                        q.push(v.clone());
                    }
                }
            }
        }
        if comp.len() < 2 {
            continue;
        }
        // A PlusCal call stack has one frame shape per procedure. Different
        // procedures may share a shape, but a tag must identify one shape.
        let tag_candidates = ["type", "kind", "tag", "mtype", "op", "procedure", "t"];
        let mut chosen_tag: Option<String> = None;
        let mut tag_group: Vec<String> = Vec::new();
        for cand in tag_candidates {
            // A short string field such as t can discriminate a message
            // sequence. Preserve the structural sums for sets of records,
            // whose updates and helpers may widen individual payloads.
            // A later pass must retain records already used by a sum.
            if cand == "t" {
                let member = |ty: &Ty| matches!(ty, Ty::Struct(name) if comp.contains(name));
                if env
                    .vars
                    .values()
                    .any(|ty| matches!(solver.resolve(ty), Ty::Set(item) if member(&item)))
                    || env.sums.values().any(|sum| sum.variants.iter().any(|(_, ty)| member(ty)))
                {
                    continue;
                }
            }
            // A shape without this tag field, or one reusing a tag value
            // already taken by an earlier shape, cannot join the enum. Keep
            // it a plain struct rather than letting it block the shapes that
            // do share a discriminant (a message set plus an untagged helper
            // record is common: the helper never lands in the set).
            let allow_repeat = env.model_value_tags && cand == "mtype";
            let mut group: Vec<String> = Vec::new();
            let mut seen_tags: HashSet<String> = HashSet::new();
            for sn in &comp {
                let Some(sd) = env.structs.get(sn) else { continue };
                let mut fnames: Vec<String> = sd.fields.iter().map(|(k, _)| k.clone()).collect();
                fnames.sort();
                let Some(tags) = rec_tags.get(&(fnames, cand.to_string())) else { continue };
                if tags.is_empty() {
                    continue;
                }
                if !allow_repeat && tags.iter().any(|t| seen_tags.contains(t)) {
                    continue;
                }
                seen_tags.extend(tags.iter().cloned());
                group.push(sn.clone());
            }
            // Two shapes (or one shape with two tags) are the minimum for an
            // enum to be worth synthesizing.
            if group.len() >= 2 {
                // A shape left out of the group may stay a plain struct only
                // if it never feeds the same carrier variable as a group
                // member. Otherwise the variable would be typed by the enum
                // while this producer still returns its own struct (a tag
                // reused by two shapes, or an untagged record that really
                // lands in the message set). Reject this candidate and let
                // the structural-sum fallback carry the whole component.
                let split_carrier = comp.iter().any(|sn| {
                    !group.contains(sn)
                        && feeds
                            .values()
                            .any(|set| set.contains(sn) && group.iter().any(|g| set.contains(g)))
                });
                if split_carrier {
                    continue;
                }
                chosen_tag = Some(cand.to_string());
                tag_group = group;
                break;
            }
        }
        let Some(tag_field) = chosen_tag else {
            // If two clashed structs do NOT share a tag field, check if one of them is a 1-field
            // singleton sentinel record from a 0-arg op (e.g. `top == [top |-> "top"]` in
            // Stuttering / LockHS unified with `S == [id, ctxt, val]`): promote it to `Option<S>`!
            if comp.len() == 2 {
                let s0 = &comp[0];
                let s1 = &comp[1];
                let find_sentinel_pair = |sent_sn: &str, base_sn: &str| -> Option<String> {
                    let ssd = env.structs.get(sent_sn)?;
                    let bsd = env.structs.get(base_sn)?;
                    if ssd.fields.len() != 1 {
                        return None;
                    }
                    let sf = &ssd.fields[0].0;
                    if bsd.fields.iter().any(|(k, _)| k == sf) {
                        return None;
                    }
                    // Find 0-arg def whose body is `[sf |-> "..."]`.
                    module.defs.iter().find_map(|d| {
                        if d.params.is_empty()
                            && let ExprKind::RecordLit(fs) = &d.body.kind
                            && fs.len() == 1
                            && fs[0].0 == *sf
                            && matches!(fs[0].1.kind, ExprKind::Str(_))
                        {
                            Some(d.name.clone())
                        } else {
                            None
                        }
                    })
                };
                let pair = find_sentinel_pair(s0, s1)
                    .map(|op| (op, s0.clone(), s1.clone()))
                    .or_else(|| find_sentinel_pair(s1, s0).map(|op| (op, s1.clone(), s0.clone())));
                if let Some((sentinel_op, sent_sn, base_sn)) = pair {
                    env.sentinels.insert(
                        sentinel_op.clone(),
                        SentinelInfo { tla_name: sentinel_op, base_ty: Ty::Struct(base_sn) },
                    );
                    env.structs.remove(&sent_sn);
                    consumed.insert(sent_sn);
                }
            }
            continue;
        };
        let mut variants: Vec<TaggedVariant> = Vec::new();
        for sn in &tag_group {
            let sd = env.structs.get(sn).unwrap();
            let mut fnames: Vec<String> = sd.fields.iter().map(|(k, _)| k.clone()).collect();
            fnames.sort();
            let tags = rec_tags.get(&(fnames, tag_field.clone())).unwrap();
            let payload_fields: Vec<(String, Ty)> = sd
                .fields
                .iter()
                .filter(|(k, _)| k != &tag_field)
                .map(|(k, ft)| (k.clone(), solver.resolve(ft)))
                .collect();
            for t in tags {
                variants.push(TaggedVariant {
                    ctor_name: to_variant_name(t),
                    tla_tag: t.clone(),
                    fields: payload_fields.clone(),
                });
            }
        }
        // A response can carry different fields for success and
        // failure. These names identify storage only; the original
        // discriminant is still returned by every tag projection.
        if env.model_value_tags && tag_field == "mtype" {
            for i in 0..variants.len() {
                let current = &variants[i];
                let Some((_, other)) = variants
                    .iter()
                    .enumerate()
                    .find(|(j, v)| *j != i && v.tla_tag == current.tla_tag)
                else {
                    continue;
                };
                if let Some((key, _)) = current
                    .fields
                    .iter()
                    .find(|(name, _)| other.fields.iter().all(|(k, _)| k != name))
                {
                    let suffix = to_variant_name(key);
                    variants[i].ctor_name.push_str(&format!("With{suffix}"));
                }
            }
        }
        let mut tname = "Msg".to_string();
        let mut idx = 2;
        while env.tagged_enums.contains_key(&tname)
            || env.structs.contains_key(&tname)
            || env.enums.contains_key(&tname)
            || env.atom_types.contains_key(&tname)
        {
            tname = format!("Msg{idx}");
            idx += 1;
        }
        // Recursive constructors can refer to one of the component record
        // types that this enum replaces. Preserve the recursion using the
        // new nominal type before removing those definitions.
        fn promote(ty: &mut Ty, comp: &[String], target: &str) {
            match ty {
                Ty::Struct(sn) if comp.contains(sn) => *ty = Ty::TaggedEnum(target.to_owned()),
                Ty::Set(t) | Ty::Seq(t) | Ty::Option(t) => promote(t, comp, target),
                Ty::Map(k, v) => {
                    promote(k, comp, target);
                    promote(v, comp, target);
                }
                Ty::Tuple(ts) => ts.iter_mut().for_each(|t| promote(t, comp, target)),
                _ => {}
            }
        }
        for variant in &mut variants {
            for (_, field) in &mut variant.fields {
                promote(field, &tag_group, &tname);
            }
        }
        inferred_tags.insert(tname.clone());
        env.tagged_enums.insert(tname.clone(), TaggedEnumDef { name: tname, tag_field, variants });
        for sn in &tag_group {
            env.structs.remove(sn);
            consumed.insert(sn.clone());
        }
    }
    consumed
}

/// Scan the body of `\EE vars : body` / `\AA vars : body` for explicit domain membership
/// constraints (`v \in S` or `v' \in S`) so temporally-quantified variables get tight finite
/// types (e.g., `Bool`, `0..=2`, atom types, enums) instead of falling back to generic `Int`.
fn collect_temporal_var_domains(
    expr: &Expr,
    vars: &[String],
    defs: &HashMap<String, &OpDef>,
    env: &mut TypeEnv,
    solver: &mut Solver,
    out: &mut HashMap<String, Ty>,
    depth: usize,
) {
    if depth > 8 {
        return;
    }
    match &expr.kind {
        ExprKind::Infix(InfixOp::In, lhs, rhs) => {
            let vname = match &lhs.kind {
                ExprKind::Ident(v) => Some(v.as_str()),
                ExprKind::Postfix(PostfixOp::Prime, inner) => match &inner.kind {
                    ExprKind::Ident(v) => Some(v.as_str()),
                    _ => None,
                },
                _ => None,
            };
            if let Some(v) = vname
                && vars.iter().any(|x| x == v)
            {
                let ty = type_from_set_expr(rhs, v, defs, env, solver);
                if !matches!(ty, Ty::Var(_)) {
                    let resolved = solver.resolve(&ty);
                    match out.get(v) {
                        Some(prev) if prev.is_finite_type(env) && !resolved.is_finite_type(env) => {
                        }
                        Some(prev) => {
                            let merged = solver.unify(prev, &resolved);
                            out.insert(v.to_string(), merged);
                        }
                        None => {
                            out.insert(v.to_string(), resolved);
                        }
                    }
                }
            }
        }
        ExprKind::Infix(InfixOp::And | InfixOp::Implies | InfixOp::Guarantees, a, b) => {
            collect_temporal_var_domains(a, vars, defs, env, solver, out, depth + 1);
            collect_temporal_var_domains(b, vars, defs, env, solver, out, depth + 1);
        }
        ExprKind::ConjList(xs) => {
            for x in xs {
                collect_temporal_var_domains(x, vars, defs, env, solver, out, depth + 1);
            }
        }
        ExprKind::Prefix(PrefixOp::Always | PrefixOp::Eventually, inner) => {
            collect_temporal_var_domains(inner, vars, defs, env, solver, out, depth + 1);
        }
        ExprKind::Stutter { action, .. } => {
            collect_temporal_var_domains(action, vars, defs, env, solver, out, depth + 1);
        }
        ExprKind::TemporalQuant { vars: inner_vars, body, .. } => {
            let shadowed: Vec<String> =
                vars.iter().filter(|v| !inner_vars.contains(v)).cloned().collect();
            if !shadowed.is_empty() {
                collect_temporal_var_domains(body, &shadowed, defs, env, solver, out, depth + 1);
            }
        }
        ExprKind::Ident(name) => {
            if let Some(d) = defs.get(name)
                && d.params.is_empty()
            {
                collect_temporal_var_domains(&d.body, vars, defs, env, solver, out, depth + 1);
            }
        }
        _ => {}
    }
}

#[cfg(test)]
mod solver_tests {
    use super::{Solver, StructDef, Ty, TypeEnv};

    #[test]
    fn resolving_an_optional_alias_preserves_one_absence() {
        let mut solver = Solver::new(false);
        let elem = solver.fresh();
        let optional = Ty::Option(Box::new(elem.clone()));
        let member = Ty::Option(Box::new(Ty::Atom("Node".into())));
        solver.unify(&elem, &member);
        assert_eq!(solver.resolve(&optional), member);
        // A collection boundary changes the meaning of absence.
        let nested = Ty::Option(Box::new(Ty::Set(Box::new(member))));
        assert_eq!(solver.resolve(&nested), nested);
    }

    #[test]
    fn a_record_domain_used_for_choices_must_retain_its_exact_values() {
        for (body, predicate) in [
            (r"x.id \in D", true),
            (r"x \in [Keys -> Seq(D)]", true),
            (r"x \in [D -> Seq(Keys)]", false),
            (r"x \in Other(D)", false),
            (r"x \in [id : D]", true),
            (r"x \subseteq D", true),
            (r"x \in D", false),
            (r"x' \in D", false),
            (r"\E d \in D : x = d", false),
            (r"D = {}", false),
        ] {
            let src = format!("---- MODULE Domains ----\nVARIABLE x\nTest == {body}\n====");
            let module = crate::parse::parse_tla(&src).unwrap();
            assert_eq!(super::predicate_domain_only(&module, "D", true), predicate, "{body}");
        }
    }

    #[test]
    fn field_joins_reject_recursive_and_overlapping_record_payloads() {
        let mut env = TypeEnv::default();
        let mut solver = Solver::new(false);
        solver.join_fields = true;
        solver.pass = 1;
        let slot = solver.fresh();
        solver.unify(&slot, &Ty::Struct("Empty".into()));
        for (name, key, ty) in [
            ("Empty", "flag", Ty::Bool),
            ("Overlap", "flag", Ty::Bool),
            ("Loop", "child", slot.clone()),
        ] {
            env.structs.insert(
                name.into(),
                StructDef { name: name.into(), fields: vec![(key.into(), ty)] },
            );
        }
        for name in ["Overlap", "Loop"] {
            assert!(solver.field_join(&slot, &Ty::Struct(name.into()), &mut env).is_none());
            assert_eq!(solver.resolve(&slot), Ty::Struct("Empty".into()));
        }
        assert!(env.sums.is_empty());
    }

    #[test]
    fn helper_parameter_widens_to_record_sum_argument_instead_of_staying_narrow() {
        // Pins the DurableHandles shape: a helper `Wrap(s)` places `s` into a
        // record field whose consumer checks `m.s \in High`, while an unguarded
        // caller passes a widened `High | Low` record sum. Keeping `s: High`
        // forces a partial unwrap at the call site that aborts on `Low` values.
        let src = r#"---- MODULE SumParam ----
EXTENDS Integers
VARIABLE x
High == [e : {1}]
Wrap(s) == [t |-> "r", s |-> s]
Link(b) == IF b THEN [pid |-> [e |-> 1]] ELSE [pid |-> [x |-> 2]]
Decode(m) == IF m.s \in High THEN m.s.e ELSE 0
Init == x = {Wrap(Link(TRUE).pid), Wrap(Link(FALSE).pid)}
Next == x' = x
Inv == \A m \in x : Decode(m) >= 0
===="#;
        let module = crate::parse::parse_tla(src).unwrap();
        let cfg = crate::cfg::parse_cfg("INIT Init\nNEXT Next\nINVARIANT Inv\n").unwrap();
        let env = super::infer_specialized(&module, &cfg);
        let op = env.ops.get("Wrap").expect("Wrap op inferred");
        assert!(
            matches!(op.params[0].1, Ty::Sum(_)),
            "expected Wrap(s) parameter to widen to Ty::Sum, got {:?}",
            op.params[0].1
        );
    }

    #[test]
    fn long_alias_chains_resolve_without_creating_recursive_option_types() {
        // The Kafka KIP models link more variables than the former depth
        // limit. An optional sentinel then refers back through that chain.
        let mut solver = Solver::new(true);
        let first = solver.fresh();
        let mut last = first.clone();
        for _ in 0..100 {
            let next = solver.fresh();
            solver.unify(&last, &next);
            last = next;
        }
        solver.unify(&last, &Ty::Option(Box::new(first.clone())));
        assert_eq!(solver.resolve_head(&last), last);
        solver.unify(&last, &Ty::Int);
        assert_eq!(solver.resolve_head(&first), Ty::Int);
        assert_eq!(solver.resolve(&first), Ty::Int);
    }
}
