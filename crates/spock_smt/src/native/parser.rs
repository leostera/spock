//! SMT-LIB2 script and expression parser targeting [`TermArena`].

use rustc_hash::FxHashMap;

use crate::native::ast::{
    BvBinOp, BvCmpOp, BvUnaryOp, CtorDef, DatatypeDef, DefinedFun, FpBinOp, FpCmpOp, FpPredOp,
    FpUnaryOp, RawSexp, RoundingMode, Sort, SortId, Term, TermArena, TermId,
};
use crate::native::rational::{BigInt, BigRat};

/// Parsed SMT-LIB2 top-level command.
#[derive(Debug, Clone)]
pub enum Command {
    SetLogic(String),
    SetOption(String, RawSexp),
    SetInfo(String, RawSexp),
    DeclareSort { name: String, arity: u32 },
    DeclareDatatypes(Vec<DatatypeDef>),
    DeclareFun { name: String, params: Vec<SortId>, ret: SortId },
    DefineFun { name: String, def: DefinedFun },
    Assert(TermId),
    CheckSat,
    CheckSatAssuming(Vec<TermId>),
    GetValue(Vec<TermId>),
    GetInfo(String),
    Push(u32),
    Pop(u32),
    Reset,
    ResetAssertions,
    Exit,
}

/// Parses all S-expressions from an SMT-LIB2 snippet, preserving `"..."` string literals
/// separately from symbol atoms.
pub fn parse_sexps(input: &str) -> Result<Vec<RawSexp>, String> {
    let mut p = RawParser { src: input.as_bytes(), pos: 0 };
    let mut out = Vec::new();
    loop {
        p.skip_ws();
        if p.pos >= p.src.len() {
            break;
        }
        out.push(p.parse_sexp()?);
    }
    Ok(out)
}

/// Parses a single S-expression from `input`.
pub fn parse_one_raw(input: &str) -> Result<RawSexp, String> {
    let mut p = RawParser { src: input.as_bytes(), pos: 0 };
    p.skip_ws();
    p.parse_sexp()
}

struct RawParser<'a> {
    src: &'a [u8],
    pos: usize,
}

impl RawParser<'_> {
    fn skip_ws(&mut self) {
        while self.pos < self.src.len() {
            match self.src[self.pos] {
                b' ' | b'\t' | b'\r' | b'\n' => self.pos += 1,
                b';' => {
                    while self.pos < self.src.len() && self.src[self.pos] != b'\n' {
                        self.pos += 1;
                    }
                }
                _ => break,
            }
        }
    }

    fn parse_sexp(&mut self) -> Result<RawSexp, String> {
        self.skip_ws();
        if self.pos >= self.src.len() {
            return Err("unexpected end of SMT input".to_owned());
        }
        match self.src[self.pos] {
            b'(' => {
                self.pos += 1;
                let mut items = Vec::new();
                loop {
                    self.skip_ws();
                    if self.pos >= self.src.len() {
                        return Err("unclosed `(` in SMT input".to_owned());
                    }
                    if self.src[self.pos] == b')' {
                        self.pos += 1;
                        return Ok(RawSexp::List(items));
                    }
                    items.push(self.parse_sexp()?);
                }
            }
            b')' => Err("unexpected `)` in SMT input".to_owned()),
            b'|' => self.parse_quoted_symbol(),
            b'"' => self.parse_string_lit(),
            _ => self.parse_atom(),
        }
    }

    fn parse_quoted_symbol(&mut self) -> Result<RawSexp, String> {
        self.pos += 1;
        let start = self.pos;
        while self.pos < self.src.len() && self.src[self.pos] != b'|' {
            self.pos += 1;
        }
        if self.pos >= self.src.len() {
            return Err("unclosed `|` symbol in SMT input".to_owned());
        }
        let s = String::from_utf8_lossy(&self.src[start..self.pos]).into_owned();
        self.pos += 1;
        symbol(s)
    }

    fn parse_string_lit(&mut self) -> Result<RawSexp, String> {
        self.pos += 1;
        let mut raw = Vec::new();
        while self.pos < self.src.len() {
            if self.src[self.pos] == b'"' {
                if self.pos + 1 < self.src.len() && self.src[self.pos + 1] == b'"' {
                    raw.push(b'"');
                    self.pos += 2;
                } else {
                    self.pos += 1;
                    let s = String::from_utf8_lossy(&raw);
                    return Ok(RawSexp::Str(decode_smt_string_escapes(&s)));
                }
            } else {
                raw.push(self.src[self.pos]);
                self.pos += 1;
            }
        }
        Err("unclosed string literal in SMT input".to_owned())
    }

    fn parse_atom(&mut self) -> Result<RawSexp, String> {
        let start = self.pos;
        while self.pos < self.src.len() {
            match self.src[self.pos] {
                b' ' | b'\t' | b'\r' | b'\n' | b'(' | b')' | b';' => break,
                _ => self.pos += 1,
            }
        }
        let s = String::from_utf8_lossy(&self.src[start..self.pos]).into_owned();
        symbol(s)
    }
}

fn symbol(name: String) -> Result<RawSexp, String> {
    // Reserve NUL for internal identities, even in quoted symbols. String
    // literals have a separate parser and can still contain any character.
    if name.contains('\0') {
        return Err("NUL in SMT symbol".to_owned());
    }
    Ok(RawSexp::Atom(name))
}

/// Decodes SMT-LIB2 2.6 string Unicode escapes (`\u{...}` and `\uXXXX`).
pub fn decode_smt_string_escapes(raw: &str) -> String {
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

/// Parses a single SMT-LIB2 command, updating `arena` declarations immediately so subsequent
/// commands in the same script can reference newly declared sorts, datatypes, and functions.
pub fn parse_command(arena: &mut TermArena, sexp: &RawSexp) -> Result<Command, String> {
    let items = sexp.as_list().ok_or_else(|| format!("expected command list, got {sexp:?}"))?;
    let head = items
        .first()
        .and_then(RawSexp::as_atom)
        .ok_or_else(|| format!("expected command name, got {sexp:?}"))?;

    match head {
        "set-logic" => {
            let logic = items
                .get(1)
                .and_then(RawSexp::as_atom)
                .ok_or("set-logic expects a logic name")?
                .to_owned();
            Ok(Command::SetLogic(logic))
        }
        "set-option" => {
            let key = items
                .get(1)
                .and_then(RawSexp::as_atom)
                .ok_or("set-option expects a keyword")?
                .to_owned();
            let val = items.get(2).cloned().unwrap_or_else(|| RawSexp::Atom("true".to_owned()));
            Ok(Command::SetOption(key, val))
        }
        "set-info" => {
            let key = items
                .get(1)
                .and_then(RawSexp::as_atom)
                .ok_or("set-info expects a keyword")?
                .to_owned();
            let val = items.get(2).cloned().unwrap_or_else(|| RawSexp::Atom(String::new()));
            Ok(Command::SetInfo(key, val))
        }
        "declare-sort" => {
            let name = items
                .get(1)
                .and_then(RawSexp::as_atom)
                .ok_or("declare-sort expects a sort name")?
                .to_owned();
            let arity = items
                .get(2)
                .and_then(RawSexp::as_atom)
                .and_then(|s| s.parse::<u32>().ok())
                .unwrap_or(0);
            arena.declare_sort(name.clone());
            Ok(Command::DeclareSort { name, arity })
        }
        "define-sort" => {
            if items.len() != 4 {
                return Err("define-sort expects 3 arguments".to_owned());
            }
            let name = items[1].as_atom().ok_or("define-sort name must be atom")?.to_owned();
            let params = items[2].as_list().ok_or("define-sort params must be a list")?;
            if !params.is_empty() {
                return Err(format!("parametric define-sort `{name}` unsupported"));
            }
            let target = parse_sort(arena, &items[3])?;
            arena.named_sorts.insert(name.clone(), target);
            Ok(Command::DeclareSort { name, arity: 0 })
        }
        "declare-datatype" => {
            if items.len() != 3 {
                return Err("declare-datatype expects 2 arguments".to_owned());
            }
            let name = items[1].as_atom().ok_or("declare-datatype name must be atom")?.to_owned();
            let sort_id = arena.intern_sort(Sort::Datatype(name.clone()));
            arena.named_sorts.insert(name.clone(), sort_id);
            let ctor_list = items[2].as_list().ok_or("datatype constructors must be a list")?;
            let ctors = parse_dt_ctors(arena, ctor_list)?;
            let def = DatatypeDef { name, sort: sort_id, ctors };
            arena.declare_datatype(def.clone());
            Ok(Command::DeclareDatatypes(vec![def]))
        }
        "declare-datatypes" => {
            if items.len() != 3 {
                return Err("declare-datatypes expects 2 arguments".to_owned());
            }
            let sort_decls =
                items[1].as_list().ok_or("declare-datatypes sort decls must be list")?;
            let dt_bodies = items[2].as_list().ok_or("declare-datatypes bodies must be list")?;
            if sort_decls.is_empty() && !dt_bodies.is_empty() {
                // SMT-LIB 2.0 form: `(declare-datatypes () ((Name Ctor1 (Ctor2 (f T))) ...))`
                let mut names = Vec::with_capacity(dt_bodies.len());
                for body in dt_bodies {
                    let b_items = body.as_list().ok_or("SMT-LIB 2.0 datatype body must be list")?;
                    let name = b_items
                        .first()
                        .and_then(RawSexp::as_atom)
                        .ok_or("SMT-LIB 2.0 datatype missing name")?
                        .to_owned();
                    let sort_id = arena.intern_sort(Sort::Datatype(name.clone()));
                    arena.named_sorts.insert(name.clone(), sort_id);
                    names.push((name, sort_id, &b_items[1..]));
                }
                let mut defs = Vec::with_capacity(names.len());
                for (name, sort_id, ctor_slice) in names {
                    let ctors = parse_dt_ctors(arena, ctor_slice)?;
                    let def = DatatypeDef { name, sort: sort_id, ctors };
                    arena.declare_datatype(def.clone());
                    defs.push(def);
                }
                return Ok(Command::DeclareDatatypes(defs));
            }
            if sort_decls.len() != dt_bodies.len() {
                return Err("declare-datatypes count mismatch".to_owned());
            }
            // Pre-register all datatype sorts so mutually recursive field sorts resolve.
            let mut names = Vec::with_capacity(sort_decls.len());
            for sd in sort_decls {
                let sd_list = sd.as_list().ok_or("datatype sort decl must be (Name arity)")?;
                let name = sd_list
                    .first()
                    .and_then(RawSexp::as_atom)
                    .ok_or("datatype sort decl missing name")?
                    .to_owned();
                let sort_id = arena.intern_sort(Sort::Datatype(name.clone()));
                arena.named_sorts.insert(name.clone(), sort_id);
                names.push((name, sort_id));
            }
            let mut defs = Vec::with_capacity(names.len());
            for ((name, sort_id), body) in names.into_iter().zip(dt_bodies.iter()) {
                let ctor_list = body.as_list().ok_or("datatype constructors must be a list")?;
                let ctors = parse_dt_ctors(arena, ctor_list)?;
                let def = DatatypeDef { name, sort: sort_id, ctors };
                arena.declare_datatype(def.clone());
                defs.push(def);
            }
            Ok(Command::DeclareDatatypes(defs))
        }
        "declare-const" => {
            if items.len() != 3 {
                return Err(format!("declare-const expects 2 args, got {sexp:?}"));
            }
            let name = items[1].as_atom().ok_or("declare-const name must be atom")?.to_owned();
            let ret = parse_sort(arena, &items[2])?;
            arena.declare_fun(name.clone(), Vec::new(), ret);
            Ok(Command::DeclareFun { name, params: Vec::new(), ret })
        }
        "declare-fun" => {
            if items.len() != 4 {
                return Err(format!("declare-fun expects 3 args, got {sexp:?}"));
            }
            let name = items[1].as_atom().ok_or("declare-fun name must be atom")?.to_owned();
            let param_list = items[2].as_list().ok_or("declare-fun params must be a list")?;
            let mut params = Vec::with_capacity(param_list.len());
            for p in param_list {
                params.push(parse_sort(arena, p)?);
            }
            let ret = parse_sort(arena, &items[3])?;
            arena.declare_fun(name.clone(), params.clone(), ret);
            Ok(Command::DeclareFun { name, params, ret })
        }
        "define-fun" => {
            if items.len() != 5 {
                return Err(format!("define-fun expects 4 args, got {sexp:?}"));
            }
            let name = items[1].as_atom().ok_or("define-fun name must be atom")?.to_owned();
            let param_list = items[2].as_list().ok_or("define-fun params must be a list")?;
            let mut params = Vec::with_capacity(param_list.len());
            for p in param_list {
                let pair = p.as_list().ok_or("define-fun param must be (name sort)")?;
                if pair.len() != 2 {
                    return Err(format!("define-fun param must have 2 items: {p:?}"));
                }
                let pname = pair[0].as_atom().ok_or("param name must be atom")?.to_owned();
                let psort = parse_sort(arena, &pair[1])?;
                params.push((pname, psort));
            }
            let ret = parse_sort(arena, &items[3])?;
            let def = DefinedFun { params, ret, body: items[4].clone() };
            arena.defined_funs.insert(name.clone(), def.clone());
            Ok(Command::DefineFun { name, def })
        }
        "assert" => {
            if items.len() != 2 {
                return Err(format!("assert expects 1 arg, got {sexp:?}"));
            }
            let env = FxHashMap::default();
            let term = parse_term(arena, &items[1], &env)?;
            Ok(Command::Assert(term))
        }
        "check-sat" => {
            if items.len() == 1 {
                Ok(Command::CheckSat)
            } else {
                // Z3 legacy extension: `(check-sat a1 a2 ...)` == `(check-sat-assuming (a1 a2 ...))`.
                let env = FxHashMap::default();
                let mut assumps = Vec::with_capacity(items.len() - 1);
                for a in &items[1..] {
                    assumps.push(parse_term(arena, a, &env)?);
                }
                Ok(Command::CheckSatAssuming(assumps))
            }
        }
        "get-value" => {
            if items.len() != 2 {
                return Err("get-value expects 1 arg".to_owned());
            }
            let exprs = items[1].as_list().ok_or("get-value arg must be a list")?;
            let env = FxHashMap::default();
            let mut terms = Vec::with_capacity(exprs.len());
            for e in exprs {
                terms.push(parse_term(arena, e, &env)?);
            }
            Ok(Command::GetValue(terms))
        }
        "get-info" => {
            let key = items
                .get(1)
                .and_then(RawSexp::as_atom)
                .ok_or("get-info expects a keyword")?
                .to_owned();
            Ok(Command::GetInfo(key))
        }
        "push" => {
            let n = items
                .get(1)
                .and_then(RawSexp::as_atom)
                .and_then(|s| s.parse::<u32>().ok())
                .unwrap_or(1);
            Ok(Command::Push(n))
        }
        "pop" => {
            let n = items
                .get(1)
                .and_then(RawSexp::as_atom)
                .and_then(|s| s.parse::<u32>().ok())
                .unwrap_or(1);
            Ok(Command::Pop(n))
        }
        "reset" => Ok(Command::Reset),
        "reset-assertions" => Ok(Command::ResetAssertions),
        "exit" => Ok(Command::Exit),
        other => Err(format!("unsupported SMT-LIB2 command `{other}`")),
    }
}

fn parse_dt_ctors(arena: &mut TermArena, ctor_list: &[RawSexp]) -> Result<Vec<CtorDef>, String> {
    let mut ctors = Vec::with_capacity(ctor_list.len());
    for c_sexp in ctor_list {
        if let Some(ctor_name) = c_sexp.as_atom() {
            // SMT-LIB 2.0 bare nullary constructor (e.g. `zero`, `nil`)
            ctors.push(CtorDef { name: ctor_name.to_owned(), fields: Vec::new() });
            continue;
        }
        let c_items = c_sexp.as_list().ok_or("constructor decl must be a list")?;
        let ctor_name = c_items
            .first()
            .and_then(RawSexp::as_atom)
            .ok_or("constructor missing name")?
            .to_owned();
        let mut fields = Vec::with_capacity(c_items.len().saturating_sub(1));
        for f_sexp in &c_items[1..] {
            let f_items = f_sexp.as_list().ok_or("selector decl must be (name sort)")?;
            if f_items.len() != 2 {
                return Err(format!("selector decl must have 2 elements: {f_sexp:?}"));
            }
            let sel_name = f_items[0].as_atom().ok_or("selector name must be atom")?.to_owned();
            let sel_sort = parse_sort(arena, &f_items[1])?;
            fields.push((sel_name, sel_sort));
        }
        ctors.push(CtorDef { name: ctor_name, fields });
    }
    Ok(ctors)
}

/// Parses an SMT-LIB2 sort expression.
pub fn parse_sort(arena: &mut TermArena, sexp: &RawSexp) -> Result<SortId, String> {
    match sexp {
        RawSexp::Atom(name) => match name.as_str() {
            "Float16" => Ok(arena.intern_sort(Sort::FloatingPoint { eb: 5, sb: 11 })),
            "Float32" => Ok(arena.intern_sort(Sort::FloatingPoint { eb: 8, sb: 24 })),
            "Float64" => Ok(arena.intern_sort(Sort::FloatingPoint { eb: 11, sb: 53 })),
            "Float128" => Ok(arena.intern_sort(Sort::FloatingPoint { eb: 15, sb: 113 })),
            "RoundingMode" => Ok(arena.intern_sort(Sort::RoundingMode)),
            _ => {
                if let Some(&id) = arena.named_sorts.get(name.as_str()) {
                    Ok(id)
                } else {
                    Err(format!("unknown sort `{name}`"))
                }
            }
        },
        RawSexp::Str(s) => Err(format!("unexpected string literal `{s}` in sort")),
        RawSexp::List(items) => {
            let head = items
                .first()
                .and_then(RawSexp::as_atom)
                .ok_or_else(|| format!("invalid sort {sexp:?}"))?;
            match head {
                "Array" if items.len() == 3 => {
                    let k = parse_sort(arena, &items[1])?;
                    let v = parse_sort(arena, &items[2])?;
                    Ok(arena.intern_sort(Sort::Array(k, v)))
                }
                "Seq" if items.len() == 2 => {
                    let e = parse_sort(arena, &items[1])?;
                    Ok(arena.intern_sort(Sort::Seq(e)))
                }
                "_" if items.len() == 3 && items[1].as_atom() == Some("BitVec") => {
                    let w = items[2]
                        .as_atom()
                        .and_then(|s| s.parse::<u32>().ok())
                        .ok_or_else(|| format!("invalid BitVec width in {sexp:?}"))?;
                    Ok(arena.intern_sort(Sort::BitVec(w)))
                }
                "_" if items.len() == 4 && items[1].as_atom() == Some("FloatingPoint") => {
                    let eb = items[2]
                        .as_atom()
                        .and_then(|s| s.parse::<u32>().ok())
                        .filter(|&v| v >= 2)
                        .ok_or_else(|| format!("invalid FloatingPoint eb in {sexp:?}"))?;
                    let sb = items[3]
                        .as_atom()
                        .and_then(|s| s.parse::<u32>().ok())
                        .filter(|&v| v >= 2)
                        .ok_or_else(|| format!("invalid FloatingPoint sb in {sexp:?}"))?;
                    Ok(arena.intern_sort(Sort::FloatingPoint { eb, sb }))
                }
                _ => Err(format!("unsupported sort `{sexp:?}`")),
            }
        }
    }
}

/// Parses an SMT-LIB2 term in a lexical environment `env` (for `let`, `define-fun`, quantifiers).
pub fn parse_term(
    arena: &mut TermArena,
    sexp: &RawSexp,
    env: &FxHashMap<String, TermId>,
) -> Result<TermId, String> {
    match sexp {
        RawSexp::Atom(a) => parse_atom(arena, a, env),
        RawSexp::Str(s) => Ok(arena.mk_str(s.clone())),
        RawSexp::List(items) => parse_list(arena, items, env),
    }
}

fn parse_atom(
    arena: &mut TermArena,
    a: &str,
    env: &FxHashMap<String, TermId>,
) -> Result<TermId, String> {
    if let Some(&tid) = env.get(a) {
        return Ok(tid);
    }
    match a {
        "true" => return Ok(arena.true_term),
        "false" => return Ok(arena.false_term),
        _ => {}
    }
    // Bitvector binary `#b...` or hex `#x...`
    if let Some(bits) = a.strip_prefix("#b") {
        let width = bits.len() as u32;
        let val = parse_radix_bigint(bits, 2)?;
        let sort = arena.intern_sort(Sort::BitVec(width));
        return Ok(arena.intern_term(Term::BvConst { value: val, width }, sort));
    }
    if let Some(hex) = a.strip_prefix("#x") {
        let width = (hex.len() as u32) * 4;
        let val = parse_radix_bigint(hex, 16)?;
        let sort = arena.intern_sort(Sort::BitVec(width));
        return Ok(arena.intern_term(Term::BvConst { value: val, width }, sort));
    }
    // Numeric literal (integer or decimal)
    if let Some(rm) = parse_rounding_mode_atom(a) {
        let sort = arena.intern_sort(Sort::RoundingMode);
        return Ok(arena.intern_term(Term::RoundingModeConst(rm), sort));
    }
    if let Some(first) = a.as_bytes().first()
        && first.is_ascii_digit()
    {
        if a.contains('.') {
            let r = BigRat::parse_decimal(a)?;
            return Ok(arena.mk_real(r));
        }
        let n = BigInt::parse_dec(a)?;
        return Ok(arena.mk_int(n));
    }
    // 0-ary `define-fun`
    if let Some(def) = arena.defined_funs.get(a).cloned()
        && def.params.is_empty()
    {
        let empty = FxHashMap::default();
        return parse_term(arena, &def.body, &empty);
    }
    // 0-ary declared constant / constructor
    if let Some(sig) = arena.funcs.get(a).cloned()
        && sig.params.is_empty()
    {
        if arena.ctor_lookup.contains_key(a) {
            return Ok(arena.intern_term(
                Term::App { func: a.to_owned(), args: Vec::new(), sort: sig.ret },
                sig.ret,
            ));
        }
        return Ok(arena.mk_var(a.to_owned(), sig.ret));
    }
    Err(format!("undeclared symbol `{a}`"))
}

/// Substitution and model evaluation use names as keys. Each expansion of a
/// binder needs its own identity, distinct from every free symbol (including
/// later declarations). Only lexical lookup uses the original spelling.
fn bind_local(
    arena: &mut TermArena,
    env: &mut FxHashMap<String, TermId>,
    name: String,
    sort: SortId,
) -> (String, SortId) {
    let identity = format!("\0b{}", arena.num_terms());
    env.insert(name, arena.mk_var(identity.clone(), sort));
    (identity, sort)
}

fn parse_list(
    arena: &mut TermArena,
    items: &[RawSexp],
    env: &FxHashMap<String, TermId>,
) -> Result<TermId, String> {
    if items.is_empty() {
        return Err("empty S-expression list in term".to_owned());
    }

    // Compound heads: `((as const (Array K V)) val)`, `((_ is Ctor) x)`, `((_ map op) a b)`
    if let RawSexp::List(head_list) = &items[0] {
        return parse_compound_head(arena, head_list, &items[1..], env);
    }

    let head = items[0].as_atom().ok_or_else(|| format!("expected operator in term {items:?}"))?;
    let rest = &items[1..];

    match head {
        // Annotations: `(! body :pattern (...) :named ...)`
        "!" => {
            if rest.is_empty() {
                return Err("`!` annotation missing term".to_owned());
            }
            parse_term(arena, &rest[0], env)
        }

        // Indexed constants: `(_ bvN W)` and FP specials `(_ +zero eb sb)`, `(_ -zero eb sb)`,
        // `(_ +oo eb sb)`, `(_ -oo eb sb)`, `(_ NaN eb sb)`.
        "_" => {
            if rest.len() == 2
                && let Some(bv) = rest[0].as_atom().and_then(|s| s.strip_prefix("bv"))
                && let Some(w) = rest[1].as_atom().and_then(|s| s.parse::<u32>().ok())
            {
                let val = BigInt::parse_dec(bv)?;
                let sort = arena.intern_sort(Sort::BitVec(w));
                return Ok(arena.intern_term(Term::BvConst { value: val, width: w }, sort));
            }
            if rest.len() == 3
                && let Some(kind) = rest[0].as_atom()
                && let Some(eb) = rest[1].as_atom().and_then(|s| s.parse::<u32>().ok())
                && let Some(sb) = rest[2].as_atom().and_then(|s| s.parse::<u32>().ok())
                && eb >= 2
                && sb >= 2
            {
                let bits = match kind {
                    "+zero" => Some(crate::native::fp::fp_zero(false, eb, sb)),
                    "-zero" => Some(crate::native::fp::fp_zero(true, eb, sb)),
                    "+oo" => Some(crate::native::fp::fp_inf(false, eb, sb)),
                    "-oo" => Some(crate::native::fp::fp_inf(true, eb, sb)),
                    "NaN" => Some(crate::native::fp::fp_canonical_nan(eb, sb)),
                    _ => None,
                };
                if let Some(bits) = bits {
                    let sort = arena.intern_sort(Sort::FloatingPoint { eb, sb });
                    return Ok(arena.intern_term(Term::FpConst { eb, sb, bits }, sort));
                }
            }
            Err(format!("unsupported indexed identifier `(_ {rest:?})`"))
        }

        // `let ((x e1) ...) body`
        "let" => {
            if rest.len() != 2 {
                return Err("let expects bindings and body".to_owned());
            }
            let bindings = rest[0].as_list().ok_or("let bindings must be a list")?;
            let mut new_env = env.clone();
            // Parallel binding: evaluate all RHS expressions in the outer `env`.
            let mut bound = Vec::with_capacity(bindings.len());
            for b in bindings {
                let pair = b.as_list().ok_or("let binding must be (var expr)")?;
                if pair.len() != 2 {
                    return Err(format!("invalid let binding {b:?}"));
                }
                let vname = pair[0].as_atom().ok_or("let var must be atom")?.to_owned();
                let val = parse_term(arena, &pair[1], env)?;
                bound.push((vname, val));
            }
            for (k, v) in bound {
                new_env.insert(k, v);
            }
            parse_term(arena, &rest[1], &new_env)
        }

        // Pattern matching: `(match scr ((pat body) ...))`
        "match" => {
            if rest.len() != 2 {
                return Err("match expects scrutinee and arm list".to_owned());
            }
            let scr = parse_term(arena, &rest[0], env)?;
            let arms = rest[1].as_list().ok_or("match arms must be a list")?;
            desugar_match(arena, scr, arms, env)
        }

        // Quantifiers (automatically flatten curried same-polarity quantifiers like
        // `(forall ((x T)) (forall ((y T)) body))` -> `(forall ((x T) (y T)) body)`).
        "forall" | "exists" => {
            if rest.len() != 2 {
                return Err(format!("{head} expects bindings and body"));
            }
            let bindings = rest[0].as_list().ok_or("quantifier bindings must be a list")?;
            let mut vars = Vec::with_capacity(bindings.len());
            let mut inner_env = env.clone();
            for b in bindings {
                let pair = b.as_list().ok_or("quantifier binding must be (var sort)")?;
                if pair.len() != 2 {
                    return Err(format!("invalid quantifier binding {b:?}"));
                }
                let vname = pair[0].as_atom().ok_or("bound var must be atom")?.to_owned();
                let vsort = parse_sort(arena, &pair[1])?;
                vars.push(bind_local(arena, &mut inner_env, vname, vsort));
            }
            let (body_sexp, pattern_sexps) = extract_patterns(&rest[1]);
            let mut body = parse_term(arena, body_sexp, &inner_env)?;
            let mut patterns = Vec::with_capacity(pattern_sexps.len());
            for pat_group in pattern_sexps {
                let mut group = Vec::with_capacity(pat_group.len());
                for p in pat_group {
                    group.push(parse_term(arena, p, &inner_env)?);
                }
                patterns.push(group);
            }
            // Nested binders already have distinct identities.
            if head == "forall"
                && let Term::Forall { vars: ivars, body: ibody, patterns: ipats } =
                    arena.term(body).clone()
            {
                vars.extend(ivars);
                body = ibody;
                if patterns.is_empty() {
                    patterns = ipats;
                }
            } else if head == "exists"
                && let Term::Exists { vars: ivars, body: ibody, patterns: ipats } =
                    arena.term(body).clone()
            {
                vars.extend(ivars);
                body = ibody;
                if patterns.is_empty() {
                    patterns = ipats;
                }
            }
            let term = if head == "forall" {
                Term::Forall { vars, body, patterns }
            } else {
                Term::Exists { vars, body, patterns }
            };
            Ok(arena.intern_term(term, arena.bool_sort))
        }

        "lambda" => {
            if rest.len() != 2 {
                return Err("lambda expects bindings and body".to_owned());
            }
            let bindings = rest[0].as_list().ok_or("lambda bindings must be a list")?;
            let mut vars = Vec::with_capacity(bindings.len());
            let mut inner_env = env.clone();
            for b in bindings {
                let pair = b.as_list().ok_or("lambda binding must be (var sort)")?;
                if pair.len() != 2 {
                    return Err(format!("invalid lambda binding {b:?}"));
                }
                let vname = pair[0].as_atom().ok_or("lambda var must be atom")?.to_owned();
                let vsort = parse_sort(arena, &pair[1])?;
                vars.push(bind_local(arena, &mut inner_env, vname, vsort));
            }
            let body = parse_term(arena, &rest[1], &inner_env)?;
            let body_sort = arena.term_sort(body);
            let lam_sort = if vars.len() == 1 {
                arena.intern_sort(Sort::Array(vars[0].1, body_sort))
            } else {
                body_sort
            };
            Ok(arena.intern_term(Term::Lambda { vars, body, sort: lam_sort }, lam_sort))
        }

        // Core Boolean
        "not" => {
            check_arity("not", rest, 1)?;
            let a = parse_term(arena, &rest[0], env)?;
            Ok(arena.mk_not(a))
        }
        "and" => {
            let mut args = Vec::with_capacity(rest.len());
            for r in rest {
                args.push(parse_term(arena, r, env)?);
            }
            Ok(arena.mk_and(args))
        }
        "or" => {
            let mut args = Vec::with_capacity(rest.len());
            for r in rest {
                args.push(parse_term(arena, r, env)?);
            }
            Ok(arena.mk_or(args))
        }
        "xor" => {
            if rest.len() < 2 {
                return Err("xor requires at least 2 args".to_owned());
            }
            let mut acc = parse_term(arena, &rest[0], env)?;
            for r in &rest[1..] {
                let b = parse_term(arena, r, env)?;
                acc = arena.intern_term(Term::Xor(acc, b), arena.bool_sort);
            }
            Ok(acc)
        }
        "=>" | "implies" => {
            if rest.len() < 2 {
                return Err("=> requires at least 2 args".to_owned());
            }
            // Right-associative: (=> a b c) == (=> a (=> b c))
            let mut acc = parse_term(arena, rest.last().unwrap(), env)?;
            for r in rest[..rest.len() - 1].iter().rev() {
                let a = parse_term(arena, r, env)?;
                acc = arena.mk_implies(a, acc);
            }
            Ok(acc)
        }
        "ite" => {
            check_arity("ite", rest, 3)?;
            let c = parse_term(arena, &rest[0], env)?;
            let t = parse_term(arena, &rest[1], env)?;
            let f = parse_term(arena, &rest[2], env)?;
            let (t, f) = coerce_numeric_pair(arena, t, f);
            Ok(arena.mk_ite(c, t, f))
        }
        "=" | "iff" => {
            if rest.len() < 2 {
                return Err("= requires at least 2 args".to_owned());
            }
            let mut parsed = Vec::with_capacity(rest.len());
            for r in rest {
                parsed.push(parse_term(arena, r, env)?);
            }
            let mut eqs = Vec::with_capacity(parsed.len() - 1);
            for w in parsed.windows(2) {
                let (a, b) = coerce_numeric_pair(arena, w[0], w[1]);
                eqs.push(arena.mk_eq(a, b));
            }
            Ok(arena.mk_and(eqs))
        }
        "distinct" => {
            if rest.len() < 2 {
                return Ok(arena.true_term);
            }
            let mut parsed = Vec::with_capacity(rest.len());
            for r in rest {
                parsed.push(parse_term(arena, r, env)?);
            }
            if parsed.len() == 2 {
                let (a, b) = coerce_numeric_pair(arena, parsed[0], parsed[1]);
                let eq = arena.mk_eq(a, b);
                return Ok(arena.mk_not(eq));
            }
            Ok(arena.intern_term(Term::Distinct(parsed), arena.bool_sort))
        }

        // Arithmetic
        "+" => {
            if rest.is_empty() {
                return Err("+ requires at least 1 arg".to_owned());
            }
            let mut args = Vec::with_capacity(rest.len());
            for r in rest {
                args.push(parse_term(arena, r, env)?);
            }
            let sort = coerce_numeric_vec(arena, &mut args);
            if args.len() == 1 {
                return Ok(args[0]);
            }
            Ok(arena.intern_term(Term::Add(args), sort))
        }
        "-" => {
            if rest.is_empty() {
                return Err("- requires at least 1 arg".to_owned());
            }
            if rest.len() == 1 {
                let a = parse_term(arena, &rest[0], env)?;
                // Constant-fold unary negation of numeric literals immediately.
                match arena.term(a).clone() {
                    Term::IntConst(n) => return Ok(arena.mk_int(n.negate())),
                    Term::RealConst(r) => return Ok(arena.mk_real(r.negate())),
                    _ => {}
                }
                let sort = arena.term_sort(a);
                return Ok(arena.intern_term(Term::Neg(a), sort));
            }
            let mut args = Vec::with_capacity(rest.len());
            for r in rest {
                args.push(parse_term(arena, r, env)?);
            }
            let sort = coerce_numeric_vec(arena, &mut args);
            Ok(arena.intern_term(Term::Sub(args), sort))
        }
        "*" => {
            if rest.is_empty() {
                return Err("* requires at least 1 arg".to_owned());
            }
            let mut args = Vec::with_capacity(rest.len());
            for r in rest {
                args.push(parse_term(arena, r, env)?);
            }
            let sort = coerce_numeric_vec(arena, &mut args);
            if args.len() == 1 {
                return Ok(args[0]);
            }
            Ok(arena.intern_term(Term::Mul(args), sort))
        }
        "/" => {
            if rest.len() < 2 {
                return Err("/ requires at least 2 args".to_owned());
            }
            let first = parse_term(arena, &rest[0], env)?;
            let mut acc = coerce_to_real(arena, first);
            for r in &rest[1..] {
                let next = parse_term(arena, r, env)?;
                let b = coerce_to_real(arena, next);
                if let (Term::RealConst(ra), Term::RealConst(rb)) =
                    (arena.term(acc).clone(), arena.term(b).clone())
                    && !rb.is_zero()
                {
                    acc = arena.mk_real(ra.div_ref(&rb));
                } else {
                    acc = arena.intern_term(Term::RealDiv(acc, b), arena.real_sort);
                }
            }
            Ok(acc)
        }
        "div" => {
            if rest.len() < 2 {
                return Err("div requires at least 2 args".to_owned());
            }
            let mut acc = parse_term(arena, &rest[0], env)?;
            for r in &rest[1..] {
                let b = parse_term(arena, r, env)?;
                acc = arena.intern_term(Term::IntDiv(acc, b), arena.int_sort);
            }
            Ok(acc)
        }
        "mod" => {
            check_arity("mod", rest, 2)?;
            let a = parse_term(arena, &rest[0], env)?;
            let b = parse_term(arena, &rest[1], env)?;
            Ok(arena.intern_term(Term::IntMod(a, b), arena.int_sort))
        }
        "abs" => {
            check_arity("abs", rest, 1)?;
            let a = parse_term(arena, &rest[0], env)?;
            let sort = arena.term_sort(a);
            Ok(arena.intern_term(Term::Abs(a), sort))
        }
        "<" | "<=" | ">" | ">=" => {
            if rest.len() < 2 {
                return Err(format!("{head} requires at least 2 args"));
            }
            let mut parsed = Vec::with_capacity(rest.len());
            for r in rest {
                parsed.push(parse_term(arena, r, env)?);
            }
            let mut cmps = Vec::with_capacity(parsed.len() - 1);
            for w in parsed.windows(2) {
                let (a, b) = coerce_numeric_pair(arena, w[0], w[1]);
                let t = match head {
                    "<" => Term::Lt(a, b),
                    "<=" => Term::Le(a, b),
                    ">" => Term::Gt(a, b),
                    ">=" => Term::Ge(a, b),
                    _ => unreachable!(),
                };
                cmps.push(arena.intern_term(t, arena.bool_sort));
            }
            Ok(arena.mk_and(cmps))
        }
        "to_real" => {
            check_arity("to_real", rest, 1)?;
            let a = parse_term(arena, &rest[0], env)?;
            Ok(coerce_to_real(arena, a))
        }
        "to_int" => {
            check_arity("to_int", rest, 1)?;
            let a = parse_term(arena, &rest[0], env)?;
            Ok(arena.intern_term(Term::ToInt(a), arena.int_sort))
        }
        "is_int" => {
            check_arity("is_int", rest, 1)?;
            let a = parse_term(arena, &rest[0], env)?;
            Ok(arena.intern_term(Term::IsInt(a), arena.bool_sort))
        }

        // Arrays
        "select" => {
            check_arity("select", rest, 2)?;
            let arr = parse_term(arena, &rest[0], env)?;
            let idx = parse_term(arena, &rest[1], env)?;
            if let Some(reduced) = try_beta_reduce_select(arena, arr, idx, 0) {
                return Ok(reduced);
            }
            Ok(arena.mk_select(arr, idx))
        }
        "store" => {
            check_arity("store", rest, 3)?;
            let arr = parse_term(arena, &rest[0], env)?;
            let idx = parse_term(arena, &rest[1], env)?;
            let val = parse_term(arena, &rest[2], env)?;
            Ok(arena.mk_store(arr, idx, val))
        }

        // Sequences (`Seq<E>`) and Strings (`String`)
        "seq.unit" => {
            check_arity("seq.unit", rest, 1)?;
            let elem = parse_term(arena, &rest[0], env)?;
            let elem_sort = arena.term_sort(elem);
            let seq_sort = arena.intern_sort(Sort::Seq(elem_sort));
            Ok(arena.mk_seq_unit(elem, seq_sort))
        }
        "seq.++" | "str.++" => {
            if rest.is_empty() {
                return Err(format!("{head} requires at least 1 arg"));
            }
            let mut acc = parse_term(arena, &rest[0], env)?;
            for r in &rest[1..] {
                let rhs = parse_term(arena, r, env)?;
                acc = arena.mk_seq_concat(acc, rhs);
            }
            Ok(acc)
        }
        "seq.len" | "str.len" => {
            check_arity(head, rest, 1)?;
            let s = parse_term(arena, &rest[0], env)?;
            Ok(arena.mk_seq_len(s))
        }
        "seq.nth" => {
            check_arity("seq.nth", rest, 2)?;
            let s = parse_term(arena, &rest[0], env)?;
            let i = parse_term(arena, &rest[1], env)?;
            Ok(arena.mk_seq_nth(s, i))
        }
        "seq.extract" | "str.substr" => {
            check_arity(head, rest, 3)?;
            let s = parse_term(arena, &rest[0], env)?;
            let off = parse_term(arena, &rest[1], env)?;
            let len = parse_term(arena, &rest[2], env)?;
            Ok(arena.mk_seq_extract(s, off, len))
        }
        "str.at" => {
            check_arity("str.at", rest, 2)?;
            let s = parse_term(arena, &rest[0], env)?;
            let idx = parse_term(arena, &rest[1], env)?;
            let one = arena.mk_int(BigInt::ONE);
            Ok(arena.mk_seq_extract(s, idx, one))
        }
        "str.from_code" => {
            check_arity("str.from_code", rest, 1)?;
            let c = parse_term(arena, &rest[0], env)?;
            Ok(arena.intern_term(Term::StrFromCode(c), arena.string_sort))
        }
        "str.to_code" => {
            check_arity("str.to_code", rest, 1)?;
            let s = parse_term(arena, &rest[0], env)?;
            Ok(arena.intern_term(Term::StrToCode(s), arena.int_sort))
        }
        "str.prefixof" => {
            check_arity("str.prefixof", rest, 2)?;
            let p = parse_term(arena, &rest[0], env)?;
            let s = parse_term(arena, &rest[1], env)?;
            Ok(arena.intern_term(Term::StrPrefixOf(p, s), arena.bool_sort))
        }
        "str.suffixof" => {
            check_arity("str.suffixof", rest, 2)?;
            let p = parse_term(arena, &rest[0], env)?;
            let s = parse_term(arena, &rest[1], env)?;
            Ok(arena.intern_term(Term::StrSuffixOf(p, s), arena.bool_sort))
        }
        "str.contains" => {
            check_arity("str.contains", rest, 2)?;
            let s = parse_term(arena, &rest[0], env)?;
            let t = parse_term(arena, &rest[1], env)?;
            Ok(arena.intern_term(Term::StrContains(s, t), arena.bool_sort))
        }
        "str.<" => {
            check_arity("str.<", rest, 2)?;
            let a = parse_term(arena, &rest[0], env)?;
            let b = parse_term(arena, &rest[1], env)?;
            Ok(arena.intern_term(Term::StrLt(a, b), arena.bool_sort))
        }
        "str.<=" => {
            check_arity("str.<=", rest, 2)?;
            let a = parse_term(arena, &rest[0], env)?;
            let b = parse_term(arena, &rest[1], env)?;
            Ok(arena.intern_term(Term::StrLe(a, b), arena.bool_sort))
        }
        "str.in_re" => {
            check_arity("str.in_re", rest, 2)?;
            let s = parse_term(arena, &rest[0], env)?;
            if let Some(ranges) = parse_char_class_star_re(&rest[1]) {
                return Ok(arena
                    .intern_term(Term::StrInCharRanges { str_term: s, ranges }, arena.bool_sort));
            }
            Err(format!("unsupported regex in str.in_re: {:?}", rest[1]))
        }

        // --- Fixed-Size Bit-Vectors (`QF_BV`) ---
        "bvnot" | "bvneg" => {
            check_arity(head, rest, 1)?;
            let a = parse_term(arena, &rest[0], env)?;
            let sort = arena.term_sort(a);
            let Sort::BitVec(w) = *arena.sort(sort) else {
                return Err(format!("`{head}` expects BitVec arg"));
            };
            let op = if head == "bvnot" { BvUnaryOp::Not } else { BvUnaryOp::Neg };
            Ok(arena.intern_term(Term::BvUnary { op, arg: a, width: w }, sort))
        }
        "bvand" | "bvor" | "bvxor" | "bvnand" | "bvnor" | "bvxnor" | "bvadd" | "bvsub"
        | "bvmul" | "bvudiv" | "bvurem" | "bvsdiv" | "bvsrem" | "bvsmod" | "bvshl" | "bvlshr"
        | "bvashr" | "concat" => {
            if rest.len() < 2 {
                return Err(format!("`{head}` expects at least 2 args"));
            }
            let op = match head {
                "bvand" => BvBinOp::And,
                "bvor" => BvBinOp::Or,
                "bvxor" => BvBinOp::Xor,
                "bvnand" => BvBinOp::Nand,
                "bvnor" => BvBinOp::Nor,
                "bvxnor" => BvBinOp::Xnor,
                "bvadd" => BvBinOp::Add,
                "bvsub" => BvBinOp::Sub,
                "bvmul" => BvBinOp::Mul,
                "bvudiv" => BvBinOp::Udiv,
                "bvurem" => BvBinOp::Urem,
                "bvsdiv" => BvBinOp::Sdiv,
                "bvsrem" => BvBinOp::Srem,
                "bvsmod" => BvBinOp::Smod,
                "bvshl" => BvBinOp::Shl,
                "bvlshr" => BvBinOp::Lshr,
                "bvashr" => BvBinOp::Ashr,
                "concat" => BvBinOp::Concat,
                _ => unreachable!(),
            };
            let mut acc = parse_term(arena, &rest[0], env)?;
            for arg in &rest[1..] {
                let rhs = parse_term(arena, arg, env)?;
                let lw = match *arena.sort(arena.term_sort(acc)) {
                    Sort::BitVec(w) => w,
                    _ => return Err(format!("`{head}` expects BitVec args")),
                };
                let rw = match *arena.sort(arena.term_sort(rhs)) {
                    Sort::BitVec(w) => w,
                    _ => return Err(format!("`{head}` expects BitVec args")),
                };
                let out_w = if op == BvBinOp::Concat {
                    lw + rw
                } else {
                    if lw != rw {
                        return Err(format!("`{head}` width mismatch: {lw} vs {rw}"));
                    }
                    lw
                };
                let sort = arena.intern_sort(Sort::BitVec(out_w));
                acc = arena.intern_term(Term::BvBinary { op, lhs: acc, rhs, width: out_w }, sort);
            }
            Ok(acc)
        }
        "bvult" | "bvule" | "bvugt" | "bvuge" | "bvslt" | "bvsle" | "bvsgt" | "bvsge"
        | "bvcomp" => {
            check_arity(head, rest, 2)?;
            let a = parse_term(arena, &rest[0], env)?;
            let b = parse_term(arena, &rest[1], env)?;
            let op = match head {
                "bvult" => BvCmpOp::Ult,
                "bvule" => BvCmpOp::Ule,
                "bvugt" => BvCmpOp::Ugt,
                "bvuge" => BvCmpOp::Uge,
                "bvslt" => BvCmpOp::Slt,
                "bvsle" => BvCmpOp::Sle,
                "bvsgt" => BvCmpOp::Sgt,
                "bvsge" => BvCmpOp::Sge,
                "bvcomp" => BvCmpOp::Comp,
                _ => unreachable!(),
            };
            let ret_sort = if op == BvCmpOp::Comp {
                arena.intern_sort(Sort::BitVec(1))
            } else {
                arena.bool_sort
            };
            Ok(arena.intern_term(Term::BvCmp { op, lhs: a, rhs: b }, ret_sort))
        }
        "bv2nat" | "ubv_to_int" | "bv2int" => {
            check_arity(head, rest, 1)?;
            let a = parse_term(arena, &rest[0], env)?;
            if !matches!(arena.sort(arena.term_sort(a)), Sort::BitVec(_)) {
                return Err(format!("{head} expects a BitVec operand"));
            }
            Ok(arena.intern_term(Term::BvToNat(a), arena.int_sort))
        }
        "sbv_to_int" => {
            check_arity(head, rest, 1)?;
            let a = parse_term(arena, &rest[0], env)?;
            let Sort::BitVec(w) = *arena.sort(arena.term_sort(a)) else {
                return Err("sbv_to_int expects a BitVec operand".to_owned());
            };
            let nat = arena.intern_term(Term::BvToNat(a), arena.int_sort);
            let bv1 = arena.intern_sort(Sort::BitVec(1));
            let msb = arena.intern_term(
                Term::BvUnary { op: BvUnaryOp::Extract { hi: w - 1, lo: w - 1 }, arg: a, width: 1 },
                bv1,
            );
            let one1 = arena.intern_term(Term::BvConst { value: BigInt::ONE, width: 1 }, bv1);
            let is_neg = arena.mk_eq(msb, one1);
            let two_w = crate::native::bv::pow2(w);
            let two_w_t = arena.mk_int(two_w);
            let neg_val = arena.intern_term(Term::Sub(vec![nat, two_w_t]), arena.int_sort);
            Ok(arena.mk_ite(is_neg, neg_val, nat))
        }

        // Theory of IEEE-754 Floating-Point Arithmetic (`QF_FP`)
        "fp" => {
            check_arity("fp", rest, 3)?;
            let sign = parse_term(arena, &rest[0], env)?;
            let exp = parse_term(arena, &rest[1], env)?;
            let sig = parse_term(arena, &rest[2], env)?;
            let (Sort::BitVec(1), Sort::BitVec(eb), Sort::BitVec(frac_bits)) = (
                arena.sort(arena.term_sort(sign)).clone(),
                arena.sort(arena.term_sort(exp)).clone(),
                arena.sort(arena.term_sort(sig)).clone(),
            ) else {
                return Err("fp expects BitVec(1), BitVec(eb), BitVec(sb-1)".to_owned());
            };
            let sb = frac_bits + 1;
            let sort = arena.intern_sort(Sort::FloatingPoint { eb, sb });
            if let (
                Term::BvConst { value: sv, .. },
                Term::BvConst { value: ev, .. },
                Term::BvConst { value: fv, .. },
            ) = (arena.term(sign).clone(), arena.term(exp).clone(), arena.term(sig).clone())
            {
                let bits = crate::native::fp::fp_from_parts(&sv, &ev, &fv, eb, sb);
                return Ok(arena.intern_term(Term::FpConst { eb, sb, bits }, sort));
            }
            Ok(arena.intern_term(Term::FpFromParts { sign, exp, sig, eb, sb }, sort))
        }
        "fp.isNaN" | "fp.isInfinite" | "fp.isZero" | "fp.isNormal" | "fp.isSubnormal"
        | "fp.isPositive" | "fp.isNegative" => {
            check_arity(head, rest, 1)?;
            let a = parse_term(arena, &rest[0], env)?;
            if !matches!(arena.sort(arena.term_sort(a)), Sort::FloatingPoint { .. }) {
                return Err(format!("{head} expects a FloatingPoint operand"));
            }
            let op = match head {
                "fp.isNaN" => FpPredOp::IsNan,
                "fp.isInfinite" => FpPredOp::IsInf,
                "fp.isZero" => FpPredOp::IsZero,
                "fp.isNormal" => FpPredOp::IsNormal,
                "fp.isSubnormal" => FpPredOp::IsSubnormal,
                "fp.isPositive" => FpPredOp::IsPos,
                "fp.isNegative" => FpPredOp::IsNeg,
                _ => unreachable!(),
            };
            Ok(arena.intern_term(Term::FpPred { op, arg: a }, arena.bool_sort))
        }
        "fp.eq" | "fp.lt" | "fp.leq" | "fp.gt" | "fp.geq" => {
            if rest.len() < 2 {
                return Err(format!("{head} expects at least 2 operands"));
            }
            let op = match head {
                "fp.eq" => FpCmpOp::Eq,
                "fp.lt" => FpCmpOp::Lt,
                "fp.leq" => FpCmpOp::Leq,
                "fp.gt" => FpCmpOp::Gt,
                "fp.geq" => FpCmpOp::Geq,
                _ => unreachable!(),
            };
            let mut parsed = Vec::with_capacity(rest.len());
            for r in rest {
                parsed.push(parse_term(arena, r, env)?);
            }
            let mut pairs = Vec::with_capacity(parsed.len() - 1);
            for w in parsed.windows(2) {
                pairs.push(
                    arena.intern_term(Term::FpCmp { op, lhs: w[0], rhs: w[1] }, arena.bool_sort),
                );
            }
            Ok(arena.mk_and(pairs))
        }
        "fp.neg" | "fp.abs" => {
            check_arity(head, rest, 1)?;
            let a = parse_term(arena, &rest[0], env)?;
            let sort = arena.term_sort(a);
            let Sort::FloatingPoint { eb, sb } = *arena.sort(sort) else {
                return Err(format!("{head} expects a FloatingPoint operand"));
            };
            let op = if head == "fp.neg" { FpUnaryOp::Neg } else { FpUnaryOp::Abs };
            Ok(arena.intern_term(Term::FpUnary { op, arg: a, eb, sb }, sort))
        }
        "fp.sqrt" | "fp.roundToIntegral" => {
            check_arity(head, rest, 2)?;
            let rm = parse_rm_term(arena, &rest[0], env)?;
            let a = parse_term(arena, &rest[1], env)?;
            let sort = arena.term_sort(a);
            let Sort::FloatingPoint { eb, sb } = *arena.sort(sort) else {
                return Err(format!("{head} expects a FloatingPoint operand"));
            };
            let op = if head == "fp.sqrt" {
                FpUnaryOp::Sqrt(rm)
            } else {
                FpUnaryOp::RoundToIntegral(rm)
            };
            Ok(arena.intern_term(Term::FpUnary { op, arg: a, eb, sb }, sort))
        }
        "fp.add" | "fp.sub" | "fp.mul" | "fp.div" => {
            check_arity(head, rest, 3)?;
            let rm = parse_rm_term(arena, &rest[0], env)?;
            let a = parse_term(arena, &rest[1], env)?;
            let b = parse_term(arena, &rest[2], env)?;
            let sort = arena.term_sort(a);
            let Sort::FloatingPoint { eb, sb } = *arena.sort(sort) else {
                return Err(format!("{head} expects FloatingPoint operands"));
            };
            let op = match head {
                "fp.add" => FpBinOp::Add(rm),
                "fp.sub" => FpBinOp::Sub(rm),
                "fp.mul" => FpBinOp::Mul(rm),
                "fp.div" => FpBinOp::Div(rm),
                _ => unreachable!(),
            };
            Ok(arena.intern_term(Term::FpBinary { op, lhs: a, rhs: b, eb, sb }, sort))
        }
        "fp.min" | "fp.max" => {
            check_arity(head, rest, 2)?;
            let a = parse_term(arena, &rest[0], env)?;
            let b = parse_term(arena, &rest[1], env)?;
            let sort = arena.term_sort(a);
            let Sort::FloatingPoint { eb, sb } = *arena.sort(sort) else {
                return Err(format!("{head} expects FloatingPoint operands"));
            };
            let op = if head == "fp.min" { FpBinOp::Min } else { FpBinOp::Max };
            Ok(arena.intern_term(Term::FpBinary { op, lhs: a, rhs: b, eb, sb }, sort))
        }
        "fp.to_real" => {
            check_arity("fp.to_real", rest, 1)?;
            let a = parse_term(arena, &rest[0], env)?;
            Ok(arena.intern_term(Term::FpToReal(a), arena.real_sort))
        }

        // Qualified identifier as term `(as seq.empty (Seq T))`
        "as" => {
            if rest.len() == 2
                && let Some(sym) = rest[0].as_atom()
            {
                let sort = parse_sort(arena, &rest[1])?;
                if sym == "seq.empty" {
                    return Ok(arena.mk_seq_empty(sort));
                }
                return Ok(arena.intern_term(
                    Term::App { func: sym.to_owned(), args: Vec::new(), sort },
                    sort,
                ));
            }
            Err(format!("unsupported `as` expression: {items:?}"))
        }

        // User-defined `define-fun` or declared function / constructor / selector
        _ => {
            if let Some(def) = arena.defined_funs.get(head).cloned() {
                if def.params.len() != rest.len() {
                    return Err(format!(
                        "`{head}` expects {} args, got {}",
                        def.params.len(),
                        rest.len()
                    ));
                }
                let mut call_env = FxHashMap::default();
                for ((pname, _), arg_sexp) in def.params.iter().zip(rest.iter()) {
                    let arg_val = parse_term(arena, arg_sexp, env)?;
                    call_env.insert(pname.clone(), arg_val);
                }
                return parse_term(arena, &def.body, &call_env);
            }
            if let Some(sig) = arena.funcs.get(head).cloned() {
                if sig.params.len() != rest.len() {
                    return Err(format!(
                        "`{head}` expects {} args, got {}",
                        sig.params.len(),
                        rest.len()
                    ));
                }
                let mut args = Vec::with_capacity(rest.len());
                for r in rest {
                    args.push(parse_term(arena, r, env)?);
                }
                // Beta-reduce selector on matching constructor: `sel_i(C(a_0, ..., a_k)) -> a_i`.
                if args.len() == 1
                    && let Some((dt_name, ctor_idx, field_idx)) =
                        arena.selector_lookup.get(head).cloned()
                    && let Term::App { func: cf, args: cargs, .. } = arena.term(args[0]).clone()
                    && arena.ctor_lookup.get(cf.as_str()) == Some(&(dt_name, ctor_idx))
                    && field_idx < cargs.len()
                {
                    return Ok(cargs[field_idx]);
                }
                return Ok(arena.intern_term(
                    Term::App { func: head.to_owned(), args, sort: sig.ret },
                    sig.ret,
                ));
            }
            // SMT-LIB 2.0 old-style datatype tester `(is-Ctor x)`
            if rest.len() == 1
                && let Some(ctor) = head.strip_prefix("is-")
                && arena.ctor_lookup.contains_key(ctor)
            {
                let arg = parse_term(arena, &rest[0], env)?;
                return Ok(
                    arena.intern_term(Term::Tester { ctor: ctor.to_owned(), arg }, arena.bool_sort)
                );
            }
            Err(format!("undeclared function `{head}`"))
        }
    }
}

fn parse_compound_head(
    arena: &mut TermArena,
    head_list: &[RawSexp],
    args_sexp: &[RawSexp],
    env: &FxHashMap<String, TermId>,
) -> Result<TermId, String> {
    let head = head_list
        .first()
        .and_then(RawSexp::as_atom)
        .ok_or_else(|| format!("invalid compound head {head_list:?}"))?;

    match head {
        // `((as const (Array K V)) val)`
        "as" if head_list.len() == 3 && head_list[1].as_atom() == Some("const") => {
            check_arity("as const", args_sexp, 1)?;
            let sort = parse_sort(arena, &head_list[2])?;
            let val = parse_term(arena, &args_sexp[0], env)?;
            Ok(arena.intern_term(Term::ConstArray { sort, value: val }, sort))
        }
        // `((_ is Ctor) x)`
        "_" if head_list.len() == 3 && head_list[1].as_atom() == Some("is") => {
            check_arity("_ is", args_sexp, 1)?;
            let ctor = head_list[2].as_atom().ok_or("tester ctor must be atom")?.to_owned();
            let arg = parse_term(arena, &args_sexp[0], env)?;
            if let Term::App { func, .. } = arena.term(arg)
                && arena.ctor_lookup.contains_key(func.as_str())
            {
                return Ok(arena.mk_bool(func == &ctor));
            }
            Ok(arena.intern_term(Term::Tester { ctor, arg }, arena.bool_sort))
        }
        // `((_ extract hi lo) x)`
        "_" if head_list.len() == 4 && head_list[1].as_atom() == Some("extract") => {
            check_arity("_ extract", args_sexp, 1)?;
            let hi: u32 = head_list[2]
                .as_atom()
                .and_then(|s| s.parse().ok())
                .ok_or("extract hi must be u32")?;
            let lo: u32 = head_list[3]
                .as_atom()
                .and_then(|s| s.parse().ok())
                .ok_or("extract lo must be u32")?;
            let arg = parse_term(arena, &args_sexp[0], env)?;
            let Sort::BitVec(in_w) = *arena.sort(arena.term_sort(arg)) else {
                return Err("extract expects BitVec arg".to_owned());
            };
            if hi < lo || hi >= in_w {
                return Err(format!("invalid extract [{hi}:{lo}] on BitVec({in_w})"));
            }
            let out_w = hi - lo + 1;
            let sort = arena.intern_sort(Sort::BitVec(out_w));
            Ok(arena.intern_term(
                Term::BvUnary { op: BvUnaryOp::Extract { hi, lo }, arg, width: out_w },
                sort,
            ))
        }
        // `((_ zero_extend k) x)` / `((_ sign_extend k) x)` / `((_ rotate_left k) x)` /
        // `((_ rotate_right k) x)` / `((_ repeat k) x)`
        "_" if head_list.len() == 3
            && matches!(
                head_list[1].as_atom(),
                Some("zero_extend" | "sign_extend" | "rotate_left" | "rotate_right" | "repeat")
            ) =>
        {
            check_arity("indexed bv op", args_sexp, 1)?;
            let k: u32 = head_list[2]
                .as_atom()
                .and_then(|s| s.parse().ok())
                .ok_or("bv indexed op parameter must be u32")?;
            let arg = parse_term(arena, &args_sexp[0], env)?;
            let Sort::BitVec(in_w) = *arena.sort(arena.term_sort(arg)) else {
                return Err("indexed bv op expects BitVec arg".to_owned());
            };
            let (op, out_w) = match head_list[1].as_atom().unwrap() {
                "zero_extend" => (BvUnaryOp::ZeroExtend(k), in_w + k),
                "sign_extend" => (BvUnaryOp::SignExtend(k), in_w + k),
                "rotate_left" => (BvUnaryOp::RotateLeft(k), in_w),
                "rotate_right" => (BvUnaryOp::RotateRight(k), in_w),
                "repeat" => (BvUnaryOp::Repeat(k), in_w * k),
                _ => unreachable!(),
            };
            let sort = arena.intern_sort(Sort::BitVec(out_w));
            Ok(arena.intern_term(Term::BvUnary { op, arg, width: out_w }, sort))
        }
        // `((_ int2bv w) x)`
        "_" if head_list.len() == 3 && head_list[1].as_atom() == Some("int2bv") => {
            check_arity("int2bv", args_sexp, 1)?;
            let w: u32 = head_list[2]
                .as_atom()
                .and_then(|s| s.parse().ok())
                .filter(|&w| w > 0)
                .ok_or("int2bv width must be a positive u32")?;
            let arg = parse_term(arena, &args_sexp[0], env)?;
            let sort = arena.intern_sort(Sort::BitVec(w));
            Ok(arena.intern_term(Term::IntToBv { arg, width: w }, sort))
        }
        // `((_ to_fp eb sb) x)` (BV bit-reinterpret) or `((_ to_fp eb sb) rm x)` (FP/Real/BV -> FP)
        "_" if head_list.len() == 4
            && matches!(head_list[1].as_atom(), Some("to_fp" | "to_fp_unsigned")) =>
        {
            let is_unsigned = head_list[1].as_atom() == Some("to_fp_unsigned");
            let eb: u32 = head_list[2]
                .as_atom()
                .and_then(|s| s.parse().ok())
                .filter(|&v| v >= 2)
                .ok_or("to_fp eb must be >= 2")?;
            let sb: u32 = head_list[3]
                .as_atom()
                .and_then(|s| s.parse().ok())
                .filter(|&v| v >= 2)
                .ok_or("to_fp sb must be >= 2")?;
            let sort = arena.intern_sort(Sort::FloatingPoint { eb, sb });
            if !is_unsigned && args_sexp.len() == 1 {
                let arg = parse_term(arena, &args_sexp[0], env)?;
                return Ok(arena.intern_term(
                    Term::FpFromBv { arg, eb, sb, signed: None, unsigned: None },
                    sort,
                ));
            }
            check_arity("to_fp", args_sexp, 2)?;
            let rm = parse_rm_term(arena, &args_sexp[0], env)?;
            let arg = parse_term(arena, &args_sexp[1], env)?;
            match arena.sort(arena.term_sort(arg)).clone() {
                Sort::FloatingPoint { .. } if !is_unsigned => Ok(arena.intern_term(
                    Term::FpUnary { op: FpUnaryOp::ToFp { eb, sb, rm }, arg, eb, sb },
                    sort,
                )),
                Sort::BitVec(_) => Ok(arena.intern_term(
                    Term::FpFromBv {
                        arg,
                        eb,
                        sb,
                        signed: if is_unsigned { None } else { Some(rm) },
                        unsigned: if is_unsigned { Some(rm) } else { None },
                    },
                    sort,
                )),
                Sort::Real | Sort::Int if !is_unsigned => {
                    Ok(arena.intern_term(Term::FpFromReal { rm, arg, eb, sb }, sort))
                }
                other => Err(format!("unsupported to_fp operand sort {other:?}")),
            }
        }
        // `((_ fp.to_sbv w) rm x)` / `((_ fp.to_ubv w) rm x)`
        "_" if head_list.len() == 3
            && matches!(head_list[1].as_atom(), Some("fp.to_sbv" | "fp.to_ubv")) =>
        {
            check_arity("fp.to_bv", args_sexp, 2)?;
            let w: u32 = head_list[2]
                .as_atom()
                .and_then(|s| s.parse().ok())
                .filter(|&w| w > 0)
                .ok_or("fp.to_bv width must be > 0")?;
            let signed = head_list[1].as_atom() == Some("fp.to_sbv");
            let rm = parse_rm_term(arena, &args_sexp[0], env)?;
            let arg = parse_term(arena, &args_sexp[1], env)?;
            let sort = arena.intern_sort(Sort::BitVec(w));
            Ok(arena.intern_term(Term::FpToBv { rm, arg, width: w, signed }, sort))
        }
        // `((_ map op) a b)`
        "_" if head_list.len() == 3 && head_list[1].as_atom() == Some("map") => {
            let op = head_list[2].as_atom().ok_or("map op must be atom")?.to_owned();
            let mut args = Vec::with_capacity(args_sexp.len());
            for a in args_sexp {
                args.push(parse_term(arena, a, env)?);
            }
            let sort = args
                .first()
                .map(|&a| arena.term_sort(a))
                .ok_or("map requires at least one array arg")?;
            Ok(arena.intern_term(Term::MapArray { op, args, sort }, sort))
        }
        _ => Err(format!("unsupported compound head `{head_list:?}`")),
    }
}

/// Desugars `(match scr ((pat body) ...))` into nested `ite` expressions using `Tester` and
/// datatype selectors.
fn desugar_match(
    arena: &mut TermArena,
    scr: TermId,
    arms: &[RawSexp],
    env: &FxHashMap<String, TermId>,
) -> Result<TermId, String> {
    if arms.is_empty() {
        return Err("match has no arms".to_owned());
    }
    let mut parsed_arms: Vec<(Option<TermId>, TermId)> = Vec::with_capacity(arms.len());
    for arm in arms {
        let pair = arm.as_list().ok_or("match arm must be (pat body)")?;
        if pair.len() != 2 {
            return Err(format!("invalid match arm {arm:?}"));
        }
        let mut arm_env = env.clone();
        let cond = match &pair[0] {
            RawSexp::Atom(sym) => {
                if arena.ctor_lookup.contains_key(sym.as_str()) {
                    Some(
                        arena.intern_term(
                            Term::Tester { ctor: sym.clone(), arg: scr },
                            arena.bool_sort,
                        ),
                    )
                } else {
                    // Wildcard / variable binding pattern
                    arm_env.insert(sym.clone(), scr);
                    None
                }
            }
            RawSexp::Str(s) => {
                let lit = arena.mk_str(s.clone());
                Some(arena.mk_eq(scr, lit))
            }
            RawSexp::List(pat_items) => {
                let ctor = pat_items
                    .first()
                    .and_then(RawSexp::as_atom)
                    .ok_or("match constructor pattern missing name")?;
                let (dt_name, ctor_idx) = arena
                    .ctor_lookup
                    .get(ctor)
                    .cloned()
                    .ok_or_else(|| format!("unknown constructor `{ctor}` in match"))?;
                let fields = arena.datatypes[&dt_name].ctors[ctor_idx].fields.clone();
                if fields.len() != pat_items.len() - 1 {
                    return Err(format!(
                        "constructor `{ctor}` expects {} bindings, got {}",
                        fields.len(),
                        pat_items.len() - 1
                    ));
                }
                for ((sel_name, sel_sort), bind_sexp) in fields.iter().zip(pat_items[1..].iter()) {
                    let bname = bind_sexp.as_atom().ok_or("match field binding must be atom")?;
                    let sel_term = arena.intern_term(
                        Term::App { func: sel_name.clone(), args: vec![scr], sort: *sel_sort },
                        *sel_sort,
                    );
                    arm_env.insert(bname.to_owned(), sel_term);
                }
                Some(
                    arena.intern_term(
                        Term::Tester { ctor: ctor.to_owned(), arg: scr },
                        arena.bool_sort,
                    ),
                )
            }
        };
        let body = parse_term(arena, &pair[1], &arm_env)?;
        parsed_arms.push((cond, body));
    }

    // Build nested `ite` from last arm backward.
    let mut acc = parsed_arms.pop().unwrap().1;
    for (cond, body) in parsed_arms.into_iter().rev() {
        acc = match cond {
            None => body,
            Some(c) => arena.mk_ite(c, body, acc),
        };
    }
    Ok(acc)
}

fn extract_patterns(sexp: &RawSexp) -> (&RawSexp, Vec<Vec<&RawSexp>>) {
    if let RawSexp::List(items) = sexp
        && items.first().and_then(RawSexp::as_atom) == Some("!")
        && items.len() >= 2
    {
        let mut patterns = Vec::new();
        let mut i = 2;
        while i + 1 < items.len() {
            if items[i].as_atom() == Some(":pattern")
                && let Some(pat_list) = items[i + 1].as_list()
            {
                // Standard SMT-LIB2 is `:pattern (t1 ...)` (list of pattern terms).
                // Legacy Z3 scripts also write `:pattern (f x)` where the list IS one term.
                if pat_list.first().and_then(RawSexp::as_atom).is_some() {
                    patterns.push(vec![&items[i + 1]]);
                } else {
                    patterns.push(pat_list.iter().collect());
                }
            }
            i += 2;
        }
        return (&items[1], patterns);
    }
    (sexp, Vec::new())
}

/// Parses `(re.* <char-class>)` into inclusive Unicode codepoint ranges `(lo, hi)`.
fn parse_char_class_star_re(sexp: &RawSexp) -> Option<Vec<(u32, u32)>> {
    let items = sexp.as_list()?;
    if items.len() == 2 && items[0].as_atom() == Some("re.*") {
        let mut ranges = Vec::new();
        collect_char_ranges(&items[1], &mut ranges)?;
        return Some(ranges);
    }
    None
}

fn collect_char_ranges(sexp: &RawSexp, out: &mut Vec<(u32, u32)>) -> Option<()> {
    let items = sexp.as_list()?;
    let head = items.first()?.as_atom()?;
    match head {
        "re.union" => {
            for sub in &items[1..] {
                collect_char_ranges(sub, out)?;
            }
            Some(())
        }
        "re.range" if items.len() == 3 => {
            let lo = items[1].as_str()?;
            let hi = items[2].as_str()?;
            let mut lc = lo.chars();
            let mut hc = hi.chars();
            let a = lc.next()?;
            let b = hc.next()?;
            if lc.next().is_some() || hc.next().is_some() {
                return None;
            }
            out.push((a as u32, b as u32));
            Some(())
        }
        "str.to_re" if items.len() == 2 => {
            let s = items[1].as_str()?;
            let mut cs = s.chars();
            let c = cs.next()?;
            if cs.next().is_some() {
                return None;
            }
            out.push((c as u32, c as u32));
            Some(())
        }
        "re.allchar" if items.len() == 1 => {
            out.push((0, 0x10_FFFF));
            Some(())
        }
        _ => None,
    }
}

fn coerce_to_real(arena: &mut TermArena, t: TermId) -> TermId {
    if arena.term_sort(t) == arena.real_sort {
        return t;
    }
    if let Term::IntConst(n) = arena.term(t).clone() {
        return arena.mk_real(BigRat::from_bigint(n));
    }
    arena.intern_term(Term::ToReal(t), arena.real_sort)
}

fn coerce_numeric_pair(arena: &mut TermArena, a: TermId, b: TermId) -> (TermId, TermId) {
    let sa = arena.term_sort(a);
    let sb = arena.term_sort(b);
    if sa == arena.real_sort && sb == arena.int_sort {
        (a, coerce_to_real(arena, b))
    } else if sa == arena.int_sort && sb == arena.real_sort {
        (coerce_to_real(arena, a), b)
    } else {
        (a, b)
    }
}

fn coerce_numeric_vec(arena: &mut TermArena, args: &mut [TermId]) -> SortId {
    let has_real = args.iter().any(|&a| arena.term_sort(a) == arena.real_sort);
    if has_real {
        for a in args.iter_mut() {
            *a = coerce_to_real(arena, *a);
        }
        arena.real_sort
    } else {
        arena.int_sort
    }
}

fn parse_rounding_mode_atom(a: &str) -> Option<RoundingMode> {
    match a {
        "RNE" | "roundNearestTiesToEven" => Some(RoundingMode::Rne),
        "RNA" | "roundNearestTiesToAway" => Some(RoundingMode::Rna),
        "RTP" | "roundTowardPositive" => Some(RoundingMode::Rtp),
        "RTN" | "roundTowardNegative" => Some(RoundingMode::Rtn),
        "RTZ" | "roundTowardZero" => Some(RoundingMode::Rtz),
        _ => None,
    }
}

fn parse_rm_term(
    arena: &mut TermArena,
    sexp: &RawSexp,
    env: &FxHashMap<String, TermId>,
) -> Result<RoundingMode, String> {
    if let Some(a) = sexp.as_atom()
        && let Some(rm) = parse_rounding_mode_atom(a)
    {
        return Ok(rm);
    }
    let tid = parse_term(arena, sexp, env)?;
    match arena.term(tid) {
        Term::RoundingModeConst(rm) => Ok(*rm),
        other => Err(format!("expected constant RoundingMode, got {other:?}")),
    }
}

fn check_arity(name: &str, args: &[RawSexp], expected: usize) -> Result<(), String> {
    if args.len() != expected {
        Err(format!("`{name}` expects {expected} arg(s), got {}", args.len()))
    } else {
        Ok(())
    }
}

/// Beta-reduces `(select arr idx)` when `arr` is a `Term::Lambda`, `Term::ConstArray`,
/// or a finite `Term::Store` chain rooted at a `Term::Lambda` (never expanding deep store
/// chains on opaque array variables).
fn try_beta_reduce_select(
    arena: &mut TermArena,
    arr: TermId,
    idx: TermId,
    depth: usize,
) -> Option<TermId> {
    if depth > 32 {
        return None;
    }
    match arena.term(arr).clone() {
        Term::Lambda { vars, body, .. } if vars.len() == 1 => {
            let mut subst = FxHashMap::default();
            subst.insert(vars[0].0.clone(), idx);
            Some(crate::native::quant::substitute(arena, body, &subst))
        }
        Term::Store(base, k, v) => {
            if let Some(eq) = arena.const_eq(idx, k, 0) {
                return if eq {
                    Some(v)
                } else {
                    try_beta_reduce_select(arena, base, idx, depth + 1)
                };
            }
            let rest = try_beta_reduce_select(arena, base, idx, depth + 1)?;
            let cond = arena.mk_eq(idx, k);
            Some(arena.mk_ite(cond, v, rest))
        }
        Term::ConstArray { value, .. } => Some(value),
        Term::MapArray { op, args, .. } => {
            // Only push `select` through `MapArray` if at least one argument reduces
            // (e.g. contains a `Lambda`, `ConstArray`, or nested reducible `MapArray`).
            let reduced: Vec<Option<TermId>> =
                args.iter().map(|&a| try_beta_reduce_select(arena, a, idx, depth + 1)).collect();
            if !reduced.iter().any(Option::is_some) {
                return None;
            }
            let arg_sels: Vec<TermId> = args
                .into_iter()
                .zip(reduced)
                .map(|(a, r)| r.unwrap_or_else(|| arena.mk_select(a, idx)))
                .collect();
            match op.as_str() {
                "and" => Some(arena.mk_and(arg_sels)),
                "or" => Some(arena.mk_or(arg_sels)),
                "not" if arg_sels.len() == 1 => Some(arena.mk_not(arg_sels[0])),
                "=>" if arg_sels.len() == 2 => Some(arena.mk_implies(arg_sels[0], arg_sels[1])),
                "xor" if arg_sels.len() == 2 => {
                    Some(arena.intern_term(Term::Xor(arg_sels[0], arg_sels[1]), arena.bool_sort))
                }
                "=" if arg_sels.len() == 2 => Some(arena.mk_eq(arg_sels[0], arg_sels[1])),
                _ => None,
            }
        }
        _ => None,
    }
}

fn parse_radix_bigint(digits: &str, radix: u32) -> Result<BigInt, String> {
    let base = BigInt::from_i64(i64::from(radix));
    let mut acc = BigInt::ZERO;
    for ch in digits.chars() {
        let d = ch.to_digit(radix).ok_or_else(|| format!("invalid base-{radix} digit `{ch}`"))?;
        acc = acc.mul_ref(&base).add_ref(&BigInt::from_i64(i64::from(d)));
    }
    Ok(acc)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_declarations_define_fun_let_and_match() {
        let script = r#"
            (set-logic ALL)
            (declare-sort Node 0)
            (declare-datatypes ((Opt_0 0)) (((OptNone_0) (OptSome_0 (opt_val_0 Int)))))
            (declare-const a Int)
            (declare-const m (Array Node Opt_0))
            (declare-const n Node)
            (define-fun inc ((x Int)) Int (+ x 1))
            (assert (let ((y (inc a)))
              (match (select m n)
                ((OptNone_0 (= y 0))
                 ((OptSome_0 v) (> (+ v y) 10))))))
            (check-sat)
        "#;
        let sexps = parse_sexps(script).unwrap();
        let mut arena = TermArena::new();
        let mut cmds = Vec::new();
        for s in &sexps {
            cmds.push(parse_command(&mut arena, s).unwrap());
        }
        assert!(matches!(cmds.last(), Some(Command::CheckSat)));
        assert!(arena.datatypes.contains_key("Opt_0"));
        assert!(arena.funcs.contains_key("opt_val_0"));
        assert!(arena.defined_funs.contains_key("inc"));
    }
}
