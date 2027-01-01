//! Parser for TLC `.cfg` configuration files.

#[derive(Clone, Debug, Default)]
pub struct TlcConfig {
    pub specification: Option<String>,
    pub init: Option<String>,
    pub next: Option<String>,
    pub constants: Vec<ConstAssignment>,
    pub invariants: Vec<String>,
    pub properties: Vec<String>,
    pub constraints: Vec<String>,
    pub action_constraints: Vec<String>,
    pub symmetry: Option<String>,
    pub view: Option<String>,
    pub check_deadlock: Option<bool>,
    pub alias: Option<String>,
    pub postcondition: Option<String>,
}

#[derive(Clone, Debug)]
pub struct ConstAssignment {
    pub name: String,
    pub module: Option<String>,
    pub kind: AssignKind,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AssignKind {
    /// `C = val` (model value, int, bool, string, or nested set of values).
    Value(CfgVal),
    /// `C <- Op` or `C <-[Mod] Op` (operator/constant override).
    Override(String),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CfgVal {
    Int(i64),
    Bool(bool),
    Str(String),
    ModelValue(String),
    Set(Vec<CfgVal>),
}

const KEYWORDS: &[&str] = &[
    "CONSTANT",
    "CONSTANTS",
    "INIT",
    "NEXT",
    "SPECIFICATION",
    "INVARIANT",
    "INVARIANTS",
    "PROPERTY",
    "PROPERTIES",
    "CONSTRAINT",
    "CONSTRAINTS",
    "ACTION_CONSTRAINT",
    "ACTION_CONSTRAINTS",
    "SYMMETRY",
    "VIEW",
    "CHECK_DEADLOCK",
    "POSTCONDITION",
    "ALIAS",
    "_PERIODIC",
    "_POSSIBLE",
];

fn is_keyword(s: &str) -> bool {
    KEYWORDS.contains(&s)
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Tok {
    Ident(String),
    Symbol(String),
    Int(i64),
    Str(String),
    Eq,
    LArrow, // <-
    LBrace,
    RBrace,
    LBracket,
    RBracket,
    Comma,
}

fn tokenize(src: &str) -> Result<Vec<Tok>, String> {
    let bytes = src.as_bytes();
    let mut i = 0;
    let mut toks = Vec::new();
    while i < bytes.len() {
        let b = bytes[i];
        if b.is_ascii_whitespace() {
            i += 1;
            continue;
        }
        match b {
            b'\\' if bytes.get(i + 1) == Some(&b'*') => {
                while i < bytes.len() && bytes[i] != b'\n' {
                    i += 1;
                }
            }
            b'(' if bytes.get(i + 1) == Some(&b'*') => {
                i += 2;
                let mut depth = 1usize;
                while depth != 0 {
                    match bytes.get(i..i + 2) {
                        Some(b"(*") => {
                            depth += 1;
                            i += 2;
                        }
                        Some(b"*)") => {
                            depth -= 1;
                            i += 2;
                        }
                        Some(_) => i += 1,
                        None => return Err("unterminated block comment in .cfg".into()),
                    }
                }
            }
            b'{' => {
                toks.push(Tok::LBrace);
                i += 1;
            }
            b'}' => {
                toks.push(Tok::RBrace);
                i += 1;
            }
            b'[' => {
                toks.push(Tok::LBracket);
                i += 1;
            }
            b']' => {
                toks.push(Tok::RBracket);
                i += 1;
            }
            b',' => {
                toks.push(Tok::Comma);
                i += 1;
            }
            b'=' => {
                toks.push(Tok::Eq);
                i += 1;
            }
            b'<' if i + 1 < bytes.len() && bytes[i + 1] == b'-' => {
                toks.push(Tok::LArrow);
                i += 2;
            }
            b'"' => {
                i += 1;
                let mut s = String::new();
                loop {
                    match bytes.get(i) {
                        Some(b'"') => {
                            i += 1;
                            break;
                        }
                        Some(b'\\') => i += 1,
                        _ => {}
                    }
                    let Some(ch) = src[i..].chars().next().filter(|c| !matches!(c, '\r' | '\n'))
                    else {
                        return Err("unterminated string in .cfg".into());
                    };
                    s.push(ch);
                    i += ch.len_utf8();
                }
                toks.push(Tok::Str(s));
            }
            b'-' if i + 1 < bytes.len() && bytes[i + 1].is_ascii_digit() => {
                let start = i;
                i += 1;
                while i < bytes.len() && bytes[i].is_ascii_digit() {
                    i += 1;
                }
                let n = src[start..i]
                    .parse::<i64>()
                    .map_err(|e| format!("bad integer in .cfg: {e}"))?;
                toks.push(Tok::Int(n));
            }
            c if c.is_ascii_digit() => {
                let start = i;
                while i < bytes.len() && bytes[i].is_ascii_digit() {
                    i += 1;
                }
                let n = src[start..i]
                    .parse::<i64>()
                    .map_err(|e| format!("bad integer in .cfg: {e}"))?;
                toks.push(Tok::Int(n));
            }
            c if c.is_ascii_alphabetic() || c == b'_' => {
                let start = i;
                while i < bytes.len()
                    && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_' || bytes[i] == b'!')
                {
                    i += 1;
                }
                toks.push(Tok::Ident(src[start..i].to_string()));
            }
            b'\\' => {
                let start = i;
                i += 1;
                while i < bytes.len() && bytes[i].is_ascii_alphabetic() {
                    i += 1;
                }
                toks.push(Tok::Symbol(src[start..i].to_owned()));
            }
            b'+' | b'-' | b'*' | b'/' | b'%' | b'^' | b'.' | b'<' | b'>' => {
                let start = i;
                i += 1;
                while i < bytes.len() && (bytes[i] == b || bytes[i] == b'=') {
                    i += 1;
                }
                toks.push(Tok::Symbol(src[start..i].to_owned()));
            }
            other => {
                // Skip rare punctuation like `(` / `)` around overrides if any.
                if other == b';' {
                    i += 1;
                } else {
                    return Err(format!("unexpected character '{}' in .cfg", other as char));
                }
            }
        }
    }
    Ok(toks)
}

fn parse_val(toks: &[Tok], pos: &mut usize) -> Result<CfgVal, String> {
    match toks.get(*pos) {
        Some(Tok::Int(n)) => {
            *pos += 1;
            Ok(CfgVal::Int(*n))
        }
        Some(Tok::Str(s)) => {
            *pos += 1;
            Ok(CfgVal::Str(s.clone()))
        }
        Some(Tok::Ident(s)) if !is_keyword(s) => {
            *pos += 1;
            match s.as_str() {
                "TRUE" => Ok(CfgVal::Bool(true)),
                "FALSE" => Ok(CfgVal::Bool(false)),
                _ => Ok(CfgVal::ModelValue(s.clone())),
            }
        }
        Some(Tok::LBrace) => {
            *pos += 1;
            let mut items = Vec::new();
            if !matches!(toks.get(*pos), Some(Tok::RBrace)) {
                loop {
                    items.push(parse_val(toks, pos)?);
                    match toks.get(*pos) {
                        Some(Tok::RBrace) => break,
                        Some(Tok::Comma) => *pos += 1,
                        _ => return Err("expected ',' or '}' in .cfg set".into()),
                    }
                }
            }
            *pos += 1;
            Ok(CfgVal::Set(items))
        }
        other => Err(format!("expected constant value in .cfg, got {other:?}")),
    }
}

fn take_name(toks: &[Tok], pos: &mut usize, keyword: &str) -> Result<String, String> {
    match toks.get(*pos) {
        Some(Tok::Ident(name)) if !is_keyword(name) => {
            *pos += 1;
            Ok(name.clone())
        }
        _ => Err(format!("expected identifier after {keyword} in .cfg")),
    }
}

fn take_module(toks: &[Tok], pos: &mut usize) -> Result<Option<String>, String> {
    if !matches!(toks.get(*pos), Some(Tok::LBracket)) {
        return Ok(None);
    }
    *pos += 1;
    let name = take_name(toks, pos, "[")?;
    if !matches!(toks.get(*pos), Some(Tok::RBracket)) {
        return Err(format!("expected ] after module {name} in .cfg assignment"));
    }
    *pos += 1;
    Ok(Some(name))
}

pub fn parse_cfg(src: &str) -> Result<TlcConfig, String> {
    let toks = tokenize(src)?;
    let mut cfg = TlcConfig::default();
    let mut i = 0;

    while i < toks.len() {
        let kw = match &toks[i] {
            Tok::Ident(s) if is_keyword(s) => {
                i += 1;
                s.as_str()
            }
            other => return Err(format!("expected .cfg keyword, got {other:?}")),
        };

        match kw {
            "SPECIFICATION" | "INIT" | "NEXT" | "SYMMETRY" | "VIEW" | "ALIAS" | "POSTCONDITION" => {
                let field = match kw {
                    "SPECIFICATION" => &mut cfg.specification,
                    "INIT" => &mut cfg.init,
                    "NEXT" => &mut cfg.next,
                    "SYMMETRY" => &mut cfg.symmetry,
                    "VIEW" => &mut cfg.view,
                    "ALIAS" => &mut cfg.alias,
                    _ => &mut cfg.postcondition,
                };
                if field.is_some() {
                    return Err(format!("duplicate {kw} in .cfg"));
                }
                *field = Some(take_name(&toks, &mut i, kw)?);
            }
            "CHECK_DEADLOCK" => {
                if cfg.check_deadlock.is_some() {
                    return Err("duplicate CHECK_DEADLOCK in .cfg".into());
                }
                let v = take_name(&toks, &mut i, kw)?;
                cfg.check_deadlock = Some(match v.to_uppercase().as_str() {
                    "TRUE" => true,
                    "FALSE" => false,
                    _ => return Err(format!("expected TRUE/FALSE after CHECK_DEADLOCK, got {v}")),
                });
            }
            "INVARIANT" | "INVARIANTS" | "PROPERTY" | "PROPERTIES" | "CONSTRAINT"
            | "CONSTRAINTS" | "ACTION_CONSTRAINT" | "ACTION_CONSTRAINTS" => {
                let names = match kw {
                    "INVARIANT" | "INVARIANTS" => &mut cfg.invariants,
                    "PROPERTY" | "PROPERTIES" => &mut cfg.properties,
                    "CONSTRAINT" | "CONSTRAINTS" => &mut cfg.constraints,
                    _ => &mut cfg.action_constraints,
                };
                // TLC keeps a section whose every entry is commented out. The
                // next keyword, not a missing name, ends the section.
                while let Some(Tok::Ident(name)) = toks.get(i) {
                    if is_keyword(name) {
                        break;
                    }
                    names.push(name.clone());
                    i += 1;
                }
            }
            "CONSTANT" | "CONSTANTS" => {
                while let Some(Tok::Ident(name) | Tok::Symbol(name)) = toks.get(i) {
                    if is_keyword(name) {
                        break;
                    }
                    if matches!(toks[i], Tok::Symbol(_))
                        && !matches!(toks.get(i + 1), Some(Tok::LArrow))
                    {
                        return Err(format!("expected <- after operator {name} in .cfg"));
                    }
                    let cname = name.clone();
                    i += 1;
                    match toks.get(i) {
                        Some(Tok::Eq) => {
                            i += 1;
                            let module = take_module(&toks, &mut i)?;
                            let val = parse_val(&toks, &mut i)?;
                            cfg.constants.push(ConstAssignment {
                                name: cname,
                                module,
                                kind: AssignKind::Value(val),
                            });
                        }
                        Some(Tok::LArrow) => {
                            i += 1;
                            let module = take_module(&toks, &mut i)?;
                            let target = if let Some(Tok::Symbol(name)) = toks.get(i) {
                                i += 1;
                                name.clone()
                            } else {
                                take_name(&toks, &mut i, "<-")?
                            };
                            cfg.constants.push(ConstAssignment {
                                name: cname,
                                module,
                                kind: AssignKind::Override(target),
                            });
                        }
                        // Bare model value declaration `CONSTANTS a1 a2`
                        _ => {
                            cfg.constants.push(ConstAssignment {
                                name: cname.clone(),
                                module: None,
                                kind: AssignKind::Value(CfgVal::ModelValue(cname)),
                            });
                        }
                    }
                }
            }
            "_PERIODIC" => {
                let _ = take_name(&toks, &mut i, kw)?;
            }
            _ => return Err(format!("unsupported .cfg keyword {kw}")),
        }
    }

    if cfg.specification.is_some() && (cfg.init.is_some() || cfg.next.is_some()) {
        return Err("SPECIFICATION cannot be combined with INIT or NEXT in .cfg".into());
    }
    Ok(cfg)
}
