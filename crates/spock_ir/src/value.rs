//! Values, as the engine reports them and a trace says them, and how spock writes them.

use std::fmt::Write as _;

use serde::{Deserialize, Serialize};

use crate::{Field, Program, TypeDefKind, TypeId};

/// Display name for element `index` of an unbound [`TypeDefKind::Abstract`] type `type_name`
/// (e.g. `RM` -> `r0`, `r1`, matching RFD0009).
pub fn abstract_atom(type_name: &str, index: u32) -> String {
    let prefix = type_name.chars().next().map(|c| c.to_ascii_lowercase()).unwrap_or('a');
    format!("{prefix}{index}")
}

/// A value, to be printed with the program's names. It mirrors the IR's literals.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum Value {
    Bool(bool),
    Int(i64),
    Atom(TypeId, u32),
    /// A struct's fields, in declared order.
    Struct(TypeId, Vec<Value>),
    /// A constructor by index, and its payload.
    Ctor(TypeId, u32, Vec<Value>),
    Tuple(Vec<Value>),
    /// Without duplicates: in spock's order when the engine made it, in any order from a
    /// trace.
    Set(Vec<Value>),
    Seq(Vec<Value>),
    /// Each key once: sorted by key when the engine made it, in any order from a trace.
    Map(Vec<(Value, Value)>),
    /// Never routed through a JSON number or the signed `Int` representation.
    BitVec(crate::bitvec::BitVec),
    /// A sized IEEE/OCP floating-point scalar.
    Float(crate::float::FloatVal),
    /// An exact canonical rational number.
    Rational(crate::rational::Rational),
    /// A Unicode scalar value.
    Char(char),
    /// A valid UTF-8 string.
    String(String),
}

impl Value {
    /// The value as a spock literal: `{a -> Read, b -> Done}`, `Some(1)`, `State { x: 0 }`.
    pub fn show(&self, program: &Program) -> String {
        let mut out = String::new();
        write_value(&mut out, program, self);
        out
    }
}

/// Whether a constructor's fields are positional, `Some(Int)`, rather than named.
pub fn positional(fields: &[Field]) -> bool {
    fields.iter().all(|f| f.name.bytes().all(|b| b.is_ascii_digit()))
}

fn write_value(out: &mut String, program: &Program, value: &Value) {
    let list = |out: &mut String, open: &str, items: &[Value], close: &str| {
        out.push_str(open);
        for (i, item) in items.iter().enumerate() {
            if i > 0 {
                out.push_str(", ");
            }
            write_value(out, program, item);
        }
        out.push_str(close);
    };
    match value {
        Value::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
        Value::Int(n) => {
            let _ = write!(out, "{n}");
        }
        Value::BitVec(n) => {
            let _ = write!(out, "{n}");
        }
        Value::Float(v) => {
            let _ = write!(out, "{v}");
        }
        Value::Rational(r) => {
            let _ = write!(out, "{r}");
        }
        Value::Char(c) => {
            let _ = write!(out, "{c:?}");
        }
        Value::String(s) => {
            let _ = write!(out, "{s:?}");
        }
        Value::Atom(ty, index) => {
            let def = program.def(*ty);
            match &def.kind {
                TypeDefKind::Atoms(atoms) => out.push_str(&atoms[*index as usize]),
                TypeDefKind::Abstract => out.push_str(&abstract_atom(&def.name, *index)),
                _ => {
                    let _ = write!(out, "{}#{index}", def.name);
                }
            }
        }
        Value::Struct(ty, values) => {
            let def = program.def(*ty);
            let names = match &def.kind {
                TypeDefKind::Struct(fields) => fields.iter().map(|f| f.name.as_str()).collect(),
                _ => Vec::new(),
            };
            out.push_str(&def.name);
            write_fields(out, program, &names, values);
        }
        Value::Ctor(ty, index, values) => {
            let ctor = match &program.def(*ty).kind {
                TypeDefKind::Variant(ctors) => ctors.get(*index as usize),
                _ => None,
            };
            let Some(ctor) = ctor else {
                let _ = write!(out, "{}#{index}", program.def(*ty).name);
                return;
            };
            out.push_str(&ctor.name);
            if ctor.fields.is_empty() {
                return;
            }
            if positional(&ctor.fields) {
                list(out, "(", values, ")");
            } else {
                let names: Vec<&str> = ctor.fields.iter().map(|f| f.name.as_str()).collect();
                write_fields(out, program, &names, values);
            }
        }
        Value::Tuple(items) if items.len() == 1 => list(out, "(", items, ",)"),
        Value::Tuple(items) => list(out, "(", items, ")"),
        Value::Set(items) => list(out, "{", items, "}"),
        Value::Seq(items) => list(out, "[", items, "]"),
        Value::Map(pairs) => {
            out.push('{');
            for (i, (k, v)) in pairs.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                write_value(out, program, k);
                out.push_str(" -> ");
                write_value(out, program, v);
            }
            out.push('}');
        }
    }
}

fn write_fields(out: &mut String, program: &Program, names: &[&str], values: &[Value]) {
    if values.is_empty() {
        out.push_str(" {}");
        return;
    }
    out.push_str(" { ");
    for (i, v) in values.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        let _ = write!(out, "{}: ", names.get(i).copied().unwrap_or("?"));
        write_value(out, program, v);
    }
    out.push_str(" }");
}
