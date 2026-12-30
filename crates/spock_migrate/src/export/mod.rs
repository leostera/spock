//! Reverse migration: export statically typed `.spock` specifications back into
//! TLA+ (`.tla` + TLC `.cfg`) or Quint (`.qnt`) whenever the spec uses translatable
//! constructs, reporting structured warnings for Spock-only features (such as IEEE-754 floats,
//! exact rationals, bitvec overflow semantics, or branching/past/probabilistic temporal formulas).

pub mod quint;
pub mod tla;

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use spock_ir::{Domain, Expr, ExprKind, FnId, Program, Temporal};
use spock_syntax::{Files, SourceRoot, parse};
use spock_types::{Constants, Entry, load_entry, lower};

/// Model clauses supply the current state (and sometimes its successor) implicitly.
/// An ordinary call supplies its own arguments, even when it calls a model predicate.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Predicate {
    State,
    Step,
}

fn predicates(program: &Program) -> BTreeMap<FnId, Predicate> {
    let m = &program.model;
    let mut roles = BTreeMap::new();
    for &id in m
        .invariants
        .iter()
        .chain(&m.constraints)
        .chain(&m.view)
        .chain(&m.terminal)
        .chain(m.fairness.iter().filter_map(|f| f.changes.as_ref()))
    {
        roles.insert(id, Predicate::State);
    }
    for &id in m.step_properties.iter().chain(&m.step_constraints) {
        roles.insert(id, Predicate::Step);
    }
    for p in &m.properties {
        for t in p.formula.subformulas() {
            match t {
                Temporal::State(id, _) => {
                    roles.insert(*id, Predicate::State);
                }
                Temporal::Step(id, _) => {
                    roles.insert(*id, Predicate::Step);
                }
                _ => {}
            }
        }
    }
    roles
}

/// Only predicates that also appear in expressions need both a named model
/// entry point and a function accepting explicit records.
fn called_predicates(program: &Program, roles: &BTreeMap<FnId, Predicate>) -> BTreeSet<FnId> {
    let mut called = BTreeSet::new();
    let mut call = |e: &Expr| {
        if let ExprKind::Call(fid, _) = e.kind
            && roles.contains_key(&fid)
        {
            called.insert(fid);
        }
    };
    for f in &program.fns {
        f.body.visit(&mut call);
    }
    for a in &program.actions {
        a.body.visit(&mut call, &mut |_| {});
    }
    for p in &program.model.properties {
        for t in p.formula.subformulas() {
            match t {
                Temporal::State(_, args) | Temporal::Step(_, args) => {
                    for arg in args {
                        arg.visit(&mut call);
                    }
                }
                Temporal::All(_, Domain::Set(e), _)
                | Temporal::Any(_, Domain::Set(e), _)
                | Temporal::ExistsVar { domain: Domain::Set(e), .. }
                | Temporal::ForallVar { domain: Domain::Set(e), .. } => e.visit(&mut call),
                _ => {}
            }
        }
    }
    for f in &program.model.fairness {
        for arg in &f.args {
            arg.visit(&mut call);
        }
        for (_, d) in &f.binders {
            if let Domain::Set(e) = d {
                e.visit(&mut call);
            }
        }
    }
    called
}

struct DiskFiles;

impl Files for DiskFiles {
    fn read(&self, path: &str) -> Result<String, String> {
        std::fs::read_to_string(path).map_err(|e| e.to_string())
    }
}

/// Target language when exporting a `.spock` specification.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExportTarget {
    /// TLA+ module (`.tla`) plus TLC configuration (`.cfg`).
    Tla,
    /// Quint specification (`.qnt`).
    Quint,
}

/// Options controlling `.spock` → TLA+ / Quint export.
#[derive(Clone, Debug, Default)]
pub struct ExportOptions {
    /// Which `model <name>` to export when the `.spock` file declares multiple models.
    pub model: Option<String>,
    /// Override the emitted TLA+ / Quint module name (defaults to `<stem>` or model name).
    pub module_name: Option<String>,
}

/// Result of exporting a `.spock` model to TLA+ or Quint.
#[derive(Clone, Debug)]
pub struct ExportResult {
    pub target: ExportTarget,
    /// Primary output source (`.tla` or `.qnt`).
    pub code: String,
    /// Accompanying TLC `.cfg` file (always `Some` for `ExportTarget::Tla`, `None` for `Quint`).
    pub cfg: Option<String>,
    pub module_name: String,
    pub model_name: String,
    /// Warnings about Spock-only features that have approximate or no equivalent in the target.
    pub warnings: Vec<String>,
}

/// Export an in-memory `.spock` source string to TLA+ or Quint.
pub fn export_spock_str(
    spock_src: &str,
    target: ExportTarget,
    opts: &ExportOptions,
) -> Result<ExportResult, String> {
    let file = parse(spock_src).map_err(|d| format!("spock parse error: {}", d.message))?;
    let program = lower(&file, "<input>.spock", opts.model.as_deref())
        .map_err(|diags| diags.into_iter().map(|d| d.message).collect::<Vec<_>>().join("\n"))?;
    let module_name = opts.module_name.clone().unwrap_or_else(|| pascal_ident(&program.model.name));
    if program.has_contracts() {
        return Err(
            "cannot export a model with requires or ensures without losing contract checks".into(),
        );
    }
    Ok(export_program(&program, target, &module_name))
}

/// Export a `.spock` file on disk (resolving `use` imports via `SourceRoot`) to TLA+ or Quint.
pub fn export_spock_file(
    spock_path: &Path,
    target: ExportTarget,
    opts: &ExportOptions,
) -> Result<ExportResult, String> {
    let source = std::fs::read_to_string(spock_path)
        .map_err(|e| format!("{}: {e}", spock_path.display()))?;
    let spec_str = spock_path.to_string_lossy();
    let root = SourceRoot::infer_on_disk(spock_path).map_err(|e| format!("{spec_str}: {e}"))?;
    let entry = Entry { path: &spec_str, source: &source, root: &root, files: &DiskFiles };
    let loaded = load_entry(entry, opts.model.as_deref(), Constants::Bound)
        .or_else(|_| load_entry(entry, opts.model.as_deref(), Constants::Abstract))
        .map_err(|diags| diags.into_iter().map(|d| d.message).collect::<Vec<_>>().join("\n"))?;
    let program = loaded.program;
    let default_mod = spock_path
        .file_stem()
        .and_then(|s| s.to_str())
        .map(pascal_ident)
        .filter(|s| !s.is_empty())
        .unwrap_or_else(|| pascal_ident(&program.model.name));
    let module_name = opts.module_name.clone().unwrap_or(default_mod);
    if program.has_contracts() {
        return Err(
            "cannot export a model with requires or ensures without losing contract checks".into(),
        );
    }
    Ok(export_program(&program, target, &module_name))
}

/// Export an already-lowered [`spock_ir::Program`] to TLA+ or Quint.
pub fn export_program(program: &Program, target: ExportTarget, module_name: &str) -> ExportResult {
    match target {
        ExportTarget::Tla => tla::emit_tla(program, module_name),
        ExportTarget::Quint => quint::emit_quint(program, module_name),
    }
}

/// Convert a snake_case / kebab-case identifier into a valid PascalCase module identifier.
pub(crate) fn pascal_ident(raw: &str) -> String {
    let mut out = String::new();
    let mut cap = true;
    for ch in raw.chars() {
        if ch.is_ascii_alphanumeric() {
            if cap {
                out.push(ch.to_ascii_uppercase());
                cap = false;
            } else {
                out.push(ch);
            }
        } else {
            cap = true;
        }
    }
    if out.is_empty() || out.chars().next().is_some_and(|c| c.is_ascii_digit()) {
        format!("M{out}")
    } else {
        out
    }
}

/// Sanitize a Spock identifier (e.g. `State::inc`, `#history`, `$lo`) into a valid ASCII ident.
pub(crate) fn clean_ident(raw: &str) -> String {
    let trimmed = raw.strip_prefix('#').unwrap_or(raw);
    let mut out = String::with_capacity(trimmed.len());
    for ch in trimmed.chars() {
        if ch.is_ascii_alphanumeric() || ch == '_' {
            out.push(ch);
        } else {
            out.push('_');
        }
    }
    while out.contains("__") {
        out = out.replace("__", "_");
    }
    let out = out.trim_matches('_').to_owned();
    if out.is_empty() || out.chars().next().is_some_and(|c| c.is_ascii_digit()) {
        format!("v_{out}")
    } else {
        out
    }
}
