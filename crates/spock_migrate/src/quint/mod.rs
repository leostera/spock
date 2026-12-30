//! Migrate Quint (`.qnt`) specifications into idiomatic, statically typed Spock (`.spock`) files.

pub mod ast;
pub mod emit;
pub mod infer;
pub mod lexer;
pub mod parse;
pub mod resolve;

use std::path::Path;

use crate::{
    emit::{EmitOptions, EmitOutput},
    observe::MigrateObserver,
};

/// Migrate an in-memory Quint (`.qnt`) specification string into idiomatic Spock.
pub fn migrate_quint_str(quint_src: &str, opts: &EmitOptions) -> Result<EmitOutput, String> {
    let resolved = resolve::resolve_str(quint_src, opts.model_name.as_deref())?;
    let env = infer::infer_module(&resolved);
    Ok(emit::emit_spock(&resolved, &env, opts))
}

/// Migrate a Quint (`.qnt`) file on disk (resolving local `from "..."` imports) into idiomatic Spock.
pub fn migrate_quint_file(quint_path: &Path, opts: &EmitOptions) -> Result<EmitOutput, String> {
    migrate_quint_file_inner(quint_path, opts, None)
}

/// Same as [`migrate_quint_file`], reporting every file read and missing-import probe to
/// `observer`.
pub fn migrate_quint_file_with_observer(
    quint_path: &Path,
    opts: &EmitOptions,
    observer: &mut dyn MigrateObserver,
) -> Result<EmitOutput, String> {
    migrate_quint_file_inner(quint_path, opts, Some(observer))
}

pub(crate) fn migrate_quint_file_inner(
    quint_path: &Path,
    opts: &EmitOptions,
    mut observer: Option<&mut dyn MigrateObserver>,
) -> Result<EmitOutput, String> {
    let resolved =
        resolve::resolve_file_with_observer(quint_path, opts.model_name.as_deref(), &mut observer)?;
    let mut effective_opts = opts.clone();
    if effective_opts.source_name.is_none() {
        effective_opts.source_name =
            quint_path.file_name().and_then(|n| n.to_str()).map(String::from);
    }
    let env = infer::infer_module(&resolved);
    Ok(emit::emit_spock(&resolved, &env, &effective_opts))
}
