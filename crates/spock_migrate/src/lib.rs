//! Migrate TLA+ (`.tla` and `.cfg`) specifications into idiomatic, statically typed Spock
//! (`.spock`) files with static type inference and semantics-preserving optimizations.

pub mod action;
pub mod ast;
pub mod cfg;
mod cfg_checks;
mod configured_records;
pub mod emit;
pub mod export;
pub mod infer;
mod membership;
pub mod observe;
pub mod parse;
pub mod quint;
pub mod sampled_init;
pub mod tracekit;

use std::path::Path;

pub use cfg::TlcConfig;
pub use emit::{EmitOptions as MigrateOptions, EmitOutput as MigrateResult};
pub use export::{
    ExportOptions, ExportResult, ExportTarget, export_program, export_spock_file, export_spock_str,
};
pub use infer::{Diagnostic, TypeEnv};
pub use observe::MigrateObserver;
pub use quint::{migrate_quint_file, migrate_quint_file_with_observer, migrate_quint_str};

/// Migrate a single in-memory TLA+ source string and optional `.cfg` string into idiomatic Spock.
pub fn migrate_str(
    tla_src: &str,
    cfg_src: Option<&str>,
    opts: &MigrateOptions,
) -> Result<MigrateResult, String> {
    let mut cfg = match cfg_src {
        Some(s) => cfg::parse_cfg(s)?,
        None => TlcConfig::default(),
    };
    let mut module = parse::resolve_source(tla_src, &mut cfg)?;
    cfg_checks::apply_overrides(&mut module, &mut cfg)?;
    validate_cfg(&module, &cfg)?;
    parse::inline_primed_arg_calls(&mut module, &cfg);
    membership::expand_record_membership(&mut module, &cfg);
    action::prepare_spec(&mut module, &cfg)?;
    Ok(emit::emit_configured(&module, &cfg, opts))
}

/// Migrate a `.tla` file on disk (resolving local `EXTENDS` modules in the same directory)
/// with an optional `.cfg` file (auto-discovered as `<stem>.cfg` if `cfg_path` is `None`).
pub fn migrate_file(
    tla_path: &Path,
    cfg_path: Option<&Path>,
    opts: &MigrateOptions,
) -> Result<MigrateResult, String> {
    migrate_file_inner(tla_path, cfg_path, opts, None)
}

/// Same as [`migrate_file`], reporting every file read and missing-path probe to `observer` so
/// callers can track exact migration dependencies.
pub fn migrate_file_with_observer(
    tla_path: &Path,
    cfg_path: Option<&Path>,
    opts: &MigrateOptions,
    observer: &mut dyn MigrateObserver,
) -> Result<MigrateResult, String> {
    migrate_file_inner(tla_path, cfg_path, opts, Some(observer))
}

fn migrate_file_inner(
    tla_path: &Path,
    cfg_path: Option<&Path>,
    opts: &MigrateOptions,
    mut observer: Option<&mut dyn MigrateObserver>,
) -> Result<MigrateResult, String> {
    if tla_path.extension().and_then(|e| e.to_str()).is_some_and(|e| e.eq_ignore_ascii_case("qnt"))
    {
        return quint::migrate_quint_file_inner(tla_path, opts, observer);
    }
    let mut cfg = if let Some(cp) = cfg_path {
        let s = std::fs::read_to_string(cp).map_err(|e| format!("{}: {e}", cp.display()))?;
        if let Some(obs) = observer.as_deref_mut() {
            obs.on_file_read(cp, &s);
        }
        cfg::parse_cfg(&s)?
    } else {
        let inferred_cfg = tla_path.with_extension("cfg");
        match std::fs::read_to_string(&inferred_cfg) {
            Ok(s) => {
                if let Some(obs) = observer.as_deref_mut() {
                    obs.on_file_read(&inferred_cfg, &s);
                }
                cfg::parse_cfg(&s)?
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                if let Some(obs) = observer.as_deref_mut() {
                    obs.on_missing_probe(&inferred_cfg);
                }
                TlcConfig::default()
            }
            Err(e) => return Err(format!("{}: {e}", inferred_cfg.display())),
        }
    };

    let mut merged = parse::load_resolved_module_with_observer(tla_path, &mut cfg, &mut observer)?;
    cfg_checks::apply_overrides(&mut merged, &mut cfg)?;
    validate_cfg(&merged, &cfg)?;
    parse::inline_primed_arg_calls(&mut merged, &cfg);
    membership::expand_record_membership(&mut merged, &cfg);
    action::prepare_spec(&mut merged, &cfg)?;

    let mut effective_opts = opts.clone();
    if effective_opts.source_name.is_none() {
        effective_opts.source_name =
            tla_path.file_name().and_then(|n| n.to_str()).map(String::from);
    }

    Ok(emit::emit_configured(&merged, &cfg, &effective_opts))
}

/// Verify explicit roots before inference can substitute default actions or omit
/// unresolved obligations. A configured operator is always invoked with no arguments.
fn validate_cfg(module: &ast::TlaModule, cfg: &TlcConfig) -> Result<(), String> {
    // A TLC POSTCONDITION (and `_PERIODIC` operator) runs after or alongside
    // model checking and never changes the transition system, so accepting it
    // keeps the migrated model exact. Spock has no post-check phase to attach
    // the operator to; the configuration is still validated by parse_cfg.
    // Flattening preserved separate builtin and local meanings. A global
    // configuration replacement here would incorrectly change both.
    for def in &module.defs {
        if let Some(name) = def.name.strip_prefix("Scoped-")
            && cfg.constants.iter().any(|c| {
                c.name == name
                    || matches!(&c.kind,cfg::AssignKind::Override(target) if target == name)
            })
        {
            return Err(format!("ambiguous configuration for scoped operator {name}"));
        }
    }
    let mut configured = false;
    let mut require = |kind: &str, name: &str| {
        configured = true;
        match module.defs.iter().find(|op| op.name == name) {
            Some(op) if op.params.is_empty() => Ok(()),
            Some(_) => {
                Err(format!("{kind} `{name}` in .cfg requires an operator with no arguments"))
            }
            None => Err(format!("unknown {kind} operator `{name}` in .cfg")),
        }
    };
    for (kind, op) in [
        ("SPECIFICATION", &cfg.specification),
        ("INIT", &cfg.init),
        ("NEXT", &cfg.next),
        ("VIEW", &cfg.view),
        ("SYMMETRY", &cfg.symmetry),
    ] {
        if let Some(name) = op {
            require(kind, name)?;
        }
    }
    for (kind, names) in [
        ("INVARIANT", &cfg.invariants),
        ("PROPERTY", &cfg.properties),
        ("CONSTRAINT", &cfg.constraints),
        ("ACTION_CONSTRAINT", &cfg.action_constraints),
    ] {
        for name in names {
            require(kind, name)?;
        }
    }
    // The unreachable dummy state only models assumptions. Never let it
    // discard a configured check or an implicit temporal specification.
    if module.variables.is_empty()
        && (configured
            || module.defs.iter().any(|def| {
                def.params.is_empty() && matches!(def.name.as_str(), "Spec" | "Init" | "Next")
            }))
    {
        return Err("cannot migrate state checks on a variable-free module".into());
    }
    cfg_checks::validate_roots(module, cfg)
}
