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
pub mod parse;
pub mod quint;

use std::path::Path;

pub use cfg::TlcConfig;
pub use emit::{EmitOptions as MigrateOptions, EmitOutput as MigrateResult};
pub use export::{
    ExportOptions, ExportResult, ExportTarget, export_program, export_spock_file, export_spock_str,
};
pub use infer::{Diagnostic, TypeEnv};
pub use quint::{migrate_quint_file, migrate_quint_str};

/// Migrate a single in-memory TLA+ source string and optional `.cfg` string into idiomatic Spock.
pub fn migrate_str(
    tla_src: &str,
    cfg_src: Option<&str>,
    opts: &MigrateOptions,
) -> Result<MigrateResult, String> {
    let mut module = parse::parse_tla(tla_src)?;
    parse::inline_higher_order_ops(&mut module);
    let mut cfg = match cfg_src {
        Some(s) => cfg::parse_cfg(s)?,
        None => TlcConfig::default(),
    };
    lower_cfg_bool_overrides(&mut module, &mut cfg);
    cfg_checks::apply_overrides(&mut module, &cfg)?;
    validate_cfg(&module, &cfg)?;
    parse::inline_primed_arg_calls(&mut module, &cfg);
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
    if tla_path.extension().and_then(|e| e.to_str()) == Some("qnt") {
        return quint::migrate_quint_file(tla_path, opts);
    }
    let modules = parse::load_module_graph(tla_path)?;
    let mut merged = parse::merge_extended_modules(modules);
    let dir = tla_path.parent().unwrap_or_else(|| Path::new("."));
    parse::expand_aliased_instances(&mut merged, dir)?;

    let inferred_cfg = tla_path.with_extension("cfg");
    let mut cfg = if let Some(cp) = cfg_path {
        let s = std::fs::read_to_string(cp).map_err(|e| format!("{}: {e}", cp.display()))?;
        cfg::parse_cfg(&s)?
    } else if inferred_cfg.exists() {
        let s = std::fs::read_to_string(&inferred_cfg)
            .map_err(|e| format!("{}: {e}", inferred_cfg.display()))?;
        cfg::parse_cfg(&s)?
    } else {
        TlcConfig::default()
    };

    lower_cfg_bool_overrides(&mut merged, &mut cfg);
    cfg_checks::apply_overrides(&mut merged, &cfg)?;
    validate_cfg(&merged, &cfg)?;
    parse::inline_primed_arg_calls(&mut merged, &cfg);
    action::prepare_spec(&mut merged, &cfg)?;

    let mut effective_opts = opts.clone();
    if effective_opts.source_name.is_none() {
        effective_opts.source_name =
            tla_path.file_name().and_then(|n| n.to_str()).map(String::from);
    }

    Ok(emit::emit_configured(&merged, &cfg, &effective_opts))
}

/// Lower `.cfg` boolean literal overrides such as `SetStableTimestamp <- FALSE`
/// (which TLC accepts even for parameterized operators to disable actions).
fn lower_cfg_bool_overrides(module: &mut ast::TlaModule, cfg: &mut TlcConfig) {
    let mut kept = Vec::with_capacity(cfg.constants.len());
    for mut entry in std::mem::take(&mut cfg.constants) {
        if let cfg::AssignKind::Override(ref target) = entry.kind
            && (target == "TRUE" || target == "FALSE")
            && !module.defs.iter().any(|d| d.name == *target)
            && !module.constants.iter().any(|c| c.name == *target)
        {
            let b = target == "TRUE";
            if let Some(def) = module.defs.iter_mut().find(|d| d.name == entry.name) {
                def.body = ast::Expr::new(ast::ExprKind::Bool(b), def.body.span);
                def.is_recursive = false;
                continue;
            }
            if module.constants.iter().any(|c| c.name == entry.name) {
                entry.kind = cfg::AssignKind::Value(cfg::CfgVal::Bool(b));
            }
        }
        kept.push(entry);
    }
    cfg.constants = kept;
}

/// Verify explicit roots before inference can substitute default actions or omit
/// unresolved obligations. A configured operator is always invoked with no arguments.
fn validate_cfg(module: &ast::TlaModule, cfg: &TlcConfig) -> Result<(), String> {
    if let Some(post) = &cfg.postcondition {
        return Err(format!("unsupported TLC POSTCONDITION `{post}`"));
    }
    let require = |kind: &str, name: &str| match module.defs.iter().find(|op| op.name == name) {
        Some(op) if op.params.is_empty() => Ok(()),
        Some(_) => Err(format!("{kind} `{name}` in .cfg requires an operator with no arguments")),
        None => Err(format!("unknown {kind} operator `{name}` in .cfg")),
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
    cfg_checks::validate_roots(module, cfg)
}
