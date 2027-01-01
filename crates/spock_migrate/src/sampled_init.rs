//! Explicit sampled-initialization migration and replay for TLC's `RandomSubset`.
//!
//! Ordinary migration keeps refusing every `RandomSubset`: a sampled run is not an exact
//! check. This opt-in API accepts one directly assigned top-level `Init` draw with a finite
//! configured domain, records the site/cardinality/cohort in a versioned manifest, and emits a
//! model whose draw constant is fixed for the whole behavior. Nested draws, helper evaluations,
//! shadowed names, unbounded domains and multiple sites are refused rather than guessed or
//! enumerated.
//!
//! `replay` validates a recorded manifest against the source and replays the recorded
//! schedule through the engine's compiled trace session. Every result is labeled sampled.

use std::collections::BTreeSet;

use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

use crate::ast::{ConstDecl, ExceptStep, Expr, ExprKind, InfixOp, OpDef, PrefixOp, Span, TlaModule};
use crate::cfg::{AssignKind, CfgVal, ConstAssignment, TlcConfig};

pub const RECORD_VERSION: u32 = 1;

/// Largest finite domain an explicit sample will enumerate.
const MAX_RANGE: i64 = 100_000;
/// Largest definition chain an evaluator will follow.
const MAX_EVAL_DEPTH: usize = 16;
/// Largest enabled-step list a replay will inspect without refusing.
const MAX_ENABLED: usize = 100_000;

/// A configured scalar value. Model values stay names, never engine indices.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(tag = "kind", content = "value", rename_all = "snake_case", deny_unknown_fields)]
pub enum Scalar {
    Int(i64),
    Bool(bool),
    Str(String),
    Atom(String),
}

impl Scalar {
    fn from_cfg(value: &CfgVal) -> Result<Self, String> {
        match value {
            CfgVal::Int(n) => Ok(Self::Int(*n)),
            CfgVal::Bool(b) => Ok(Self::Bool(*b)),
            CfgVal::Str(s) => Ok(Self::Str(s.clone())),
            CfgVal::ModelValue(name) => Ok(Self::Atom(name.clone())),
            CfgVal::Set(_) => Err("expected a scalar value, found a set".into()),
        }
    }

    fn to_cfg(&self) -> CfgVal {
        match self {
            Self::Int(n) => CfgVal::Int(*n),
            Self::Bool(b) => CfgVal::Bool(*b),
            Self::Str(s) => CfgVal::Str(s.clone()),
            Self::Atom(name) => CfgVal::ModelValue(name.clone()),
        }
    }

    pub fn show(&self) -> String {
        match self {
            Self::Int(n) => n.to_string(),
            Self::Bool(b) => b.to_string(),
            Self::Str(s) => format!("{s:?}"),
            Self::Atom(name) => name.clone(),
        }
    }

    /// Whether `value` is this scalar under `program`'s names.
    fn matches_value(&self, program: &spock_ir::Program, value: &spock_ir::Value) -> bool {
        match (self, value) {
            (Self::Int(n), spock_ir::Value::Int(m)) => n == m,
            (Self::Bool(b), spock_ir::Value::Bool(m)) => b == m,
            (Self::Str(s), spock_ir::Value::String(m)) => s == m,
            (Self::Atom(name), spock_ir::Value::Atom(ty, index)) => {
                match &program.def(*ty).kind {
                    spock_ir::TypeDefKind::Atoms(atoms) => {
                        atoms.get(*index as usize).is_some_and(|atom| atom == name)
                    }
                    _ => false,
                }
            }
            _ => false,
        }
    }
}

/// Stable source identity of the one sampled initialization site.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Site {
    pub init: String,
    pub variable: String,
    pub line: usize,
    pub column: usize,
}

/// The recorded initial draw and the recorded behavior's schedule.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ReplayRecord {
    pub version: u32,
    pub source_sha256: String,
    pub config_sha256: String,
    pub init: String,
    pub next: String,
    pub site: Site,
    pub cardinality: usize,
    pub domain: Vec<Scalar>,
    pub draw: Vec<Scalar>,
    /// The recorded behavior's steps, in order: a prefix of the behavior, possibly empty (the
    /// initial state alone). Each step carries the state it reached.
    pub schedule: Vec<ScheduleStep>,
    /// Whether the recorded behavior's last state — the initial state when `schedule` is
    /// empty — has no enabled `Next` step. Replay requires this to equal what it observes.
    pub terminal_deadlock: bool,
    /// Observable Print output of the recorded run. `None` means the recording carries no
    /// Print reference. The engine does not capture Print output, so a recording that
    /// supplies lines cannot be validated here and replay refuses it.
    pub observations: Option<Observations>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ScheduleStep {
    pub action: String,
    pub args: Vec<Scalar>,
    /// The full state after this step, as spock's trace JSON writes it (sets and maps in
    /// canonical order). An action like `Connect` can choose among several clients with no
    /// arguments, so the recorded successor is what pins the observed behavior.
    pub state: serde_json::Value,
}

#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Observations {
    pub init: Vec<String>,
    pub terminal: Vec<String>,
}

#[derive(Clone, Debug)]
pub struct Template {
    pub module: TlaModule,
    pub cfg: TlcConfig,
    pub init: String,
    pub next: String,
    pub variable: String,
    pub site: Site,
    pub requested: usize,
    pub cardinality: usize,
    pub domain: Vec<Scalar>,
}

#[derive(Clone, Debug)]
pub struct Migrated {
    pub result: crate::MigrateResult,
    pub record: ReplayRecord,
}

/// A replayed sampled behavior: the recorded draw's initial state, every recorded step, and
/// the terminal enabledness. Always sampled, never an exact check.
#[derive(Clone, Debug, Serialize)]
pub struct ReplayOutcome {
    pub mode: &'static str,
    pub record_digest: String,
    pub initial_states: usize,
    pub draw: Vec<Scalar>,
    pub steps_taken: usize,
    pub enabled_at_end: usize,
    pub terminal_deadlock: bool,
    pub initial_state: serde_json::Value,
    pub terminal_state: serde_json::Value,
}

pub fn digest(bytes: &[u8]) -> String {
    format!("{:x}", Sha256::digest(bytes))
}

/// Resolve and prepare a source only for explicit sampling. Does not mutate exact migration.
pub fn template_str(source: &str, cfg_source: &str) -> Result<Template, String> {
    let mut cfg = crate::cfg::parse_cfg(cfg_source)?;
    let mut module = crate::parse::resolve_source(source, &mut cfg)?;
    crate::cfg_checks::apply_overrides(&mut module, &mut cfg)?;
    crate::validate_cfg(&module, &cfg)?;
    crate::parse::inline_primed_arg_calls(&mut module, &cfg);
    crate::membership::expand_record_membership(&mut module, &cfg);
    crate::action::prepare_spec(&mut module, &cfg)?;
    let (init, next) = selected_roots(&module, &cfg)?;
    refuse_shadowed(&module)?;
    let binding = find_binding(&module, &init)?;
    let requested = evaluate_cardinality(&module, &cfg, &binding.count, 0)?;
    if requested < 0 {
        return Err(format!("RandomSubset count {requested} is negative"));
    }
    let domain = evaluate_domain(&module, &cfg, &binding.domain, 0)?;
    if domain.is_empty() && requested != 0 {
        return Err("RandomSubset domain is empty".into());
    }
    let mut seen = BTreeSet::new();
    for value in &domain {
        if !seen.insert(value.clone()) {
            return Err("RandomSubset domain contains duplicate values".into());
        }
    }
    let cardinality = (requested as usize).min(domain.len());
    Ok(Template {
        module,
        cfg,
        init,
        next,
        variable: binding.variable,
        site: binding.site,
        requested: requested as usize,
        cardinality,
        domain,
    })
}

/// Build the opt-in migration and its canonical record for one observed draw.
pub fn migrate_sampled(
    source: &str,
    cfg_source: &str,
    draw: &[Scalar],
    schedule: Vec<ScheduleStep>,
    terminal_deadlock: bool,
    observations: Option<Observations>,
    opts: &crate::MigrateOptions,
) -> Result<Migrated, String> {
    let mut template = template_str(source, cfg_source)?;
    validate_draw(&template, draw)?;
    let const_name = draw_constant(&template.site);
    if template.module.constants.iter().any(|c| c.name == const_name)
        || template.cfg.constants.iter().any(|c| c.name == const_name)
    {
        return Err(format!("constant name {const_name} is already defined"));
    }
    let site = template.site.clone();
    let variable = template.variable.clone();
    replace_init_site(&mut template.module, &site, &variable)?;
    template.module.constants.push(ConstDecl {
        name: const_name.clone(),
        arity: 0,
        span: Span { line: site.line, col: site.column, start: 0, end: 0 },
    });
    template.cfg.constants.push(ConstAssignment {
        name: const_name,
        module: None,
        kind: AssignKind::Value(CfgVal::Set(draw.iter().map(Scalar::to_cfg).collect())),
    });
    let mut result = crate::emit::emit_configured(&template.module, &template.cfg, opts);
    if let Some(problem) = result
        .typecheck_errors
        .iter()
        .find(|e| e.contains("RandomSubset") || e.contains("Print"))
    {
        return Err(problem.clone());
    }
    if !result.typecheck_errors.is_empty() {
        return Err(format!(
            "sampled migration did not typecheck: {}",
            result.typecheck_errors.join("; ")
        ));
    }
    result.code = format!(
        "// Sampled replay: fixed draw at {} (line {}, col {}); not an exact check.\n{}",
        site.variable, site.line, site.column, result.code
    );
    let record = ReplayRecord {
        version: RECORD_VERSION,
        source_sha256: digest(source.as_bytes()),
        config_sha256: digest(cfg_source.as_bytes()),
        init: template.init.clone(),
        next: template.next.clone(),
        site: template.site.clone(),
        cardinality: template.cardinality,
        domain: template.domain.clone(),
        draw: draw.to_vec(),
        schedule,
        terminal_deadlock,
        observations,
    };
    Ok(Migrated { result, record })
}

/// Explicitly replay one recorded draw and schedule against the migrated model.
///
/// Refuses any record that asks for observable Print validation (the engine captures no Print
/// output), any record whose version/digest/site/cardinality/domain/draw does not match, and
/// any schedule step that is not enabled at its point. Never consults or writes a check cache.
pub fn replay(
    source: &str,
    cfg_source: &str,
    record: &ReplayRecord,
    opts: &crate::MigrateOptions,
) -> Result<ReplayOutcome, String> {
    let template = template_str(source, cfg_source)?;
    validate_record(&template, record, source, cfg_source)?;
    if let Some(obs) = &record.observations
        && (!obs.init.is_empty() || !obs.terminal.is_empty())
    {
        return Err(
            "recorded Print observations cannot be validated: the engine does not capture Print output"
                .into(),
        );
    }
    let migrated = migrate_sampled(
        source,
        cfg_source,
        &record.draw,
        record.schedule.clone(),
        record.terminal_deadlock,
        record.observations.clone(),
        opts,
    )?;
    let program = spock_types::load("sampled.spock", &migrated.result.code, None)
        .map_err(|d| format!("sampled model did not load: {d:?}"))?;
    let options = spock_engine::trace::Options::default();
    let mut session = spock_engine::trace::Session::open(&program, &options)
        .map_err(|o| format!("sampled model did not open: {o:?}"))?;
    let initials = session
        .initial_states(2)
        .map_err(|o| format!("sampled Init failed: {o:?}"))?;
    if initials.len() != 1 {
        return Err(format!(
            "sampled Init produced {} initial states, expected one fixed draw",
            initials.len()
        ));
    }
    let initial = initials[0].clone();
    let mut frontier = vec![initial.clone()];
    let mut steps_taken = 0usize;
    // The full action name of each recorded step, as the model names it, for the invariant pass.
    let mut matched_actions: Vec<String> = Vec::with_capacity(record.schedule.len());
    for step in &record.schedule {
        let mut probe = spock_engine::trace::Session::open_from_frontier(
            &program,
            &options,
            &frontier,
            steps_taken,
        )
        .map_err(|o| format!("sampled replay could not reopen frontier: {o:?}"))?;
        let enabled = probe
            .enabled_steps(MAX_ENABLED)
            .map_err(|o| format!("sampled replay could not read enabled steps: {o:?}"))?;
        if enabled.len() >= MAX_ENABLED {
            return Err(format!(
                "replay reached the {MAX_ENABLED}-step enabledness limit at step {steps_taken}"
            ));
        }
        let wanted = step_action_name(&step.action);
        let recorded = canonical_state(&program, &step.state);
        let next = enabled.into_iter().find(|e| {
            let last = e.action_name.rsplit("::").next().unwrap_or(&e.action_name);
            (e.action_name == step.action || last == wanted || last == step.action)
                && e.args.len() == step.args.len()
                && e.args
                    .iter()
                    .zip(&step.args)
                    .all(|(value, scalar)| scalar.matches_value(&program, value))
                && canonical_state(&program, &state_json(&program, &e.next_state)) == recorded
        });
        let Some(found) = next else {
            return Err(format!(
                "recorded schedule step {} ({:?}) does not match any enabled successor at step {}",
                step.action, step.args, steps_taken
            ));
        };
        matched_actions.push(found.action_name.clone());
        frontier = vec![found.next_state];
        steps_taken += 1;
    }
    let mut probe = spock_engine::trace::Session::open_from_frontier(
        &program,
        &options,
        &frontier,
        steps_taken,
    )
    .map_err(|o| format!("sampled replay could not reopen final frontier: {o:?}"))?;
    let enabled = probe
        .enabled_steps(MAX_ENABLED)
        .map_err(|o| format!("sampled replay could not read final enabled steps: {o:?}"))?;
    if enabled.len() >= MAX_ENABLED {
        return Err(format!(
            "replay reached the {MAX_ENABLED}-step enabledness limit at the final state"
        ));
    }
    let enabled_at_end = enabled.len();
    let terminal_deadlock = enabled_at_end == 0;
    if terminal_deadlock != record.terminal_deadlock {
        return Err(format!(
            "recorded terminal deadlock={} but replay found {} enabled step(s)",
            record.terminal_deadlock, enabled_at_end
        ));
    }
    check_recorded_invariants(&program, &initial, &record.schedule, &matched_actions)?;
    Ok(ReplayOutcome {
        mode: "sampled",
        record_digest: digest(&serde_json::to_vec(record).map_err(|e| e.to_string())?),
        initial_states: initials.len(),
        draw: record.draw.clone(),
        steps_taken,
        enabled_at_end,
        terminal_deadlock,
        initial_state: canonical_state(&program, &state_json(&program, &initial)),
        terminal_state: canonical_state(&program, &state_json(&program, &frontier[0])),
    })
}

/// Evaluates the model's configured invariants (and state constraints) on the recorded initial
/// state and every recorded successor, through the engine's own trace validation.
///
/// The enabledness walk above prunes on types and CONSTRAINTS only, so it would never notice
/// an invariant the recorded behavior violates. The trace says exactly what was recorded, so
/// validation reports the first violated invariant by name.
fn check_recorded_invariants(
    program: &spock_ir::Program,
    initial: &spock_engine::State,
    schedule: &[ScheduleStep],
    matched_actions: &[String],
) -> Result<(), String> {
    let mut lines = Vec::with_capacity(schedule.len() + 1);
    lines.push(serde_json::json!({ "state": state_json(program, initial) }).to_string());
    for (step, action) in schedule.iter().zip(matched_actions) {
        let args: Vec<serde_json::Value> =
            step.args.iter().map(scalar_json).collect();
        lines.push(
            serde_json::json!({
                "action": action,
                "args": args,
                "state": step.state,
            })
            .to_string(),
        );
    }
    let text = lines.join("\n");
    let trace = spock_types::trace(program, "sampled-replay", &text)
        .map_err(|diagnostics| {
            let detail = diagnostics
                .iter()
                .map(|d| d.message.clone())
                .collect::<Vec<_>>()
                .join("; ");
            format!("recorded behavior did not read back as a trace: {detail}")
        })?;
    let options = spock_engine::trace::Options::default();
    let mut session = spock_engine::trace::Session::open(program, &options)
        .map_err(|o| format!("sampled model did not open for the invariant check: {o:?}"))?;
    match session.validate(&trace).outcome {
        spock_engine::trace::Outcome::Matches { .. } => Ok(()),
        spock_engine::trace::Outcome::InvariantViolated { name, .. } => {
            Err(format!("recorded behavior violates invariant {name}"))
        }
        spock_engine::trace::Outcome::PropertyViolated { name, .. } => {
            Err(format!("recorded behavior violates property {name}"))
        }
        spock_engine::trace::Outcome::Diverges { at, misses, .. } => {
            Err(format!(
                "recorded behavior does not match the model at step {at}: {}",
                misses
                    .first()
                    .map(|m| format!("{:?}", m.why))
                    .unwrap_or_else(|| "no matching step".into())
            ))
        }
        spock_engine::trace::Outcome::Error { message, .. } => {
            Err(format!("evaluating the recorded behavior failed: {message}"))
        }
    }
}

fn scalar_json(value: &Scalar) -> serde_json::Value {
    match value {
        Scalar::Int(n) => serde_json::Value::from(*n),
        Scalar::Bool(b) => serde_json::Value::Bool(*b),
        Scalar::Str(s) => serde_json::Value::String(s.clone()),
        Scalar::Atom(a) => serde_json::Value::String(a.clone()),
    }
}

fn step_action_name(name: &str) -> String {
    crate::infer::to_snake(name)
}

pub fn validate_draw(template: &Template, draw: &[Scalar]) -> Result<(), String> {
    if draw.len() != template.cardinality {
        return Err(format!(
            "draw has {} members, expected cardinality {} for count {} over {} values",
            draw.len(),
            template.cardinality,
            template.requested,
            template.domain.len()
        ));
    }
    let mut drawn = BTreeSet::new();
    for value in draw {
        if !template.domain.contains(value) {
            return Err(format!("draw member {} is outside the recorded domain", value.show()));
        }
        if !drawn.insert(value) {
            return Err(format!("draw contains duplicate member {}", value.show()));
        }
    }
    Ok(())
}

/// Validate an external manifest against the current source/config before migration.
pub fn validate_record(
    template: &Template,
    record: &ReplayRecord,
    source: &str,
    cfg: &str,
) -> Result<(), String> {
    if record.version != RECORD_VERSION {
        return Err(format!("unsupported sampled record version {}", record.version));
    }
    if record.source_sha256 != digest(source.as_bytes()) {
        return Err("sampled record source digest does not match the supplied .tla".into());
    }
    if record.config_sha256 != digest(cfg.as_bytes()) {
        return Err("sampled record config digest does not match the supplied .cfg".into());
    }
    if record.site != template.site || record.init != template.init || record.next != template.next {
        return Err(format!(
            "sampled record site {}/{}:{}:{} does not match Init site {}/{}:{}:{}",
            record.site.init,
            record.site.variable,
            record.site.line,
            record.site.column,
            template.site.init,
            template.site.variable,
            template.site.line,
            template.site.column
        ));
    }
    if record.cardinality != template.cardinality || record.domain != template.domain {
        return Err("sampled record domain or cardinality does not match the configured Init".into());
    }
    validate_draw(template, &record.draw)
}

fn selected_roots(module: &TlaModule, cfg: &TlcConfig) -> Result<(String, String), String> {
    let spec = crate::action::unpack_spec(module, cfg);
    let init = spec
        .init_op
        .ok_or("sampled initialization could not resolve an initial predicate")?;
    let next = spec
        .next_op
        .ok_or("sampled initialization could not resolve a next-state action")?;
    Ok((init, next))
}

/// Refuse a module or `LET` definition that shadows `RandomSubset`, so the draw site can only
/// ever be the TLC randomization builtin.
fn refuse_shadowed(module: &TlaModule) -> Result<(), String> {
    if module.defs.iter().any(|d| d.name == "RandomSubset") {
        return Err("RandomSubset is defined by the module; explicit sampling refuses shadowed draws".into());
    }
    let mut shadowed = false;
    fn walk(expr: &Expr, shadowed: &mut bool) {
        if *shadowed {
            return;
        }
        if let ExprKind::Let { defs, body } = &expr.kind {
            if defs.iter().any(|d| d.name == "RandomSubset") {
                *shadowed = true;
                return;
            }
            for d in defs {
                walk(&d.body, shadowed);
            }
            walk(body, shadowed);
            return;
        }
        visit_children(expr, &mut |child| walk(child, shadowed));
    }
    for def in &module.defs {
        walk(&def.body, &mut shadowed);
    }
    if shadowed {
        return Err("a LET binds RandomSubset; explicit sampling refuses shadowed draws".into());
    }
    Ok(())
}

struct Binding {
    variable: String,
    site: Site,
    count: Expr,
    domain: Expr,
}

fn find_binding(module: &TlaModule, init: &str) -> Result<Binding, String> {
    let def = module
        .defs
        .iter()
        .find(|d| d.name == init && d.params.is_empty())
        .ok_or_else(|| format!("INIT {init} is not a module operator"))?;
    let mut found = Vec::new();
    let parts = crate::infer::split_conjuncts(&def.body);
    for part in parts {
        if let Some(binding) = direct_binding(part, def, module) {
            found.push(binding);
        }
    }
    let direct_total = found.len();
    let total = count_draws(&def.body, module, 0);
    if total != direct_total {
        return Err("Init evaluates RandomSubset outside a direct top-level variable assignment; explicit sampling refuses nested or repeated draws".into());
    }
    for other in &module.defs {
        if other.name != def.name && count_draws(&other.body, module, 0) > 0 {
            return Err(format!(
                "operator {} evaluates RandomSubset; only the configured Init site is sampled",
                other.name
            ));
        }
    }
    match found.len() {
        1 => Ok(found.remove(0)),
        0 => Err("no directly assigned top-level Init RandomSubset found".into()),
        n => Err(format!("sampled initialization supports one Init site, found {n}")),
    }
}

fn direct_binding(expr: &Expr, def: &OpDef, module: &TlaModule) -> Option<Binding> {
    let ExprKind::Infix(InfixOp::Eq, lhs, rhs) = &expr.kind else {
        return None;
    };
    let ExprKind::Ident(variable) = &lhs.kind else {
        return None;
    };
    if !module.variables.contains(variable) {
        return None;
    }
    let (count, domain) = random_subset_args(rhs, module)?;
    Some(Binding {
        variable: variable.clone(),
        site: Site {
            init: def.name.clone(),
            variable: variable.clone(),
            line: rhs.span.line,
            column: rhs.span.col,
        },
        count,
        domain,
    })
}

fn random_subset_args(expr: &Expr, module: &TlaModule) -> Option<(Expr, Expr)> {
    let ExprKind::Apply { callee, args } = &expr.kind else {
        return None;
    };
    let ExprKind::Ident(name) = &callee.kind else {
        return None;
    };
    if name != "RandomSubset" || module.defs.iter().any(|d| d.name == *name) || args.len() != 2 {
        return None;
    }
    Some((args[0].clone(), args[1].clone()))
}

fn count_draws(expr: &Expr, module: &TlaModule, depth: usize) -> usize {
    if depth > 128 {
        return 1;
    }
    let mut count = usize::from(random_subset_args(expr, module).is_some());
    visit_children(expr, &mut |child| {
        count += count_draws(child, module, depth + 1);
    });
    count
}

/// Visit every subexpression, with no catch-all arm: a new [`ExprKind`] variant must be
/// classified here so a draw can never hide from [`count_draws`].
fn visit_children(expr: &Expr, f: &mut impl FnMut(&Expr)) {
    match &expr.kind {
        ExprKind::Bool(_)
        | ExprKind::Int(_)
        | ExprKind::Str(_)
        | ExprKind::NatSet
        | ExprKind::IntSet
        | ExprKind::BoolSet
        | ExprKind::StrSet
        | ExprKind::Ident(_)
        | ExprKind::PrevFuncVal
        | ExprKind::Unsupported(_) => {}
        ExprKind::Apply { callee, args } => {
            f(callee);
            for arg in args {
                f(arg);
            }
        }
        ExprKind::ModuleRef { op, .. } => f(op),
        ExprKind::Prefix(_, e) | ExprKind::Postfix(_, e) | ExprKind::FieldAccess(e, _) => f(e),
        ExprKind::Infix(_, a, b)
        | ExprKind::FuncSet { domain: a, codomain: b }
        | ExprKind::Fairness { vars: a, action: b, .. }
        | ExprKind::Stutter { action: a, vars: b, .. } => {
            f(a);
            f(b);
        }
        ExprKind::ConjList(xs)
        | ExprKind::DisjList(xs)
        | ExprKind::SetLit(xs)
        | ExprKind::TupleLit(xs) => {
            for x in xs {
                f(x);
            }
        }
        ExprKind::Quant { bounds, body, .. } | ExprKind::FuncLit { bounds, body } => {
            for b in bounds {
                f(&b.domain);
            }
            f(body);
        }
        ExprKind::SetFilter { bound, filter } => {
            f(&bound.domain);
            f(filter);
        }
        ExprKind::SetMap { expr: e, bounds } => {
            for b in bounds {
                f(&b.domain);
            }
            f(e);
        }
        ExprKind::If { cond, then_br, else_br } => {
            f(cond);
            f(then_br);
            f(else_br);
        }
        ExprKind::Case { arms, other } => {
            for (guard, body) in arms {
                f(guard);
                f(body);
            }
            if let Some(other) = other {
                f(other);
            }
        }
        ExprKind::Let { defs, body } => {
            for d in defs {
                f(&d.body);
            }
            f(body);
        }
        ExprKind::FuncApply { base, args } => {
            f(base);
            for a in args {
                f(a);
            }
        }
        ExprKind::RecordLit(fs) | ExprKind::RecordSet(fs) => {
            for (_, v) in fs {
                f(v);
            }
        }
        ExprKind::Except { base, updates } => {
            f(base);
            for update in updates {
                for step in &update.path {
                    if let ExceptStep::Index(indices) = step {
                        for index in indices {
                            f(index);
                        }
                    }
                }
                f(&update.value);
            }
        }
        ExprKind::Choose { domain, body, .. } => {
            if let Some(d) = domain {
                f(d);
            }
            f(body);
        }
        ExprKind::UnboundedQuant { body, .. }
        | ExprKind::TemporalQuant { body, .. }
        | ExprKind::Lambda { body, .. } => f(body),
    }
}

fn evaluate_cardinality(
    module: &TlaModule,
    cfg: &TlcConfig,
    expr: &Expr,
    depth: usize,
) -> Result<i64, String> {
    if depth > MAX_EVAL_DEPTH {
        return Err("RandomSubset count resolves through too many definitions".into());
    }
    match &expr.kind {
        ExprKind::Int(n) => Ok(*n),
        ExprKind::Ident(name) => {
            if let Some(assignment) = cfg.constants.iter().find(|c| c.name == *name)
                && let AssignKind::Value(CfgVal::Int(n)) = &assignment.kind
            {
                return Ok(*n);
            }
            let def = module
                .defs
                .iter()
                .find(|d| d.name == *name && d.params.is_empty())
                .ok_or_else(|| format!("RandomSubset count {name} is not a configured constant"))?;
            evaluate_cardinality(module, cfg, &def.body, depth + 1)
        }
        ExprKind::Infix(op @ (InfixOp::Sub | InfixOp::Add), a, b) => {
            let a = evaluate_cardinality(module, cfg, a, depth + 1)?;
            let b = evaluate_cardinality(module, cfg, b, depth + 1)?;
            match op {
                InfixOp::Sub => a.checked_sub(b),
                _ => a.checked_add(b),
            }
            .ok_or_else(|| "RandomSubset count overflows".into())
        }
        ExprKind::Prefix(PrefixOp::Neg, inner) => evaluate_cardinality(module, cfg, inner, depth + 1)?
            .checked_neg()
            .ok_or_else(|| "RandomSubset count overflows".into()),
        _ => Err("RandomSubset count must resolve to a configured integer constant".into()),
    }
}

fn evaluate_domain(
    module: &TlaModule,
    cfg: &TlcConfig,
    expr: &Expr,
    depth: usize,
) -> Result<Vec<Scalar>, String> {
    if depth > MAX_EVAL_DEPTH {
        return Err("RandomSubset domain resolves through too many definitions".into());
    }
    match &expr.kind {
        ExprKind::Ident(name) => {
            if let Some(assignment) = cfg.constants.iter().find(|c| c.name == *name) {
                return match &assignment.kind {
                    AssignKind::Value(CfgVal::Set(items)) => {
                        items.iter().map(Scalar::from_cfg).collect()
                    }
                    AssignKind::Value(_) => Err(format!("RandomSubset domain {name} is not a set")),
                    AssignKind::Override(_) => {
                        Err(format!("RandomSubset domain {name} is an operator override"))
                    }
                };
            }
            if let Some(def) = module.defs.iter().find(|d| d.name == *name && d.params.is_empty()) {
                return evaluate_domain(module, cfg, &def.body, depth + 1);
            }
            Err(format!("RandomSubset domain {name} is not a configured finite set"))
        }
        ExprKind::SetLit(items) => {
            let mut out = Vec::new();
            for item in items {
                out.push(evaluate_scalar(module, cfg, item, depth + 1)?);
            }
            Ok(out)
        }
        ExprKind::Infix(InfixOp::Range, lo, hi) => {
            let lo = evaluate_cardinality(module, cfg, lo, depth + 1)?;
            let hi = evaluate_cardinality(module, cfg, hi, depth + 1)?;
            if hi < lo {
                return Ok(Vec::new());
            }
            let count = hi
                .checked_sub(lo)
                .and_then(|d| d.checked_add(1))
                .ok_or("range overflows")?;
            if count > MAX_RANGE {
                return Err(format!(
                    "RandomSubset domain has {count} values; explicit sampling is bounded to {MAX_RANGE}"
                ));
            }
            Ok((lo..=hi).map(Scalar::Int).collect())
        }
        _ => Err("RandomSubset domain must be a configured finite set or literal set/range".into()),
    }
}

fn evaluate_scalar(
    module: &TlaModule,
    cfg: &TlcConfig,
    expr: &Expr,
    depth: usize,
) -> Result<Scalar, String> {
    if depth > MAX_EVAL_DEPTH {
        return Err("RandomSubset domain element resolves through too many definitions".into());
    }
    match &expr.kind {
        ExprKind::Int(n) => Ok(Scalar::Int(*n)),
        ExprKind::Bool(b) => Ok(Scalar::Bool(*b)),
        ExprKind::Str(s) => Ok(Scalar::Str(s.clone())),
        ExprKind::Ident(name) => {
            if let Some(assignment) = cfg.constants.iter().find(|c| c.name == *name) {
                if let AssignKind::Value(value) = &assignment.kind {
                    return Scalar::from_cfg(value);
                }
                return Err(format!("RandomSubset domain element {name} is an operator override"));
            }
            if let Some(def) = module.defs.iter().find(|d| d.name == *name && d.params.is_empty()) {
                return evaluate_scalar(module, cfg, &def.body, depth + 1);
            }
            Err(format!(
                "RandomSubset domain element {name} is not a configured constant or definition"
            ))
        }
        ExprKind::Prefix(PrefixOp::Neg, inner) => {
            match evaluate_scalar(module, cfg, inner, depth + 1)? {
                Scalar::Int(n) => {
                    n.checked_neg().map(Scalar::Int).ok_or_else(|| "integer overflow".into())
                }
                _ => Err("unary minus needs an integer".into()),
            }
        }
        _ => Err("RandomSubset domain elements must be literals or configured scalar names".into()),
    }
}

fn draw_constant(site: &Site) -> String {
    format!("SPOCK_SAMPLED_DRAW_{}_{}", site.line, site.column)
}

fn replace_init_site(module: &mut TlaModule, site: &Site, variable: &str) -> Result<(), String> {
    let const_name = draw_constant(site);
    let def = module
        .defs
        .iter_mut()
        .find(|d| d.name == site.init && d.params.is_empty())
        .ok_or_else(|| format!("INIT {} disappeared", site.init))?;
    let mut changed = 0usize;
    replace_top(&mut def.body, site, variable, &const_name, &mut changed);
    if changed != 1 {
        return Err(format!("expected one Init draw site, replaced {changed}"));
    }
    Ok(())
}

fn replace_top(expr: &mut Expr, site: &Site, variable: &str, const_name: &str, changed: &mut usize) {
    match &mut expr.kind {
        ExprKind::Infix(InfixOp::And, a, b) => {
            replace_top(a, site, variable, const_name, changed);
            replace_top(b, site, variable, const_name, changed);
        }
        ExprKind::ConjList(xs) => {
            for x in xs {
                replace_top(x, site, variable, const_name, changed);
            }
        }
        ExprKind::Infix(InfixOp::Eq, lhs, rhs) => {
            let matches_var = matches!(&lhs.kind, ExprKind::Ident(v) if *v == variable);
            if matches_var
                && rhs.span.line == site.line
                && rhs.span.col == site.column
                && matches!(&rhs.kind, ExprKind::Apply { callee, args } if matches!(&callee.kind, ExprKind::Ident(n) if n == "RandomSubset") && args.len() == 2)
            {
                **rhs = Expr::new(ExprKind::Ident(const_name.to_owned()), rhs.span);
                *changed += 1;
            }
        }
        _ => {}
    }
}

/// Normalize a state's JSON using the model's types so that two encodings of the same state
/// compare equal: sets and map entries are ordered canonically while sequences keep their
/// order. Ordering by shape alone would wrongly accept a reordered sequence.
pub fn canonical_state(program: &spock_ir::Program, state: &serde_json::Value) -> serde_json::Value {
    let state_ty = spock_ir::Type::Def(program.state);
    match program.tys.iter().position(|ty| *ty == state_ty) {
        Some(index) => canonical_typed(program, spock_ir::Ty(index as u32), state),
        None => state.clone(),
    }
}

fn canonical_typed(
    program: &spock_ir::Program,
    ty: spock_ir::Ty,
    value: &serde_json::Value,
) -> serde_json::Value {
    use serde_json::Value as J;
    let key = |t: spock_ir::Ty, v: &J| sort_key(program, t, v);
    match (program.ty(ty), value) {
        (spock_ir::Type::Set(inner), J::Array(items)) => {
            let mut out: Vec<J> = items.iter().map(|v| canonical_typed(program, *inner, v)).collect();
            out.sort_by_key(|v| key(*inner, v));
            J::Array(out)
        }
        (spock_ir::Type::Seq(inner), J::Array(items)) => {
            J::Array(items.iter().map(|v| canonical_typed(program, *inner, v)).collect())
        }
        (spock_ir::Type::Map(k, v), J::Array(pairs)) => {
            let mut out: Vec<J> = pairs
                .iter()
                .map(|pair| match pair {
                    J::Array(p) if p.len() == 2 => J::Array(vec![
                        canonical_typed(program, *k, &p[0]),
                        canonical_typed(program, *v, &p[1]),
                    ]),
                    other => other.clone(),
                })
                .collect();
            out.sort_by_key(|pair| pair.get(0).map_or_else(String::new, |entry| key(*k, entry)));
            J::Array(out)
        }
        (spock_ir::Type::Tuple(tys), J::Array(items)) => J::Array(
            items
                .iter()
                .enumerate()
                .map(|(i, v)| tys.get(i).map_or_else(|| v.clone(), |t| canonical_typed(program, *t, v)))
                .collect(),
        ),
        (spock_ir::Type::Def(id), J::Object(map)) => match &program.def(*id).kind {
            spock_ir::TypeDefKind::Struct(fields) => {
                let mut out = serde_json::Map::new();
                for (name, v) in map {
                    let normalized = fields
                        .iter()
                        .find(|f| &f.name == name)
                        .map_or_else(|| v.clone(), |f| canonical_typed(program, f.ty, v));
                    out.insert(name.clone(), normalized);
                }
                J::Object(out)
            }
            spock_ir::TypeDefKind::Variant(ctors) => {
                let mut out = serde_json::Map::new();
                for (name, v) in map {
                    let normalized = ctors
                        .iter()
                        .find(|c| &c.name == name)
                        .map_or_else(
                            || v.clone(),
                            |c| match (&c.fields[..], v) {
                                ([field], payload) if !payload.is_array() || c.fields.len() == 1 => {
                                    canonical_typed(program, field.ty, payload)
                                }
                                (fields, J::Array(items)) if fields.len() == items.len() => {
                                    J::Array(
                                        fields
                                            .iter()
                                            .zip(items)
                                            .map(|(f, item)| canonical_typed(program, f.ty, item))
                                            .collect(),
                                    )
                                }
                                _ => v.clone(),
                            },
                        );
                    out.insert(name.clone(), normalized);
                }
                J::Object(out)
            }
            _ => value.clone(),
        },
        _ => value.clone(),
    }
}

/// A stable order for set members that follows the model: atoms in their declared order,
/// then integers, strings and booleans; composites fall back to their JSON encoding.
fn sort_key(program: &spock_ir::Program, ty: spock_ir::Ty, value: &serde_json::Value) -> String {
    use serde_json::Value as J;
    match (program.ty(ty), value) {
        (spock_ir::Type::Def(id), J::String(name)) => match &program.def(*id).kind {
            spock_ir::TypeDefKind::Atoms(names) => {
                let index = names.iter().position(|n| n == name).unwrap_or(usize::MAX);
                format!("0:{index:020}")
            }
            _ => format!("2:{name}"),
        },
        (spock_ir::Type::Int, J::Number(n)) => {
            // Shift into unsigned space so negative integers sort before positive ones.
            let value = n.as_i64().unwrap_or(i64::MAX) as u64 ^ (1 << 63);
            format!("1:{value:020}")
        }
        (_, J::String(text)) => format!("2:{text}"),
        (_, J::Bool(flag)) => format!("3:{}", u8::from(*flag)),
        (_, other) => format!("4:{}", serde_json::to_string(other).unwrap_or_default()),
    }
}

fn state_json(program: &spock_ir::Program, state: &spock_engine::State) -> serde_json::Value {
    let mut map = serde_json::Map::new();
    for (field, value) in program.state_fields().iter().zip(&state.fields) {
        if field.is_ghost() {
            continue;
        }
        map.insert(field.name.clone(), value_json(program, value));
    }
    serde_json::Value::Object(map)
}

/// A concrete value as JSON, with atoms under their model names and maps as `[key, value]`
/// pairs in engine order, matching spock's trace wire format.
fn value_json(program: &spock_ir::Program, value: &spock_ir::Value) -> serde_json::Value {
    use spock_ir::Value;
    match value {
        Value::Bool(b) => serde_json::Value::Bool(*b),
        Value::Int(n) => serde_json::Value::from(*n),
        Value::String(s) => serde_json::Value::String(s.clone()),
        Value::Atom(ty, index) => match &program.def(*ty).kind {
            spock_ir::TypeDefKind::Atoms(atoms) => atoms
                .get(*index as usize)
                .map(|name| serde_json::Value::String(name.clone()))
                .unwrap_or_else(|| serde_json::Value::from(*index)),
            spock_ir::TypeDefKind::Abstract => {
                serde_json::Value::String(spock_ir::abstract_atom(&program.def(*ty).name, *index))
            }
            _ => serde_json::Value::from(*index),
        },
        Value::Set(items) | Value::Seq(items) | Value::Tuple(items) => {
            serde_json::Value::Array(items.iter().map(|v| value_json(program, v)).collect())
        }
        Value::Map(pairs) => serde_json::Value::Array(
            pairs
                .iter()
                .map(|(k, v)| {
                    serde_json::Value::Array(vec![value_json(program, k), value_json(program, v)])
                })
                .collect(),
        ),
        Value::Struct(ty, fields) => {
            let mut map = serde_json::Map::new();
            if let spock_ir::TypeDefKind::Struct(defs) = &program.def(*ty).kind {
                for (field, value) in defs.iter().zip(fields) {
                    map.insert(field.name.clone(), value_json(program, value));
                }
            }
            serde_json::Value::Object(map)
        }
        Value::Ctor(ty, index, fields) => {
            let mut map = serde_json::Map::new();
            let name = match &program.def(*ty).kind {
                spock_ir::TypeDefKind::Variant(ctors) => ctors
                    .get(*index as usize)
                    .map(|c| c.name.clone())
                    .unwrap_or_else(|| format!("ctor{index}")),
                _ => format!("ctor{index}"),
            };
            if fields.len() == 1 {
                map.insert(name, value_json(program, &fields[0]));
            } else {
                map.insert(
                    name,
                    serde_json::Value::Array(fields.iter().map(|v| value_json(program, v)).collect()),
                );
            }
            serde_json::Value::Object(map)
        }
        other => serde_json::Value::String(other.show(program)),
    }
}
