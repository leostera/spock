//! spock in wasm (RFD0011): [`check`], [`prove`] and [`trace`] for JavaScript, in Cloudflare Workers,
//! Durable Objects and browsers. Each takes a spec's source and options as JSON, and gives the
//! report `spock check --json` or `spock trace --json` gives, as JSON text, by the same code,
//! and if asked, what `spock check` or `spock trace` prints for it, as the report's `text`.
//! A spec can load other files from the supplied in-memory module table.
//!
//! The engine runs the compiled code with the VM's loop here, on one worker. It has no clock
//! here, so a report's time is the host's: what JavaScript's `performance.now()` measured
//! around the engine's work ([`clock`]), which stands still while code runs in Workers.
//!
//! A call that stops without returning, at a trap or when V8 runs out of its own stack, leaves
//! the instance's memory as it was in the middle of the call, and the instance can't be
//! trusted with another: `js/spock.js` replaces it after one. Without it, a call into an
//! instance that wasn't replaced is refused ([`Call`]), and so is one whose first allocation
//! finds the last one unfinished ([`allocator`]). The call after either gets a new instance.

mod allocator;
mod clock;

use std::{
    collections::BTreeMap,
    sync::atomic::{AtomicBool, Ordering},
};

use serde::{Deserialize, Serialize};
use spock_engine::{Options, Outcome, State, Value, trace as engine_trace};
use spock_ir::{Program, Seen};
use spock_lint::{LintOptions as EngineLintOptions, lint as run_lint, to_json as lint_to_json};
use spock_report::{Sources, TraceFile, json, json::TraceCoverage};
use spock_syntax::{Diagnostic, Files, Span};
use wasm_bindgen::prelude::*;

/// The path a report gives a spec its options don't name.
const SPEC: &str = "spec.spock";
/// The path a report gives a trace its options don't name.
const TRACE: &str = "trace.jsonl";
/// Default candidate frontier cap for wasm [`TraceSession`]s (issue #28): keeps Durable Object
/// isolates well within Cloudflare Workers' 128 MiB limit unless raised explicitly.
pub const DEFAULT_SESSION_MAX_STATES: usize = 10_000;

/// In-memory module table backed by `options.files` (`{ [path]: text }`, issue #27).
/// When empty, keeps the historical message ("the wasm build checks only the file it is given")
/// so callers and tests recognize missing `use` files consistently.
struct MapFiles<'a>(&'a BTreeMap<String, String>);

impl Files for MapFiles<'_> {
    fn read(&self, path: &str) -> Result<String, String> {
        if self.0.is_empty() {
            return Err(
                "the wasm build checks only the file it is given (pass `options.files` for `use`d modules)"
                    .into(),
            );
        }
        if let Some(text) = self.0.get(path) {
            return Ok(text.clone());
        }
        let normalized = path.strip_prefix("./").unwrap_or(path);
        if let Some(text) = self.0.get(normalized) {
            return Ok(text.clone());
        }
        Err(format!("file not provided in `options.files`: {path}"))
    }
}

/// How to check a spec: the options [`check`] takes, as a JSON object.
#[derive(Debug, Default, Deserialize)]
#[serde(default, deny_unknown_fields, rename_all = "camelCase")]
pub struct CheckOptions {
    /// The spec's path, as the report names it and its errors' locations do: `spec.spock`
    /// unless given.
    pub path: Option<String>,
    /// The model to check, which a spec with one model needn't name.
    pub model: Option<String>,
    /// Additional `.spock` files keyed by path as `use` resolves them (issue #27).
    pub files: BTreeMap<String, String>,
    /// Check bounded paths with the native SMT solver instead of enumerating states.
    pub symbolic: bool,
    /// Number of transitions to unroll for a symbolic check (default 10).
    pub depth: Option<usize>,
    /// Stop with an error once this many distinct states are found, after the level that
    /// finds them, as `--max-distinct` does.
    pub max_distinct: Option<u64>,
    /// Stop with an error once this many states are generated (issue #29).
    pub max_generated: Option<u64>,
    /// Stop cleanly with `"Out of available memory"` if wasm linear memory plus pending table
    /// growth exceeds this many bytes (issue #29, e.g. `96 * 1024 * 1024` in a 128 MB Worker).
    pub max_memory_bytes: Option<u64>,
    /// Whether to add `text` to the report: what `spock check` prints for it, without color.
    pub text: bool,
}

/// How to check a trace: the options [`trace`] takes, as a JSON object.
#[derive(Debug, Default, Deserialize)]
#[serde(default, deny_unknown_fields, rename_all = "camelCase")]
pub struct TraceOptions {
    /// The spec's path, as the report names it: `spec.spock` unless given.
    pub path: Option<String>,
    /// The trace's path, as the report names it: `trace.jsonl` unless given.
    pub trace_path: Option<String>,
    /// The model to check the trace against, which a spec with one model needn't name.
    pub model: Option<String>,
    /// Additional `.spock` files keyed by path as `use` resolves them (issue #27).
    pub files: BTreeMap<String, String>,
    /// Stop with an error when the run could be in more than this many states at one of the
    /// trace's events, as `--max-states` does: 1,000,000 unless given.
    pub max_states: Option<usize>,
    /// Allow at most this many hidden steps between consecutive trace events, as `--max-hidden`
    /// does: unbounded unless given.
    pub max_hidden: Option<usize>,
    /// Whether to add `text` to the report: what `spock trace` prints for it, without color.
    pub text: bool,
}

/// Checks a model of `source`, a `.spock` file's text, and returns the report
/// `spock check --json` prints. `options` is a JSON object of [`CheckOptions`], camel-cased:
/// `{"model": "small", "maxDistinct": 100000, "text": true}`. Throws a `SpockError` if
/// `options` isn't one, or either isn't a string.
#[wasm_bindgen]
pub fn check(
    #[wasm_bindgen(unchecked_param_type = "string")] source: JsValue,
    #[wasm_bindgen(unchecked_param_type = "string")] options: JsValue,
) -> Result<String, JsValue> {
    let _call = Call::enter().ok_or_else(refused)?;
    let source = string(&source, "the source")?;
    let options = options_of(&string(&options, "the options")?).map_err(|m| spock_error(&m))?;
    Ok(check_report(&source, &options))
}

/// Prove inductive safety properties using the built-in solver. Returns the
/// report printed by `spock prove --json`, without CLI suite grading or CTI triage.
#[wasm_bindgen]
pub fn prove(
    #[wasm_bindgen(unchecked_param_type = "string")] source: JsValue,
    #[wasm_bindgen(unchecked_param_type = "string")] options: JsValue,
) -> Result<String, JsValue> {
    let _call = Call::enter().ok_or_else(refused)?;
    let source = string(&source, "the source")?;
    let options = options_of(&string(&options, "the options")?).map_err(|m| spock_error(&m))?;
    Ok(prove_report(&source, &options))
}

/// How to select a spec and request text for [`prove`].
pub type ProveOptions = ValidateOptions;

/// How to validate a spec without state-space exploration.
#[derive(Debug, Default, Deserialize)]
#[serde(default, deny_unknown_fields, rename_all = "camelCase")]
pub struct ValidateOptions {
    /// The spec's path, as diagnostics name it: `spec.spock` unless given.
    pub path: Option<String>,
    /// Optional model name to type-check (if omitted, checks the first/only model when present).
    pub model: Option<String>,
    /// Additional `.spock` files keyed by path as `use` resolves them (issue #27).
    pub files: BTreeMap<String, String>,
    /// Whether to include formatted diagnostic text.
    pub text: bool,
}

/// How to lint a spec in wasm.
#[derive(Debug, Default, Deserialize)]
#[serde(default, deny_unknown_fields, rename_all = "camelCase")]
pub struct LintWasmOptions {
    /// The spec's path, as findings name it: `spec.spock` unless given.
    pub path: Option<String>,
    /// The model to lint (defaults to the first/only model when omitted).
    pub model: Option<String>,
    /// Additional `.spock` files keyed by path as `use` resolves them (issue #27).
    pub files: BTreeMap<String, String>,
    /// Skip state-space exploration and report only static IR lints.
    pub no_search: bool,
    /// Stop coverage/arm searches at this many distinct states (default 50,000 in wasm).
    pub max_distinct: Option<u64>,
    /// Measure undeclared symmetry candidates up to this many states.
    pub measure: Option<u64>,
}

/// Format a complete source file with the same comment-preserving formatter as `spock fmt`.
/// No model, imports or state-space exploration is needed. Invalid syntax is a SpockError;
/// the caller keeps its original text.
#[wasm_bindgen(js_name = format)]
pub fn format_source(
    #[wasm_bindgen(unchecked_param_type = "string")] source: JsValue,
) -> Result<String, JsValue> {
    let _call = Call::enter().ok_or_else(refused)?;
    let source = string(&source, "the source")?;
    spock_syntax::format(&source).map_err(|error| spock_error(&error.message))
}

/// Parse and type-check `source` without exploring its state space. Returns JSON with
/// `{ ok, models, model, diagnostics, text? }`. Fast enough for live editor validation.
#[wasm_bindgen]
pub fn validate(
    #[wasm_bindgen(unchecked_param_type = "string")] source: JsValue,
    #[wasm_bindgen(unchecked_param_type = "string")] options: JsValue,
) -> Result<String, JsValue> {
    let _call = Call::enter().ok_or_else(refused)?;
    let source = string(&source, "the source")?;
    let options = options_of(&string(&options, "the options")?).map_err(|m| spock_error(&m))?;
    Ok(validate_report(&source, &options))
}

/// Run `spock lint` on a model of `source`, returning JSON with `{ ok, version, spec, model, lints }`
/// or `{ ok: false, diagnostics, text }` if the spec does not parse or type-check.
#[wasm_bindgen]
pub fn lint(
    #[wasm_bindgen(unchecked_param_type = "string")] source: JsValue,
    #[wasm_bindgen(unchecked_param_type = "string")] options: JsValue,
) -> Result<String, JsValue> {
    let _call = Call::enter().ok_or_else(refused)?;
    let source = string(&source, "the source")?;
    let options = options_of(&string(&options, "the options")?).map_err(|m| spock_error(&m))?;
    Ok(lint_report(&source, &options))
}

/// Checks `trace`, a trace of a system's run as `spock trace` reads one (JSON lines, or a
/// behavior as `--json` prints one), against a model of `source` (RFD0008), and returns the
/// report `spock trace --json` prints. `options` is a JSON object of [`TraceOptions`],
/// camel-cased. Throws a `SpockError` if `options` isn't one, or any of the three isn't a
/// string.
#[wasm_bindgen]
pub fn trace(
    #[wasm_bindgen(unchecked_param_type = "string")] source: JsValue,
    #[wasm_bindgen(unchecked_param_type = "string")] trace: JsValue,
    #[wasm_bindgen(unchecked_param_type = "string")] options: JsValue,
) -> Result<String, JsValue> {
    let _call = Call::enter().ok_or_else(refused)?;
    let source = string(&source, "the source")?;
    let trace = string(&trace, "the trace")?;
    let options = options_of(&string(&options, "the options")?).map_err(|m| spock_error(&m))?;
    Ok(trace_report(&source, &trace, &options))
}

/// The string `value` is, or a `SpockError` that says `what` must be one. The module takes
/// its arguments as JavaScript values and copies them in itself, inside the call: wasm-bindgen's
/// glue copies a string argument in before the call, and given anything else, a number or an
/// object, it asks the allocator to grow a block it never allocated, and the call traps, as
/// the audit found.
fn string(value: &JsValue, what: &str) -> Result<String, JsValue> {
    let not = || spock_error(&format!("{what} must be a string, not {}", kind(value)));
    value.as_string().ok_or_else(not)
}

/// What `value` is, as JavaScript's `typeof` names it, for an error: "a number", "an object".
fn kind(value: &JsValue) -> String {
    if value.is_null() {
        return "null".to_owned();
    }
    match value.js_typeof().as_string().as_deref() {
        Some("undefined") => "undefined".to_owned(),
        Some("object") => "an object".to_owned(),
        Some(kind) => format!("a {kind}"),
        None => "something else".to_owned(),
    }
}

/// Whether a call into the module is under way: set as one starts and cleared as it returns,
/// so a call that stopped without returning leaves it set. A trap, or V8 running out of its
/// own stack, unwinds the module's frames without their epilogues: the stack pointer, the
/// allocator and whatever else the call was changing stay as they were (RFD0011), and a later
/// call could fail or answer wrong.
static CALLING: AtomicBool = AtomicBool::new(false);

/// A call into the module, from [`Call::enter`] until it returns.
struct Call;

impl Call {
    /// The call, or none if the last one stopped without returning. The flag stays set then,
    /// for every call until the instance is replaced: the request for a new one can be lost
    /// where V8's stack runs out as it is made.
    fn enter() -> Option<Call> {
        if CALLING.swap(true, Ordering::Relaxed) {
            // Not `then_some(Call)`, which makes the guard first and drops it here, clearing
            // the flag (the audit's P2-AW).
            None
        } else {
            Some(Call)
        }
    }
}

impl Drop for Call {
    fn drop(&mut self) {
        CALLING.store(false, Ordering::Relaxed);
    }
}

/// The error for a call into an instance whose last call stopped without returning. The glue
/// makes a fresh instance as it throws it, for the next call.
fn refused() -> JsValue {
    // Only where the call returns an error: the glue makes the new instance before it frees
    // what the call returned, and would free memory of the old instance in the new one
    // (wasm-bindgen 0.2.130).
    wasm_bindgen::handler::schedule_reinit();
    JsError::new(
        "the last call into this instance of spock stopped without returning, at a trap or \
         when JavaScript's stack ran out, so its memory can't be trusted: this call is \
         refused, and the next one gets a new instance (RFD0011)",
    )
    .into()
}

/// The error the module throws for a call it refuses having run as it should, so its
/// instance is as sound as before: for arguments it can't read. Its name is `SpockError`;
/// `js/spock.js` keeps the instance after one, and replaces it after any other exception.
fn spock_error(message: &str) -> JsValue {
    let error = js::Error::new(message);
    error.set_name("SpockError");
    error.into()
}

mod js {
    use wasm_bindgen::prelude::*;

    #[wasm_bindgen]
    extern "C" {
        /// JavaScript's `Error`.
        pub type Error;

        #[wasm_bindgen(constructor)]
        pub fn new(message: &str) -> Error;

        #[wasm_bindgen(method, setter)]
        pub fn set_name(this: &Error, name: &str);
    }
}

/// The options in `json`, an object of camel-cased fields, or why they aren't.
pub fn options_of<T: for<'de> Deserialize<'de>>(json: &str) -> Result<T, String> {
    serde_json::from_str(json).map_err(|err| format!("the options: {err}"))
}

/// Both SMT modes accept models with unbound constants and abstract types,
/// exactly as the CLI does. Explicit exploration still requires concrete values.
fn load_abstract(
    path: &str,
    source: &str,
    model: Option<&str>,
    files: &dyn Files,
) -> Result<Program, Vec<Diagnostic>> {
    let root = spock_types::SourceRoot::infer(path);
    let entry = spock_types::Entry { path, source, root: &root, files };
    spock_types::load_entry(entry, model, spock_types::Constants::Abstract)
        .map(|loaded| loaded.program)
}

/// What [`check`] returns.
pub fn check_report(source: &str, options: &CheckOptions) -> String {
    let path = options.path.as_deref().unwrap_or(SPEC);
    let model = options.model.as_deref();
    let files = MapFiles(&options.files);
    let loaded = if options.symbolic {
        load_abstract(path, source, model, &files)
    } else {
        spock_types::load_all_with(path, source, model, &files)
    };
    let program = match loaded {
        Ok(program) => program,
        Err(diagnostics) => {
            let (message, location) = first_error(path, source, &files, &diagnostics);
            let printed =
                options.text.then(|| diagnostics_text(&diagnostics, path, source, &files));
            return with_text(json::spec_error(path, model, message, location), printed);
        }
    };
    if options.symbolic {
        if options.max_distinct.is_some()
            || options.max_generated.is_some()
            || options.max_memory_bytes.is_some()
        {
            return json::spec_error(
                path,
                model,
                "explicit state and memory limits are unavailable in symbolic mode",
                None,
            );
        }
        let smt = spock_smt::SymbolicOptions {
            solver: spock_smt::Solver::Native,
            depth: options.depth.unwrap_or(10),
            timeout: std::time::Duration::ZERO,
            dump_smt: false,
        };
        let started = clock::Started::now();
        let mut report = spock_smt::check_symbolic_with_cache(&program, &smt, true, None);
        report.elapsed = started.elapsed_or(report.elapsed);
        let sources =
            Sources { spec: path, source, program: &program, files: &files, color: false };
        let location = match &report.outcome {
            spock_smt::SymbolicOutcome::ContractViolated { span: Some(span), .. }
            | spock_smt::SymbolicOutcome::Error { span: Some(span), .. } => {
                span_location(&sources, *span)
            }
            _ => None,
        };
        let printed = options.text.then(|| spock_report::symbolic(&sources, &report));
        return with_text(json::symbolic_report(path, &program, &report, location), printed);
    }
    if options.depth.is_some() {
        return json::spec_error(path, model, "depth requires symbolic mode", None);
    }
    let engine = Options {
        workers: 1,
        progress: false,
        max_distinct: options.max_distinct,
        max_generated: options.max_generated,
        max_memory_bytes: options.max_memory_bytes,
        ..Options::default()
    };
    let started = clock::Started::now();
    let mut report = spock_engine::check(&program, &engine);
    report.elapsed = started.elapsed_or(report.elapsed);
    let sources = Sources { spec: path, source, program: &program, files: &files, color: false };
    let location = match &report.outcome {
        Outcome::ContractViolated { span: Some(span), .. }
        | Outcome::Error { span: Some(span), .. } => span_location(&sources, *span),
        _ => None,
    };
    let printed = options.text.then(|| spock_report::check(&sources, &report));
    with_text(json::report(path, &program, &report, location), printed)
}

/// The inductive proof report for a single spec, with no filesystem or subprocesses.
pub fn prove_report(source: &str, options: &ProveOptions) -> String {
    let path = options.path.as_deref().unwrap_or(SPEC);
    let model = options.model.as_deref();
    let files = MapFiles(&options.files);
    let program = match load_abstract(path, source, model, &files) {
        Ok(program) => program,
        Err(diagnostics) => {
            let (message, location) = first_error(path, source, &files, &diagnostics);
            let printed =
                options.text.then(|| diagnostics_text(&diagnostics, path, source, &files));
            return with_text(json::prove_error(path, model, message, location), printed);
        }
    };
    let smt = spock_smt::ProveOptions {
        solver: spock_smt::Solver::Native,
        timeout: std::time::Duration::ZERO,
        workers: 1,
        check_vacuity: true,
        dump_smt: false,
        no_cache: true,
        cache_dir: None,
        ..spock_smt::ProveOptions::default()
    };
    let started = clock::Started::now();
    let mut report = spock_smt::prove(&program, &smt);
    report.elapsed = started.elapsed_or(report.elapsed);
    let sources = Sources { spec: path, source, program: &program, files: &files, color: false };
    let location = match &report.outcome {
        spock_smt::ProveOutcome::Error { span: Some(span), .. } => span_location(&sources, *span),
        _ => None,
    };
    let printed = options.text.then(|| spock_report::prove(&sources, &report));
    with_text(json::prove_report(path, &program, &report, &[], location), printed)
}

/// What [`trace`] returns.
pub fn trace_report(source: &str, text: &str, options: &TraceOptions) -> String {
    let path = options.path.as_deref().unwrap_or(SPEC);
    let trace_path = options.trace_path.as_deref().unwrap_or(TRACE);
    let model = options.model.as_deref();
    let files = MapFiles(&options.files);
    let cannot = |message: &str, location: Option<json::Location>, printed: Option<String>| {
        with_text(json::trace_error(path, model, trace_path, message, location), printed)
    };
    let program = match spock_types::load_all_with(path, source, model, &files) {
        Ok(program) => program,
        Err(diagnostics) => {
            let (message, location) = first_error(path, source, &files, &diagnostics);
            let printed =
                options.text.then(|| diagnostics_text(&diagnostics, path, source, &files));
            return cannot(message, location, printed);
        }
    };
    let trace = match spock_types::trace(&program, trace_path, text) {
        Ok(trace) => trace,
        Err(diagnostics) => {
            let first = &diagnostics[0];
            let location = Some(location(trace_path, text, first.span));
            let printed =
                options.text.then(|| diagnostics_text(&diagnostics, trace_path, text, &files));
            return cannot(&first.message, location, printed);
        }
    };
    let defaults = engine_trace::Options::default();
    let engine = engine_trace::Options {
        max_states: options.max_states.unwrap_or(defaults.max_states),
        max_hidden: options.max_hidden,
    };
    let started = clock::Started::now();
    let mut report = spock_engine::validate(&program, &trace, &engine);
    report.elapsed = started.elapsed_or(report.elapsed);
    let behavior = match &report.outcome {
        engine_trace::Outcome::Matches { behavior }
        | engine_trace::Outcome::InvariantViolated { behavior, .. }
        | engine_trace::Outcome::PropertyViolated { behavior, .. }
        | engine_trace::Outcome::Diverges { behavior, .. }
        | engine_trace::Outcome::Error { behavior, .. } => behavior,
    };
    let coverage = Some(TraceCoverage::of(&program, &trace, behavior));
    let sources = Sources { spec: path, source, program: &program, files: &files, color: false };
    let file = TraceFile { path: trace_path, text, trace: &trace };
    let location = match &report.outcome {
        engine_trace::Outcome::Error { span: Some(span), .. } => span_location(&sources, *span),
        engine_trace::Outcome::Error { span: None, at: Some(at), .. } => {
            Some(location(trace_path, text, file.line_span(*at)))
        }
        _ => None,
    };
    let lines: Vec<u32> = trace.events.iter().map(|e| e.line).collect();
    let json = json::trace_report(
        path,
        trace_path,
        &program,
        &lines,
        &report,
        location,
        coverage.as_ref(),
        &[],
    );
    with_text(json, options.text.then(|| spock_report::trace(&sources, &file, &report)))
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct DiagnosticJson {
    message: String,
    path: String,
    line: usize,
    column: usize,
    span: [u32; 2],
}

fn diagnostics_to_json(
    path: &str,
    source: &str,
    files: &dyn Files,
    diagnostics: &[Diagnostic],
) -> Vec<DiagnosticJson> {
    diagnostics
        .iter()
        .map(|d| {
            let (file, text): (&str, String) = match d.file.as_deref() {
                Some(other) if other != path => (other, files.read(other).unwrap_or_default()),
                _ => (path, source.to_owned()),
            };
            let loc = location(file, &text, d.span);
            DiagnosticJson {
                message: d.message.clone(),
                path: loc.file,
                line: loc.line,
                column: loc.column,
                span: [d.span.lo, d.span.hi],
            }
        })
        .collect()
}

/// What [`validate`] returns: parses and type-checks without state-space search.
pub fn validate_report(source: &str, options: &ValidateOptions) -> String {
    let path = options.path.as_deref().unwrap_or(SPEC);
    let files = MapFiles(&options.files);
    let parsed = match spock_syntax::parse(source) {
        Ok(file) => file,
        Err(err) => {
            let diags = [err];
            let text = options.text.then(|| diagnostics_text(&diags, path, source, &files));
            return serde_json::to_string(&serde_json::json!({
                "ok": false,
                "models": Vec::<String>::new(),
                "model": options.model,
                "diagnostics": diagnostics_to_json(path, source, &files, &diags),
                "text": text,
            }))
            .expect("validate json");
        }
    };
    let models = spock_types::models(&parsed);
    let target_model: Option<&str> =
        options.model.as_deref().or_else(|| models.first().map(String::as_str));
    match spock_types::load_all_with(path, source, target_model, &files) {
        Ok(program) => serde_json::to_string(&serde_json::json!({
            "ok": true,
            "models": models,
            "model": program.model.name,
            "diagnostics": Vec::<DiagnosticJson>::new(),
        }))
        .expect("validate json"),
        Err(diags) => {
            let text = options.text.then(|| diagnostics_text(&diags, path, source, &files));
            serde_json::to_string(&serde_json::json!({
                "ok": false,
                "models": models,
                "model": target_model,
                "diagnostics": diagnostics_to_json(path, source, &files, &diags),
                "text": text,
            }))
            .expect("validate json")
        }
    }
}

/// What [`lint`] returns: runs `spock_lint` on a model of `source`.
pub fn lint_report(source: &str, options: &LintWasmOptions) -> String {
    let path = options.path.as_deref().unwrap_or(SPEC);
    let files = MapFiles(&options.files);
    let target_model_owned = if options.model.is_some() {
        options.model.clone()
    } else {
        spock_syntax::parse(source).ok().and_then(|f| spock_types::models(&f).into_iter().next())
    };
    let program =
        match spock_types::load_all_with(path, source, target_model_owned.as_deref(), &files) {
            Ok(program) => program,
            Err(diags) => {
                let text = diagnostics_text(&diags, path, source, &files);
                return serde_json::to_string(&serde_json::json!({
                    "ok": false,
                    "lints": Vec::<serde_json::Value>::new(),
                    "diagnostics": diagnostics_to_json(path, source, &files, &diags),
                    "text": text,
                }))
                .expect("lint error json");
            }
        };
    let lint_opts = EngineLintOptions {
        measure: options.measure,
        max_distinct: options.max_distinct.unwrap_or(50_000),
        no_search: options.no_search,
        root: None,
    };
    let report = run_lint(path, source, &program, &lint_opts);
    let mut val = lint_to_json(&report);
    if let Some(obj) = val.as_object_mut() {
        obj.insert("ok".to_owned(), serde_json::Value::Bool(true));
    }
    serde_json::to_string(&val).expect("lint json")
}

/// Persisted session frontier snapshot for Durable Object eviction/resume (issue #28).
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct FrontierSnapshot {
    pub version: u32,
    pub matched: usize,
    pub frontier: Vec<serde_json::Value>,
}

/// Incremental trace-checking session for JavaScript, Cloudflare Workers, and Durable Objects
/// (RFD0008, RFD0011, issue #28). Keeps the compiled model warm across `push` calls and exposes
/// [`TraceSession::frontier`] + [`TraceSession::reopen`] so a Durable Object can survive isolate
/// eviction without replaying its entire trace.
#[wasm_bindgen]
pub struct TraceSession {
    path: String,
    trace_path: String,
    source: String,
    files: BTreeMap<String, String>,
    program: Program,
    session: engine_trace::Session,
    text: bool,
    lines: Vec<u32>,
}

impl TraceSession {
    /// Native/shared constructor for [`TraceSession::open`].
    pub fn open_native(source: &str, options: &TraceOptions) -> Result<Self, String> {
        let path = options.path.as_deref().unwrap_or(SPEC).to_owned();
        let trace_path = options.trace_path.as_deref().unwrap_or(TRACE).to_owned();
        let model = options.model.as_deref();
        let files = MapFiles(&options.files);
        let program =
            spock_types::load_all_with(&path, source, model, &files).map_err(|diags| {
                let (msg, _) = first_error(&path, source, &files, &diags);
                msg.to_owned()
            })?;
        let engine = engine_trace::Options {
            max_states: options.max_states.unwrap_or(DEFAULT_SESSION_MAX_STATES),
            max_hidden: options.max_hidden,
        };
        let session = engine_trace::Session::open(&program, &engine).map_err(|out| match out {
            engine_trace::Outcome::Error { message, .. } => message,
            other => format!("failed to open trace session: {other:?}"),
        })?;
        Ok(Self {
            path,
            trace_path,
            source: source.to_owned(),
            files: options.files.clone(),
            program,
            session,
            text: options.text,
            lines: Vec::new(),
        })
    }

    /// Native/shared constructor for [`TraceSession::reopen`] from a persisted [`FrontierSnapshot`].
    pub fn reopen_native(
        source: &str,
        snapshot_json: &str,
        options: &TraceOptions,
    ) -> Result<Self, String> {
        let snap: FrontierSnapshot =
            serde_json::from_str(snapshot_json).map_err(|e| format!("the snapshot: {e}"))?;
        if snap.version != 1 {
            return Err(format!("unsupported frontier snapshot version {}", snap.version));
        }
        let path = options.path.as_deref().unwrap_or(SPEC).to_owned();
        let trace_path = options.trace_path.as_deref().unwrap_or(TRACE).to_owned();
        let model = options.model.as_deref();
        let files = MapFiles(&options.files);
        let program =
            spock_types::load_all_with(&path, source, model, &files).map_err(|diags| {
                let (msg, _) = first_error(&path, source, &files, &diags);
                msg.to_owned()
            })?;

        let mut frontier_states = Vec::with_capacity(snap.frontier.len());
        for (idx, state_val) in snap.frontier.iter().enumerate() {
            let line = serde_json::json!({ "state": state_val }).to_string();
            let parsed = spock_types::trace(&program, &trace_path, &line)
                .map_err(|diags| format!("frontier state {idx}: {}", diags[0].message))?;
            let ev = parsed
                .events
                .into_iter()
                .next()
                .ok_or_else(|| format!("frontier state {idx}: empty"))?;
            let fields = seen_to_concrete_fields(&ev.state, idx)?;
            frontier_states.push(State { action: None, args: Vec::new(), fields });
        }

        let engine = engine_trace::Options {
            max_states: options.max_states.unwrap_or(DEFAULT_SESSION_MAX_STATES),
            max_hidden: options.max_hidden,
        };
        let session = engine_trace::Session::open_from_frontier(
            &program,
            &engine,
            &frontier_states,
            snap.matched,
        )
        .map_err(|out| match out {
            engine_trace::Outcome::Error { message, .. } => message,
            other => format!("failed to reopen trace session: {other:?}"),
        })?;
        Ok(Self {
            path,
            trace_path,
            source: source.to_owned(),
            files: options.files.clone(),
            program,
            session,
            text: options.text,
            lines: Vec::new(),
        })
    }

    /// Native/shared implementation of [`TraceSession::push`].
    pub fn push_line(&mut self, event_line: &str) -> String {
        let line_no = (self.session.matched() + 1) as u32;
        let initial = self.session.matched() == 0;
        let ev = match spock_types::trace_json_event(
            &self.program,
            &self.trace_path,
            event_line,
            line_no,
            initial,
        ) {
            Ok(ev) => ev,
            Err(diag) => {
                let loc = Some(location(&self.trace_path, event_line, diag.span));
                let files = MapFiles(&self.files);
                let diags = [diag];
                let printed = self
                    .text
                    .then(|| diagnostics_text(&diags, &self.trace_path, event_line, &files));
                let report = with_text(
                    json::trace_error(
                        &self.path,
                        Some(&self.program.model.name),
                        &self.trace_path,
                        &diags[0].message,
                        loc,
                    ),
                    printed,
                );
                return format!("{{\"ok\":false,\"report\":{report}}}");
            }
        };
        let started = clock::Started::now();
        match self.session.push(&ev) {
            Ok(states) => {
                self.lines.push(line_no);
                serde_json::json!({
                    "ok": true,
                    "states": states,
                    "matched": self.session.matched(),
                })
                .to_string()
            }
            Err(mut report) => {
                report.elapsed = started.elapsed_or(report.elapsed);
                let mut lines = self.lines.clone();
                lines.push(line_no);
                let files = MapFiles(&self.files);
                let sources = Sources {
                    spec: &self.path,
                    source: &self.source,
                    program: &self.program,
                    files: &files,
                    color: false,
                };
                let loc = match &report.outcome {
                    engine_trace::Outcome::Error { span: Some(span), .. } => {
                        span_location(&sources, *span)
                    }
                    _ => None,
                };
                let report_json = json::trace_report(
                    &self.path,
                    &self.trace_path,
                    &self.program,
                    &lines,
                    &report,
                    loc,
                    None,
                    &[],
                );
                format!("{{\"ok\":false,\"report\":{report_json}}}")
            }
        }
    }

    /// Native/shared implementation of [`TraceSession::behavior`].
    pub fn behavior_json(&mut self) -> String {
        match self.session.behavior() {
            Ok(steps) => {
                let encoded: Vec<serde_json::Value> = steps
                    .iter()
                    .map(|m| json::trace_event_json(&self.program, &m.state, true))
                    .collect();
                serde_json::json!({
                    "ok": true,
                    "matched": self.session.matched(),
                    "behavior": encoded,
                })
                .to_string()
            }
            Err(outcome) => {
                let message = match outcome {
                    engine_trace::Outcome::Error { message, .. } => message,
                    other => format!("{other:?}"),
                };
                serde_json::json!({
                    "ok": false,
                    "error": message,
                })
                .to_string()
            }
        }
    }

    /// Native/shared implementation of [`TraceSession::frontier`].
    pub fn frontier_json(&self) -> String {
        let states: Vec<serde_json::Value> = self
            .session
            .frontier()
            .iter()
            .map(|st| json::state_json(&self.program, st, true))
            .collect();
        let snap =
            FrontierSnapshot { version: 1, matched: self.session.matched(), frontier: states };
        serde_json::to_string(&snap).expect("frontier snapshot JSON")
    }

    /// Native/shared matched count.
    pub fn matched_count(&self) -> usize {
        self.session.matched()
    }

    /// Native/shared reset.
    pub fn reset_native(&mut self) {
        self.session.reset();
        self.lines.clear();
    }
}

#[wasm_bindgen]
impl TraceSession {
    /// Opens an incremental trace session for `source` with `options` (JSON [`TraceOptions`]).
    #[wasm_bindgen(js_name = open)]
    pub fn open(
        #[wasm_bindgen(unchecked_param_type = "string")] source: JsValue,
        #[wasm_bindgen(unchecked_param_type = "string")] options: JsValue,
    ) -> Result<TraceSession, JsValue> {
        let _call = Call::enter().ok_or_else(refused)?;
        let source = string(&source, "the source")?;
        let options: TraceOptions =
            options_of(&string(&options, "the options")?).map_err(|m| spock_error(&m))?;
        Self::open_native(&source, &options).map_err(|m| spock_error(&m))
    }

    /// Reopens a trace session from a JSON snapshot previously returned by [`Self::frontier`].
    #[wasm_bindgen(js_name = reopen)]
    pub fn reopen(
        #[wasm_bindgen(unchecked_param_type = "string")] source: JsValue,
        #[wasm_bindgen(unchecked_param_type = "string")] snapshot: JsValue,
        #[wasm_bindgen(unchecked_param_type = "string")] options: JsValue,
    ) -> Result<TraceSession, JsValue> {
        let _call = Call::enter().ok_or_else(refused)?;
        let source = string(&source, "the source")?;
        let snapshot = string(&snapshot, "the snapshot")?;
        let options: TraceOptions =
            options_of(&string(&options, "the options")?).map_err(|m| spock_error(&m))?;
        Self::reopen_native(&source, &snapshot, &options).map_err(|m| spock_error(&m))
    }

    /// Pushes one JSONL event line into the session, returning JSON `{ ok, states, matched }` or
    /// `{ ok: false, report }` while leaving the session unchanged on refusal.
    #[wasm_bindgen(js_name = push)]
    pub fn push(
        &mut self,
        #[wasm_bindgen(unchecked_param_type = "string")] event: JsValue,
    ) -> Result<String, JsValue> {
        let _call = Call::enter().ok_or_else(refused)?;
        let event = string(&event, "the event")?;
        Ok(self.push_line(&event))
    }

    /// Returns one matching behavior from the session's current frontier as JSON.
    #[wasm_bindgen(js_name = behavior)]
    pub fn behavior(&mut self) -> Result<String, JsValue> {
        let _call = Call::enter().ok_or_else(refused)?;
        Ok(self.behavior_json())
    }

    /// Serializes the current candidate frontier as JSON for persistence across DO eviction.
    #[wasm_bindgen(js_name = frontier)]
    pub fn frontier(&self) -> Result<String, JsValue> {
        let _call = Call::enter().ok_or_else(refused)?;
        Ok(self.frontier_json())
    }

    /// Returns how many events have matched so far (including events before `reopen`).
    #[wasm_bindgen(js_name = matched)]
    pub fn matched(&self) -> Result<usize, JsValue> {
        let _call = Call::enter().ok_or_else(refused)?;
        Ok(self.matched_count())
    }

    /// Clears matched events and frontier states while keeping the compiled model warm.
    #[wasm_bindgen(js_name = reset)]
    pub fn reset(&mut self) -> Result<(), JsValue> {
        let _call = Call::enter().ok_or_else(refused)?;
        self.reset_native();
        Ok(())
    }
}

fn seen_to_concrete_fields(seen: &Seen, idx: usize) -> Result<Vec<Value>, String> {
    let parts = match seen {
        Seen::Fields(parts) => parts,
        Seen::Is(Value::Struct(_, values)) => return Ok(values.clone()),
        _ => return Err(format!("frontier state {idx} must be a complete state object")),
    };
    let mut out = Vec::with_capacity(parts.len());
    for (f_idx, part) in parts.iter().enumerate() {
        match part {
            Seen::Is(v) => out.push(v.clone()),
            _ => {
                return Err(format!(
                    "frontier state {idx} field {f_idx} must be a concrete value, not a wildcard"
                ));
            }
        }
    }
    Ok(out)
}

/// What `spock` prints for `diagnostics`, the errors of the file at `path`, without color.
fn diagnostics_text(
    diagnostics: &[Diagnostic],
    path: &str,
    source: &str,
    files: &dyn Files,
) -> String {
    spock_report::diagnostics_with(diagnostics, path, source, false, files)
}

/// `report`, a JSON object, with `text`, if there is one, as its last field: what the
/// `spock` command prints for the report.
fn with_text(report: String, text: Option<String>) -> String {
    let Some(text) = text else {
        return report;
    };
    let fields = report.trim_end().strip_suffix('}').expect("a report is a JSON object");
    let text = serde_json::to_string(&text).expect("a string is JSON");
    format!("{fields},\"text\":{text}}}")
}

/// A report's error, from the first of `diagnostics`: its message, and where it is.
fn first_error<'d>(
    path: &str,
    source: &str,
    files: &dyn Files,
    diagnostics: &'d [Diagnostic],
) -> (&'d str, Option<json::Location>) {
    let first = &diagnostics[0];
    let location = match &first.file {
        Some(file) if file != path => {
            files.read(file).ok().map(|text| location(file, &text, first.span))
        }
        _ => Some(location(path, source, first.span)),
    };
    (&first.message, location)
}

/// Where `span` is in the spec, for a report.
fn span_location(sources: &Sources, span: spock_ir::Span) -> Option<json::Location> {
    let (path, source) = sources.source(span)?;
    Some(location(&path, &source, Span { lo: span.lo, hi: span.hi }))
}

fn location(path: &str, source: &str, span: Span) -> json::Location {
    json::Location::at(path, source, span.lo)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn validate_and_lint_valid_and_invalid_specs() {
        let valid = r#"
type RM;
type RMState = | Working | Prepared | Committed | Aborted

struct State {
    rm_state: Map<RM, RMState>,
}

impl State {
    action init() -> State {
        State { rm_state: { rm -> Working for rm: RM } }
    }

    action prepare(self, rm: RM) -> State {
        require self.rm_state[rm] == Working;
        Self { ..self, rm_state: self.rm_state.update(rm, Prepared) }
    }

    action next(self) -> State {
        any rm: RM { self.prepare(rm) }
    }
}

model two_rms {
    type RM = {r1, r2};
    init = State::init;
    next = State::next;
    deadlock = false;
}
"#;
        let v: serde_json::Value =
            serde_json::from_str(&validate_report(valid, &ValidateOptions::default())).unwrap();
        assert_eq!(v["ok"], true);
        assert_eq!(v["model"], "two_rms");
        assert_eq!(v["models"], serde_json::json!(["two_rms"]));

        let l: serde_json::Value = serde_json::from_str(&lint_report(
            valid,
            &LintWasmOptions { no_search: false, ..Default::default() },
        ))
        .unwrap();
        assert_eq!(l["ok"], true);
        assert!(l["lints"].as_array().unwrap().iter().any(|x| x["code"] == "symmetry-undeclared"));

        let bad = "struct State { n: 0..4, }";
        let err: serde_json::Value = serde_json::from_str(&validate_report(
            bad,
            &ValidateOptions { text: true, ..Default::default() },
        ))
        .unwrap();
        assert_eq!(err["ok"], false);
        assert!(!err["diagnostics"].as_array().unwrap().is_empty());
    }

    #[test]
    fn a_call_that_never_returned_turns_away_every_call_after_it() {
        drop(Call::enter().expect("no call under way"));
        let call = Call::enter().expect("the last call returned");
        // As a trap leaves it: the call's frames are gone, and its guard never dropped.
        std::mem::forget(call);
        assert!(Call::enter().is_none(), "a call after one that never returned");
        assert!(Call::enter().is_none(), "a call after one that was turned away");
        CALLING.store(false, Ordering::Relaxed);
    }
}
