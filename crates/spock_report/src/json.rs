//! The reports `spock check --json` and `spock trace --json` print (RFD0003, The report).
//! Objects keep declared order: a state's fields are in the order the state struct declares
//! them.

use crate::show;
use std::collections::BTreeSet;

use serde::{Serialize, Serializer, ser::SerializeMap as _};
use spock_engine::{
    Ending, Outcome, Report, State, Value,
    trace::{self, Difference, Matched, Miss, Why},
};
use spock_ir::{Field, Program, Seen, Trace, Ty, Type, TypeDefKind, positional};
use spock_smt::{
    CtiReachability, DecodedState, Failure, ObligationKind, ProveOutcome, ProveReport,
    SymbolicOutcome, SymbolicReport, UnknownObligation,
};

/// Action, field, and stutter coverage observed on a conforming trace.
/// Fields missing from a specific logged trace line under a per-state observation gate (#46).
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct LineUnobserved {
    pub line: u32,
    pub fields: Vec<String>,
}

#[derive(Debug, Clone, Serialize)]
pub struct TraceCoverage {
    pub actions: Vec<String>,
    pub leaf_actions: Vec<String>,
    pub missing_actions: Vec<String>,
    pub observed_fields: Vec<String>,
    pub spec_fields: Vec<String>,
    pub missing_fields: Vec<String>,
    pub stutters: usize,
    /// Terminal-state completion status across all surviving final candidate states when the
    /// model declares a `terminal` predicate and the trace matched (issue #50).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub terminal: Option<trace::TerminalStatus>,
    /// Whether the trace ended with an explicit `{"end": true}` marker (issue #60).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub ended: Option<bool>,
    /// Selected state fields when `--observe-fields` projected the trace before checking (#53).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub observed_fields_projection: Option<Vec<String>>,
    /// Per-line missing required fields under `--require-all-fields-every-state` /
    /// `--require-fields-every-state` (#46).
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub unobserved_by_line: Vec<LineUnobserved>,
}

/// Field paths observed so far in a stream of accepted events.
/// The caller decides when a speculative observation becomes permanent.
pub struct ObservedFields<'p> {
    program: &'p Program,
    state_ty: Option<Ty>,
    paths: BTreeSet<String>,
}

impl<'p> ObservedFields<'p> {
    pub fn new(program: &'p Program) -> Self {
        let state_ty = program
            .tys
            .iter()
            .position(|t| *t == Type::Def(program.state))
            .map(|idx| Ty(idx as u32));
        Self { program, state_ty, paths: BTreeSet::new() }
    }

    pub fn record(&mut self, event: &spock_ir::Event) {
        if let Some(ty) = self.state_ty {
            collect_observed_paths(self.program, ty, "", &event.state, &mut self.paths);
        }
    }

    pub fn into_paths(self) -> BTreeSet<String> {
        self.paths
    }
}

impl TraceCoverage {
    /// What `behavior`, a behavior of `program`'s model that matches `trace`, covers: the
    /// actions its steps take, of those that can name a step, its stutters, and the fields
    /// of the state the trace's events saw.
    pub fn of(program: &Program, trace: &Trace, behavior: &[Matched]) -> TraceCoverage {
        let mut actions = BTreeSet::new();
        let mut stutters = 0usize;
        for (idx, step) in behavior.iter().enumerate() {
            if let Some(id) = step.state.action {
                actions.insert(program.actions[id.index()].name.clone());
            } else if idx > 0 {
                stutters += 1;
            }
        }
        let leaf_actions = spock_engine::trace::step_actions(program);
        let missing_actions =
            leaf_actions.iter().filter(|a| !actions.contains(*a)).cloned().collect();
        let spec_fields = state_field_paths(program);
        let mut fields = ObservedFields::new(program);
        for event in behavior.iter().filter_map(|step| step.event.and_then(|i| trace.events.get(i)))
        {
            fields.record(event);
        }
        let observed = fields.into_paths();
        let missing_fields =
            spec_fields.iter().filter(|f| !observed.contains(*f)).cloned().collect();
        TraceCoverage {
            actions: actions.into_iter().collect(),
            leaf_actions,
            missing_actions,
            observed_fields: observed.into_iter().collect(),
            spec_fields,
            missing_fields,
            stutters,
            terminal: None,
            ended: None,
            observed_fields_projection: None,
            unobserved_by_line: Vec::new(),
        }
    }

    /// Attaches terminal-state completion metadata from a trace report (issue #50).
    pub fn with_terminal(mut self, terminal: Option<trace::TerminalStatus>) -> Self {
        self.terminal = terminal;
        self
    }

    /// Attaches end-marker presence metadata from a parsed trace (issue #60).
    pub fn with_ended(mut self, ended: bool) -> Self {
        self.ended = Some(ended);
        self
    }

    /// Attaches the explicit `--observe-fields` projection list (issue #53).
    pub fn with_projection(mut self, fields: Vec<String>) -> Self {
        self.observed_fields_projection = Some(fields);
        self
    }

    /// Attaches per-line missing required fields (issue #46).
    pub fn with_unobserved_by_line(mut self, lines: Vec<LineUnobserved>) -> Self {
        self.unobserved_by_line = lines;
        self
    }

    /// Computes the union of action and field coverage across multiple independent traces of
    /// `program` (issue #52).
    pub fn union(
        program: &Program,
        coverages: &[TraceCoverage],
        projection: Option<Vec<String>>,
    ) -> TraceCoverage {
        let leaf_actions = spock_engine::trace::step_actions(program);
        let spec_fields = state_field_paths(program);
        let mut actions = BTreeSet::new();
        let mut observed_fields = BTreeSet::new();
        let mut stutters = 0usize;
        for cov in coverages {
            actions.extend(cov.actions.iter().cloned());
            observed_fields.extend(cov.observed_fields.iter().cloned());
            stutters = stutters.saturating_add(cov.stutters);
        }
        let missing_actions =
            leaf_actions.iter().filter(|a| !actions.contains(*a)).cloned().collect();
        let missing_fields =
            spec_fields.iter().filter(|f| !observed_fields.contains(*f)).cloned().collect();
        TraceCoverage {
            actions: actions.into_iter().collect(),
            leaf_actions,
            missing_actions,
            observed_fields: observed_fields.into_iter().collect(),
            spec_fields,
            missing_fields,
            stutters,
            terminal: None,
            ended: None,
            observed_fields_projection: projection,
            unobserved_by_line: Vec::new(),
        }
    }

    /// Counts only events in the matched prefix. As in [`TraceCoverage::of`],
    /// diverging or unvalidated trailing events do not contribute fields.
    pub fn of_matched(program: &Program, trace: &Trace, behavior: &[Matched]) -> TraceCoverage {
        Self::of(program, trace, behavior)
    }
}

/// Resolves user-supplied field selectors (exact leaf names like `p.a` or struct prefixes like
/// `p`) against `program`'s `State` fields. Returns canonical deduplicated leaf paths in spec
/// order, or an error naming the first unknown field.
pub fn resolve_state_fields(
    program: &Program,
    requested: &[String],
) -> Result<Vec<String>, String> {
    let spec_fields = state_field_paths(program);
    let mut selected = BTreeSet::new();
    for raw in requested {
        let name = raw.trim();
        if spec_fields.iter().any(|f| f == name) {
            selected.insert(name.to_owned());
            continue;
        }
        let prefix = format!("{name}.");
        let mut matched_prefix = false;
        for leaf in &spec_fields {
            if leaf.starts_with(&prefix) {
                selected.insert(leaf.clone());
                matched_prefix = true;
            }
        }
        if !matched_prefix {
            let valid =
                if spec_fields.is_empty() { "(none)".to_owned() } else { spec_fields.join(", ") };
            return Err(format!("unknown State field `{name}` (available: {valid})"));
        }
    }
    Ok(spec_fields.into_iter().filter(|f| selected.contains(f)).collect())
}

/// Checks every logged state in `trace` and returns lines missing any of `required_leaves`
/// (issue #46).
pub fn unobserved_fields_per_line(
    program: &Program,
    trace: &Trace,
    required_leaves: &[String],
) -> Vec<LineUnobserved> {
    if required_leaves.is_empty() {
        return Vec::new();
    }
    let Some(ty_idx) = program.tys.iter().position(|t| *t == Type::Def(program.state)) else {
        return Vec::new();
    };
    let state_ty = Ty(ty_idx as u32);
    let mut out = Vec::new();
    for ev in &trace.events {
        let mut line_observed = BTreeSet::new();
        collect_observed_paths(program, state_ty, "", &ev.state, &mut line_observed);
        let missing: Vec<String> =
            required_leaves.iter().filter(|f| !line_observed.contains(*f)).cloned().collect();
        if !missing.is_empty() {
            out.push(LineUnobserved { line: ev.line, fields: missing });
        }
    }
    out
}

/// Projects every event's observed `state` in `trace` down to `selected` fields (replacing all
/// unselected fields with [`Seen::Unknown`]) without altering actions, arguments, or line
/// numbers (issue #53). Returns the canonical kept leaf field paths.
pub fn project_trace_fields(
    program: &Program,
    trace: &mut Trace,
    selected: &[String],
) -> Result<Vec<String>, String> {
    let kept = resolve_state_fields(program, selected)?;
    let kept_set: BTreeSet<&str> = kept.iter().map(String::as_str).collect();
    let Some(ty_idx) = program.tys.iter().position(|t| *t == Type::Def(program.state)) else {
        return Ok(kept);
    };
    let state_ty = Ty(ty_idx as u32);
    for ev in &mut trace.events {
        prune_seen(program, state_ty, "", &mut ev.state, &kept_set);
    }
    Ok(kept)
}

fn prune_seen(program: &Program, ty: Ty, prefix: &str, seen: &mut Seen, kept: &BTreeSet<&str>) {
    if let Type::Def(id) = program.ty(ty)
        && let TypeDefKind::Struct(fields) = &program.def(*id).kind
        && !fields.is_empty()
    {
        if let Seen::Is(spock_ir::Value::Struct(_, vals)) = seen {
            let unpacked = vals.iter().cloned().map(Seen::Is).collect();
            *seen = Seen::Fields(unpacked);
        }
        if let Seen::Fields(parts) = seen {
            for (f, part) in fields.iter().zip(parts.iter_mut()) {
                let path =
                    if prefix.is_empty() { f.name.clone() } else { format!("{prefix}.{}", f.name) };
                if f.is_ghost() {
                    *part = Seen::Unknown;
                } else {
                    prune_seen(program, f.ty, &path, part, kept);
                }
            }
        }
        return;
    }
    if !prefix.is_empty() && !kept.contains(prefix) {
        *seen = Seen::Unknown;
    }
}

/// Lists every leaf field path on `State`, expanding nested structs as `p.a`, `p.b`
/// (while keeping empty structs and non-struct fields as a single entry).
pub fn state_field_paths(program: &Program) -> Vec<String> {
    fn walk(program: &Program, ty: Ty, prefix: &str, out: &mut Vec<String>) {
        if let Type::Def(id) = program.ty(ty)
            && let TypeDefKind::Struct(fields) = &program.def(*id).kind
            && !fields.is_empty()
        {
            for f in fields {
                if f.is_ghost() {
                    continue;
                }
                let path =
                    if prefix.is_empty() { f.name.clone() } else { format!("{prefix}.{}", f.name) };
                walk(program, f.ty, &path, out);
            }
            return;
        }
        if !prefix.is_empty() {
            out.push(prefix.to_owned());
        }
    }
    let mut out = Vec::new();
    if let TypeDefKind::Struct(fields) = &program.def(program.state).kind {
        for f in fields {
            if f.is_ghost() {
                continue;
            }
            walk(program, f.ty, &f.name, &mut out);
        }
    }
    out
}

fn seen_has_observation(seen: &Seen) -> bool {
    match seen {
        Seen::Unknown => false,
        Seen::Is(_) => true,
        Seen::Fields(parts) => parts.iter().any(seen_has_observation),
        Seen::Keys(entries) => entries.iter().any(|(_, v)| seen_has_observation(v)),
        Seen::Items(items) => items.iter().any(|(_, v)| seen_has_observation(v)),
    }
}

fn collect_observed_paths(
    program: &Program,
    ty: Ty,
    prefix: &str,
    seen: &Seen,
    out: &mut BTreeSet<String>,
) {
    match seen {
        Seen::Unknown => {}
        Seen::Is(_) => {
            if let Type::Def(id) = program.ty(ty)
                && let TypeDefKind::Struct(fields) = &program.def(*id).kind
                && !fields.is_empty()
            {
                for f in fields {
                    let path = if prefix.is_empty() {
                        f.name.clone()
                    } else {
                        format!("{prefix}.{}", f.name)
                    };
                    collect_observed_paths(program, f.ty, &path, seen, out);
                }
            } else if !prefix.is_empty() {
                out.insert(prefix.to_owned());
            }
        }
        Seen::Fields(parts) => {
            if let Type::Def(id) = program.ty(ty)
                && let TypeDefKind::Struct(fields) = &program.def(*id).kind
                && !fields.is_empty()
            {
                for (f, part) in fields.iter().zip(parts) {
                    let path = if prefix.is_empty() {
                        f.name.clone()
                    } else {
                        format!("{prefix}.{}", f.name)
                    };
                    collect_observed_paths(program, f.ty, &path, part, out);
                }
            } else if !prefix.is_empty() && seen_has_observation(seen) {
                out.insert(prefix.to_owned());
            }
        }
        Seen::Keys(_) | Seen::Items(_) => {
            if !prefix.is_empty() && seen_has_observation(seen) {
                out.insert(prefix.to_owned());
            }
        }
    }
}

/// Where an error is: a file, and a 1-based line and column.
#[derive(Clone, Debug, Serialize)]
pub struct Location {
    pub file: String,
    pub line: usize,
    pub column: usize,
}

impl Location {
    /// Where the byte `lo` of `source`, the text of the file at `path`, is.
    pub fn at(path: &str, source: &str, lo: u32) -> Location {
        let (line, column) = spock_syntax::line_col(source, lo);
        Location { file: path.to_owned(), line, column }
    }
}

/// How a suite graded one model's actual report: what the model's `expect` asked for, whether
/// the actual outcome met it, and whether the case passed under the run's grading (RFD0021).
/// It is written next to the actual report's fields and never changes them.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Assessment {
    /// The model's expectation, as `expect = ..;` writes it; null when the model didn't load.
    pub expected: Option<String>,
    /// Whether the actual outcome is a complete answer that meets `expected`.
    pub expectation_matched: bool,
    /// Whether the case passed: `expectation_matched`, or with `--ignore-expect`, a successful
    /// actual outcome.
    pub passed: bool,
}

#[derive(Serialize)]
struct Json<'a> {
    version: u32,
    spec: &'a str,
    model: Option<&'a str>,
    outcome: Kind<'a>,
    distinct: u64,
    generated: u64,
    depth: u32,
    seconds: f64,
    unchecked: &'a [String],
    trace: Vec<Step<'a>>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    witnesses: Vec<ReachabilityWitness<'a>>,
    /// A branching prefix or an initial state outside a probability region is not a violating run.
    #[serde(skip_serializing_if = "Option::is_none")]
    trace_kind: Option<&'static str>,
    /// For a temporal property's violation by a behavior: the index in `trace` of the state
    /// the last state steps back to forever.
    #[serde(skip_serializing_if = "Option::is_none")]
    back_to: Option<usize>,
    /// The action and arguments of that step, unless it is a stutter.
    #[serde(skip_serializing_if = "Option::is_none")]
    back_step: Option<BackStep<'a>>,
    #[serde(flatten, skip_serializing_if = "Option::is_none")]
    assessment: Option<&'a Assessment>,
}

#[derive(Serialize)]
struct ReachabilityWitness<'a> {
    name: &'a str,
    kind: spock_engine::WitnessKind,
    trace: Vec<Step<'a>>,
}

#[derive(Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
enum Kind<'a> {
    Skipped {
        reason: &'a str,
    },
    Ok,
    /// TLA+'s `ASSUME`.
    Assumption {
        name: &'a str,
    },
    Invariant {
        name: &'a str,
    },
    Contract {
        name: &'a str,
        clause: &'static str,
        args: Vec<JsonValue<'a>>,
        #[serde(skip_serializing_if = "Option::is_none")]
        result: Option<JsonValue<'a>>,
        location: Option<Location>,
    },
    StepProperty {
        name: &'a str,
    },
    /// A temporal property.
    Property {
        name: &'a str,
    },
    Deadlock,
    Error {
        message: &'a str,
        location: Option<Location>,
    },
}

/// The report of a check that ran.
pub fn report(
    spec: &str,
    program: &Program,
    report: &Report,
    location: Option<Location>,
) -> String {
    report_assessed(spec, program, report, location, None)
}

/// [`report`], with how a suite graded it written next to the actual outcome.
pub fn report_assessed(
    spec: &str,
    program: &Program,
    report: &Report,
    location: Option<Location>,
    assessment: Option<&Assessment>,
) -> String {
    let outcome = match &report.outcome {
        Outcome::Ok => Kind::Ok,
        Outcome::AssumptionViolated { name } => Kind::Assumption { name },
        Outcome::InvariantViolated { name, .. } => Kind::Invariant { name },
        Outcome::ContractViolated { name, post, args, result, .. } => Kind::Contract {
            name,
            clause: if *post { "ensures" } else { "requires" },
            args: each(program, args).collect(),
            result: result.as_ref().map(|value| JsonValue { program, value }),
            location,
        },
        Outcome::PropertyViolated { name, .. } => Kind::StepProperty { name },
        Outcome::TemporalViolated { name, .. } => Kind::Property { name },
        Outcome::Deadlock { .. } => Kind::Deadlock,
        Outcome::Error { message, .. } => Kind::Error { message, location },
    };
    let (back_to, back_step) = match &report.outcome {
        Outcome::TemporalViolated { trace, ending, .. } => {
            let step = match ending {
                Ending::Back { step, .. } => Some(BackStep { program, state: step }),
                Ending::Branch | Ending::Probability | Ending::Prefix | Ending::Stutters => None,
            };
            (ending.back_to(trace.len()), step)
        }
        _ => (None, None),
    };
    let json = Json {
        version: 1,
        spec,
        model: Some(&program.model.name),
        outcome,
        distinct: report.distinct,
        generated: report.generated,
        depth: report.depth,
        seconds: report.elapsed.as_secs_f64(),
        unchecked: &report.unchecked,
        trace: report.outcome.trace().iter().map(|state| Step { program, state }).collect(),
        witnesses: report
            .witnesses
            .iter()
            .map(|w| ReachabilityWitness {
                name: &w.name,
                kind: w.kind,
                trace: w.trace.iter().map(|state| Step { program, state }).collect(),
            })
            .collect(),
        trace_kind: match report.outcome {
            Outcome::TemporalViolated { ending: Ending::Branch, .. } => Some("branching_prefix"),
            Outcome::TemporalViolated { ending: Ending::Probability, .. } => {
                Some("probability_initial")
            }
            _ => None,
        },
        back_to,
        back_step,
        assessment,
    };
    to_string(&json)
}

/// A selected model explicitly excluded from search. There are no engine
/// statistics or traces for it.
pub fn skipped(spec: &str, model: Option<&str>, assessment: Option<&Assessment>) -> String {
    #[derive(Serialize)]
    struct Skipped<'a> {
        version: u32,
        spec: &'a str,
        model: Option<&'a str>,
        outcome: Kind<'a>,
        #[serde(flatten, skip_serializing_if = "Option::is_none")]
        assessment: Option<&'a Assessment>,
    }
    to_string(&Skipped {
        version: 1,
        spec,
        model,
        outcome: Kind::Skipped { reason: "check = false" },
        assessment,
    })
}

/// One line, or indented for a terminal.
fn to_string(json: &impl Serialize) -> String {
    use std::io::IsTerminal as _;
    let text = if std::io::stdout().is_terminal() {
        serde_json::to_string_pretty(json)
    } else {
        serde_json::to_string(json)
    };
    text.expect("a report is JSON")
}

/// The report of a check that couldn't run, since the spec has an error.
pub fn spec_error(
    spec: &str,
    model: Option<&str>,
    message: &str,
    location: Option<Location>,
) -> String {
    spec_error_assessed(spec, model, message, location, None)
}

/// [`spec_error`], with how a suite graded it.
pub fn spec_error_assessed(
    spec: &str,
    model: Option<&str>,
    message: &str,
    location: Option<Location>,
    assessment: Option<&Assessment>,
) -> String {
    let json = Json {
        version: 1,
        spec,
        model,
        outcome: Kind::Error { message, location },
        distinct: 0,
        generated: 0,
        depth: 0,
        seconds: 0.0,
        unchecked: &[],
        trace: Vec::new(),
        trace_kind: None,
        witnesses: Vec::new(),
        back_to: None,
        back_step: None,
        assessment,
    };
    to_string(&json)
}

/// The step back of a behavior that loops: its action and arguments.
struct BackStep<'a> {
    program: &'a Program,
    state: &'a State,
}

impl Serialize for BackStep<'_> {
    fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        let program = self.program;
        let action = self.state.action.map(|id| program.actions[id.index()].name.as_str());
        let args: Vec<JsonValue> = each(program, &self.state.args).collect();
        let mut map = s.serialize_map(Some(2))?;
        map.serialize_entry("action", &action)?;
        map.serialize_entry("args", &args)?;
        map.end()
    }
}

/// A step of a trace, and the action that reached it.
struct Step<'a> {
    program: &'a Program,
    state: &'a State,
}

fn decoded_state(s: &DecodedState) -> State {
    State { action: s.action, args: s.args.clone(), fields: s.fields.clone() }
}

/// The report of `spock check --symbolic --json`.
pub fn symbolic_report(
    spec: &str,
    program: &Program,
    report: &SymbolicReport,
    location: Option<Location>,
) -> String {
    symbolic_report_assessed(spec, program, report, location, None)
}

/// [`symbolic_report`], with how a suite graded it.
pub fn symbolic_report_assessed(
    spec: &str,
    program: &Program,
    report: &SymbolicReport,
    location: Option<Location>,
    assessment: Option<&Assessment>,
) -> String {
    #[derive(Serialize)]
    #[serde(tag = "kind", rename_all = "snake_case")]
    enum SymKind<'a> {
        Ok,
        Assumption { name: &'a str },
        Invariant { name: &'a str },
        Contract { name: &'a str, clause: &'static str, location: Option<Location> },
        StepProperty { name: &'a str },
        Unknown { depth: usize, reason: &'a str },
        Error { message: &'a str, location: Option<Location> },
    }
    #[derive(Serialize)]
    struct SymJson<'a> {
        version: u32,
        mode: &'static str,
        spec: &'a str,
        model: &'a str,
        outcome: SymKind<'a>,
        depth_checked: usize,
        seconds: f64,
        unchecked: Vec<String>,
        trace: Vec<Step<'a>>,
        #[serde(skip_serializing_if = "Option::is_none")]
        trace_decode_error: Option<&'a str>,
        #[serde(flatten, skip_serializing_if = "Option::is_none")]
        assessment: Option<&'a Assessment>,
    }
    let (outcome, states): (SymKind<'_>, Vec<State>) = match &report.outcome {
        SymbolicOutcome::Ok => (SymKind::Ok, Vec::new()),
        SymbolicOutcome::AssumptionViolated { name } => (SymKind::Assumption { name }, Vec::new()),
        SymbolicOutcome::InvariantViolated { name, trace } => {
            (SymKind::Invariant { name }, trace.iter().map(decoded_state).collect())
        }
        SymbolicOutcome::ContractViolated { name, post, trace, .. } => (
            SymKind::Contract {
                name,
                clause: if *post { "ensures" } else { "requires" },
                location,
            },
            trace.iter().map(decoded_state).collect(),
        ),
        SymbolicOutcome::PropertyViolated { name, trace } => {
            (SymKind::StepProperty { name }, trace.iter().map(decoded_state).collect())
        }
        SymbolicOutcome::Unknown { depth, reason } => {
            (SymKind::Unknown { depth: *depth, reason }, Vec::new())
        }
        SymbolicOutcome::Error { message, trace, .. } => {
            (SymKind::Error { message, location }, trace.iter().map(decoded_state).collect())
        }
    };
    let trace = states.iter().map(|state| Step { program, state }).collect();
    to_string(&SymJson {
        version: 1,
        mode: "symbolic",
        spec,
        model: &program.model.name,
        outcome,
        depth_checked: report.depth_checked,
        seconds: report.elapsed.as_secs_f64(),
        unchecked: crate::symbolic_unchecked(program, report),
        trace,
        trace_decode_error: report.trace_decode_error.as_deref(),
        assessment,
    })
}

#[derive(Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
enum ProveKind<'a> {
    Proved,
    Failed,
    Unknown,
    Aborted { reason: spock_smt::AbortReason },
    Error { message: &'a str, location: Option<Location> },
}

#[derive(Serialize)]
struct ProveJson<'a> {
    version: u32,
    spec: &'a str,
    model: Option<&'a str>,
    outcome: ProveKind<'a>,
    obligations: usize,
    proved: usize,
    failed: usize,
    unknown: usize,
    seconds: f64,
    unchecked: Vec<String>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    failures: Vec<JsonFailure<'a>>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    unknowns: Vec<JsonUnknown<'a>>,
    #[serde(flatten, skip_serializing_if = "Option::is_none")]
    assessment: Option<&'a Assessment>,
}

#[derive(Serialize)]
struct JsonFailure<'a> {
    kind: &'static str,
    label: &'a str,
    action: Option<&'a str>,
    target: &'a str,
    #[serde(skip_serializing_if = "Option::is_none")]
    pre: Option<OwnedStep<'a>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    post: Option<OwnedStep<'a>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    decode_error: Option<&'a str>,
    #[serde(skip_serializing_if = "Option::is_none")]
    reachability: Option<JsonReachability<'a>>,
}

#[derive(Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
enum JsonReachability<'a> {
    Reachable { steps: usize, witness: Vec<OwnedStep<'a>> },
    Unreachable { depth: usize },
}

#[derive(Serialize)]
struct JsonUnknown<'a> {
    kind: &'static str,
    label: &'a str,
    reason: &'a str,
}

struct OwnedStep<'a> {
    program: &'a Program,
    state: State,
}

impl Serialize for OwnedStep<'_> {
    fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        Step { program: self.program, state: &self.state }.serialize(s)
    }
}

fn obligation_kind(k: ObligationKind) -> &'static str {
    match k {
        ObligationKind::Vacuity => "vacuity",
        ObligationKind::InitType => "init_type",
        ObligationKind::InitInductive => "init_inductive",
        ObligationKind::InitProperty => "init_property",
        ObligationKind::StepType => "step_type",
        ObligationKind::StepInductive => "step_inductive",
        ObligationKind::SafetyInvariant => "safety_invariant",
        ObligationKind::StepProperty => "step_property",
        ObligationKind::WellDefined => "well_defined",
    }
}

/// The report of `spock prove --json` when the spec failed to load.
pub fn prove_error(
    spec: &str,
    model: Option<&str>,
    message: &str,
    location: Option<Location>,
) -> String {
    prove_error_assessed(spec, model, message, location, None)
}

/// [`prove_error`], with how a suite graded it.
pub fn prove_error_assessed(
    spec: &str,
    model: Option<&str>,
    message: &str,
    location: Option<Location>,
    assessment: Option<&Assessment>,
) -> String {
    to_string(&ProveJson {
        version: 1,
        spec,
        model,
        outcome: ProveKind::Error { message, location },
        obligations: 0,
        proved: 0,
        failed: 0,
        unknown: 0,
        seconds: 0.0,
        unchecked: Vec::new(),
        failures: Vec::new(),
        unknowns: Vec::new(),
        assessment,
    })
}

/// The report of `spock prove --json`.
pub fn prove_report(
    spec: &str,
    program: &Program,
    report: &ProveReport,
    triage: &[Option<CtiReachability>],
    location: Option<Location>,
) -> String {
    prove_report_assessed(spec, program, report, triage, location, None)
}

/// [`prove_report`], with how a suite graded it.
pub fn prove_report_assessed(
    spec: &str,
    program: &Program,
    report: &ProveReport,
    triage: &[Option<CtiReachability>],
    location: Option<Location>,
    assessment: Option<&Assessment>,
) -> String {
    fn map_unknowns(us: &[UnknownObligation]) -> Vec<JsonUnknown<'_>> {
        us.iter()
            .map(|u| JsonUnknown {
                kind: obligation_kind(u.kind),
                label: &u.label,
                reason: &u.reason,
            })
            .collect()
    }
    let mut failures = Vec::new();
    let mut unknowns = map_unknowns(&report.unknowns);
    let outcome = match &report.outcome {
        ProveOutcome::Proved => ProveKind::Proved,
        ProveOutcome::Failed { failures: fs } => {
            failures = fs
                .iter()
                .enumerate()
                .map(|(i, f): (usize, &Failure)| {
                    let reachability = triage.get(i).and_then(Option::as_ref).map(|r| match r {
                        CtiReachability::Reachable { witness } => JsonReachability::Reachable {
                            steps: witness.len().saturating_sub(1),
                            witness: witness
                                .iter()
                                .map(|s| OwnedStep { program, state: decoded_state(s) })
                                .collect(),
                        },
                        CtiReachability::Unreachable { depth } => {
                            JsonReachability::Unreachable { depth: *depth }
                        }
                    });
                    JsonFailure {
                        kind: obligation_kind(f.kind),
                        label: &f.label,
                        action: f.action.map(|id| program.actions[id.index()].name.as_str()),
                        target: &f.target,
                        pre: f
                            .cti
                            .pre
                            .as_ref()
                            .map(|s| OwnedStep { program, state: decoded_state(s) }),
                        post: f
                            .cti
                            .post
                            .as_ref()
                            .map(|s| OwnedStep { program, state: decoded_state(s) }),
                        decode_error: f.cti.decode_error.as_deref(),
                        reachability,
                    }
                })
                .collect();
            ProveKind::Failed
        }
        ProveOutcome::Unknown { unknowns: us } => {
            if unknowns.is_empty() {
                unknowns = map_unknowns(us);
            }
            ProveKind::Unknown
        }
        ProveOutcome::Aborted { reason } => ProveKind::Aborted { reason: *reason },
        ProveOutcome::Error { message, .. } => ProveKind::Error { message, location },
    };
    to_string(&ProveJson {
        version: 1,
        spec,
        model: Some(&program.model.name),
        outcome,
        obligations: report.obligations,
        proved: report.proved,
        failed: report.failed,
        unknown: report.unknown,
        seconds: report.elapsed.as_secs_f64(),
        unchecked: crate::prove_unchecked(program, report),
        failures,
        unknowns,
        assessment,
    })
}

impl Serialize for Step<'_> {
    fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        let mut map = s.serialize_map(Some(3))?;
        step_entries::<S>(&mut map, self.program, self.state)?;
        map.end()
    }
}

/// A step's `action`, `args` and `state`.
fn step_entries<S: Serializer>(
    map: &mut S::SerializeMap,
    program: &Program,
    state: &State,
) -> Result<(), S::Error> {
    let action = state.action.map(|id| program.actions[id.index()].name.as_str());
    let args: Vec<JsonValue> = each(program, &state.args).collect();
    map.serialize_entry("action", &action)?;
    map.serialize_entry("args", &args)?;
    let fields = Fields { program, fields: program.state_fields(), values: &state.fields };
    map.serialize_entry("state", &fields)
}

struct Fields<'a> {
    program: &'a Program,
    fields: &'a [Field],
    values: &'a [Value],
}

impl Serialize for Fields<'_> {
    fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        let mut map = s.serialize_map(Some(self.values.len()))?;
        for (f, v) in self.fields.iter().zip(self.values) {
            map.serialize_entry(&f.name, &JsonValue { program: self.program, value: v })?;
        }
        map.end()
    }
}

/// A value as serde writes the Rust type it would be: a struct is an object, a tuple, a set or
/// a sequence an array, a map an array of `[key, value]`, an atom or a constructor without
/// fields its name, and a constructor with fields `{ "Name": payload }`. Fixed-width
/// integers use their tagged decimal-string wire format, not a JSON number.
/// Encode a concrete value with the existing trace wire format, including typed words.
pub fn value_json(program: &Program, value: &Value) -> serde_json::Value {
    serde_json::to_value(JsonValue { program, value }).expect("a value is JSON")
}

/// Encode a concrete [`State`] as a JSON object mapping each `State` field name to its wire value.
/// When `include_ghost` is false, `#field` ghost state fields are omitted so generated traces
/// match real-world implementation observations.
pub fn state_json(
    program: &Program,
    state: &spock_engine::State,
    include_ghost: bool,
) -> serde_json::Value {
    let mut map = serde_json::Map::new();
    for (field, value) in program.state_fields().iter().zip(&state.fields) {
        if field.is_ghost() && !include_ghost {
            continue;
        }
        map.insert(field.name.clone(), value_json(program, value));
    }
    serde_json::Value::Object(map)
}

/// Encode a single trace event (`{"action": ..., "args": [...], "state": {...}}`) in Spock's
/// canonical NDJSON trace format (RFD0008).
pub fn trace_event_json(
    program: &Program,
    state: &spock_engine::State,
    include_ghost: bool,
) -> serde_json::Value {
    let mut obj = serde_json::Map::new();
    if let Some(action_id) = state.action {
        let name = program
            .actions
            .get(action_id.index())
            .map(|a| a.name.clone())
            .unwrap_or_else(|| format!("action_{}", action_id.0));
        obj.insert("action".into(), serde_json::Value::String(name));
        if !state.args.is_empty() {
            let args: Vec<serde_json::Value> =
                state.args.iter().map(|v| value_json(program, v)).collect();
            obj.insert("args".into(), serde_json::Value::Array(args));
        }
    } else {
        let init_name = program
            .actions
            .get(program.model.init.index())
            .map(|a| a.name.clone())
            .unwrap_or_else(|| "init".into());
        obj.insert("action".into(), serde_json::Value::String(init_name));
    }
    obj.insert("state".into(), state_json(program, state, include_ghost));
    serde_json::Value::Object(obj)
}

/// Encode a single input-only trace step (`{"action": ..., "args": [...]}`) with no `"state"`
/// field, keeping predicted model state out of real system replay/observation paths (issues #37, #39).
pub fn trace_input_json(program: &Program, action_name: &str, args: &[Value]) -> serde_json::Value {
    let mut obj = serde_json::Map::new();
    obj.insert("action".into(), serde_json::Value::String(action_name.to_owned()));
    let encoded_args: Vec<serde_json::Value> =
        args.iter().map(|v| value_json(program, v)).collect();
    obj.insert("args".into(), serde_json::Value::Array(encoded_args));
    serde_json::Value::Object(obj)
}

struct JsonValue<'a> {
    program: &'a Program,
    value: &'a Value,
}

impl Serialize for JsonValue<'_> {
    fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        let program = self.program;
        match self.value {
            Value::Bool(b) => s.serialize_bool(*b),
            Value::Int(n) => s.serialize_i64(*n),
            Value::BitVec(bits) => bits.serialize(s),
            Value::Float(f) => {
                if f.is_nan() {
                    s.serialize_str("NaN")
                } else if f.is_infinite() {
                    s.serialize_str(if f.to_f64().is_sign_negative() {
                        "-Infinity"
                    } else {
                        "Infinity"
                    })
                } else {
                    s.serialize_f64(f.to_f64())
                }
            }
            Value::Char(c) => s.serialize_str(&c.to_string()),
            Value::Rational(r) => s.serialize_str(&r.to_string()),
            Value::String(text) => s.serialize_str(text),
            Value::Atom(ty, index) => {
                let def = program.def(*ty);
                match &def.kind {
                    TypeDefKind::Atoms(atoms) => s.serialize_str(&atoms[*index as usize]),
                    TypeDefKind::Abstract => {
                        s.serialize_str(&spock_ir::abstract_atom(&def.name, *index))
                    }
                    _ => s.serialize_u32(*index),
                }
            }
            Value::Struct(ty, values) => match &program.def(*ty).kind {
                TypeDefKind::Struct(fields) => Fields { program, fields, values }.serialize(s),
                _ => s.collect_seq(each(program, values)),
            },
            Value::Ctor(ty, index, values) => {
                let TypeDefKind::Variant(ctors) = &program.def(*ty).kind else {
                    return s.collect_seq(each(program, values));
                };
                let ctor = &ctors[*index as usize];
                if values.is_empty() {
                    return s.serialize_str(&ctor.name);
                }
                let mut map = s.serialize_map(Some(1))?;
                match values.as_slice() {
                    [value] if positional(&ctor.fields) => {
                        map.serialize_entry(&ctor.name, &JsonValue { program, value })?
                    }
                    _ if positional(&ctor.fields) => {
                        map.serialize_entry(&ctor.name, &each(program, values).collect::<Vec<_>>())?
                    }
                    _ => map.serialize_entry(
                        &ctor.name,
                        &Fields { program, fields: &ctor.fields, values },
                    )?,
                }
                map.end()
            }
            Value::Tuple(items) | Value::Set(items) | Value::Seq(items) => {
                s.collect_seq(each(program, items))
            }
            Value::Map(pairs) => {
                s.collect_seq(pairs.iter().map(|(k, v)| {
                    (JsonValue { program, value: k }, JsonValue { program, value: v })
                }))
            }
        }
    }
}

fn each<'a>(program: &'a Program, values: &'a [Value]) -> impl Iterator<Item = JsonValue<'a>> {
    values.iter().map(move |value| JsonValue { program, value })
}

/// The report of `spock trace`: whether a behavior of the model matches the trace.
#[derive(Serialize)]
struct TraceJson<'a> {
    version: u32,
    spec: &'a str,
    model: Option<&'a str>,
    trace: &'a str,
    outcome: TraceKind<'a>,
    /// The trace's states.
    states: usize,
    /// How many of them, from the first, a behavior matches.
    matched: usize,
    /// The most states the run could have been in at one of them.
    most: usize,
    generated: u64,
    seconds: f64,
    /// A behavior that matches the trace, or the states `matched` of it.
    behavior: Vec<MatchedStep<'a>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    coverage: Option<&'a TraceCoverage>,
}

#[derive(Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
enum TraceKind<'a> {
    Matches,
    Coverage {
        errors: &'a [String],
    },
    Invariant {
        name: &'a str,
        line: u32,
    },
    StepProperty {
        name: &'a str,
        line: u32,
    },
    /// No behavior matches the trace's state at `line`.
    Diverges {
        line: u32,
        misses: Vec<MissJson<'a>>,
    },
    Error {
        message: &'a str,
        location: Option<Location>,
        /// The line of the trace the check had got to.
        line: Option<u32>,
    },
}

/// What `spock trace` reports of a check that ran. `lines` are the lines of the trace's states.
#[allow(clippy::too_many_arguments)]
pub fn trace_report(
    spec: &str,
    path: &str,
    program: &Program,
    lines: &[u32],
    report: &trace::Report,
    location: Option<Location>,
    coverage: Option<&TraceCoverage>,
    coverage_errors: &[String],
) -> String {
    let line = |event: usize| lines[event];
    let (outcome, behavior) = match &report.outcome {
        trace::Outcome::Matches { behavior } if !coverage_errors.is_empty() => {
            (TraceKind::Coverage { errors: coverage_errors }, behavior)
        }
        trace::Outcome::Matches { behavior } => (TraceKind::Matches, behavior),
        trace::Outcome::InvariantViolated { name, at, behavior } => {
            (TraceKind::Invariant { name, line: line(*at) }, behavior)
        }
        trace::Outcome::PropertyViolated { name, at, behavior } => {
            (TraceKind::StepProperty { name, line: line(*at) }, behavior)
        }
        trace::Outcome::Diverges { at, behavior, misses } => {
            let misses = misses.iter().map(|miss| MissJson { program, miss }).collect();
            (TraceKind::Diverges { line: line(*at), misses }, behavior)
        }
        trace::Outcome::Error { message, at, behavior, .. } => {
            (TraceKind::Error { message, location, line: at.map(line) }, behavior)
        }
    };
    let json = TraceJson {
        version: 1,
        spec,
        model: Some(&program.model.name),
        trace: path,
        outcome,
        states: lines.len(),
        matched: report.matched,
        most: report.most,
        generated: report.generated,
        seconds: report.elapsed.as_secs_f64(),
        behavior: behavior
            .iter()
            .map(|matched| MatchedStep { program, line: matched.event.map(line), matched })
            .collect(),
        coverage,
    };
    to_string(&json)
}

/// What `spock trace` reports when it can't check: the spec or the trace has an error.
pub fn trace_error(
    spec: &str,
    model: Option<&str>,
    path: &str,
    message: &str,
    location: Option<Location>,
) -> String {
    let json = TraceJson {
        version: 1,
        spec,
        model,
        trace: path,
        outcome: TraceKind::Error { message, location, line: None },
        states: 0,
        matched: 0,
        most: 0,
        generated: 0,
        seconds: 0.0,
        behavior: Vec::new(),
        coverage: None,
    };
    to_string(&json)
}

/// A state of a behavior that matches a trace: the trace's line it matches, or null after a
/// hidden step, then the step as `--json`'s traces write it.
struct MatchedStep<'a> {
    program: &'a Program,
    line: Option<u32>,
    matched: &'a Matched,
}

impl Serialize for MatchedStep<'_> {
    fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        let mut map = s.serialize_map(Some(4))?;
        map.serialize_entry("line", &self.line)?;
        step_entries::<S>(&mut map, self.program, &self.matched.state)?;
        map.end()
    }
}

/// Why the step fails from one of the states the run could be in: `from` it, null at the
/// first line, and `why`.
struct MissJson<'a> {
    program: &'a Program,
    miss: &'a Miss,
}

impl Serialize for MissJson<'_> {
    fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        let program = self.program;
        let mut map = s.serialize_map(Some(2))?;
        let from = self.miss.from.as_ref().map(|state| Step { program, state });
        map.serialize_entry("from", &from)?;
        map.serialize_entry("why", &WhyJson { program, why: &self.miss.why })?;
        map.end()
    }
}

/// `{"kind": "not_enabled"}`, `{"kind": "arguments", "arguments": [[..], ..]}`, or
/// `{"kind": "differs", "step": .., "differences": [..]}`, whose step is null for a stutter.
struct WhyJson<'a> {
    program: &'a Program,
    why: &'a Why,
}

impl Serialize for WhyJson<'_> {
    fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        let program = self.program;
        let mut map = s.serialize_map(None)?;
        match self.why {
            Why::NotEnabled => map.serialize_entry("kind", "not_enabled")?,
            Why::Arguments(lists) => {
                map.serialize_entry("kind", "arguments")?;
                let lists: Vec<Vec<JsonValue>> =
                    lists.iter().map(|args| each(program, args).collect()).collect();
                map.serialize_entry("arguments", &lists)?;
            }
            Why::Differs { step, differences, candidates, allowed } => {
                map.serialize_entry("kind", "differs")?;
                map.serialize_entry("step", &step.as_ref().map(|state| Step { program, state }))?;
                let differences: Vec<DifferenceJson> = differences
                    .iter()
                    .map(|difference| DifferenceJson { program, difference })
                    .collect();
                map.serialize_entry("differences", &differences)?;
                if *candidates > 1 {
                    map.serialize_entry("candidates", candidates)?;
                }
                if !allowed.is_empty() {
                    let allowed: Vec<JsonValue> =
                        allowed.iter().map(|value| JsonValue { program, value }).collect();
                    map.serialize_entry("allowed", &allowed)?;
                }
            }
        }
        map.end()
    }
}

/// `{"path": "pc[a]", "seen": .., "spec": ..}`: the path as a trace's key writes it, what the
/// line saw there (null when it saw only parts), and what the spec has (null when its map or
/// sequence has nothing there).
struct DifferenceJson<'a> {
    program: &'a Program,
    difference: &'a Difference,
}

impl Serialize for DifferenceJson<'_> {
    fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        let (program, difference) = (self.program, self.difference);
        let mut map = s.serialize_map(Some(3))?;
        map.serialize_entry("path", &show::path(program, &difference.path))?;
        let seen = difference.seen.as_ref().map(|value| JsonValue { program, value });
        let spec = difference.spec.as_ref().map(|value| JsonValue { program, value });
        map.serialize_entry("seen", &seen)?;
        map.serialize_entry("spec", &spec)?;
        map.end()
    }
}
