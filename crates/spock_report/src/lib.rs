//! What spock prints for people: the report of a check (RFD0001), the report of a trace's
//! check (RFD0008), and the values, behaviors and errors in them. The `spock` command prints
//! these, and spock_trace's rejections are these, so a test that checks a trace fails with
//! what `spock trace` would print. [`json`] is the same reports for programs, as
//! `spock check --json` and the wasm module (RFD0011) give them.

pub mod json;
pub mod quote;
pub mod show;
mod smt;
mod style;
mod trace;

use spock_engine::{Ending, Outcome, Report};
use spock_ir::Program;
use spock_syntax::{Diagnostic, Span};

pub use smt::{
    prove, prove_unchecked, prove_with_triage, smt_unchecked, symbolic, symbolic_unchecked,
    temporal_proof_candidate,
};
pub use spock_syntax::{Disk, Files};
pub use trace::{TraceFile, trace};

/// The spec a report is about, and how to print it.
pub struct Sources<'a> {
    /// The path of the spec checked, and its text. The files it uses are read through `files`
    /// when an error is in one of them.
    pub spec: &'a str,
    pub source: &'a str,
    pub program: &'a Program,
    /// Where used files are read from when rendering an error or span in them.
    pub files: &'a dyn Files,
    /// Whether human reports print in terminal colors. JSON stays unstyled.
    pub color: bool,
}

impl Sources<'_> {
    /// The path and the text of the file `span` points into.
    pub fn source(&self, span: spock_ir::Span) -> Option<(String, String)> {
        let path = self.program.files.get(span.file as usize)?;
        if path == self.spec {
            return Some((path.clone(), self.source.to_owned()));
        }
        Some((path.clone(), self.files.read(path).ok()?))
    }

    /// `error: {message}`, and where, if `span` says.
    pub fn error(&self, message: String, span: Option<spock_ir::Span>) -> String {
        match span.and_then(|span| Some((span, self.source(span)?))) {
            Some((span, (path, source))) => render(
                &Diagnostic::new(Span { lo: span.lo, hi: span.hi }, message),
                &path,
                &source,
                self.color,
            ),
            None => {
                format!("{} {message}\n", style::Palette(self.color).paint(style::ERROR, "error:"))
            }
        }
    }

    /// Where the assumption, invariant or property `name` is declared: a function's name in its
    /// declaration, a temporal property's declaration, or for a field's range check,
    /// `State.x: 0..=N - 1`, the field.
    fn function(&self, name: &str) -> Option<spock_ir::Span> {
        let Some(function) = self.program.fns.iter().find(|f| f.name == name) else {
            // A part of a temporal property is checked under the property's name.
            let properties = &self.program.model.properties;
            if let Some(property) = properties.iter().find(|p| p.name == name) {
                return Some(property.span);
            }
            let (field, _) = name.split_once(": ")?;
            let (state, field) = field.split_once('.')?;
            if state != self.program.def(self.program.state).name {
                return None;
            }
            return Some(self.program.state_fields().iter().find(|f| f.name == field)?.span);
        };
        let span = function.span;
        let short = name.rsplit("::").next()?;
        let (_, source) = self.source(span)?;
        let declaration = source.get(span.lo as usize..span.hi as usize)?;
        match declaration.find(&format!("fn {short}")) {
            Some(at) => {
                let lo = span.lo + at as u32 + 3;
                Some(spock_ir::Span { lo, hi: lo + short.len() as u32, ..span })
            }
            None => Some(span),
        }
    }
}

/// An error as rustc prints one, in color or not.
fn render(diagnostic: &Diagnostic, path: &str, source: &str, color: bool) -> String {
    match color {
        true => diagnostic.render_in_color(path, source),
        false => diagnostic.render(path, source),
    }
}

/// The errors of loading a spec, or of reading a trace, at `path`: each in its file, which is
/// `path` unless it says, and how many when there are several.
pub fn diagnostics(errors: &[Diagnostic], path: &str, source: &str, color: bool) -> String {
    diagnostics_with(errors, path, source, color, &Disk)
}

/// As [`diagnostics`], reading any other file an error points into through `files`.
pub fn diagnostics_with(
    errors: &[Diagnostic],
    path: &str,
    source: &str,
    color: bool,
    files: &dyn Files,
) -> String {
    let rendered: Vec<String> = errors
        .iter()
        .map(|d| match &d.file {
            Some(file) if file != path => {
                let text = files.read(file).unwrap_or_default();
                render(d, file, &text, color)
            }
            _ => render(d, path, source, color),
        })
        .collect();
    let mut out = rendered.join("\n");
    if errors.len() > 1 {
        out += &format!("\n{} errors\n", errors.len());
    }
    out
}

/// The report of a check, as `spock check` prints it.
pub fn check(sources: &Sources, report: &Report) -> String {
    let program = sources.program;
    let palette = style::Palette(sources.color);
    let model = palette.paint(style::HEADING, &program.model.name);
    let behavior = |what: &str, trace: &[spock_engine::State]| {
        format!(
            "{}\n{}",
            palette.paint(style::HEADING, format!("{what}, {}:", states(trace.len()))),
            show::trace_in_color(program, trace, sources.color)
        )
    };
    let mut out = match &report.outcome {
        Outcome::Ok => String::new(),
        Outcome::AssumptionViolated { name } => {
            sources.error(format!("assumption {name} is false"), sources.function(name))
        }
        Outcome::InvariantViolated { name, trace } => {
            sources.error(format!("invariant {name} is violated"), sources.function(name))
                + &behavior("a shortest behavior to a state that violates it", trace)
        }
        Outcome::PropertyViolated { name, trace } => {
            sources.error(format!("step property {name} is violated"), sources.function(name))
                + &behavior("a shortest behavior whose last step violates it", trace)
        }
        Outcome::TemporalViolated { name, trace, ending: Ending::Probability } => {
            sources.error(
                format!("qualitative probability property {name} is violated"),
                sources.function(name),
            ) + &behavior("an initial state outside its probability region", trace)
        }
        Outcome::TemporalViolated { name, trace, ending: Ending::Branch } => {
            sources.error(
                format!("branching-time property {name} is violated"),
                sources.function(name),
            ) + &behavior("a path to a state where the branching check fails", trace)
        }
        Outcome::TemporalViolated { name, trace, ending } => {
            let then = match ending {
                Ending::Probability | Ending::Branch | Ending::Prefix => String::new(),
                Ending::Stutters => ", then stutters forever".to_owned(),
                Ending::Back { to, .. } => format!(", then back to state {} forever", to + 1),
            };
            let back = match ending {
                Ending::Back { to, step } => show::back_in_color(program, *to, step, sources.color),
                Ending::Probability | Ending::Branch | Ending::Prefix | Ending::Stutters => {
                    String::new()
                }
            };
            sources.error(format!("temporal property {name} is violated"), sources.function(name))
                + &format!(
                    "a behavior that violates it, {}{then}:\n{}{back}",
                    states(trace.len()),
                    show::trace_in_color(program, trace, sources.color)
                )
        }
        Outcome::Deadlock { trace } => {
            sources.error("deadlock".to_owned(), None)
                + &behavior("a shortest behavior to a state with no successor", trace)
        }
        Outcome::Error { message, span, trace } => {
            let mut out = sources.error(message.clone(), *span);
            if !trace.is_empty() {
                out += &behavior("while exploring the last state of", trace);
            }
            out
        }
    };
    for w in &report.witnesses {
        let target = match w.kind {
            spock_engine::WitnessKind::Reachability => "the target",
            spock_engine::WitnessKind::FairReachability => "a target with a fair continuation",
        };
        out += &behavior(&format!("{}: a shortest path from Init to {target}", w.name), &w.trace);
    }
    if report.outcome == Outcome::Ok {
        out += &format!("{model}: {} 🖖\n", show::summary_in_color(report, sources.color));
    } else {
        out += &format!("{model}: {}\n", show::summary_in_color(report, sources.color));
    }
    if !report.unchecked.is_empty() {
        let unchecked = report.unchecked.join(", ");
        if program.model.properties.iter().any(|p| {
            p.formula.subformulas().any(|q| {
                matches!(
                    q,
                    spock_ir::Temporal::Branch(_)
                        | spock_ir::Temporal::Past(_)
                        | spock_ir::Temporal::Probability(..)
                        | spock_ir::Temporal::Guarantees(..)
                        | spock_ir::Temporal::ExistsVar { .. }
                        | spock_ir::Temporal::ForallVar { .. }
                )
            })
        }) {
            out += &palette.paint(style::WARNING, format!(
                "warning: the following temporal properties were not fully checked: {unchecked}\n"
            ));
        } else {
            out += &palette.paint(style::WARNING, format!(
                "warning: the check stopped before liveness, so it didn't check all of {unchecked}\n"
            ));
        }
    }
    if let Some(q) = quote::for_check(&program.model.name, &report.outcome) {
        out += &palette.paint(style::MUTED, q);
    }
    out
}

/// `1 state`, `5 states`.
fn states(n: usize) -> String {
    if n == 1 { "1 state".to_owned() } else { format!("{n} states") }
}

#[cfg(test)]
mod tests {
    use std::collections::HashMap;

    use super::*;

    struct MemFiles(HashMap<&'static str, &'static str>);

    impl Files for MemFiles {
        fn read(&self, path: &str) -> Result<String, String> {
            self.0.get(path).map(|s| (*s).to_owned()).ok_or_else(|| format!("missing {path}"))
        }

        fn identity(
            &self,
            path: &str,
        ) -> Result<spock_syntax::FileIdentity, spock_syntax::FileIdentityError> {
            Ok(spock_syntax::FileIdentity::lexical(path))
        }
    }

    #[test]
    fn diagnostics_with_and_sources_read_used_files_from_reader() {
        let used = "const N: Int = true;\n";
        let files = MemFiles(HashMap::from([("mem/b.spock", used)]));
        let diag = Diagnostic::new(Span { lo: 15, hi: 19 }, "expected `Int`, found `Bool`")
            .in_file("mem/b.spock");
        let rendered = diagnostics_with(&[diag], "mem/a.spock", "use b;\n", false, &files);
        assert!(rendered.contains("mem/b.spock:1:16"), "{rendered}");
        assert!(rendered.contains("const N: Int = true;"), "{rendered}");

        let mut program = Program::default();
        program.files = vec!["mem/a.spock".into(), "mem/b.spock".into()];
        let sources = Sources {
            spec: "mem/a.spock",
            source: "use b;\n",
            program: &program,
            files: &files,
            color: false,
        };
        let span = spock_ir::Span { file: 1, lo: 15, hi: 19 };
        let (path, text) = sources.source(span).expect("reads used file from MemFiles");
        assert_eq!(path, "mem/b.spock");
        assert_eq!(text, used);
    }
}
