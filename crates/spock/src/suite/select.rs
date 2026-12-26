//! Which models a suite command runs: the files its paths reach (or `./spec`), each file's
//! models, narrowed by an exact `--model` and a substring `--filter` (RFD0021).

use std::{fmt, path::PathBuf, sync::Arc};

use spock_report::json::Location;

use crate::specs::{self, DEFAULT_DIR, SpecFile};

/// What the command line selected.
pub(crate) struct Selection {
    /// Files and directories; none means `./spec`.
    pub(crate) paths: Vec<PathBuf>,
    /// Explicit source root (`--root`), if given.
    pub(crate) root: Option<PathBuf>,
    /// Only models with exactly this name, in every selected file.
    pub(crate) model: Option<String>,
    /// Only models whose `FILE MODEL` label contains this.
    pub(crate) filter: Option<String>,
}

/// One unit of a suite: a model of a file, or a file that has no models to run because it
/// couldn't be read or parsed, or has none. Its source is read once, at selection.
pub(crate) struct Case {
    /// The file, as reports write it.
    pub(crate) spec: String,
    /// The file's text when it was selected.
    pub(crate) source: Arc<str>,
    /// The parsed AST shared by all models discovered in this file, so multi-model files are
    /// parsed once instead of once per model.
    pub(crate) parsed: Option<Arc<spock_syntax::ast::File>>,
    pub(crate) subject: Subject,
}

pub(crate) enum Subject {
    Model(String),
    File(FileProblem),
}

/// Why a selected file has no model to run. It is a case of its own, so that it is reported
/// and graded, and doesn't stop the other files' models.
#[derive(Clone)]
pub(crate) struct FileProblem {
    /// The first error, for a report.
    pub(crate) message: String,
    /// Every error, rendered for people.
    pub(crate) detail: String,
    pub(crate) location: Option<Location>,
}

impl Case {
    /// The model's name, or `None` for a file problem.
    pub(crate) fn model(&self) -> Option<&str> {
        match &self.subject {
            Subject::Model(name) => Some(name),
            Subject::File(_) => None,
        }
    }

    /// `FILE MODEL`, or `FILE` for a file problem: what `--filter` matches and what output
    /// names a case by.
    pub(crate) fn label(&self) -> String {
        match &self.subject {
            Subject::Model(name) => format!("{} {name}", self.spec),
            Subject::File(_) => self.spec.clone(),
        }
    }
}

/// Why nothing can run: the selection itself is wrong. Nothing is printed on stdout then.
pub(crate) enum SelectionError {
    /// A path is missing or a directory can't be read.
    Discovery(String),
    /// The selection reaches no model.
    Empty { default_dir: bool, model: Option<String>, filter: Option<String> },
}

impl fmt::Display for SelectionError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            SelectionError::Discovery(message) => f.write_str(message),
            SelectionError::Empty { default_dir, model, filter } => {
                let place =
                    if *default_dir { format!(" in ./{DEFAULT_DIR}") } else { String::new() };
                match (model, filter) {
                    (Some(model), Some(filter)) => {
                        write!(f, "no models named `{model}` match `{filter}`{place}")
                    }
                    (Some(model), None) => write!(f, "no models named `{model}` found{place}"),
                    (None, Some(filter)) => write!(f, "no models match `{filter}`{place}"),
                    (None, None) => write!(f, "no models found{place}"),
                }
            }
        }
    }
}

/// The cases `selection` reaches, in discovery order.
pub(crate) fn select(selection: &Selection, color: bool) -> Result<Vec<Case>, SelectionError> {
    let default_dir = selection.paths.is_empty();
    let files =
        if default_dir { specs::default_files() } else { specs::discover_files(&selection.paths) }
            .map_err(SelectionError::Discovery)?;
    let cases: Vec<Case> =
        files.iter().flat_map(|file| file_cases(file, selection, color)).collect();
    if cases.is_empty() {
        return Err(SelectionError::Empty {
            default_dir,
            model: selection.model.clone(),
            filter: selection.filter.clone(),
        });
    }
    Ok(cases)
}

/// The selected models of `file`, or the problem that keeps it from having any.
fn file_cases(file: &SpecFile, selection: &Selection, color: bool) -> Vec<Case> {
    let spec = specs::display_path(file.path());
    let case =
        |source: Arc<str>, parsed, subject| Case { spec: spec.clone(), source, parsed, subject };
    let source: Arc<str> = match std::fs::read_to_string(file.path()) {
        Ok(source) => source.into(),
        Err(err) => {
            let problem = FileProblem {
                message: err.to_string(),
                detail: format!("{spec}: {err}\n"),
                location: None,
            };
            return vec![case(Arc::from(""), None, Subject::File(problem))];
        }
    };
    let parsed = match spock_syntax::parse(&source) {
        Ok(parsed) => Arc::new(parsed),
        Err(diagnostic) => {
            let detail =
                spock_report::diagnostics(std::slice::from_ref(&diagnostic), &spec, &source, color);
            let location = Some(Location::at(&spec, &source, diagnostic.span.lo));
            let problem = FileProblem { message: diagnostic.message, detail, location };
            return vec![case(source, None, Subject::File(problem))];
        }
    };
    let root = match super::load::source_root(&spec, selection.root.as_deref()) {
        Ok(root) => root,
        Err(problem) => return vec![case(source, Some(parsed), Subject::File(problem))],
    };
    let entry =
        spock_types::Entry { path: &spec, source: &source, root: &root, files: &spock_types::Disk };
    let models = spock_types::models_in_entry(&parsed, entry);
    if models.is_empty() {
        if !file.explicit() {
            return Vec::new();
        }
        let message = "this file has no model".to_owned();
        let detail = format!("{spec}: {message}\n");
        return vec![case(
            source,
            Some(parsed),
            Subject::File(FileProblem { message, detail, location: None }),
        )];
    }
    models
        .into_iter()
        .filter(|model| {
            selection.model.as_ref().is_none_or(|wanted| {
                wanted == model
                    || model.strip_prefix(wanted.as_str()).is_some_and(|r| r.starts_with('['))
            })
        })
        .filter(|model| {
            selection
                .filter
                .as_ref()
                .is_none_or(|filter| format!("{spec} {model}").contains(filter))
        })
        .map(|model| case(source.clone(), Some(parsed.clone()), Subject::Model(model)))
        .collect()
}
