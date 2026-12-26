//! Lowering a selected model to the program an engine checks.

use std::path::Path;

use spock_syntax::{Diagnostic, SourceRoot};
use spock_types::Loaded;

use super::select::{Case, FileProblem};

/// Whether unbound `type T;` and `const C: Ty;` stay abstract, for a proof or a symbolic check,
/// or are an error, for an explicit-state check.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Binding {
    AllowAbstract,
    Concrete,
}

/// Discovery and lowering must resolve imports from the same directory, even
/// when a relative entry path omits the enclosing `spec/` directory.
pub(super) fn source_root(spec: &str, root: Option<&Path>) -> Result<SourceRoot, FileProblem> {
    match root {
        Some(dir) => Ok(SourceRoot::new(dir)),
        None => SourceRoot::infer_on_disk(spec).map_err(|error| FileProblem {
            detail: format!("{spec}: {error}\n"),
            message: error.to_string(),
            location: None,
        }),
    }
}

/// `case`'s model, from the source read when it was selected.
pub(crate) fn load(
    case: &Case,
    model: &str,
    binding: Binding,
    root: Option<&Path>,
    color: bool,
) -> Result<Loaded, FileProblem> {
    let root = source_root(&case.spec, root)?;
    let constants = match binding {
        Binding::AllowAbstract => spock_types::Constants::Abstract,
        Binding::Concrete => spock_types::Constants::Bound,
    };
    let entry = spock_types::Entry {
        path: &case.spec,
        source: &case.source,
        root: &root,
        files: &spock_report::Disk,
    };
    let loaded = match &case.parsed {
        Some(file) => spock_types::load_parsed(file, entry, Some(model), constants),
        None => spock_types::load_entry(entry, Some(model), constants),
    };
    loaded.map_err(|diagnostics| problem(case, &diagnostics, color))
}

/// Every error, rendered, and the first, for a report.
fn problem(case: &Case, diagnostics: &[Diagnostic], color: bool) -> FileProblem {
    let detail = spock_report::diagnostics(diagnostics, &case.spec, &case.source, color);
    let Some(first) = diagnostics.first() else {
        return FileProblem { message: "the model didn't load".to_owned(), detail, location: None };
    };
    let location = match &first.file {
        Some(path) if *path != case.spec => {
            let text = std::fs::read_to_string(path).unwrap_or_default();
            crate::location(path, &text, first.span)
        }
        _ => crate::location(&case.spec, &case.source, first.span),
    };
    FileProblem { message: first.message.clone(), detail, location: Some(location) }
}
