//! Project defaults for explicit-state checking. Resolve once, before loading any source.

use std::{
    fmt, fs, io,
    path::{Path, PathBuf},
};

use serde::Deserialize;

pub(crate) const NAME: &str = "spock.toml";

pub(crate) const STARTER: &str = "\
# Project defaults for `spock` and `spock check`. CLI flags override these values.
#
# Next steps after `spock init`:
#   1. Write a spec under ./spec, for example spec/counter.spock
#   2. Run `spock` to check every model under ./spec, or `spock check spec/counter.spock`
#   3. Run `spock skill` for the coding-agent guide, or `spock --help` for every command
#
# Every setting below is optional; delete a line to use the built-in default.
[check]
# Stop with an error (not a proof) after finding this many distinct states.
# max_distinct = 1_000_000

# Try GPU checking when the model and machine are eligible; otherwise fall back to
# the CPU automatically. Opt in with true, or pass --gpu; --no-gpu forces the CPU.
gpu = false
";

#[derive(clap::Args)]
pub(crate) struct Args {
    /// Read defaults from FILE instead of discovering the nearest spock.toml.
    #[arg(long = "config", value_name = "FILE", conflicts_with = "no_config")]
    pub(crate) path: Option<PathBuf>,
    /// Ignore spock.toml; use only CLI flags and built-in defaults.
    #[arg(long)]
    pub(crate) no_config: bool,
}

#[derive(Default, Deserialize)]
#[serde(default, deny_unknown_fields)]
struct Project {
    check: CheckDefaults,
}

#[derive(Debug, Deserialize, PartialEq, Eq)]
#[serde(default, deny_unknown_fields)]
pub(crate) struct CheckDefaults {
    pub(crate) max_distinct: Option<u64>,
    gpu: bool,
}

impl Default for CheckDefaults {
    /// CPU by default; GPU checking is opt-in (`--gpu` or `gpu = true`). Ineligible models
    /// and machines fall back to the CPU.
    fn default() -> Self {
        Self { max_distinct: None, gpu: false }
    }
}

impl CheckDefaults {
    /// Explicit mode flags win over the project preference. SMT never inherits GPU use.
    pub(crate) fn gpu(&self, enable: bool, disable: bool, symbolic: bool) -> bool {
        !symbolic && (enable || (!disable && self.gpu))
    }
}

#[derive(Debug)]
pub(crate) enum Error {
    Read { path: PathBuf, source: io::Error },
    Parse { path: PathBuf, source: toml::de::Error },
    WorkingDirectory(io::Error),
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Read { path, source } => write!(f, "{}: {source}", path.display()),
            Self::Parse { path, source } => write!(f, "{}: {source}", path.display()),
            Self::WorkingDirectory(source) => {
                write!(f, "cannot locate the working directory: {source}")
            }
        }
    }
}

impl std::error::Error for Error {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::Read { source, .. } => Some(source),
            Self::Parse { source, .. } => Some(source),
            Self::WorkingDirectory(source) => Some(source),
        }
    }
}

pub(crate) fn load(args: &Args) -> Result<CheckDefaults, Error> {
    if args.no_config {
        return Ok(CheckDefaults::default());
    }
    let path = match &args.path {
        Some(path) => Some(path.clone()),
        None => {
            let cwd = std::env::current_dir().map_err(Error::WorkingDirectory)?;
            discover(&cwd)?
        }
    };
    let Some(path) = path else { return Ok(CheckDefaults::default()) };
    let text =
        fs::read_to_string(&path).map_err(|source| Error::Read { path: path.clone(), source })?;
    parse(&text).map_err(|source| Error::Parse { path, source })
}

fn parse(text: &str) -> Result<CheckDefaults, toml::de::Error> {
    toml::from_str::<Project>(text).map(|project| project.check)
}

/// Nearest manifest, bounded by the current Git repository. A worktree's `.git` file counts.
fn discover(cwd: &Path) -> Result<Option<PathBuf>, Error> {
    for dir in cwd.ancestors() {
        let config = dir.join(NAME);
        if exists(&config)? {
            return Ok(Some(config));
        }
        if exists(&dir.join(".git"))? {
            break;
        }
    }
    Ok(None)
}

/// Do not follow links here: a dangling manifest must fail when read, not disappear.
fn exists(path: &Path) -> Result<bool, Error> {
    match fs::symlink_metadata(path) {
        Ok(_) => Ok(true),
        Err(error) if error.kind() == io::ErrorKind::NotFound => Ok(false),
        Err(source) => Err(Error::Read { path: path.to_owned(), source }),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn starter_and_omitted_fields_preserve_builtin_defaults() {
        for source in ["", "[check]", STARTER] {
            assert_eq!(parse(source).unwrap(), CheckDefaults::default());
        }
        assert_eq!(
            parse("[check]\nmax_distinct = 1_000\ngpu = true").unwrap(),
            CheckDefaults { max_distinct: Some(1000), gpu: true }
        );
        // Zero has the same meaning as --max-distinct 0, not an unlimited search.
        assert_eq!(parse("[check]\nmax_distinct = 0").unwrap().max_distinct, Some(0));
    }

    #[test]
    fn gpu_is_opt_in_and_only_an_explicit_true_turns_it_on() {
        assert!(!CheckDefaults::default().gpu);
        assert!(!parse("").unwrap().gpu);
        assert!(!parse("[check]\nmax_distinct = 1").unwrap().gpu);
        assert!(!parse(STARTER).unwrap().gpu);
        assert!(parse("[check]\ngpu = true").unwrap().gpu);
    }

    #[test]
    fn misspellings_wrong_types_and_duplicate_keys_are_errors() {
        for source in [
            "gpu = true",
            "[chek]\ngpu = true",
            "[check]\nmax_states = 10",
            "[check]\ngpu = 'true'",
            "[check]\nmax_distinct = -1",
            "[check]\nmax_distinct = 1.5",
            "[check]\nmax_distinct = 999999999999999999999999",
            "[check]\ngpu = true\ngpu = false",
        ] {
            assert!(parse(source).is_err(), "{source}");
        }
    }

    #[test]
    fn explicit_gpu_choices_override_config_and_smt_does_not_inherit_it() {
        for configured in [false, true] {
            let defaults = CheckDefaults { max_distinct: None, gpu: configured };
            assert_eq!(defaults.gpu(false, false, false), configured);
            assert!(defaults.gpu(true, false, false));
            assert!(!defaults.gpu(false, true, false));
            assert!(!defaults.gpu(false, false, true));
        }
    }

    #[test]
    fn discovery_uses_the_nearest_file_and_stops_at_git_markers() {
        let temp = tempfile::tempdir().unwrap();
        let project = temp.path().join("project");
        let nested = project.join("spec/deep");
        fs::create_dir_all(&nested).unwrap();
        fs::write(temp.path().join(NAME), "outside").unwrap();
        for marker_is_file in [true, false] {
            let marker = project.join(".git");
            if marker_is_file {
                fs::write(&marker, "gitdir: elsewhere").unwrap();
            } else {
                fs::create_dir(&marker).unwrap();
            }
            assert_eq!(discover(&nested).unwrap(), None);
            fs::write(project.join(NAME), STARTER).unwrap();
            assert_eq!(discover(&nested).unwrap(), Some(project.join(NAME)));
            fs::write(nested.join(NAME), STARTER).unwrap();
            assert_eq!(discover(&nested).unwrap(), Some(nested.join(NAME)));
            fs::remove_file(nested.join(NAME)).unwrap();
            fs::remove_file(project.join(NAME)).unwrap();
            if marker_is_file {
                fs::remove_file(marker).unwrap();
            } else {
                fs::remove_dir(marker).unwrap();
            }
        }
    }
}
