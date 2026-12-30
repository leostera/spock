//! Loading `.spock` and `.tla` (+ `.cfg`) specifications from disk or git revisions,
//! and pairing their models for comparison.

use std::{
    collections::BTreeSet,
    fs,
    path::{Path, PathBuf},
    process::Command,
    time::{Duration, Instant},
};

use spock_ir::Program;
use spock_migrate::MigrateOptions;
use spock_types::{Constants, Disk, Entry, Files, SourceRoot};

use crate::{MigrationCacheStatus, SideLoadTiming, migrate_cache::LazyMigrateCache};

/// Identifies one side of a diff pair on disk or in git.
#[derive(Clone, Debug)]
pub struct SideSpec {
    /// Display path (for JSON `a.path` / `b.path`).
    pub path: String,
    /// Optional `.cfg` path (for TLA+ sides).
    pub cfg: Option<String>,
    /// Loaded source content and origin.
    pub source: LoadedSource,
}

#[derive(Clone, Debug)]
pub enum LoadedSource {
    /// `.spock` source loaded from disk at `disk_path`.
    SpockDisk { disk_path: PathBuf, source: String },
    /// `.spock` source loaded from a git revision (`git show <rev>:<rel_path>`).
    SpockGit { repo_root: PathBuf, rev: String, rel_path: String, source: String },
    /// `.spock` source produced by migrating a `.tla` (+ optional `.cfg`) file.
    MigratedTla { source: String, notes: Vec<String> },
    /// Side is absent (e.g., file added or deleted in git mode).
    Absent,
}

/// One lowered model ready for structural and behavioural comparison.
#[derive(Clone, Debug)]
pub struct LoadedModel {
    pub name: String,
    pub program: Program,
}

/// Result of inspecting all models on one side.
#[derive(Clone, Debug)]
pub struct InspectedSide {
    pub path: String,
    pub cfg: Option<String>,
    pub is_tla: bool,
    pub notes: Vec<String>,
    pub models: Result<Vec<String>, String>,
    pub source: LoadedSource,
}

/// A `spock_types::Files` implementation that reads imported modules from a git revision
/// (`git show <rev>:<rel_path>`), falling back to disk if needed.
struct GitFiles {
    repo_root: PathBuf,
    rev: String,
}

impl Files for GitFiles {
    fn read(&self, path: &str) -> Result<String, String> {
        let p = Path::new(path);
        let rel = if p.is_absolute() { p.strip_prefix(&self.repo_root).unwrap_or(p) } else { p };
        let rel_str = rel.to_string_lossy().replace('\\', "/");
        if let Ok(content) = git_show(&self.repo_root, &self.rev, &rel_str) {
            return Ok(content);
        }
        // Fall back to reading directly from disk in case the import lives outside git.
        fs::read_to_string(path).map_err(|e| format!("{path}: {e}"))
    }
}

/// Loads one side from a file path on disk (`.spock`, `.tla`, or `.qnt`, with optional explicit
/// `.cfg`), bypassing the migration cache.
pub fn load_side_from_disk(path: &Path, cfg: Option<&Path>) -> InspectedSide {
    let mut cache = LazyMigrateCache::new(true, None);
    load_side_from_disk_cached(path, cfg, &mut cache).side
}

pub(crate) struct LoadedSideWithTiming {
    pub side: InspectedSide,
    pub timing: SideLoadTiming,
}

pub(crate) fn load_side_from_disk_cached(
    path: &Path,
    cfg: Option<&Path>,
    cache: &mut LazyMigrateCache,
) -> LoadedSideWithTiming {
    let total_start = Instant::now();
    let display_path = path.display().to_string();
    let ext = path.extension().and_then(|e| e.to_str()).unwrap_or("").to_ascii_lowercase();

    if ext == "tla" || ext == "qnt" {
        let resolved_cfg = cfg.map(PathBuf::from).or_else(|| {
            let inferred = path.with_extension("cfg");
            inferred.exists().then_some(inferred)
        });
        let cfg_str = resolved_cfg.as_ref().map(|p| p.display().to_string());
        let opts = MigrateOptions::default();
        let mig_start = Instant::now();
        let outcome = cache.migrate_file(path, resolved_cfg.as_deref(), &opts);
        let migrate_duration = mig_start.elapsed();
        let cache_status = outcome.cache_status;
        let side = match outcome.result {
            Ok(res) => {
                let mut notes = Vec::new();
                if !res.typecheck_errors.is_empty() {
                    notes.push(format!(
                        "tla migration reported {} typecheck diagnostic(s)",
                        res.typecheck_errors.len()
                    ));
                }
                let models = list_models_in_spock_str(&display_path, &res.code, None, &Disk);
                InspectedSide {
                    path: display_path.clone(),
                    cfg: cfg_str,
                    is_tla: true,
                    notes: notes.clone(),
                    models,
                    source: LoadedSource::MigratedTla { source: res.code, notes },
                }
            }
            Err(err) => InspectedSide {
                path: display_path.clone(),
                cfg: cfg_str,
                is_tla: true,
                notes: Vec::new(),
                models: Err(format!("TLA+ migration failed: {err}")),
                source: LoadedSource::Absent,
            },
        };
        LoadedSideWithTiming {
            side,
            timing: SideLoadTiming {
                path: display_path,
                cache_status,
                migrate_duration,
                total_load_duration: total_start.elapsed(),
            },
        }
    } else {
        let side = match fs::read_to_string(path) {
            Ok(source) => {
                let root = SourceRoot::infer_on_disk(&display_path).ok();
                let models = list_models_in_spock_str(&display_path, &source, root.as_ref(), &Disk);
                InspectedSide {
                    path: display_path.clone(),
                    cfg: cfg.map(|p| p.display().to_string()),
                    is_tla: false,
                    notes: Vec::new(),
                    models,
                    source: LoadedSource::SpockDisk { disk_path: path.to_path_buf(), source },
                }
            }
            Err(err) => InspectedSide {
                path: display_path.clone(),
                cfg: cfg.map(|p| p.display().to_string()),
                is_tla: false,
                notes: Vec::new(),
                models: Err(format!("cannot read `{}`: {err}", path.display())),
                source: LoadedSource::Absent,
            },
        };
        LoadedSideWithTiming {
            side,
            timing: SideLoadTiming {
                path: display_path,
                cache_status: MigrationCacheStatus::NotApplicable,
                migrate_duration: Duration::ZERO,
                total_load_duration: total_start.elapsed(),
            },
        }
    }
}

/// Loads a `.spock` or `.tla` file from a git revision `<rev>:<rel_path>`, bypassing the migration
/// cache.
pub fn load_side_from_git(repo_root: &Path, rev: &str, rel_path: &str) -> InspectedSide {
    let mut cache = LazyMigrateCache::new(true, None);
    load_side_from_git_cached(repo_root, rev, rel_path, &mut cache).side
}

pub(crate) fn load_side_from_git_cached(
    repo_root: &Path,
    rev: &str,
    rel_path: &str,
    cache: &mut LazyMigrateCache,
) -> LoadedSideWithTiming {
    let total_start = Instant::now();
    let display_path = format!("{rev}:{rel_path}");
    let ext =
        Path::new(rel_path).extension().and_then(|e| e.to_str()).unwrap_or("").to_ascii_lowercase();

    match git_show(repo_root, rev, rel_path) {
        Ok(content) => {
            if ext == "tla" {
                let cfg_rel =
                    Path::new(rel_path).with_extension("cfg").to_string_lossy().replace('\\', "/");
                let cfg_content = git_show(repo_root, rev, &cfg_rel).ok();
                let cfg_display = cfg_content.as_ref().map(|_| format!("{rev}:{cfg_rel}"));
                let opts = MigrateOptions::default();
                let mig_start = Instant::now();
                let outcome =
                    cache.migrate_git_tla(rev, rel_path, &content, cfg_content.as_deref(), &opts);
                let migrate_duration = mig_start.elapsed();
                let cache_status = outcome.cache_status;
                let side = match outcome.result {
                    Ok(res) => {
                        let models =
                            list_models_in_spock_str(&display_path, &res.code, None, &Disk);
                        InspectedSide {
                            path: display_path.clone(),
                            cfg: cfg_display,
                            is_tla: true,
                            notes: Vec::new(),
                            models,
                            source: LoadedSource::MigratedTla {
                                source: res.code,
                                notes: Vec::new(),
                            },
                        }
                    }
                    Err(err) => InspectedSide {
                        path: display_path.clone(),
                        cfg: cfg_display,
                        is_tla: true,
                        notes: Vec::new(),
                        models: Err(format!("TLA+ migration failed for {rev}:{rel_path}: {err}")),
                        source: LoadedSource::Absent,
                    },
                };
                LoadedSideWithTiming {
                    side,
                    timing: SideLoadTiming {
                        path: display_path,
                        cache_status,
                        migrate_duration,
                        total_load_duration: total_start.elapsed(),
                    },
                }
            } else {
                let git_files =
                    GitFiles { repo_root: repo_root.to_path_buf(), rev: rev.to_owned() };
                let full_virtual = repo_root.join(rel_path);
                let full_str = full_virtual.display().to_string();
                let root = SourceRoot::infer(&full_str);
                let models = list_models_in_spock_str(&full_str, &content, Some(&root), &git_files);
                let side = InspectedSide {
                    path: display_path.clone(),
                    cfg: None,
                    is_tla: false,
                    notes: Vec::new(),
                    models,
                    source: LoadedSource::SpockGit {
                        repo_root: repo_root.to_path_buf(),
                        rev: rev.to_owned(),
                        rel_path: rel_path.to_owned(),
                        source: content,
                    },
                };
                LoadedSideWithTiming {
                    side,
                    timing: SideLoadTiming {
                        path: display_path,
                        cache_status: MigrationCacheStatus::NotApplicable,
                        migrate_duration: Duration::ZERO,
                        total_load_duration: total_start.elapsed(),
                    },
                }
            }
        }
        Err(_) => LoadedSideWithTiming {
            side: InspectedSide {
                path: display_path.clone(),
                cfg: None,
                is_tla: ext == "tla",
                notes: vec![format!("file absent in {rev}")],
                models: Ok(Vec::new()),
                source: LoadedSource::Absent,
            },
            timing: SideLoadTiming {
                path: display_path,
                cache_status: MigrationCacheStatus::NotApplicable,
                migrate_duration: Duration::ZERO,
                total_load_duration: total_start.elapsed(),
            },
        },
    }
}

/// Lowers a specific named model from `side` into a `spock_ir::Program`.
pub fn lower_model(side: &InspectedSide, model_name: Option<&str>) -> Result<LoadedModel, String> {
    match &side.source {
        LoadedSource::Absent => Err(format!("side `{}` has no source", side.path)),
        LoadedSource::SpockDisk { disk_path, source } => {
            let path_str = disk_path.display().to_string();
            let root =
                SourceRoot::infer_on_disk(&path_str).map_err(|e| format!("{path_str}: {e}"))?;
            let loaded = spock_types::load_entry(
                Entry { path: &path_str, source, root: &root, files: &Disk },
                model_name,
                Constants::Bound,
            )
            .map_err(|diags| spock_report::diagnostics(&diags, &path_str, source, false))?;
            Ok(LoadedModel { name: loaded.program.model.name.clone(), program: loaded.program })
        }
        LoadedSource::SpockGit { repo_root, rev, rel_path, source } => {
            let virtual_path = repo_root.join(rel_path).display().to_string();
            let root = SourceRoot::infer(&virtual_path);
            let files = GitFiles { repo_root: repo_root.clone(), rev: rev.clone() };
            let loaded = spock_types::load_entry(
                Entry { path: &virtual_path, source, root: &root, files: &files },
                model_name,
                Constants::Bound,
            )
            .map_err(|diags| spock_report::diagnostics(&diags, &side.path, source, false))?;
            Ok(LoadedModel { name: loaded.program.model.name.clone(), program: loaded.program })
        }
        LoadedSource::MigratedTla { source, .. } => {
            let root = SourceRoot::infer(&side.path);
            let loaded = spock_types::load_entry(
                Entry { path: &side.path, source, root: &root, files: &Disk },
                model_name,
                Constants::Bound,
            )
            .map_err(|diags| spock_report::diagnostics(&diags, &side.path, source, false))?;
            Ok(LoadedModel { name: loaded.program.model.name.clone(), program: loaded.program })
        }
    }
}

fn list_models_in_spock_str(
    path: &str,
    source: &str,
    root: Option<&SourceRoot>,
    files: &dyn Files,
) -> Result<Vec<String>, String> {
    let parsed = spock_syntax::parse(source)
        .map_err(|d| spock_report::diagnostics(&[d], path, source, false))?;
    let models = match root {
        Some(r) => {
            let entry = Entry { path, source, root: r, files };
            spock_types::models_in_entry(&parsed, entry)
        }
        None => spock_types::models(&parsed),
    };
    Ok(models)
}

/// A matched (or one-sided) pair of model names between side A and side B.
pub type ModelPair = (Option<String>, Option<String>);

/// Computes `(model_a, model_b)` pairs to compare between two inspected sides.
pub fn pair_models(
    a: &InspectedSide,
    b: &InspectedSide,
    requested_model: Option<&str>,
) -> Result<Vec<ModelPair>, String> {
    let models_a = match &a.models {
        Ok(m) => m.as_slice(),
        Err(e) => return Err(e.clone()),
    };
    let models_b = match &b.models {
        Ok(m) => m.as_slice(),
        Err(e) => return Err(e.clone()),
    };

    if let Some(req) = requested_model {
        let a_has = models_a.iter().any(|m| m == req);
        let b_has = models_b.iter().any(|m| m == req);
        let pick_a = if a_has {
            Some(req.to_owned())
        } else if a.is_tla && models_a.len() == 1 {
            // Migrated TLA+ side has a single synthesized model name; pair it with `--model`.
            Some(models_a[0].clone())
        } else if matches!(a.source, LoadedSource::Absent) {
            None
        } else {
            return Err(format!(
                "model `{req}` not found in `{}` (available: {})",
                a.path,
                models_a.join(", ")
            ));
        };
        let pick_b = if b_has {
            Some(req.to_owned())
        } else if b.is_tla && models_b.len() == 1 {
            Some(models_b[0].clone())
        } else if matches!(b.source, LoadedSource::Absent) {
            None
        } else {
            return Err(format!(
                "model `{req}` not found in `{}` (available: {})",
                b.path,
                models_b.join(", ")
            ));
        };
        return Ok(vec![(pick_a, pick_b)]);
    }

    // Absent side (added or deleted file in git mode).
    if matches!(a.source, LoadedSource::Absent) {
        return Ok(models_b.iter().map(|m| (None, Some(m.clone()))).collect());
    }
    if matches!(b.source, LoadedSource::Absent) {
        return Ok(models_a.iter().map(|m| (Some(m.clone()), None)).collect());
    }

    // Single model on each side: pair them even if renamed (e.g., TLA+ vs Spock or renamed model).
    if models_a.len() == 1 && models_b.len() == 1 {
        return Ok(vec![(Some(models_a[0].clone()), Some(models_b[0].clone()))]);
    }

    // Multi-model files: pair matching model names first, then report added/removed models.
    let a_set: BTreeSet<&str> = models_a.iter().map(String::as_str).collect();
    let b_set: BTreeSet<&str> = models_b.iter().map(String::as_str).collect();

    let mut pairs = Vec::new();
    for m in models_a {
        if b_set.contains(m.as_str()) {
            pairs.push((Some(m.clone()), Some(m.clone())));
        }
    }
    for m in models_a {
        if !b_set.contains(m.as_str()) {
            pairs.push((Some(m.clone()), None));
        }
    }
    for m in models_b {
        if !a_set.contains(m.as_str()) {
            pairs.push((None, Some(m.clone())));
        }
    }
    if pairs.is_empty() && models_a.is_empty() && models_b.is_empty() {
        return Ok(Vec::new());
    }
    Ok(pairs)
}

/// Resolves the git repository root containing `dir`.
pub fn git_repo_root(dir: &Path) -> Result<PathBuf, String> {
    let out = Command::new("git")
        .arg("-C")
        .arg(dir)
        .args(["rev-parse", "--show-toplevel"])
        .output()
        .map_err(|e| format!("failed to run git: {e}"))?;
    if !out.status.success() {
        return Err(format!(
            "not inside a git repository: {}",
            String::from_utf8_lossy(&out.stderr).trim()
        ));
    }
    Ok(PathBuf::from(String::from_utf8_lossy(&out.stdout).trim()))
}

/// Resolves the git base revision: explicit `--base`, else `origin/main` if it exists, else `HEAD`.
pub fn resolve_git_base(repo_root: &Path, explicit: Option<&str>) -> Result<String, String> {
    if let Some(rev) = explicit {
        if git_rev_exists(repo_root, rev) {
            return Ok(rev.to_owned());
        }
        return Err(format!("git revision `{rev}` not found"));
    }
    if git_rev_exists(repo_root, "origin/main") {
        return Ok("origin/main".to_owned());
    }
    if git_rev_exists(repo_root, "HEAD") {
        return Ok("HEAD".to_owned());
    }
    Err("could not resolve default git base (`origin/main` or `HEAD`)".to_owned())
}

fn git_rev_exists(repo_root: &Path, rev: &str) -> bool {
    Command::new("git")
        .arg("-C")
        .arg(repo_root)
        .args(["rev-parse", "--verify", "--quiet", rev])
        .output()
        .map(|o| o.status.success())
        .unwrap_or(false)
}

/// Lists all spec files (`.spock` and `.tla`) changed between `base` and the working tree,
/// including commits since `base`, staged edits, unstaged edits, and untracked files.
pub fn git_changed_specs(repo_root: &Path, base: &str) -> Result<Vec<String>, String> {
    let mut changed = BTreeSet::new();

    // Tracked files changed between `base` and working tree (includes commits, staged, unstaged).
    let diff_out = Command::new("git")
        .arg("-C")
        .arg(repo_root)
        .args(["diff", "--name-only", "--diff-filter=ACMRTUD", base])
        .output()
        .map_err(|e| format!("git diff failed: {e}"))?;
    if !diff_out.status.success() {
        return Err(format!(
            "git diff `{base}` failed: {}",
            String::from_utf8_lossy(&diff_out.stderr).trim()
        ));
    }
    for line in String::from_utf8_lossy(&diff_out.stdout).lines() {
        let p = line.trim();
        if !p.is_empty() {
            collect_spec_path(repo_root, p, &mut changed);
        }
    }

    // Untracked non-ignored files in the working tree.
    let untracked_out = Command::new("git")
        .arg("-C")
        .arg(repo_root)
        .args(["ls-files", "--others", "--exclude-standard"])
        .output()
        .map_err(|e| format!("git ls-files failed: {e}"))?;
    if untracked_out.status.success() {
        for line in String::from_utf8_lossy(&untracked_out.stdout).lines() {
            let p = line.trim();
            if !p.is_empty() {
                collect_spec_path(repo_root, p, &mut changed);
            }
        }
    }

    Ok(changed.into_iter().collect())
}

fn collect_spec_path(repo_root: &Path, rel: &str, out: &mut BTreeSet<String>) {
    let ext =
        Path::new(rel).extension().and_then(|e| e.to_str()).unwrap_or("").to_ascii_lowercase();
    match ext.as_str() {
        "spock" | "tla" => {
            out.insert(rel.to_owned());
        }
        "cfg" => {
            // If a `.cfg` changed, pair it with its sibling `.tla` if present.
            let tla = Path::new(rel).with_extension("tla");
            if repo_root.join(&tla).exists() {
                out.insert(tla.to_string_lossy().replace('\\', "/"));
            }
        }
        _ => {}
    }
}

fn git_show(repo_root: &Path, rev: &str, rel_path: &str) -> Result<String, String> {
    let spec = format!("{rev}:{rel_path}");
    let out = Command::new("git")
        .arg("-C")
        .arg(repo_root)
        .args(["show", &spec])
        .output()
        .map_err(|e| format!("git show {spec} failed: {e}"))?;
    if !out.status.success() {
        return Err(format!(
            "git show {spec} failed: {}",
            String::from_utf8_lossy(&out.stderr).trim()
        ));
    }
    String::from_utf8(out.stdout).map_err(|e| format!("git show {spec} non-UTF-8: {e}"))
}
