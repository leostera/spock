use std::{fs, path::Path, process::Command, sync::Arc, thread};

use spock_diff::{
    DiffOptions, MigrationCacheStatus, Verdict, diff_git_with_timings, diff_pair_paths_with_timings,
};

const COUNTER_SPOCK_MAX4: &str = r#"
struct State {
    x: 0..=4,
}

impl State {
    action init() -> State {
        State { x: 0 }
    }

    action next(self) -> State {
        if self.x < 4 {
            State { x: self.x + 1 }
        } else {
            State { x: 0 }
        }
    }
}

model counter {
    init = State::init;
    next = State::next;
}
"#;

fn opts_with_cache(cache_dir: &Path) -> DiffOptions {
    DiffOptions { cache_dir: Some(cache_dir.to_path_buf()), ..DiffOptions::default() }
}

#[test]
fn tla_cold_miss_to_warm_hit_is_byte_identical_including_typecheck_diagnostics() {
    let tmp = tempfile::tempdir().expect("tempdir");
    let cache_dir = tmp.path().join("cache");

    // A TLA+ spec with an intentionally untypable/unsupported construct or clean spec, plus a
    // clean counter spec. First test clean counter spec:
    let tla_path = tmp.path().join("Counter.tla");
    let cfg_path = tmp.path().join("Counter.cfg");
    let spock_path = tmp.path().join("counter.spock");
    fs::write(
        &tla_path,
        "---- MODULE Counter ----\n\
         EXTENDS Naturals\n\
         VARIABLE x\n\
         Init == x = 0\n\
         Next == IF x < 4 THEN x' = x + 1 ELSE x' = 0\n\
         ====\n",
    )
    .expect("write Counter.tla");
    fs::write(&cfg_path, "INIT Init\nNEXT Next\n").expect("write Counter.cfg");
    fs::write(&spock_path, COUNTER_SPOCK_MAX4).expect("write counter.spock");

    let opts = opts_with_cache(&cache_dir);
    let cold = diff_pair_paths_with_timings(&tla_path, Some(&cfg_path), &spock_path, None, &opts);
    assert_eq!(cold.timings.side_a_loads[0].cache_status, MigrationCacheStatus::Miss);
    assert_eq!(cold.timings.side_b_loads[0].cache_status, MigrationCacheStatus::NotApplicable);
    assert_eq!(cold.reports.len(), 1);
    assert_eq!(cold.reports[0].verdict, Verdict::Identical);
    let pair_timing = &cold.timings.pairs[0];
    assert!(pair_timing.lower_duration > std::time::Duration::ZERO);
    assert!(pair_timing.explore_a_duration > std::time::Duration::ZERO);
    assert!(pair_timing.explore_b_duration > std::time::Duration::ZERO);
    assert!(pair_timing.compare_duration > std::time::Duration::ZERO);

    let warm = diff_pair_paths_with_timings(&tla_path, Some(&cfg_path), &spock_path, None, &opts);
    assert_eq!(warm.timings.side_a_loads[0].cache_status, MigrationCacheStatus::Hit);
    assert_eq!(warm.reports, cold.reports);

    let cold_json = serde_json::to_string(&cold.reports).expect("serialize cold");
    let warm_json = serde_json::to_string(&warm.reports).expect("serialize warm");
    assert_eq!(warm_json, cold_json);

    // Also test a TLA+ spec whose migration emits typecheck diagnostics (notes must match!).
    let diag_tla = tmp.path().join("BadType.tla");
    fs::write(
        &diag_tla,
        "---- MODULE BadType ----\n\
         EXTENDS Naturals\n\
         VARIABLE x\n\
         Init == x = 0\n\
         Next == x' = \"not_an_int\" + x\n\
         ====\n",
    )
    .expect("write BadType.tla");
    let diag_cold = diff_pair_paths_with_timings(&diag_tla, None, &spock_path, None, &opts);
    assert_eq!(diag_cold.timings.side_a_loads[0].cache_status, MigrationCacheStatus::Miss);
    assert!(
        diag_cold.reports[0]
            .notes
            .iter()
            .any(|n| n.contains("tla migration reported") && n.contains("typecheck diagnostic(s)")),
        "expected migration typecheck diagnostic note, got {:?}",
        diag_cold.reports[0].notes
    );
    let diag_warm = diff_pair_paths_with_timings(&diag_tla, None, &spock_path, None, &opts);
    assert_eq!(diag_warm.timings.side_a_loads[0].cache_status, MigrationCacheStatus::Hit);
    assert_eq!(diag_warm.reports, diag_cold.reports);
    assert_eq!(
        serde_json::to_string(&diag_warm.reports).expect("serialize diag warm"),
        serde_json::to_string(&diag_cold.reports).expect("serialize diag cold"),
    );
}

#[test]
fn quint_cold_miss_to_warm_hit_and_transitive_import_invalidation() {
    let tmp = tempfile::tempdir().expect("tempdir");
    let cache_dir = tmp.path().join("cache");

    let leaf = tmp.path().join("leaf.qnt");
    let mid = tmp.path().join("mid.qnt");
    let main = tmp.path().join("main.qnt");
    let spock_path = tmp.path().join("counter.spock");

    fs::write(&leaf, "module leaf {\n  pure val LIMIT = 4\n}\n").expect("write leaf.qnt");
    fs::write(
        &mid,
        "module mid {\n\
           import leaf.* from \"./leaf\"\n\
           export leaf.*\n\
           pure def nextVal(x: int): int = if (x < LIMIT) x + 1 else 0\n\
         }\n",
    )
    .expect("write mid.qnt");
    fs::write(
        &main,
        "module main {\n\
           import mid.* from \"./mid\"\n\
           var x: int\n\
           action init = { x' = 0 }\n\
           action step = { x' = nextVal(x) }\n\
         }\n",
    )
    .expect("write main.qnt");
    fs::write(&spock_path, COUNTER_SPOCK_MAX4).expect("write counter.spock");

    let opts = opts_with_cache(&cache_dir);

    // 1. Cold miss -> Identical (5 states).
    let cold = diff_pair_paths_with_timings(&main, None, &spock_path, None, &opts);
    assert_eq!(cold.timings.side_a_loads[0].cache_status, MigrationCacheStatus::Miss);
    assert_eq!(cold.reports[0].verdict, Verdict::Identical, "notes: {:?}", cold.reports[0].notes);

    // 2. Warm hit -> byte-identical.
    let warm = diff_pair_paths_with_timings(&main, None, &spock_path, None, &opts);
    assert_eq!(warm.timings.side_a_loads[0].cache_status, MigrationCacheStatus::Hit);
    assert_eq!(warm.reports, cold.reports);

    // 3. Mutate 2-hop transitive import `leaf.qnt` (LIMIT 4 -> 2) within the same millisecond!
    fs::write(&leaf, "module leaf {\n  pure val LIMIT = 2\n}\n").expect("mutate leaf.qnt");
    let mutated = diff_pair_paths_with_timings(&main, None, &spock_path, None, &opts);
    assert_eq!(mutated.timings.side_a_loads[0].cache_status, MigrationCacheStatus::Miss);
    assert_eq!(mutated.reports[0].verdict, Verdict::Differs);
    let beh = mutated.reports[0].behaviour.as_ref().expect("behaviour");
    assert_eq!(beh.a.states, 3);
    assert_eq!(beh.b.states, 5);
}

#[test]
fn quint_missing_import_creation_invalidates_negative_probe() {
    let tmp = tempfile::tempdir().expect("tempdir");
    let cache_dir = tmp.path().join("cache");
    let main = tmp.path().join("main.qnt");
    let opt = tmp.path().join("opt.qnt");
    let spock_path = tmp.path().join("counter.spock");

    fs::write(
        &main,
        "module main {\n\
           import opt.* from \"./opt\"\n\
           var x: int\n\
           action init = { x' = 0 }\n\
           action step = { x' = if (x < 4) x + 1 else 0 }\n\
         }\n",
    )
    .expect("write main.qnt");
    fs::write(&spock_path, COUNTER_SPOCK_MAX4).expect("write counter.spock");

    let opts = opts_with_cache(&cache_dir);
    let cold = diff_pair_paths_with_timings(&main, None, &spock_path, None, &opts);
    assert_eq!(cold.timings.side_a_loads[0].cache_status, MigrationCacheStatus::Miss);

    let warm = diff_pair_paths_with_timings(&main, None, &spock_path, None, &opts);
    assert_eq!(warm.timings.side_a_loads[0].cache_status, MigrationCacheStatus::Hit);

    // Creating previously missing `opt.qnt` MUST invalidate the Quint negative probe!
    fs::write(&opt, "module opt {\n  pure val EXTRA = 1\n}\n").expect("create opt.qnt");
    let after_create = diff_pair_paths_with_timings(&main, None, &spock_path, None, &opts);
    assert_eq!(after_create.timings.side_a_loads[0].cache_status, MigrationCacheStatus::Miss);
}

#[test]
fn root_mutation_invalidates_even_when_mtime_is_preserved() {
    let tmp = tempfile::tempdir().expect("tempdir");
    let cache_dir = tmp.path().join("cache");
    let tla_path = tmp.path().join("Counter.tla");
    let cfg_path = tmp.path().join("Counter.cfg");
    let spock_path = tmp.path().join("counter.spock");

    fs::write(
        &tla_path,
        "---- MODULE Counter ----\n\
         EXTENDS Naturals\n\
         VARIABLE x\n\
         Init == x = 0\n\
         Next == IF x < 4 THEN x' = x + 1 ELSE x' = 0\n\
         ====\n",
    )
    .expect("write Counter.tla");
    fs::write(&cfg_path, "INIT Init\nNEXT Next\n").expect("write Counter.cfg");
    fs::write(&spock_path, COUNTER_SPOCK_MAX4).expect("write counter.spock");

    let orig_mtime = fs::metadata(&tla_path).expect("metadata").modified().expect("mtime");
    let opts = opts_with_cache(&cache_dir);

    let cold = diff_pair_paths_with_timings(&tla_path, Some(&cfg_path), &spock_path, None, &opts);
    assert_eq!(cold.timings.side_a_loads[0].cache_status, MigrationCacheStatus::Miss);
    assert_eq!(cold.reports[0].verdict, Verdict::Identical);

    // Same-length replacement AND explicitly restore original mtime to test against mtime races!
    fs::write(
        &tla_path,
        "---- MODULE Counter ----\n\
         EXTENDS Naturals\n\
         VARIABLE x\n\
         Init == x = 0\n\
         Next == IF x < 2 THEN x' = x + 1 ELSE x' = 0\n\
         ====\n",
    )
    .expect("rewrite Counter.tla");
    fs::File::options()
        .write(true)
        .open(&tla_path)
        .expect("open tla for set_modified")
        .set_modified(orig_mtime)
        .expect("restore original mtime");

    let after = diff_pair_paths_with_timings(&tla_path, Some(&cfg_path), &spock_path, None, &opts);
    assert_eq!(after.timings.side_a_loads[0].cache_status, MigrationCacheStatus::Miss);
    assert_eq!(after.reports[0].verdict, Verdict::Differs);
    assert_eq!(after.reports[0].behaviour.as_ref().expect("beh").a.states, 3);
}

#[test]
fn transitive_extends_and_cfg_mutation_invalidate_cache() {
    let tmp = tempfile::tempdir().expect("tempdir");
    let cache_dir = tmp.path().join("cache");
    let leaf = tmp.path().join("Leaf.tla");
    let mid = tmp.path().join("Mid.tla");
    let root = tmp.path().join("Main.tla");
    let spock_path = tmp.path().join("counter.spock");

    fs::write(&leaf, "---- MODULE Leaf ----\nEXTENDS Naturals\nLimit == 4\n====\n")
        .expect("write Leaf.tla");
    fs::write(&mid, "---- MODULE Mid ----\nEXTENDS Naturals, Leaf\nBound == Limit\n====\n")
        .expect("write Mid.tla");
    fs::write(
        &root,
        "---- MODULE Main ----\n\
         EXTENDS Naturals, Mid\n\
         VARIABLE x\n\
         Init == x = 0\n\
         Next == IF x < Bound THEN x' = x + 1 ELSE x' = 0\n\
         ====\n",
    )
    .expect("write Main.tla");
    fs::write(&spock_path, COUNTER_SPOCK_MAX4).expect("write counter.spock");

    let opts = opts_with_cache(&cache_dir);

    // Cold miss -> Identical (5 states).
    let cold = diff_pair_paths_with_timings(&root, None, &spock_path, None, &opts);
    assert_eq!(cold.timings.side_a_loads[0].cache_status, MigrationCacheStatus::Miss);
    assert_eq!(cold.reports[0].verdict, Verdict::Identical);

    // Warm hit.
    let warm = diff_pair_paths_with_timings(&root, None, &spock_path, None, &opts);
    assert_eq!(warm.timings.side_a_loads[0].cache_status, MigrationCacheStatus::Hit);
    assert_eq!(warm.reports[0].verdict, Verdict::Identical);

    // Mutate 2-hop transitive EXTENDS dependency `Leaf.tla` (preserving mtime too!).
    let leaf_mtime = fs::metadata(&leaf).expect("leaf meta").modified().expect("leaf mtime");
    fs::write(&leaf, "---- MODULE Leaf ----\nEXTENDS Naturals\nLimit == 2\n====\n")
        .expect("mutate Leaf.tla");
    fs::File::options()
        .write(true)
        .open(&leaf)
        .expect("open leaf")
        .set_modified(leaf_mtime)
        .expect("restore leaf mtime");

    let after_leaf = diff_pair_paths_with_timings(&root, None, &spock_path, None, &opts);
    assert_eq!(after_leaf.timings.side_a_loads[0].cache_status, MigrationCacheStatus::Miss);
    assert_eq!(after_leaf.reports[0].verdict, Verdict::Differs);
    assert_eq!(after_leaf.reports[0].behaviour.as_ref().expect("beh").a.states, 3);

    // Next run hits with the updated Leaf.
    let warm2 = diff_pair_paths_with_timings(&root, None, &spock_path, None, &opts);
    assert_eq!(warm2.timings.side_a_loads[0].cache_status, MigrationCacheStatus::Hit);
    assert_eq!(warm2.reports[0].behaviour.as_ref().expect("beh").a.states, 3);

    // Now create an auto-discovered sibling `Main.cfg` that overrides `Limit <- 4` (or changes Next).
    let auto_cfg = tmp.path().join("Main.cfg");
    fs::write(&auto_cfg, "INIT Init\nNEXT Next\nCONSTANT Limit = 4\n").expect("write Main.cfg");
    let after_cfg = diff_pair_paths_with_timings(&root, None, &spock_path, None, &opts);
    assert_eq!(after_cfg.timings.side_a_loads[0].cache_status, MigrationCacheStatus::Miss);
    assert!(after_cfg.reports[0].a.cfg.is_some());
}

#[test]
fn instance_dependency_mutation_invalidates_cache_without_parent_fallback() {
    let tmp = tempfile::tempdir().expect("tempdir");
    let cache_dir = tmp.path().join("cache");
    let sub = tmp.path().join("spec");
    fs::create_dir_all(&sub).expect("create spec dir");

    // Only the exact sibling filename is visible to the current module resolver.
    fs::write(
        sub.join("Helper.tla"),
        "---- MODULE Helper ----\nEXTENDS Naturals\nLimit == 4\n====\n",
    )
    .expect("write parent Helper.tla");

    let root = sub.join("Main.tla");
    fs::write(
        &root,
        "---- MODULE Main ----\n\
         EXTENDS Naturals\n\
         VARIABLE x\n\
         H == INSTANCE Helper\n\
         Init == x = 0\n\
         Next == IF x < H!Limit THEN x' = x + 1 ELSE x' = 0\n\
         ====\n",
    )
    .expect("write Main.tla");
    let spock_path = tmp.path().join("counter.spock");
    fs::write(&spock_path, COUNTER_SPOCK_MAX4).expect("write counter.spock");

    let opts = opts_with_cache(&cache_dir);

    // 1. Cold miss -> resolves spec/Helper.tla (5 states, Identical).
    let cold = diff_pair_paths_with_timings(&root, None, &spock_path, None, &opts);
    assert_eq!(cold.timings.side_a_loads[0].cache_status, MigrationCacheStatus::Miss);
    assert_eq!(cold.reports[0].verdict, Verdict::Identical);

    // 2. Warm hit.
    let warm = diff_pair_paths_with_timings(&root, None, &spock_path, None, &opts);
    assert_eq!(warm.timings.side_a_loads[0].cache_status, MigrationCacheStatus::Hit);
    assert_eq!(warm.reports[0].verdict, Verdict::Identical);

    // A parent file cannot shadow the exact dependency or invalidate its cache entry.
    fs::write(
        tmp.path().join("Helper.tla"),
        "---- MODULE Helper ----\nEXTENDS Naturals\nLimit == 1\n====\n",
    )
    .expect("write unrelated parent Helper.tla");
    let parent_created = diff_pair_paths_with_timings(&root, None, &spock_path, None, &opts);
    assert_eq!(parent_created.timings.side_a_loads[0].cache_status, MigrationCacheStatus::Hit);
    assert_eq!(parent_created.reports, cold.reports);

    // 3. Mutate the exact INSTANCE dependency with Limit == 1!
    fs::write(
        sub.join("Helper.tla"),
        "---- MODULE Helper ----\nEXTENDS Naturals\nLimit == 1\n====\n",
    )
    .expect("write shadowing spec/Helper.tla");

    let shadowed = diff_pair_paths_with_timings(&root, None, &spock_path, None, &opts);
    assert_eq!(shadowed.timings.side_a_loads[0].cache_status, MigrationCacheStatus::Miss);
    assert_eq!(shadowed.reports[0].verdict, Verdict::Differs);
    assert_eq!(shadowed.reports[0].behaviour.as_ref().expect("beh").a.states, 2);
}

#[test]
fn unrelated_sibling_directory_does_not_invalidate_exact_instance_dependency() {
    let tmp = tempfile::tempdir().expect("tempdir");
    let cache_dir = tmp.path().join("cache");
    let project = tmp.path().join("project");
    let spec_dir = project.join("main_spec");
    let late_dir = project.join("z_lib");
    fs::create_dir_all(&spec_dir).expect("create spec dir");
    fs::create_dir_all(&late_dir).expect("create z_lib dir");

    fs::write(
        spec_dir.join("SubHelper.tla"),
        "---- MODULE SubHelper ----\nEXTENDS Naturals\nMaxX == 4\n====\n",
    )
    .expect("write main_spec/SubHelper.tla");

    let root = spec_dir.join("App.tla");
    fs::write(
        &root,
        "---- MODULE App ----\n\
         EXTENDS Naturals\n\
         VARIABLE x\n\
         S == INSTANCE SubHelper\n\
         Init == x = 0\n\
         Next == IF x < S!MaxX THEN x' = x + 1 ELSE x' = 0\n\
         ====\n",
    )
    .expect("write App.tla");
    let spock_path = tmp.path().join("counter.spock");
    fs::write(&spock_path, COUNTER_SPOCK_MAX4).expect("write counter.spock");

    let opts = opts_with_cache(&cache_dir);

    let cold = diff_pair_paths_with_timings(&root, None, &spock_path, None, &opts);
    assert_eq!(cold.timings.side_a_loads[0].cache_status, MigrationCacheStatus::Miss);
    assert_eq!(cold.reports[0].verdict, Verdict::Identical);

    let warm = diff_pair_paths_with_timings(&root, None, &spock_path, None, &opts);
    assert_eq!(warm.timings.side_a_loads[0].cache_status, MigrationCacheStatus::Hit);

    // A newly created sibling directory must not affect exact-filename resolution.
    let early_dir = project.join("a_override");
    fs::create_dir_all(&early_dir).expect("create a_override dir");
    fs::write(
        early_dir.join("SubHelper.tla"),
        "---- MODULE SubHelper ----\nEXTENDS Naturals\nMaxX == 1\n====\n",
    )
    .expect("write a_override/SubHelper.tla");

    let unchanged = diff_pair_paths_with_timings(&root, None, &spock_path, None, &opts);
    assert_eq!(unchanged.timings.side_a_loads[0].cache_status, MigrationCacheStatus::Hit);
    assert_eq!(unchanged.reports, cold.reports);

    // Removing the actual dependency must miss and fail, never fall back to a sibling.
    fs::remove_file(spec_dir.join("SubHelper.tla")).expect("remove actual dependency");
    let missing = diff_pair_paths_with_timings(&root, None, &spock_path, None, &opts);
    assert_eq!(missing.timings.side_a_loads[0].cache_status, MigrationCacheStatus::Miss);
    assert_eq!(missing.reports[0].verdict, Verdict::Error);
    assert!(missing.reports[0].notes.iter().any(|note| note.contains("SubHelper")));
}

#[test]
fn corrupted_and_truncated_cache_files_fallback_cleanly_and_heal() {
    let tmp = tempfile::tempdir().expect("tempdir");
    let cache_dir = tmp.path().join("cache");
    let tla_path = tmp.path().join("Counter.tla");
    let cfg_path = tmp.path().join("Counter.cfg");
    let spock_path = tmp.path().join("counter.spock");

    fs::write(
        &tla_path,
        "---- MODULE Counter ----\n\
         EXTENDS Naturals\n\
         VARIABLE x\n\
         Init == x = 0\n\
         Next == IF x < 4 THEN x' = x + 1 ELSE x' = 0\n\
         ====\n",
    )
    .expect("write Counter.tla");
    fs::write(&cfg_path, "INIT Init\nNEXT Next\n").expect("write Counter.cfg");
    fs::write(&spock_path, COUNTER_SPOCK_MAX4).expect("write counter.spock");

    let opts = opts_with_cache(&cache_dir);
    let cold = diff_pair_paths_with_timings(&tla_path, Some(&cfg_path), &spock_path, None, &opts);
    assert_eq!(cold.timings.side_a_loads[0].cache_status, MigrationCacheStatus::Miss);
    assert_eq!(cold.reports[0].verdict, Verdict::Identical);

    let store_path = cache_dir.join("migrate/v2/store");
    assert!(store_path.exists(), "expected store file at {}", store_path.display());

    // 1. Flip a byte in `store` (corrupt checksum/payload).
    let mut bytes = fs::read(&store_path).expect("read store");
    assert!(bytes.len() > 32);
    let last_idx = bytes.len() - 1;
    bytes[last_idx] ^= 0xff;
    fs::write(&store_path, &bytes).expect("write flipped store");

    let recovered =
        diff_pair_paths_with_timings(&tla_path, Some(&cfg_path), &spock_path, None, &opts);
    assert_eq!(recovered.timings.side_a_loads[0].cache_status, MigrationCacheStatus::Miss);
    assert_eq!(recovered.reports, cold.reports);

    // Store should have healed so the next call hits!
    let healed = diff_pair_paths_with_timings(&tla_path, Some(&cfg_path), &spock_path, None, &opts);
    assert_eq!(healed.timings.side_a_loads[0].cache_status, MigrationCacheStatus::Hit);
    assert_eq!(healed.reports, cold.reports);

    // 2. Truncate `store` to 10 bytes.
    fs::write(&store_path, &bytes[..10]).expect("write truncated store");
    let after_trunc =
        diff_pair_paths_with_timings(&tla_path, Some(&cfg_path), &spock_path, None, &opts);
    assert_eq!(after_trunc.timings.side_a_loads[0].cache_status, MigrationCacheStatus::Miss);
    assert_eq!(after_trunc.reports, cold.reports);

    // 3. Corrupt `builds` file as well.
    let builds_path = cache_dir.join("migrate/v2/builds");
    fs::write(&builds_path, b"not-valid-postcard-or-checksum").expect("corrupt builds");
    let after_builds =
        diff_pair_paths_with_timings(&tla_path, Some(&cfg_path), &spock_path, None, &opts);
    assert_eq!(after_builds.reports, cold.reports);
}

#[test]
fn no_cache_option_bypasses_read_and_write() {
    let tmp = tempfile::tempdir().expect("tempdir");
    let cache_dir = tmp.path().join("cache");
    let tla_path = tmp.path().join("Counter.tla");
    let cfg_path = tmp.path().join("Counter.cfg");
    let spock_path = tmp.path().join("counter.spock");

    fs::write(
        &tla_path,
        "---- MODULE Counter ----\n\
         EXTENDS Naturals\n\
         VARIABLE x\n\
         Init == x = 0\n\
         Next == IF x < 4 THEN x' = x + 1 ELSE x' = 0\n\
         ====\n",
    )
    .expect("write Counter.tla");
    fs::write(&cfg_path, "INIT Init\nNEXT Next\n").expect("write Counter.cfg");
    fs::write(&spock_path, COUNTER_SPOCK_MAX4).expect("write counter.spock");

    // First run with no_cache=true must bypass and not even create the cache dir.
    let no_cache_opts = DiffOptions {
        no_cache: true,
        cache_dir: Some(cache_dir.clone()),
        ..DiffOptions::default()
    };
    let bypassed =
        diff_pair_paths_with_timings(&tla_path, Some(&cfg_path), &spock_path, None, &no_cache_opts);
    assert_eq!(bypassed.timings.side_a_loads[0].cache_status, MigrationCacheStatus::Bypassed);
    assert_eq!(bypassed.reports[0].verdict, Verdict::Identical);
    assert!(!cache_dir.exists(), "no_cache must not populate cache directory");

    // Populate the cache with a normal run.
    let cached_opts = opts_with_cache(&cache_dir);
    let cold =
        diff_pair_paths_with_timings(&tla_path, Some(&cfg_path), &spock_path, None, &cached_opts);
    assert_eq!(cold.timings.side_a_loads[0].cache_status, MigrationCacheStatus::Miss);
    let warm =
        diff_pair_paths_with_timings(&tla_path, Some(&cfg_path), &spock_path, None, &cached_opts);
    assert_eq!(warm.timings.side_a_loads[0].cache_status, MigrationCacheStatus::Hit);

    // Even with a warm cache present, no_cache=true MUST bypass!
    let bypassed_again =
        diff_pair_paths_with_timings(&tla_path, Some(&cfg_path), &spock_path, None, &no_cache_opts);
    assert_eq!(bypassed_again.timings.side_a_loads[0].cache_status, MigrationCacheStatus::Bypassed);
    assert_eq!(bypassed_again.reports, cold.reports);
}

#[test]
fn git_mode_caches_tla_migrations_and_discriminates_disk_vs_git() {
    let tmp = tempfile::tempdir().expect("tempdir");
    let root = tmp.path().join("repo");
    let cache_dir = tmp.path().join("cache");
    fs::create_dir_all(&root).expect("create repo dir");

    let git = |args: &[&str]| {
        let out = Command::new("git").current_dir(&root).args(args).output().expect("run git");
        assert!(
            out.status.success(),
            "git {:?} failed: {}",
            args,
            String::from_utf8_lossy(&out.stderr)
        );
    };

    git(&["init", "-b", "main"]);
    git(&["config", "user.email", "test@example.com"]);
    git(&["config", "user.name", "Test"]);

    fs::write(
        root.join("Counter.tla"),
        "---- MODULE Counter ----\n\
         EXTENDS Naturals\n\
         VARIABLE x\n\
         Init == x = 0\n\
         Next == IF x < 4 THEN x' = x + 1 ELSE x' = 0\n\
         ====\n",
    )
    .expect("write Counter.tla");
    fs::write(root.join("Counter.cfg"), "INIT Init\nNEXT Next\n").expect("write Counter.cfg");
    git(&["add", "."]);
    git(&["commit", "-m", "init"]);

    // Edit working tree copy so HEAD vs worktree differs.
    fs::write(
        root.join("Counter.tla"),
        "---- MODULE Counter ----\n\
         EXTENDS Naturals\n\
         VARIABLE x\n\
         Init == x = 0\n\
         Next == IF x < 2 THEN x' = x + 1 ELSE x' = 0\n\
         ====\n",
    )
    .expect("edit Counter.tla");

    let opts = opts_with_cache(&cache_dir);
    let cold = diff_git_with_timings(&root, Some("HEAD"), &opts).expect("git diff cold");
    assert_eq!(cold.reports.len(), 1);
    assert_eq!(cold.reports[0].verdict, Verdict::Differs);
    assert_eq!(cold.timings.side_a_loads[0].cache_status, MigrationCacheStatus::Miss);
    assert_eq!(cold.timings.side_b_loads[0].cache_status, MigrationCacheStatus::Miss);

    let warm = diff_git_with_timings(&root, Some("HEAD"), &opts).expect("git diff warm");
    assert_eq!(warm.reports, cold.reports);
    assert_eq!(warm.timings.side_a_loads[0].cache_status, MigrationCacheStatus::Hit);
    assert_eq!(warm.timings.side_b_loads[0].cache_status, MigrationCacheStatus::Hit);
}

#[test]
fn concurrent_migrations_into_shared_cache_do_not_corrupt_store() {
    let tmp = tempfile::tempdir().expect("tempdir");
    let cache_dir = Arc::new(tmp.path().join("cache"));
    let spock_path = Arc::new(tmp.path().join("counter.spock"));
    fs::write(spock_path.as_ref(), COUNTER_SPOCK_MAX4).expect("write counter.spock");

    let mut handles = Vec::new();
    for i in 0..4usize {
        let tla = tmp.path().join(format!("Counter{i}.tla"));
        let cfg = tmp.path().join(format!("Counter{i}.cfg"));
        fs::write(
            &tla,
            format!(
                "---- MODULE Counter{i} ----\n\
                 EXTENDS Naturals\n\
                 VARIABLE x\n\
                 Init == x = 0\n\
                 Next == IF x < 4 THEN x' = x + 1 ELSE x' = 0\n\
                 ====\n"
            ),
        )
        .expect("write tla");
        fs::write(&cfg, "INIT Init\nNEXT Next\n").expect("write cfg");

        let cache = Arc::clone(&cache_dir);
        let spk = Arc::clone(&spock_path);
        handles.push(thread::spawn(move || {
            let opts = opts_with_cache(cache.as_ref());
            let out = diff_pair_paths_with_timings(&tla, Some(&cfg), spk.as_ref(), None, &opts);
            assert_eq!(out.reports.len(), 1);
            assert_eq!(out.reports[0].verdict, Verdict::Identical);
        }));
    }
    for h in handles {
        h.join().expect("thread finished cleanly");
    }

    // Every one of the 4 concurrent entries must now be intact and hit the cache!
    let opts = opts_with_cache(cache_dir.as_ref());
    for i in 0..4usize {
        let tla = tmp.path().join(format!("Counter{i}.tla"));
        let cfg = tmp.path().join(format!("Counter{i}.cfg"));
        let warm = diff_pair_paths_with_timings(&tla, Some(&cfg), spock_path.as_ref(), None, &opts);
        assert_eq!(
            warm.timings.side_a_loads[0].cache_status,
            MigrationCacheStatus::Hit,
            "entry {i} lost during concurrent commits"
        );
        assert_eq!(warm.reports[0].verdict, Verdict::Identical);
    }
}

#[cfg(unix)]
#[test]
fn quint_repointing_symlink_alias_invalidates_cache() {
    use std::os::unix::fs::symlink;

    let tmp = tempfile::tempdir().expect("tempdir");
    let cache_dir = tmp.path().join("cache");
    let real = tmp.path().join("real.qnt");
    let alt = tmp.path().join("alt.qnt");
    let alias = tmp.path().join("alias.qnt");
    let main = tmp.path().join("main.qnt");
    let spock_path = tmp.path().join("counter.spock");

    fs::write(&real, "module real_mod {\n  pure val LIMIT = 4\n}\n").expect("write real.qnt");
    fs::write(&alt, "module alt_mod {\n  pure val LIMIT = 2\n}\n").expect("write alt.qnt");
    symlink(&real, &alias).expect("symlink alias.qnt -> real.qnt");

    // `resolve_file` pops pending imports LIFO, so `./real` is loaded first and canonical-path
    // deduplication skips `./alias` while it points to `real.qnt`.
    fs::write(
        &main,
        "module main {\n\
           import alt_mod.* from \"./alias\"\n\
           import real_mod.* from \"./real\"\n\
           var x: int\n\
           action init = { x' = 0 }\n\
           action step = { x' = if (x < LIMIT) x + 1 else 0 }\n\
         }\n",
    )
    .expect("write main.qnt");
    fs::write(&spock_path, COUNTER_SPOCK_MAX4).expect("write counter.spock");

    let opts = opts_with_cache(&cache_dir);

    // 1. Cold miss -> resolves `real_mod` (LIMIT = 4, 5 states, Identical).
    let cold = diff_pair_paths_with_timings(&main, None, &spock_path, None, &opts);
    assert_eq!(cold.timings.side_a_loads[0].cache_status, MigrationCacheStatus::Miss);
    assert_eq!(cold.reports[0].verdict, Verdict::Identical, "notes: {:?}", cold.reports[0].notes);

    // 2. Warm hit -> byte-identical while symlink still points to `real.qnt`.
    let warm = diff_pair_paths_with_timings(&main, None, &spock_path, None, &opts);
    assert_eq!(warm.timings.side_a_loads[0].cache_status, MigrationCacheStatus::Hit);
    assert_eq!(warm.reports, cold.reports);

    // 3. Re-point `alias.qnt -> alt.qnt` (LIMIT = 2): MUST invalidate cache and observe Differs!
    fs::remove_file(&alias).expect("remove old alias symlink");
    symlink(&alt, &alias).expect("re-point alias.qnt -> alt.qnt");

    let repointed = diff_pair_paths_with_timings(&main, None, &spock_path, None, &opts);
    assert_eq!(
        repointed.timings.side_a_loads[0].cache_status,
        MigrationCacheStatus::Miss,
        "re-pointing a skipped symlink alias must invalidate the migration cache"
    );
    assert_eq!(repointed.reports[0].verdict, Verdict::Differs);
    let beh = repointed.reports[0].behaviour.as_ref().expect("behaviour");
    assert_eq!(beh.a.states, 3);
    assert_eq!(beh.b.states, 5);

    // 4. Subsequent run hits the refreshed cache entry.
    let warm_after = diff_pair_paths_with_timings(&main, None, &spock_path, None, &opts);
    assert_eq!(warm_after.timings.side_a_loads[0].cache_status, MigrationCacheStatus::Hit);
    assert_eq!(warm_after.reports, repointed.reports);
}

#[cfg(unix)]
#[test]
fn quint_repointing_symlink_onto_already_visited_file_invalidates_cache() {
    use std::os::unix::fs::symlink;

    let tmp = tempfile::tempdir().expect("tempdir");
    let cache_dir = tmp.path().join("cache");
    let (d1, d2, other) = (tmp.path().join("d1"), tmp.path().join("d2"), tmp.path().join("other"));
    for d in [&d1, &d2, &other] {
        fs::create_dir_all(d).expect("mkdir");
    }
    // `d1/x.qnt` and `other/x.qnt` are distinct files with identical content; each imports the
    // `./y` beside its *lexical* path. Only `d2/y.qnt` defines `W`.
    let x = "module X {\n  import Y.* from \"./y\"\n}\n";
    fs::write(d1.join("x.qnt"), x).expect("write d1/x.qnt");
    fs::write(other.join("x.qnt"), x).expect("write other/x.qnt");
    fs::write(d1.join("y.qnt"), "module Y {\n  pure val UNUSED = 0\n}\n").expect("write d1/y");
    fs::write(
        d2.join("y.qnt"),
        "module Y {\n  pure val UNUSED = 0\n}\nmodule W {\n  pure val LIMIT = 4\n}\n",
    )
    .expect("write d2/y");
    symlink(other.join("x.qnt"), d2.join("x.qnt")).expect("symlink d2/x.qnt -> other/x.qnt");

    let main = tmp.path().join("main.qnt");
    fs::write(
        &main,
        "module main {\n\
           import X.* from \"./d2/x\"\n\
           import X.* from \"./d1/x\"\n\
           import W.*\n\
           var x: int\n\
           action init = { x' = 0 }\n\
           action step = { x' = if (x < LIMIT) x + 1 else 0 }\n\
         }\n",
    )
    .expect("write main.qnt");
    let spock_path = tmp.path().join("counter.spock");
    fs::write(&spock_path, COUNTER_SPOCK_MAX4).expect("write counter.spock");

    let opts = opts_with_cache(&cache_dir);
    let cold = diff_pair_paths_with_timings(&main, None, &spock_path, None, &opts);
    assert_eq!(cold.timings.side_a_loads[0].cache_status, MigrationCacheStatus::Miss);
    assert_eq!(cold.reports[0].verdict, Verdict::Identical, "notes: {:?}", cold.reports[0].notes);
    let warm = diff_pair_paths_with_timings(&main, None, &spock_path, None, &opts);
    assert_eq!(warm.timings.side_a_loads[0].cache_status, MigrationCacheStatus::Hit);

    // Re-point `d2/x.qnt` at the already-visited `d1/x.qnt`: every lexical path keeps identical
    // bytes, but canonical-path dedup now skips `d2/x.qnt`, so `d2/y.qnt` (and `W`) is never loaded.
    fs::remove_file(d2.join("x.qnt")).expect("remove symlink");
    symlink(d1.join("x.qnt"), d2.join("x.qnt")).expect("re-point d2/x.qnt -> d1/x.qnt");

    let fresh = diff_pair_paths_with_timings(
        &main,
        None,
        &spock_path,
        None,
        &DiffOptions { no_cache: true, ..opts.clone() },
    );
    let cached = diff_pair_paths_with_timings(&main, None, &spock_path, None, &opts);
    assert_ne!(cached.timings.side_a_loads[0].cache_status, MigrationCacheStatus::Hit);
    assert_eq!(cached.reports, fresh.reports, "cache must never diverge from a fresh migration");
}
