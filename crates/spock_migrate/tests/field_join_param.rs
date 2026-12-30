use std::path::Path;

use spock_engine::{Options, Outcome, check};
use spock_migrate::{MigrateOptions, migrate_file};

#[test]
fn durable_handles_helper_parameter_unifies_with_widened_record_field() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../docs/notes/diff-triage/durable_handles_union_param");
    let tla = dir.join("DurableHandlesMin.tla");
    let cfg = dir.join("DurableHandlesMin.cfg");

    for optimize in [true, false] {
        let migrated =
            migrate_file(&tla, Some(&cfg), &MigrateOptions { optimize, ..Default::default() })
                .expect("migrate_file should succeed on DurableHandlesMin");
        assert!(
            migrated.typecheck_errors.is_empty(),
            "typecheck errors (optimize={optimize}): {:?}\n{}",
            migrated.typecheck_errors,
            migrated.code
        );
        assert!(
            migrated.diagnostics.is_empty(),
            "diagnostics (optimize={optimize}): {:?}\n{}",
            migrated.diagnostics,
            migrated.code
        );

        let program = spock_types::load("durable_handles_min.spock", &migrated.code, None)
            .expect("migrated DurableHandlesMin should typecheck");
        let report = check(&program, &Options { workers: 1, ..Options::exact() });
        assert!(report.unchecked.is_empty(), "unchecked: {:?}", report.unchecked);
        match &report.outcome {
            Outcome::InvariantViolated { name, trace, .. } => {
                assert!(
                    name.ends_with("inv") || name.ends_with("Inv"),
                    "expected Inv violation, got {name}"
                );
                assert_eq!(
                    trace.len(),
                    3,
                    "expected shortest 3-state counterexample, got {}",
                    trace.len()
                );
            }
            other => panic!(
                "expected Inv violation (optimize={optimize}), got {other:?}\n{}",
                migrated.code
            ),
        }
    }
}
