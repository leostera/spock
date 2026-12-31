use spock_engine::{Options, Outcome, check};
use spock_migrate::{MigrateOptions, migrate_str};

fn verify(source: &str, name: &str, expected: fn(&Outcome) -> bool, states: u64) {
    for optimize in [false, true] {
        let cfg = format!("INIT Init NEXT Next INVARIANT {name}");
        let m = migrate_str(source, Some(&cfg), &MigrateOptions { optimize, ..Default::default() })
            .unwrap();
        assert!(m.typecheck_errors.is_empty(), "{:?}\n{}", m.typecheck_errors, m.code);
        assert!(m.diagnostics.is_empty(), "{:?}\n{}", m.diagnostics, m.code);
        let p = spock_types::load("rows.spock", &m.code, None).unwrap();
        let report = check(&p, &Options { workers: 1, ..Options::exact() });
        assert!(report.unchecked.is_empty());
        assert!(expected(&report.outcome), "{name}: {report:?}\n{}", m.code);
        assert_eq!(report.distinct, states);
    }
}

#[test]
fn concrete_reads_follow_nested_keys_without_freezing_state() {
    let source = r"---- MODULE Rows ----
EXTENDS Naturals
VARIABLE x
Init == x = 1
Next == x' = 3 - x
Rows[i \in 0..4] == [j \in 0..i |->
      IF j = 0 THEN [k \in 0..2 |-> IF k = 0 THEN x ELSE Rows[i][0][k-1] + 1]
      ELSE IF j = 1 THEN x ELSE Rows[i][j-1] + x]
Cube[i, j \in 0..3] == [k \in 0..3 |->
      IF k = 0 THEN i+j ELSE Cube[i,j][k-1]+1]
Exact == /\ Rows[2][0][2] = x+2
         /\ Rows[3][3] = x+x+x
         /\ DOMAIN Rows[2] = 0..2
         /\ DOMAIN Rows[2][0] = 0..2
         /\ Cube[1,2] = [k \in 0..3 |-> k+3]
         /\ DOMAIN Cube = (0..3) \X (0..3)
Bad == Rows[3][3] = 3
BadDomain == DOMAIN Rows[2] = 0..4
====";
    verify(source, "Exact", |o| matches!(o, Outcome::Ok), 2);
    verify(
        source,
        "Bad",
        |o| matches!(o, Outcome::InvariantViolated {trace,..} if trace.len() == 2),
        2,
    );
    verify(
        source,
        "BadDomain",
        |o| matches!(o, Outcome::InvariantViolated {trace,..} if trace.len() == 1),
        1,
    );
}

#[test]
fn domain_of_a_row_demands_entries_that_a_single_lookup_can_skip() {
    let source = r"---- MODULE Err ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1-x
Rows[i \in 0..3] == [j \in 0..1 |->
      IF j = 0 THEN 1 \div x ELSE IF i = 0 THEN 0 ELSE Rows[i-1][1] + 1]
Chosen == Rows[2][1] = 2
Keys == DOMAIN Rows[2] = 0..1
Partial == Rows[2][0] = 1
Root == DOMAIN Rows = 0..3
Mixed[i \in 0..3] == [j \in 0..1 |->
      IF j = 0 THEN [k \in 0..1 |-> 1 \div x]
      ELSE IF i = 0 THEN 0 ELSE Mixed[i-1][1] + 1]
Outer == DOMAIN Mixed[2] = 0..1
Inner == DOMAIN Mixed[2][0] = 0..1
====";
    for name in ["Root", "Chosen"] {
        verify(source, name, |o| matches!(o, Outcome::Ok), 2);
    }
    for name in ["Keys", "Partial", "Outer", "Inner"] {
        verify(
            source,
            name,
            |o| matches!(o, Outcome::Error { message, .. } if message.contains("division by zero")),
            1,
        );
    }
}
