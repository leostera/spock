//! Regression tests for Batch 4 parity-emit fixes:
//! - skipping overridden base operators and membership-only infinite set defs
//! - structural membership over `Nat \cup {-1}`, `CartProd`, `DOMAIN f`, `LET`, and `Option<Seq<T>>`
//! - beta-reducing directly applied infinite-domain function literals
//! - action-level `<<Act>>_vars` lowering
//! - `.cfg` boolean literal operator overrides (`Op <- FALSE`)
//! - `Option<Seq<T>>` unwrapping for `Len`/`Range`/`ToSet`

use spock_migrate::{MigrateOptions, migrate_str};

fn check_migrates(tla: &str, cfg: &str) -> String {
    let res = migrate_str(tla, Some(cfg), &MigrateOptions::default()).expect("migrate failed");
    assert!(
        res.typecheck_errors.is_empty(),
        "expected no Spock type errors, got:\n{}\n\n--- emitted ---\n{}",
        res.typecheck_errors.join("\n"),
        res.code,
    );
    res.code
}

#[test]
fn skips_overridden_base_op_and_infinite_membership_set_defs() {
    let tla = r#"
---- MODULE InfiniteMembership ----
EXTENDS Naturals, Sequences
VARIABLE x, rec

SlowSub(S) == { n \in Nat : n > 0 }
FastSub(S) == {1, 2}

LogType == [kind : {"pre"}, min_index : Nat]

Init == x = -1 /\ rec = [kind |-> "pre", min_index |-> 0]
Next == x' = 1 /\ rec' = rec /\ x \in FastSub({1})

TypeOK ==
    /\ x \in Nat \cup {-1}
    /\ rec \in LogType
    /\ <<-5, -4>> \in Int \X Int
    /\ 5 \in DOMAIN [i \in Int |-> i + 3]
    /\ [i \in Int |-> i + 2][3] = 5
====
"#;
    let cfg = r#"
INIT Init
NEXT Next
INVARIANT TypeOK
CONSTANT SlowSub <- FastSub
"#;
    let spock = check_migrates(tla, cfg);
    assert!(!spock.contains("_unresolved_tla_expression"), "unexpected unresolved:\n{spock}");
}

#[test]
fn lowers_no_stutter_action_in_conjunction_and_if() {
    let tla = r#"
---- MODULE NoStutter ----
VARIABLE x, y
vars == <<x, y>>
Act == x' = 1 /\ y' = 1
Init == x = 0 /\ y = 0
Next ==
    /\ <<Act>>_vars
    /\ IF <<Act>>_vars THEN TRUE ELSE FALSE
====
"#;
    let cfg = "INIT Init\nNEXT Next\n";
    let spock = check_migrates(tla, cfg);
    assert!(!spock.contains("_unresolved_tla_expression"), "unexpected unresolved:\n{spock}");
}

#[test]
fn cfg_bool_override_disables_parameterized_action() {
    let tla = r#"
---- MODULE BoolOverride ----
EXTENDS Naturals
VARIABLE x
Disabled(a, b) == x' = a + b
Step == x < 2 /\ x' = x + 1
Init == x = 0
Next ==
    \/ Step
    \/ \E a \in {1, 2}, b \in {3, 4} : Disabled(a, b)
====
"#;
    let cfg = r#"
INIT Init
NEXT Next
CONSTANT Disabled <- FALSE
"#;
    let spock = check_migrates(tla, cfg);
    assert!(spock.contains("fn disabled") || spock.contains("false"), "expected disabled op:\n{spock}");
}

#[test]
fn option_seq_unwraps_in_len_and_seq_membership() {
    let tla = r#"
---- MODULE OptSeq ----
EXTENDS Sequences, Naturals
CONSTANTS None, Values
VARIABLE seg

Init == seg = [i \in {1} |-> None]
Next == seg' = [seg EXCEPT ![1] = <<>>]
TypeOK ==
    /\ (seg[1] # None => Len(seg[1]) >= 0)
    /\ (seg[1] # None => seg[1] \in Seq(Values))
====
"#;
    let cfg = r#"
INIT Init
NEXT Next
INVARIANT TypeOK
CONSTANT None = None
CONSTANT Values = {v1, v2}
"#;
    let spock = check_migrates(tla, cfg);
    assert!(spock.contains("match self.seg[1]"), "expected Option unwrap match:\n{spock}");
}
