use spock_engine::{Options, Outcome, check};
use spock_migrate::{MigrateOptions, migrate_str};

fn check_invariant(inv: &str, optimize: bool) -> Result<Outcome, Vec<String>> {
    check_with_value("0", inv, optimize)
}

fn check_with_value(value: &str, inv: &str, optimize: bool) -> Result<Outcome, Vec<String>> {
    let source = format!(
        r"---- MODULE SeqProbe ----
EXTENDS Integers, Sequences
VARIABLE x
Init == x = {value}
Next == UNCHANGED x
Inv == {inv}
===="
    );
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let r = migrate_str(&source, Some(cfg), &MigrateOptions { optimize, ..Default::default() })
        .unwrap();
    if !r.typecheck_errors.is_empty() {
        return Err(r.typecheck_errors);
    }
    let program = spock_types::load("seq.spock", &r.code, None).unwrap();
    let report = check(&program, &Options::exact());
    assert!(report.unchecked.is_empty(), "{}", r.code);
    Ok(report.outcome)
}

#[test]
fn one_based_functions_preserve_elements_and_domain() {
    for inv in [
        r"LET s == [i \in 1..2 |-> i] IN Tail(s) = <<2>>",
        r"LET s == [i \in 1..2 |-> i] IN Append(s,3) = <<1,2,3>>",
        r"LET s == [i \in 1..2 |-> i] IN SubSeq(s,1,1) = <<1>>",
        r"LET s == [i \in 1..2 |-> i] IN Head(s) = 1 /\ Len(s) = 2",
        r"Tail([i \in 1..2 |-> i]) = <<2>>",
        r"LET s == [i \in 1..2 |-> i] IN <<>> \o s = <<1,2>>",
        r"LET s == [i \in 1..0 |-> i] IN <<>> \o s = <<>>",
        r"LET s == [i \in 1..(-1) |-> i] IN <<>> \o s = <<>>",
        r"[i \in 1..2 |-> i] = <<1,2>>",
        r"DOMAIN [i \in 1..2 |-> i] = 1..2",
        r"LET s == [i \in 1..2 |-> i] IN [s EXCEPT ![3] = 7] = <<1,2>>",
        r"LET s == [i \in 1..2 |-> i] IN s = <<1,2>> /\ DOMAIN s = 1..2 /\ s[1] = 1",
        r"SelectSeq([i \in 1..3 |-> i], LAMBDA i : i > 1) = <<2,3>>",
        r"LET s == [i \in 1..3 |-> i] kept == SelectSeq(s, LAMBDA i : i > 1) IN kept = <<2,3>>",
    ] {
        for optimize in [true, false] {
            assert_eq!(check_invariant(inv, optimize), Ok(Outcome::Ok), "{inv}");
        }
    }
    assert!(matches!(
        check_invariant(r"LET s == [i \in 1..2 |-> i] IN <<>> \o s = <<2,1>>", true),
        Ok(Outcome::InvariantViolated { .. })
    ));
}

#[test]
fn non_sequences_and_potentially_partial_functions_are_refused() {
    for inv in [
        r"<<>> \o [i \in 0..1 |-> i] = <<0,1>>",
        r"<<>> \o [i \in {1,3} |-> i] = <<1,3>>",
        r"LET s == [i \in 1..2 |-> 1 \div (2-i)] IN s[1] = 1",
    ] {
        for optimize in [true, false] {
            assert!(check_invariant(inv, optimize).is_err(), "{inv}");
        }
    }
}

#[test]
fn dynamic_batch_appends_in_index_order() {
    let source = r"---- MODULE Batch ----
EXTENDS Integers, Sequences
VARIABLES q, n
Init == q = <<0>> /\ n = 2
Next == /\ n > 0
        /\ LET start == n + 1
               batch == [i \in 1..n |-> start + i - 1]
           IN /\ q' = q \o batch
              /\ n' = 0
Inv == n > 0 \/ q = <<0,3,4>>
====";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let r = migrate_str(source, Some(cfg), &MigrateOptions::default()).unwrap();
    assert!(r.typecheck_errors.is_empty(), "{:?}\n{}", r.typecheck_errors, r.code);
    let program = spock_types::load("batch.spock", &r.code, None).unwrap();
    let report = check(&program, &Options::exact());
    assert_eq!(report.outcome, Outcome::Ok);
    assert_eq!(report.distinct, 2);
    assert!(report.unchecked.is_empty());
}

#[test]
fn sequence_elements_follow_the_function_body() {
    for inv in [
        r#"LET s == [i \in 1..2 |-> "a"] IN <<>> \o s = <<"a", "a">>"#,
        r#"SelectSeq([i \in 1..2 |-> "a"], LAMBDA e : e = "a") = <<"a", "a">>"#,
        r"LET s == [i \in 1..2 |-> i = 1] IN <<>> \o s = <<TRUE, FALSE>>",
    ] {
        assert_eq!(check_invariant(inv, true), Ok(Outcome::Ok), "{inv}");
    }
    for (value, inv) in [
        (r#""a""#, r#"LET s == [i \in 1..2 |-> x] IN <<>> \o s = <<"a", "a">>"#),
        ("[v |-> 1]", r"LET s == [i \in 1..2 |-> x] IN <<>> \o s = <<x,x>>"),
        ("[v |-> 1]", r"SelectSeq([i \in 1..2 |-> x], LAMBDA e : e.v = 1) = <<x,x>>"),
    ] {
        assert_eq!(check_with_value(value, inv, true), Ok(Outcome::Ok), "{inv}");
    }
}

#[test]
fn last_element_projection_and_left_biased_sequence_override() {
    for (key, value, states) in [
        (2, "2", Some(4)),
        (1, "2", Some(2)),
        (3, "2", None),               // A gap would stop being a sequence.
        (1, r"1 \div (y - 1)", None), // A shadowed value is still evaluated.
    ] {
        let source = format!(
            r"---- MODULE Extension ----
EXTENDS Integers, Sequences, TLC
TailItem(s) == s[Len(s)]
VARIABLES x,y
Init == x = <<>> /\ y = 1
Next == \/ x = <<>> /\ x' = Append(x, y) /\ y' = y
        \/ x # <<>> /\ x' = x @@ ({key} :> {value}) /\ y' = TailItem(x)
TypeOK == y \in Nat
Inv == x = <<>> \/ TailItem(x) = Len(x)
===="
        );
        let out = migrate_str(
            &source,
            Some("INIT Init NEXT Next INVARIANT TypeOK Inv"),
            &MigrateOptions::default(),
        )
        .unwrap();
        assert!(out.typecheck_errors.is_empty(), "{:?}\n{}", out.typecheck_errors, out.code);
        let p = spock_types::load("extend.spock", &out.code, None).unwrap();
        let report = check(&p, &Options::exact());
        if let Some(count) = states {
            assert!(matches!(report.outcome, Outcome::Ok), "{report:?}\n{}", out.code);
            assert_eq!(report.distinct, count, "{}", out.code);
        } else {
            assert!(matches!(report.outcome, Outcome::Error { .. }), "{report:?}\n{}", out.code);
        }
    }
}

#[test]
fn sequence_overrides_keep_one_based_keys_and_left_priority() {
    let source = r"---- MODULE SeqOverride ----
EXTENDS Naturals, Sequences, TLC
VARIABLES step, s
Init == step = 0 /\ s = Append(<<10>>, 20)
Next == step = 0 /\ step' = 1 /\ s' = (1 :> 99) @@ s
Left == (1 :> 99) @@ s
Right == s @@ (1 :> 99)
Sparse == (0 :> 99) @@ <<10>>
Good == /\ Len(s) = 2 /\ s[2] = 20
        /\ Left[1] = 99 /\ Left[2] = 20
        /\ Right[1] = s[1] /\ Right[2] = 20
        /\ Sparse[0] = 99 /\ Sparse[1] = 10
        /\ ((3 :> 99) @@ s)[3] = 99
        /\ (step = 1 => s[1] = 99)
Bad == step = 1 => s[1] = 10 /\ s[2] = 99
====";
    for optimize in [true, false] {
        for inv in ["Good", "Bad"] {
            let cfg = format!("INIT Init\nNEXT Next\nINVARIANT {inv}\nCHECK_DEADLOCK FALSE\n");
            let opts = MigrateOptions { optimize, ..Default::default() };
            let out = migrate_str(source, Some(&cfg), &opts).unwrap();
            assert!(out.typecheck_errors.is_empty(), "{:?}\n{}", out.typecheck_errors, out.code);
            let p = spock_types::load("seq_override.spock", &out.code, None).unwrap();
            let r = check(&p, &Options { workers: 1, ..Options::exact() });
            assert!(r.unchecked.is_empty());
            assert_eq!((r.distinct, r.generated), (2, 2), "{r:?}\n{}", out.code);
            if inv == "Good" {
                assert_eq!(r.outcome, Outcome::Ok);
            } else {
                assert!(
                    matches!(r.outcome, Outcome::InvariantViolated { trace, .. } if trace.len() == 2)
                );
            }
        }
    }
}
