//! Finiteness checks for compound TLA+ sets and function domains.

use spock_engine::{Options, Outcome, check};
use spock_migrate::{MigrateOptions, migrate_str};

fn check_migrated(name: &str, code: &str) -> spock_engine::Report {
    let program = spock_types::load(name, code, None).unwrap_or_else(|err| {
        panic!("spock_types::load failed for {name}:\n{code}\nerror: {err:?}")
    });
    let report = check(&program, &Options { workers: 1, ..Options::exact() });
    assert!(report.unchecked.is_empty(), "{report:?}");
    report
}

#[test]
fn compound_finite_sets_preserve_errors_and_refuse_unknown_domains() {
    // Test at the first successor, so a dropped invariant or a folded
    // answer cannot masquerade as success when the argument is infinite.
    let tla = r#"
---- MODULE CompoundFinite ----
EXTENDS Integers, FiniteSets, Sequences
VARIABLES x, F, h, s
Faulty == 1..2
M == {"echo", "ready"}
ByzMsgs == Faulty \X M
InfFn == [n \in Nat |-> n]
Init == x = 0 /\ F = {1} /\ h = [i \in 1..2 |-> 0] /\ s = <<1, 2>>
Next == x' = 1 - x /\ F' = F \cup {2} /\ UNCHANGED <<h, s>>
Inv == x = 0 \/ IsFiniteSet(ARG)
====
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    for optimize in [false, true] {
        let options = MigrateOptions { optimize, ..Default::default() };
        let migrate =
            |arg: &str| migrate_str(&tla.replace("ARG", arg), Some(cfg), &options).unwrap();
        let check = |arg: &str| {
            let m = migrate(arg);
            assert!(
                m.typecheck_errors.is_empty(),
                "{arg} (optimize={optimize}): {:?}\n{}",
                m.typecheck_errors,
                m.code
            );
            check_migrated("compound_finite.spock", &m.code).outcome
        };

        // Finite shapes accepted and verified true.
        for finite in [
            "F",
            "ByzMsgs",
            r"(F \cap Nat) \cup {1}",
            r"[(1..(1-x)) -> Nat]",
            r"[a : {}, b : Nat]",
            r"F \X {1}",
            r"F \cup {1}",
            r"F \ {1}",
            r"F \cap {1, 2}",
            r"F \ Nat",
            r"F \cap Nat",
            r"{y \in F : y > 0}",
            r"{y + 1 : y \in F}",
            r"[F -> {1}]",
            r"[a : F, b : {1}]",
            "DOMAIN h",
            "DOMAIN s",
            r"DOMAIN [i \in F |-> i]",
            r"{} \X Nat",
            r"Nat \X {}",
            r"[{} -> Nat]",
            r"F \X Seq({})",
            r"F \cup Seq({})",
        ] {
            assert_eq!(check(finite), Outcome::Ok, "{finite} (optimize={optimize})");
        }

        // Negative controls: infinite sets MUST evaluate to false (InvariantViolated), never Ok.
        for infinite in [
            "Nat",
            "Int",
            "Seq(SUBSET Nat)",
            "Seq(Seq({}))",
            "Seq({1})",
            r"{1} \X Nat",
            r"Nat \X {1}",
            r"F \X Nat",
            r"F \X Int",
            r"F \X Seq({1})",
            r"F \cup Nat",
            r"Nat \cup F",
            r"F \cup Int",
            r"F \cup Seq({1})",
            r"Nat \ {0}",
            r"[{1} -> Nat]",
            r"[F -> Nat]",
            r"[F -> Seq({1})]",
            r"[a : F, b : Nat]",
            r"DOMAIN [n \in Nat |-> n]",
        ] {
            assert!(
                matches!(
                    check(infinite),
                    Outcome::InvariantViolated { trace, .. } if trace.len() == 2
                ),
                "{infinite} (optimize={optimize})"
            );
        }

        // Unknown / unprovable / non-set shapes MUST be refused, never reported as finite.
        for refused in [
            r"Nat \ Int",
            r"Nat \cap Int",
            r"{n \in Nat : n > 0}",
            r"{n + 1 : n \in Nat}",
            r"[Nat -> {1, 2}]",
            r"[Nat -> {1}]",
            r"F \X h",
            r"F \cup h",
            r"{} \X h",
            "DOMAIN F",
            "DOMAIN InfFn",
        ] {
            let m = migrate(refused);
            assert!(
                !m.typecheck_errors.is_empty(),
                "{refused} (optimize={optimize}) should be refused:\n{}",
                m.code
            );
        }

        // TLC evaluates both operands, even when the result follows from
        // the first, and constructs a finite function before taking DOMAIN.
        for err in [
            r"{y \in {0} : 1 \div y = 1}",
            r"{1 \div y : y \in {0}}",
            r"DOMAIN [i \in {0} |-> 1 \div i]",
            r"Nat \cup {1 \div (1 - x)}",
            r"F \cap {1 \div (1 - x)}",
            r"F \ {1 \div (1 - x)}",
            r"[{} -> {1 \div (1 - x)}]",
            r"[a : {}, b : {1 \div (1 - x)}]",
        ] {
            assert!(
                matches!(check(err), Outcome::Error { message, trace, .. } if message.contains("zero") && trace.len() == 2),
                "{err} (optimize={optimize})"
            );
        }
    }

    // bcastByz pattern: ASSUME IsFiniteSet(ByzMsgs) with ByzMsgs == Faulty \X M.
    let bcast = r#"
---- MODULE BcastShape ----
EXTENDS Integers, FiniteSets
CONSTANTS N, F
Corr == 1..(N - F)
Faulty == (N - F + 1)..N
M == {"ECHO"}
ByzMsgs == Faulty \X M
ASSUME IsFiniteSet(Corr) /\ IsFiniteSet(Faulty) /\ IsFiniteSet(ByzMsgs)
VARIABLE rcvd
Init == rcvd = {}
Next == \E m \in ByzMsgs : rcvd' = rcvd \cup {m}
====
"#;
    let bcast_cfg = "CONSTANT N = 3\nCONSTANT F = 1\nINIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
    for optimize in [false, true] {
        let options = MigrateOptions { optimize, ..Default::default() };
        let m = migrate_str(bcast, Some(bcast_cfg), &options).unwrap();
        assert!(
            m.typecheck_errors.is_empty(),
            "bcastByz shape (optimize={optimize}): {:?}\n{}",
            m.typecheck_errors,
            m.code
        );
        let report = check_migrated("bcast_shape.spock", &m.code);
        assert_eq!(report.outcome, Outcome::Ok, "bcastByz shape (optimize={optimize})");
        assert_eq!(report.distinct, 2, "bcastByz shape (optimize={optimize})");
    }
}
