//! Regressions for sTLA+ import clusters owned by the emitter.

use spock_migrate::{MigrateOptions, migrate_file, migrate_str};

fn typechecks(tla: &str, cfg: &str) -> String {
    let migrated = migrate_str(tla, Some(cfg), &MigrateOptions::default())
        .unwrap_or_else(|err| panic!("migrate failed: {err}"));
    assert!(
        migrated.typecheck_errors.is_empty(),
        "{:?}\n{}",
        migrated.typecheck_errors,
        migrated.code
    );
    assert!(!migrated.code.is_empty());
    migrated.code
}

#[test]
fn action_implication_is_not_called_as_a_value() {
    let code = typechecks(
        r#"
---- MODULE ImpAction ----
EXTENDS Naturals
VARIABLES x, y
Bump == x' = x + 1 /\ UNCHANGED y
Step == (x < 3 => Bump) /\ y' = y + 1 /\ UNCHANGED x
Init == x = 0 /\ y = 0
Next == Step \/ \E n \in {1, 2} : (x < n => Bump) /\ y' = n /\ UNCHANGED x
====
"#,
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    );
    assert!(code.contains("if "), "{code}");
    assert!(!code.contains("==> self.bump"), "{code}");
}

#[test]
fn to_string_and_random_subset_are_bound() {
    let code = typechecks(
        r#"
---- MODULE Printed ----
EXTENDS TLC, Naturals, FiniteSets
CONSTANTS N, K
VARIABLE x
Init == x = 0 /\ Print(ToString(Cardinality(N)) \o ToString(K), TRUE)
Next == x' = x + 1 /\ UNCHANGED <<>>
Inv == Print(ToString(x), TRUE) /\ Cardinality(RandomSubset(K, N)) = K
====
"#,
        "CONSTANTS N = {a, b, c}\nK = 2\nINIT Init\nNEXT Next\nINVARIANT Inv\n",
    );
    assert!(code.contains("_shown"), "{code}");
    assert!(!code.contains(".subsets()"), "{code}");
    assert!(code.contains("_sample_size"), "{code}");
    assert!(!code.contains("to_string("), "{code}");
    assert!(!code.contains("random_subset("), "{code}");
}

#[test]
fn pick_successor_constraint_is_the_pure_definition() {
    let code = typechecks(
        r#"
---- MODULE Pick ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x + 1
NoDead == PickSuccessor(x' # 2)
====
"#,
        "INIT Init\nNEXT Next\nACTION_CONSTRAINT NoDead\n",
    );
    assert!(code.contains("_pick_successor"), "{code}");
    assert!(!code.contains("pick_successor("), "{code}");
}

#[test]
fn parameterized_instance_argument_keeps_arithmetic() {
    let dir = std::env::temp_dir().join(format!("spock-inst-arg-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let src = dir.join("Rec.tla");
    std::fs::write(
        &src,
        r#"
---- MODULE Rec ----
EXTENDS Naturals
RECURSIVE g(_)
foo(n) == INSTANCE RecA WITH A <- g, b <- n
g(n) == IF n = 0 THEN 1 ELSE n * foo(n-1)!h
====
"#,
    )
    .unwrap();
    std::fs::write(
        dir.join("RecA.tla"),
        r#"
---- MODULE RecA ----
CONSTANT A(_), b
h == A(b)
====
"#,
    )
    .unwrap();
    let migrated = migrate_file(&src, None, &MigrateOptions::default()).unwrap();
    assert!(
        migrated.typecheck_errors.is_empty(),
        "{:?}\n{}",
        migrated.typecheck_errors,
        migrated.code
    );
    assert!(migrated.code.contains("n - 1"), "{}", migrated.code);
    assert!(!migrated.code.contains("n_1"), "{}", migrated.code);
}

#[test]
fn enabled_through_instance_is_emitted_as_invariant() {
    let dir = std::env::temp_dir().join(format!("spock-inst-enabled-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let src = dir.join("Inv.tla");
    std::fs::write(
        &src,
        r#"
---- MODULE Inv ----
EXTENDS Naturals
VARIABLE x
I == INSTANCE InvA WITH u <- x, v <- x
Init == x = 1
Next == x' = x + 1
Invariant0 == I!B(Next)
Invariant1 == I!C
====
"#,
    )
    .unwrap();
    std::fs::write(
        dir.join("InvA.tla"),
        r#"
---- MODULE InvA ----
EXTENDS Naturals
VARIABLES u, v
A == u' = u /\ v' = v + 1
B(d) == ENABLED d
C == B(A)
====
"#,
    )
    .unwrap();
    std::fs::write(dir.join("Inv.cfg"), "SPECIFICATION Spec\nINVARIANT Invariant0 Invariant1\n")
        .unwrap();
    // Spec is not defined; use INIT/NEXT so the invariants are the roots.
    std::fs::write(dir.join("Inv.cfg"), "INIT Init\nNEXT Next\nINVARIANT Invariant0 Invariant1\n")
        .unwrap();
    let migrated = migrate_file(&src, None, &MigrateOptions::default()).unwrap();
    assert!(
        migrated.typecheck_errors.is_empty(),
        "{:?}\n{}",
        migrated.typecheck_errors,
        migrated.code
    );
    assert!(migrated.code.contains("fn invariant0"), "{}", migrated.code);
    assert!(migrated.code.contains("fn invariant1"), "{}", migrated.code);
    assert!(!migrated.code.contains("_unresolved_tla_expression"), "{}", migrated.code);
}

#[test]
fn nat_function_is_applied_without_enumerating_nat() {
    let code = typechecks(
        r#"
---- MODULE Fact ----
EXTENDS Naturals
fact[n \in Nat] == IF n = 0 THEN 1 ELSE n * fact[n - 1]
ASSUME fact[4] = 24
====
"#,
        "",
    );
    assert!(code.contains("fn fact(n: Int)"), "{code}");
    assert!(code.contains("fact(4)"), "{code}");
    assert!(!code.contains("_unresolved_tla_expression"), "{code}");
}

#[test]
fn configured_nat_set_is_emitted_and_unbounded_nat_is_not_invented() {
    let bounded = typechecks(
        r#"
---- MODULE Bound ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x
Inv == x \in Nat
====
"#,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANTS Nat = {0, 1, 2}\n",
    );
    assert!(
        bounded.contains("{0, 1, 2}")
            || bounded.contains("0 in {0, 1, 2}")
            || bounded.contains("in {0, 1, 2}"),
        "{bounded}"
    );
    assert!(!bounded.contains("_unresolved_tla_expression"), "{bounded}");

    let open = migrate_str(
        r#"
---- MODULE Open ----
EXTENDS Naturals, FiniteSets
ASSUME Cardinality({n \in Nat : n < 2}) = 2
====
"#,
        None,
        &MigrateOptions::default(),
    )
    .unwrap();
    assert!(
        open.typecheck_errors.iter().any(|e| e.contains("enumerating Nat")),
        "{:?}\n{}",
        open.typecheck_errors,
        open.code
    );
}

#[test]
fn model_value_membership_does_not_enumerate_nat_or_string() {
    let code = typechecks(
        r#"
---- MODULE AtomNat ----
EXTENDS Naturals, TLC
CONSTANTS a
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == /\ a \notin STRING
       /\ a \notin {i \in Nat : i > 7}
====
"#,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANTS a = a\n",
    );
    assert!(!code.contains("_unresolved_tla_expression"), "{code}");
    assert!(code.contains("_excluded"), "{code}");
}

#[test]
fn instance_tlc_print_is_a_call() {
    let code = typechecks(
        r#"
---- MODULE PrintedInstance ----
EXTENDS Naturals
ASSUME LET T == INSTANCE TLC IN T!PrintT("ok")
====
"#,
        "",
    );
    assert!(code.contains("_print_args"), "{code}");
    assert!(!code.contains("unresolved module reference"), "{code}");
}

#[test]
fn fold_set_call_is_lowered_when_the_apply_is_kept() {
    let code = typechecks(
        r#"
---- MODULE Fold ----
EXTENDS Integers, FiniteSets
ASSUME FoldSet(LAMBDA x, y : x + y, 0, {1, 2, 3}) = 6
====
"#,
        "",
    );
    assert!(code.contains("_fold_set_"), "{code}");
    assert!(!code.contains("_unresolved_tla_expression"), "{code}");
}

#[test]
fn a_different_recursive_fold_must_not_become_the_standard_fold() {
    let tla = r"---- MODULE CustomFold ----
EXTENDS Integers
RECURSIVE FoldSet(_,_,_)
FoldSet(Op(_,_), v, S) ==
    IF S = {} THEN 42
    ELSE LET w == CHOOSE x \in S : TRUE
         IN FoldSet(Op, Op(v, w), S \ {w})
VARIABLE x
Init == x = 0
Next == x' = x
Inv == FoldSet(LAMBDA a,b : a+b, 0, {1}) = 1
====";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    for optimize in [false, true] {
        let opts = spock_migrate::MigrateOptions { optimize, ..Default::default() };
        let result = spock_migrate::migrate_str(tla, Some(cfg), &opts).unwrap();
        assert!(
            result
                .typecheck_errors
                .iter()
                .any(|e| e.contains("recursive higher-order operator `FoldSet`")),
            "{result:?}"
        );
        assert!(spock_types::load_all("partial.spock", &result.code, None).is_err());
    }
}

#[test]
fn fold_set_can_name_the_remainder_but_must_remove_the_chosen_item() {
    let tla = r"---- MODULE Remainder ----
EXTENDS Integers
RECURSIVE FoldSet(_,_,_)
FoldSet(Op(_,_), v, S) ==
    IF S = {} THEN v
    ELSE LET w == CHOOSE x \in S : TRUE
         IN LET T == S \ {w}
            IN FoldSet(Op, Op(v, w), T)
VARIABLE x
Init == x = 0
Next == x' = x
Inv == FoldSet(LAMBDA a,b : a+b, 0, {1,2}) = 3
====";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let code = typechecks(tla, cfg);
    let program = spock_types::load("remainder.spock", &code, None).unwrap();
    let report = spock_engine::check(&program, &spock_engine::Options::exact());
    assert_eq!(report.outcome, spock_engine::Outcome::Ok, "{code}");
    assert_eq!(report.distinct, 1);
    for wrong in [tla.replace("S \\ {w}", "S \\ {v}"), tla.replace("w), T)", "w), S)")] {
        let result = spock_migrate::migrate_str(&wrong, Some(cfg), &Default::default()).unwrap();
        assert!(
            result
                .typecheck_errors
                .iter()
                .any(|e| e.contains("recursive higher-order operator `FoldSet`")),
            "{result:?}"
        );
    }
}

#[test]
fn fold_set_threads_state_and_captured_locals() {
    let code = typechecks(
        r#"
---- MODULE FoldState ----
EXTENDS Integers, FiniteSets
VARIABLES flag, items

RECURSIVE FoldSet(_,_,_)
FoldSet(Op(_,_), v, S) ==
    IF S = {} THEN v
    ELSE LET w == CHOOSE x \in S : TRUE
         IN FoldSet(Op, Op(v, w), S \ {w})

Allowed == flag /\ 1 \in items

AddIfAllowed(acc, x) == IF Allowed THEN acc + x ELSE acc

SumAllowed(bonus) ==
    FoldSet(LAMBDA acc, x : IF Allowed /\ x > 0 THEN acc + x + bonus ELSE acc, 0, items)

Init == flag = TRUE /\ items = {1, 2}
Next == flag' = ~flag /\ UNCHANGED items
Inv ==
    /\ SumAllowed(10) = IF flag THEN 23 ELSE 0
    /\ FoldSet(AddIfAllowed, 0, items) = IF flag THEN 3 ELSE 0
====
"#,
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    );
    assert!(code.contains("self._fold_set_"), "{code}");
    let program = spock_types::load("fold_state.spock", &code, None).unwrap();
    let report = spock_engine::check(&program, &spock_engine::Options::exact());
    assert_eq!(report.outcome, spock_engine::Outcome::Ok);
    assert_eq!(report.distinct, 2);
}

#[test]
fn fold_set_infers_empty_accumulator_type_from_operator_and_set_context() {
    let code = typechecks(
        r#"
---- MODULE FoldAccTy ----
EXTENDS Integers, FiniteSets, Sequences
VARIABLES flag, actions

RECURSIVE FoldSet(_,_,_)
FoldSet(Op(_,_), v, S) ==
    IF S = {} THEN v
    ELSE LET w == CHOOSE x \in S : TRUE
         IN FoldSet(Op, Op(v, w), S \ {w})

Drop == "drop"
Retire == "retire"

KeepValid ==
    FoldSet(
        LAMBDA have, act :
            CASE act = Drop -> IF flag THEN have \cup {Drop} ELSE have
              [] act = Retire -> have \cup {Retire},
        {},
        actions
    )

Deleted(keep) ==
    FoldSet(
        LAMBDA have, act :
            CASE act = Drop -> have \cup {Drop}
              [] act = Retire -> IF ~flag THEN have \cup {Retire} ELSE have,
        {},
        actions
    ) \ keep

NoopDiff(other) ==
    FoldSet(LAMBDA have, act : have, {}, actions) \ other

AsLet ==
    LET filtered == FoldSet(
            LAMBDA have, act : IF act = Drop THEN have \cup {act} ELSE have,
            {},
            actions
        )
    IN Drop \in filtered

AsSeq ==
    Len(FoldSet(LAMBDA acc, act : Append(acc, act), <<>>, actions)) = Cardinality(actions)

Init == flag = TRUE /\ actions = {Drop, Retire}
Next == flag' = ~flag /\ UNCHANGED actions
Inv ==
    /\ KeepValid = IF flag THEN {Drop, Retire} ELSE {Retire}
    /\ Deleted({Drop}) = IF flag THEN {} ELSE {Retire}
    /\ NoopDiff({Drop}) = {}
    /\ AsLet
    /\ AsSeq
====
"#,
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    );
    assert!(code.contains("self._fold_set_"), "{code}");
    let program = spock_types::load("fold_acc_ty.spock", &code, None).unwrap();
    let report = spock_engine::check(&program, &spock_engine::Options::exact());
    assert_eq!(report.outcome, spock_engine::Outcome::Ok);
    assert_eq!(report.distinct, 2);
}
