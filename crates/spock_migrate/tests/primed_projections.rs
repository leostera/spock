use spock_engine::{Options, Outcome, check};
use spock_migrate::{
    MigrateOptions, TlcConfig, migrate_str,
    parse::{inline_primed_arg_calls, parse_tla},
};

fn check_projection(src: &str) {
    for optimize in [false, true] {
        let cfg = "INIT Init NEXT Next INVARIANT Safe CHECK_DEADLOCK FALSE";
        let out = migrate_str(src, Some(cfg), &MigrateOptions { optimize, ..Default::default() })
            .unwrap();
        assert!(out.typecheck_errors.is_empty(), "{:?}\n{}", out.typecheck_errors, out.code);
        assert!(out.diagnostics.is_empty(), "{:?}", out.diagnostics);
        let p = spock_types::load("post.spock", &out.code, None).unwrap();
        let report = check(&p, &Options { workers: 1, ..Options::exact() });
        assert_eq!(report.outcome, Outcome::Ok, "{}", out.code);
        assert_eq!((report.distinct, report.generated), (2, 3), "{}", out.code);
        assert!(report.unchecked.is_empty());
    }
}

#[test]
fn guard_reads_the_successor_of_each_branch() {
    check_projection(
        r"---- MODULE Post ----
EXTENDS Naturals
VARIABLE status
Init == status = [k \in 1..2 |-> 0]
At(k) == status'[k]
Read(k) == \/ status' = [status EXCEPT ![k] = 1]
           \/ status' = [status EXCEPT ![k] = 2]
Next == /\ Read(1)
        /\ At(1) # 2
Safe == status[1] # 2
====
",
    );
}

#[test]
fn chained_lookup_substitutes_indices_simultaneously_in_the_callers_scope() {
    let mut module = parse_tla(
        r"---- MODULE Nested ----
VARIABLE status
Post(owner, row, col) == status'[row][col].value
Read(col) == \E row \in {1} : Post(row, col, row) # 2
Expected(col) == \E row \in {1} : status'[col][row].value # 2
====",
    )
    .unwrap();
    inline_primed_arg_calls(&mut module, &TlcConfig::default());
    assert_eq!(module.defs[1].body, module.defs[2].body);
}

#[test]
fn shadowed_operator_or_state_variable_is_not_replaced() {
    let mut module = parse_tla(
        r"---- MODULE Scopes ----
VARIABLE status
Post(k) == status'[k]
Local == LET Post(i) == i IN Post(1)
Higher(Post(_)) == Post(1)
Bound == \E <<status, k>> \in {<<1, 1>>} : Post(k) = 2
Alias(status) == Post(1)
====",
    )
    .unwrap();
    let before = module.defs.clone();
    inline_primed_arg_calls(&mut module, &TlcConfig::default());
    assert_eq!(module.defs, before);
}

#[test]
fn a_successor_read_does_not_supply_its_own_binding() {
    // etest6: Init succeeds. TLC then tries to read x' before binding it,
    // even though the equation has a relational solution. Failing migration
    // is a safeguard, not a reproduction of TLC's runtime diagnostic.
    let src = r"---- MODULE Unbound ----
VARIABLE x
Init == x = [i \in {1,2} |-> i]
Action(c) == c' = [c EXCEPT ![1] = (c[2])']
Next == \/ /\ x[1] = 1
           /\ Action(x)
        \/ UNCHANGED x
====";
    for optimize in [false, true] {
        let result = migrate_str(
            src,
            Some("INIT Init NEXT Next"),
            &MigrateOptions { optimize, ..Default::default() },
        )
        .unwrap();
        assert!(
            result
                .typecheck_errors
                .iter()
                .any(|e| e.contains("primed expression") || e.contains("x'")),
            "{:?}\n{}",
            result.typecheck_errors,
            result.code
        );
        assert!(spock_types::load("unbound.spock", &result.code, None).is_err());
    }
}
