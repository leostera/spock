//! Configured sets can share a carrier without sharing membership or cardinality.
use spock_engine::{Options, Outcome, check};
use spock_migrate::{
    MigrateOptions,
    cfg::parse_cfg,
    infer::{Ty, infer_module},
    migrate_str,
    parse::parse_tla,
};

const SOURCE: &str = r#"---- MODULE Population ----
EXTENDS FiniteSets
CONSTANTS Members, Eligible, Absent, Flags
ASSUME Absent \notin Members
VARIABLES voter, votes
Init == /\ voter \in Eligible
        /\ votes = [m \in Members |-> Absent]
Next == \E m \in Members : /\ voter' = m
                            /\ votes' = [votes EXCEPT ![m] = voter]
Safe == /\ Cardinality(Members) = 3
        /\ Eligible = {"a", "b"}
        /\ Eligible \subseteq Members
        /\ DOMAIN votes = Members
        /\ \A m \in Members : votes[m] \in Members \cup {Absent}
Bad == voter \in Eligible
===="#;

#[test]
fn shared_strings_do_not_require_an_emission_retry() {
    let module = parse_tla(SOURCE).unwrap();
    for values in [r#"{"b", "a"}"#, r#"{"a"}"#, r#"{"b", "c"}"#] {
        let cfg = parse_cfg(&format!(r#"CONSTANTS Eligible = {values} Members = {{"a", "b"}} Absent = "" Flags = {{"x", "y"}}"#)).unwrap();
        let env = infer_module(&module, &cfg);
        for name in ["Members", "Eligible"] {
            assert_eq!(env.consts.get(name).map(|c| &c.ty), Some(&Ty::Set(Box::new(Ty::Str))));
        }
    }
    let module = parse_tla("---- MODULE Disjoint ----\nCONSTANTS Members, Flags\nVARIABLES member\nInit == member \\in Members /\\ Flags = {\"x\", \"y\"}\nNext == UNCHANGED member\n====").unwrap();
    let cfg = parse_cfg(r#"CONSTANTS Members = {"a", "b"} Flags = {"x", "y"}"#).unwrap();
    let env = infer_module(&module, &cfg);
    assert!(matches!(env.set_def_types.get("Flags"), Some(Ty::Enum(_))));
    assert_eq!(env.set_def_types.get("Members"), Some(&Ty::Enum("Members".into())));
}

#[test]
fn an_excluded_string_and_map_keys_share_storage_but_not_membership() {
    let source =
        SOURCE.replace("Eligible, ", "").replace("VARIABLES", "Eligible == Members\nVARIABLES");
    let module = parse_tla(&source).unwrap();
    let cfg =
        parse_cfg(r#"CONSTANTS Members = {"a", "b"} Absent = "" Flags = {"x", "y"}"#).unwrap();
    let env = infer_module(&module, &cfg);
    assert_eq!(env.vars["votes"], Ty::Map(Box::new(Ty::Str), Box::new(Ty::Str)));
}

#[test]
fn a_nonvoter_is_reachable_but_cannot_be_an_initial_voter() {
    for optimize in [false, true] {
        let run = |inv| {
            let cfg = format!(
                r#"CONSTANTS Members = {{"a", "b", "c"}} Eligible = {{"a", "b"}} Absent = "" Flags = {{"x", "y"}}
INIT Init
NEXT Next
INVARIANT {inv}"#
            );
            let m =
                migrate_str(SOURCE, Some(&cfg), &MigrateOptions { optimize, ..Default::default() })
                    .unwrap();
            assert!(m.typecheck_errors.is_empty(), "{:?}\n{}", m.typecheck_errors, m.code);
            assert!(m.diagnostics.is_empty(), "{:?}", m.diagnostics);
            let p = spock_types::load("voters.spock", &m.code, None).unwrap();
            let report = check(&p, &Options { workers: 1, ..Options::exact() });
            assert!(report.unchecked.is_empty());
            report
        };
        assert_eq!(run("Safe").outcome, Outcome::Ok);
        assert!(
            matches!(run("Bad").outcome, Outcome::InvariantViolated { trace, .. } if trace.len() == 2)
        );
    }
}

#[test]
fn configured_overrides_keep_the_same_storage_rules_as_direct_values() {
    let module = parse_tla(
        r#"---- MODULE Overridden ----
CONSTANTS Members, Eligible, Absent, Flags
ASSUME Absent \notin Members
MCMembers == {"a", "b"}
MCEligible == {"a", "b"}
MCAbsent == ""
MCFlags == {"x", "y"}
VARIABLES voter, votes
Init == /\ voter \in Eligible
        /\ votes = [m \in Members |-> Absent]
Next == \E m \in Members : /\ voter' = m
                            /\ votes' = [votes EXCEPT ![m] = voter]
Safe == Eligible \subseteq Members
===="#,
    )
    .unwrap();
    // A scalar override (`Absent <- MCAbsent`) shares storage with configured
    // string sets just like a direct `Absent = ""` assignment.
    let cfg = parse_cfg(
        r#"CONSTANTS Members <- MCMembers Eligible <- MCEligible Absent <- MCAbsent Flags <- MCFlags"#,
    )
    .unwrap();
    let env = infer_module(&module, &cfg);
    for name in ["Members", "Eligible", "Flags"] {
        assert_eq!(env.consts.get(name).map(|c| &c.ty), Some(&Ty::Set(Box::new(Ty::Str))));
    }

    // Overlapping set overrides share storage, and a disjoint override is
    // still a closed enum when nothing else forces string storage.
    let disjoint = parse_tla(
        r#"---- MODULE DisjointOverrides ----
CONSTANTS Members, Flags
MCMembers == {"a", "b"}
MCFlags == {"x", "y"}
VARIABLES member
Init == member \in Members
Next == member' \in Flags
===="#,
    )
    .unwrap();
    let cfg = parse_cfg(r#"CONSTANTS Members <- MCMembers Flags <- MCFlags"#).unwrap();
    let env = infer_module(&disjoint, &cfg);
    assert_eq!(env.set_def_types.get("Members"), Some(&Ty::Enum("Members".into())));
    assert_eq!(env.set_def_types.get("Flags"), Some(&Ty::Enum("Flags".into())));

    // A set override resolving through another nullary alias is still a set.
    let aliased = parse_tla(
        r#"---- MODULE Aliased ----
CONSTANTS Members, Absent
MCMembers == {"a", "b"}
AliasMembers == MCMembers
MCAbsent == ""
AliasAbsent == MCAbsent
VARIABLES member
Init == member \in Members
Next == member' = Absent
===="#,
    )
    .unwrap();
    let cfg = parse_cfg(r#"CONSTANTS Members <- AliasMembers Absent <- AliasAbsent"#).unwrap();
    let env = infer_module(&aliased, &cfg);
    assert_eq!(env.consts.get("Members").map(|c| &c.ty), Some(&Ty::Set(Box::new(Ty::Str))));
}

#[test]
fn a_module_string_literal_outside_a_configured_set_disables_closed_enums() {
    // `KEYS = {"key1", "key2"}` in the cfg, but the module also puts
    // `controlKey == "controlKey"` in the same key space
    // (leapfrog: `KEY_SPACE = KEYS \union {controlKey}`).
    let module = parse_tla(
        r#"---- MODULE Leapfrog ----
CONSTANTS KEYS
VARIABLES key_space
controlKey == "controlKey"
Init == key_space = KEYS \union {controlKey}
Next == UNCHANGED key_space
Safe == controlKey \in key_space
===="#,
    )
    .unwrap();
    let cfg = parse_cfg(r#"CONSTANTS KEYS = {"key1", "key2"}"#).unwrap();
    let env = infer_module(&module, &cfg);
    assert_eq!(env.vars["key_space"], Ty::Set(Box::new(Ty::Str)));
    assert_eq!(env.consts.get("KEYS").map(|c| &c.ty), Some(&Ty::Set(Box::new(Ty::Str))));
    let m = migrate_str(
        r#"---- MODULE Leapfrog ----
CONSTANTS KEYS
VARIABLES key_space
controlKey == "controlKey"
Init == key_space = KEYS \union {controlKey}
Next == UNCHANGED key_space
Safe == controlKey \in key_space
===="#,
        Some(
            r#"CONSTANTS KEYS = {"key1", "key2"}
INIT Init
NEXT Next
INVARIANT Safe"#,
        ),
        &MigrateOptions::default(),
    )
    .unwrap();
    assert!(m.typecheck_errors.is_empty(), "{:?}\n{}", m.typecheck_errors, m.code);
    // Disjoint configured sets without module literals still keep their enums.
    let disjoint = parse_tla(
        "---- MODULE Disjoint ----\nCONSTANTS Keys, Values\nVARIABLES kv\nInit == kv = [k \\in Keys |-> \"v\"]\nNext == UNCHANGED kv\n====",
    )
    .unwrap();
    let cfg = parse_cfg(r#"CONSTANTS Keys = {"k1", "k2"} Values = {"v1", "v2"}"#).unwrap();
    let env = infer_module(&disjoint, &cfg);
    assert!(matches!(env.set_def_types.get("Keys"), Some(Ty::Enum(_))));
}
