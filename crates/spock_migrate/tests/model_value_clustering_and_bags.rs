use spock_engine::{Options, Outcome, check};
use spock_migrate::{MigrateOptions, migrate_str};

fn assert_migrates_and_checks(tla: &str, cfg: &str) {
    let m = migrate_str(tla, Some(cfg), &MigrateOptions::default())
        .expect("migration should succeed");
    assert!(
        m.typecheck_errors.is_empty(),
        "expected clean typecheck, got {:?}\n--- spock ---\n{}",
        m.typecheck_errors,
        m.code
    );
    let p = spock_types::load("test.spock", &m.code, None).expect("program should load");
    let r = check(&p, &Options { workers: 1, ..Options::exact() });
    assert_eq!(r.outcome, Outcome::Ok, "expected Ok, got {:?}", r.outcome);
}

#[test]
fn bare_model_values_sharing_state_slot_do_not_split_carriers() {
    let tla = r#"
---- MODULE RaftRole ----
CONSTANTS Server, Follower, Candidate, Leader
VARIABLES state

Init ==
    state = [i \in Server |-> Follower]

Promote(i) ==
    /\ state[i] \in {Follower, Candidate}
    /\ state' = [state EXCEPT ![i] = Leader]

StepDown(i) ==
    /\ state[i] = Leader
    /\ state' = [state EXCEPT ![i] = Follower]

Next == \E i \in Server : Promote(i) \/ StepDown(i)
====
"#;
    let cfg = r#"
CONSTANTS
    Server = {s1, s2}
    Follower = Follower
    Candidate = Candidate
    Leader = Leader
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
"#;
    assert_migrates_and_checks(tla, cfg);
}

#[test]
fn heterogeneous_model_value_tagged_message_bag_upgrades_to_sum() {
    let tla = r#"
---- MODULE MsgBag ----
EXTENDS Naturals, TLC
CONSTANTS Server, ReqVote, AppendEnt
VARIABLES messages

WithMessage(m, msgs) ==
    IF m \in DOMAIN msgs THEN [msgs EXCEPT ![m] = msgs[m] + 1]
    ELSE msgs @@ (m :> 1)

Init == messages = [m \in {} |-> 0]

SendVote(i, j) ==
    messages' = WithMessage([mtype |-> ReqVote, msrc |-> i, mdst |-> j], messages)

SendAppend(i, j) ==
    messages' = WithMessage([mtype |-> AppendEnt, msrc |-> i, mdst |-> j, mentries |-> <<1>>], messages)

Next ==
    /\ DOMAIN messages = {}
    /\ \E i, j \in Server : SendVote(i, j) \/ SendAppend(i, j)
====
"#;
    let cfg = r#"
CONSTANTS
    Server = {s1, s2}
    ReqVote = ReqVote
    AppendEnt = AppendEnt
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
"#;
    assert_migrates_and_checks(tla, cfg);
}
