//! Explicit sampled-initialization replay for TLC's `RandomSubset` (issue #121, row 1291).
//!
//! Ordinary migration keeps refusing `RandomSubset`. These tests exercise the opt-in sampled
//! path: one recorded Init draw, a recorded schedule, terminal deadlock, and the separation
//! between exact checking and sampled replay.

use spock_migrate::sampled_init::{
    Observations, RECORD_VERSION, ReplayRecord, Scalar, ScheduleStep, digest, migrate_sampled,
    replay, template_str,
};
use spock_migrate::{MigrateOptions, migrate_str};

const SHARDING_TLA: &str = include_str!("fixtures/sharding_plugin.tla");
const SHARDING_CFG: &str = include_str!("fixtures/sharding_plugin.cfg");

fn sorted_clients(mut names: Vec<&str>) -> Vec<&str> {
    names.sort_by_key(|n| n.trim_start_matches('c').parse::<u32>().unwrap_or(u32::MAX));
    names
}

fn atom(name: &str) -> Scalar {
    Scalar::Atom(name.to_owned())
}

/// The ten `Connect` steps of the recorded TLC behavior (`probe.txt`): each step adds one
/// unconnected client to the next node in the round-robin `n1, n2, n3, ...`.
fn recorded_connect_steps() -> Vec<ScheduleStep> {
    let order = ["c2", "c5", "c10", "c3", "c8", "c6", "c7", "c9", "c1", "c4"];
    let nodes = ["n1", "n2", "n3"];
    let mut connected: std::collections::BTreeMap<&str, Vec<&str>> =
        nodes.iter().map(|n| (*n, Vec::new())).collect();
    let mut steps = Vec::new();
    for (i, client) in order.iter().enumerate() {
        let node = nodes[i % 3];
        connected.get_mut(node).unwrap().push(client);
        let mut map: Vec<(&str, Vec<&str>)> = Vec::new();
        for n in nodes {
            let mut members = connected[n].clone();
            members.sort_unstable();
            map.push((n, members));
        }
        steps.push(ScheduleStep {
            action: "Connect".into(),
            args: Vec::new(),
            state: serde_json::json!({
                "connection": map,
                "nlb_curr_node": ((i + 1) % 3) + 1,
                "nlb_sequence": ["n1", "n2", "n3"],
                "queue_clients": ["c1", "c2", "c3"],
            }),
        });
    }
    steps
}

fn sharding_record(draw: &[&str], steps: usize, terminal_deadlock: bool) -> ReplayRecord {
    let template = template_str(SHARDING_TLA, SHARDING_CFG).expect("template");
    let schedule = recorded_connect_steps().into_iter().take(steps).collect();
    ReplayRecord {
        version: RECORD_VERSION,
        source_sha256: digest(SHARDING_TLA.as_bytes()),
        config_sha256: digest(SHARDING_CFG.as_bytes()),
        init: template.init.clone(),
        next: template.next.clone(),
        site: template.site.clone(),
        cardinality: template.cardinality,
        domain: template.domain.clone(),
        draw: draw.iter().map(|name| atom(name)).collect(),
        schedule,
        terminal_deadlock,
        observations: None,
    }
}

#[test]
fn fixture_sources_match_the_pinned_corpus_digests() {
    assert_eq!(
        digest(SHARDING_TLA.as_bytes()),
        "661bf25bf816f22c117c949ed7a559aa2a8e32c1803c1ab881a18175971b0bf2"
    );
    assert_eq!(
        digest(SHARDING_CFG.as_bytes()),
        "85bf917a0bf41106f563c373fe83bf2f7513175298f0634931a28e040aa54ab1"
    );
}

#[test]
fn exact_mode_still_refuses_random_subset() {
    let result = migrate_str(SHARDING_TLA, Some(SHARDING_CFG), &MigrateOptions::default())
        .expect("parse valid module");
    assert!(
        result.typecheck_errors.iter().any(|e| e.contains("RandomSubset")),
        "{:?}",
        result.typecheck_errors
    );
    assert!(spock_types::load("sharding.spock", &result.code, None).is_err());
    assert!(!result.code.contains("SPOCK_SAMPLED_DRAW"));
}

#[test]
fn recorded_draw_and_schedule_replay_to_terminal_deadlock() {
    let record = sharding_record(&["c1", "c2", "c3"], 10, true);
    let outcome = replay(SHARDING_TLA, SHARDING_CFG, &record, &MigrateOptions::default())
        .expect("replay succeeds");
    assert_eq!(outcome.mode, "sampled");
    assert_eq!(outcome.initial_states, 1);
    assert_eq!(outcome.steps_taken, 10);
    assert_eq!(outcome.enabled_at_end, 0);
    assert!(outcome.terminal_deadlock);
    assert_eq!(outcome.draw, record.draw);

    // The initial state carries exactly the recorded cohort, and the terminal state has every
    // client connected across the three nodes in round-robin order.
    let initial = outcome.initial_state.as_object().expect("initial state object");
    let queue = initial.get("queue_clients").and_then(|v| v.as_array()).expect("queue_clients");
    let queue_names = sorted_clients(queue.iter().filter_map(|v| v.as_str()).collect());
    assert_eq!(queue_names, ["c1", "c2", "c3"]);
    assert_eq!(initial["nlb_curr_node"], 1);
    assert_eq!(initial["nlb_sequence"], serde_json::json!(["n1", "n2", "n3"]));
    assert_eq!(
        initial["connection"],
        serde_json::json!([["n1", []], ["n2", []], ["n3", []]])
    );

    let terminal = outcome.terminal_state.as_object().expect("terminal state object");
    let connection = terminal["connection"].as_array().expect("connection map");
    assert_eq!(connection.len(), 3);
    let mut all: Vec<&str> = Vec::new();
    for entry in connection {
        let pair = entry.as_array().expect("map pair");
        let node = pair[0].as_str().expect("node");
        let members = pair[1].as_array().expect("members");
        assert!(!members.is_empty(), "{node} has no connections");
        all.extend(members.iter().filter_map(|v| v.as_str()));
    }
    assert_eq!(
        sorted_clients(all),
        ["c1", "c2", "c3", "c4", "c5", "c6", "c7", "c8", "c9", "c10"]
    );
    assert_eq!(terminal["nlb_curr_node"], 2);
    assert_eq!(
        terminal["queue_clients"],
        serde_json::json!(["c1", "c2", "c3"])
    );
}

#[test]
fn schedule_matches_the_source_round_robin_and_connect_guards() {
    // The recorded TLC behavior connects c2, c5, c10, c3, c8, c6, c7, c9, c1, c4 in that
    // order, one new client per step, rotating n1 -> n2 -> n3. Check the state after each step.
    let record = sharding_record(&["c1", "c2", "c3"], 10, true);
    let outcome = replay(SHARDING_TLA, SHARDING_CFG, &record, &MigrateOptions::default())
        .expect("replay succeeds");
    let connection = outcome.terminal_state["connection"].as_array().unwrap();
    let by_node: std::collections::BTreeMap<&str, Vec<&str>> = connection
        .iter()
        .map(|e| {
            let p = e.as_array().unwrap();
            let members = sorted_clients(
                p[1].as_array().unwrap().iter().filter_map(|v| v.as_str()).collect(),
            );
            (p[0].as_str().unwrap(), members)
        })
        .collect();
    assert_eq!(by_node["n1"], ["c2", "c3", "c4", "c7"]);
    assert_eq!(by_node["n2"], ["c5", "c8", "c9"]);
    assert_eq!(by_node["n3"], ["c1", "c6", "c10"]);
}

#[test]
fn replay_refuses_a_truncated_schedule_and_wrong_terminal_state() {
    let short = sharding_record(&["c1", "c2", "c3"], 9, true);
    let error = replay(SHARDING_TLA, SHARDING_CFG, &short, &MigrateOptions::default()).unwrap_err();
    assert!(error.contains("deadlock"), "{error}");

    // A prefix that does not claim to be terminal is a valid recorded prefix, not a full
    // behavior: the outcome reports that `Next` is still enabled.
    let prefix = sharding_record(&["c1", "c2", "c3"], 9, false);
    let outcome =
        replay(SHARDING_TLA, SHARDING_CFG, &prefix, &MigrateOptions::default()).expect("prefix");
    assert_eq!(outcome.steps_taken, 9);
    assert_eq!(outcome.enabled_at_end, 1);
    assert!(!outcome.terminal_deadlock);

    let finished = sharding_record(&["c1", "c2", "c3"], 10, false);
    let error =
        replay(SHARDING_TLA, SHARDING_CFG, &finished, &MigrateOptions::default()).unwrap_err();
    assert!(error.contains("deadlock"), "{error}");

    let long = sharding_record(&["c1", "c2", "c3"], 10, true);
    let mut schedule = long.schedule.clone();
    schedule.push(ScheduleStep {
        action: "Connect".into(),
        args: Vec::new(),
        state: schedule[9].state.clone(),
    });
    let error = replay(
        SHARDING_TLA,
        SHARDING_CFG,
        &ReplayRecord { schedule, ..long.clone() },
        &MigrateOptions::default(),
    )
    .unwrap_err();
    assert!(error.contains("enabled successor"), "{error}");

    // A recorded step whose observed successor differs from what the model reaches is refused.
    let mut tampered = long.clone();
    tampered.schedule[0].state["connection"] = serde_json::json!([
        ["n1", ["c9"]],
        ["n2", []],
        ["n3", []],
    ]);
    let error =
        replay(SHARDING_TLA, SHARDING_CFG, &tampered, &MigrateOptions::default()).unwrap_err();
    assert!(error.contains("enabled successor"), "{error}");

    // A recorded step with the wrong action name is refused.
    let mut wrong_action = long.clone();
    wrong_action.schedule[0].action = "Disconnect".into();
    let error =
        replay(SHARDING_TLA, SHARDING_CFG, &wrong_action, &MigrateOptions::default()).unwrap_err();
    assert!(error.contains("enabled successor"), "{error}");
}

#[test]
fn replay_refuses_records_that_do_not_match_the_source_or_draw() {
    let base = sharding_record(&["c1", "c2", "c3"], 10, true);
    let opts = MigrateOptions::default();
    let cases: Vec<(&str, ReplayRecord)> = vec![
        ("version", ReplayRecord { version: 2, ..base.clone() }),
        (
            "source",
            ReplayRecord { source_sha256: "00".repeat(32), ..base.clone() },
        ),
        (
            "config",
            ReplayRecord { config_sha256: "11".repeat(32), ..base.clone() },
        ),
        (
            "site",
            ReplayRecord {
                site: spock_migrate::sampled_init::Site {
                    init: "Other".into(),
                    variable: "queue_clients".into(),
                    line: 41,
                    column: 24,
                },
                ..base.clone()
            },
        ),
        ("cardinality", ReplayRecord { cardinality: 2, ..base.clone() }),
        (
            "domain",
            ReplayRecord { domain: vec![atom("c1"), atom("c2")], ..base.clone() },
        ),
        (
            "short draw",
            ReplayRecord { draw: vec![atom("c1"), atom("c2")], ..base.clone() },
        ),
        (
            "duplicate draw",
            ReplayRecord { draw: vec![atom("c1"), atom("c1"), atom("c2")], ..base.clone() },
        ),
        (
            "out of domain",
            ReplayRecord {
                draw: vec![atom("c1"), atom("c2"), atom("c99")],
                ..base.clone()
            },
        ),
    ];
    for (label, record) in cases {
        let error = replay(SHARDING_TLA, SHARDING_CFG, &record, &opts).unwrap_err();
        assert!(!error.is_empty(), "{label} must be refused");
    }
}

#[test]
fn recorded_print_observations_are_refused_not_silently_ignored() {
    // The engine captures no Print output, so a record that carries Print lines must be
    // refused rather than replayed as if the output had been checked.
    let record = ReplayRecord {
        observations: Some(Observations {
            init: vec!["CONFIG,3,10,3".into()],
            terminal: vec!["(n1 :> {c2, c3} @@ n2 :> {} @@ n3 :> {c1})".into()],
        }),
        ..sharding_record(&["c1", "c2", "c3"], 10, true)
    };
    let error =
        replay(SHARDING_TLA, SHARDING_CFG, &record, &MigrateOptions::default()).unwrap_err();
    assert!(error.contains("Print"), "{error}");
}

#[test]
fn a_different_draw_changes_the_initial_state_and_is_bound_to_its_schedule() {
    let first = sharding_record(&["c1", "c2", "c3"], 10, true);
    let second = sharding_record(&["c4", "c5", "c6"], 10, true);
    let opts = MigrateOptions::default();
    let a = replay(SHARDING_TLA, SHARDING_CFG, &first, &opts).expect("first");
    let again = replay(SHARDING_TLA, SHARDING_CFG, &first, &opts).expect("again");
    assert_eq!(a.initial_state["queue_clients"], serde_json::json!(["c1", "c2", "c3"]));
    assert_eq!(a.initial_state, again.initial_state);
    assert_eq!(a.terminal_state, again.terminal_state);
    assert_eq!(a.record_digest, again.record_digest);

    // A schedule recorded for one draw does not describe the other draw's behavior.
    let error = replay(SHARDING_TLA, SHARDING_CFG, &second, &opts).unwrap_err();
    assert!(error.contains("enabled successor"), "{error}");

    // Without a recorded schedule, each draw still yields its own fixed initial state.
    let no_schedule = |draw: &[&str]| ReplayRecord {
        schedule: Vec::new(),
        terminal_deadlock: false,
        ..sharding_record(draw, 0, false)
    };
    let c = replay(SHARDING_TLA, SHARDING_CFG, &no_schedule(&["c4", "c5", "c6"]), &opts)
        .expect("second initial");
    assert_eq!(c.initial_state["queue_clients"], serde_json::json!(["c4", "c5", "c6"]));
    assert_ne!(a.initial_state["queue_clients"], c.initial_state["queue_clients"]);
    assert_ne!(
        digest(&serde_json::to_vec(&no_schedule(&["c4", "c5", "c6"])).unwrap()),
        digest(&serde_json::to_vec(&first).unwrap())
    );
}

#[test]
fn draw_is_used_at_init_only_and_never_re_evaluated_by_successors() {
    let record = sharding_record(&["c1", "c2", "c3"], 10, true);
    let migrated =
        migrate_sampled(
            SHARDING_TLA,
            SHARDING_CFG,
            &record.draw,
            record.schedule.clone(),
            true,
            None,
            &MigrateOptions::default(),
        )
        .expect("migrate sampled");
    assert!(migrated.result.code.contains("Sampled replay"), "{}", migrated.result.code);
    assert!(migrated.result.code.contains("SPOCK_SAMPLED_DRAW_41_24"));
    assert!(!migrated.result.code.contains("RandomSubset"));
    // The fixed draw is a constant, so no successor action can re-evaluate it.
    let program = spock_types::load("sampled.spock", &migrated.result.code, None).unwrap();
    let options = spock_engine::trace::Options::default();
    let mut session = spock_engine::trace::Session::open(&program, &options).unwrap();
    let initial = session.initial_states(2).unwrap();
    assert_eq!(initial.len(), 1);
    let mut probe = spock_engine::trace::Session::open_from_frontier(
        &program,
        &options,
        &initial,
        0,
    )
    .unwrap();
    for step in &probe.enabled_steps(64).unwrap() {
        assert_eq!(step.next_state.fields[1], initial[0].fields[1], "queue_clients changed");
    }
}

#[test]
fn works_with_renamed_variables_and_other_cardinalities() {
    let tla = r#"---- MODULE Sample ----
EXTENDS Integers, FiniteSets, Randomization
CONSTANT Pool, Slots, Pick
VARIABLE held, count
Init ==
    /\ held = RandomSubset(Pick, Pool)
    /\ count = 0
Next ==
    /\ count < 2
    /\ count' = count + 1
    /\ UNCHANGED held
TypeOK == held \in SUBSET Pool /\ count \in 0..2
===="#;
    for (cfg, draw, steps, deadlock) in [
        ("CONSTANTS Pool = {1, 2, 3, 4, 5}\nSlots = 2\nPick = 2\nINIT Init\nNEXT Next\nINVARIANT TypeOK\n",
         vec![Scalar::Int(1), Scalar::Int(4)], 2usize, true),
        ("CONSTANTS Pool = {\"a\", \"b\"}\nSlots = 2\nPick = 1\nINIT Init\nNEXT Next\nINVARIANT TypeOK\n",
         vec![Scalar::Str("b".into())], 2, true),
        ("CONSTANTS Pool = {TRUE, FALSE}\nSlots = 2\nPick = 2\nINIT Init\nNEXT Next\nINVARIANT TypeOK\n",
         vec![Scalar::Bool(true), Scalar::Bool(false)], 2, true),
    ] {
        let template = template_str(tla, cfg).expect("template");
        assert_eq!(template.variable, "held");
        let record = ReplayRecord {
            version: RECORD_VERSION,
            source_sha256: digest(tla.as_bytes()),
            config_sha256: digest(cfg.as_bytes()),
            init: template.init.clone(),
            next: template.next.clone(),
            site: template.site.clone(),
            cardinality: template.cardinality,
            domain: template.domain.clone(),
            draw: draw.clone(),
            schedule: (0..steps)
                .map(|i| {
                    let held: Vec<serde_json::Value> = draw
                        .iter()
                        .map(|value| match value {
                            Scalar::Int(n) => serde_json::json!(n),
                            Scalar::Bool(b) => serde_json::json!(b),
                            Scalar::Str(s) => serde_json::json!(s),
                            Scalar::Atom(a) => serde_json::json!(a),
                        })
                        .collect();
                    ScheduleStep {
                        action: "Next".into(),
                        args: Vec::new(),
                        state: serde_json::json!({ "held": held, "count": i + 1 }),
                    }
                })
                .collect(),
            terminal_deadlock: deadlock,
            observations: None,
        };
        let outcome = replay(tla, cfg, &record, &MigrateOptions::default())
            .unwrap_or_else(|e| panic!("{cfg}: {e}"));
        assert_eq!(outcome.initial_state["held"].as_array().unwrap().len(), draw.len());
        assert_eq!(outcome.steps_taken, steps);
        assert_eq!(outcome.enabled_at_end, 0);
        assert!(outcome.terminal_deadlock);
    }
}

#[test]
fn nested_and_helper_draws_are_refused() {
    let nested = r#"---- MODULE Nested ----
EXTENDS Integers, FiniteSets, Randomization
VARIABLE x
Init == x = Cardinality(RandomSubset(2, 1..4))
Next == UNCHANGED x
===="#;
    let error = template_str(nested, "INIT Init\nNEXT Next\n").unwrap_err();
    assert!(error.contains("RandomSubset"), "{error}");

    let helper = r#"---- MODULE Helper ----
EXTENDS Integers, FiniteSets, Randomization
VARIABLE x, y
Draw == RandomSubset(2, 1..4)
Init == x = 0 /\ y = Draw
Next == UNCHANGED <<x, y>>
===="#;
    let error = template_str(helper, "INIT Init\nNEXT Next\n").unwrap_err();
    assert!(error.contains("RandomSubset"), "{error}");

    let multiple = r#"---- MODULE Multiple ----
EXTENDS Integers, FiniteSets, Randomization
VARIABLE x, y
Init == x = RandomSubset(2, 1..4) /\ y = RandomSubset(2, 1..4)
Next == UNCHANGED <<x, y>>
===="#;
    let error = template_str(multiple, "INIT Init\nNEXT Next\n").unwrap_err();
    assert!(error.contains("one Init site"), "{error}");

    let shadowed = r#"---- MODULE Shadowed ----
EXTENDS Integers, FiniteSets
VARIABLE x
RandomSubset(k, s) == {1}
Init == x = RandomSubset(1, 1..4)
Next == UNCHANGED x
===="#;
    let error = template_str(shadowed, "INIT Init\nNEXT Next\n").unwrap_err();
    assert!(error.contains("shadowed") || error.contains("RandomSubset"), "{error}");
}

#[test]
fn unbounded_or_over_large_domains_are_refused() {
    let unbounded = r#"---- MODULE Unbounded ----
EXTENDS Integers, FiniteSets, Randomization
VARIABLE x
Init == x = RandomSubset(2, Nat)
Next == UNCHANGED x
===="#;
    let error = template_str(unbounded, "INIT Init\nNEXT Next\n").unwrap_err();
    assert!(error.contains("domain"), "{error}");

    let huge = r#"---- MODULE Huge ----
EXTENDS Integers, FiniteSets, Randomization
VARIABLE x
Init == x = RandomSubset(2, 1..200000)
Next == UNCHANGED x
===="#;
    let error = template_str(huge, "INIT Init\nNEXT Next\n").unwrap_err();
    assert!(error.contains("bounded"), "{error}");
}

/// The committed fixture is one instance of the reusable `ReplayRecord` contract, read back
/// from JSON. Its schedule is exactly the eleven states TLC 2.19 printed for the recorded seed
/// (State 1 = initial, States 2..11 = the ten `Connect` steps in `probe.txt`).
#[test]
fn committed_record_fixture_round_trips_and_replays() {
    let raw = include_str!("fixtures/sharding_plugin.record.json");
    let record: ReplayRecord = serde_json::from_str(raw).expect("record JSON");
    assert_eq!(record.version, RECORD_VERSION);
    assert_eq!(record.source_sha256, digest(SHARDING_TLA.as_bytes()));
    assert_eq!(record.config_sha256, digest(SHARDING_CFG.as_bytes()));
    assert_eq!(record.schedule.len(), 10);
    assert!(record.terminal_deadlock);
    assert!(record.observations.is_none());

    let outcome =
        replay(SHARDING_TLA, SHARDING_CFG, &record, &MigrateOptions::default()).expect("replay");
    assert_eq!(outcome.mode, "sampled");
    assert_eq!(outcome.steps_taken, 10);
    assert_eq!(outcome.enabled_at_end, 0);
    assert!(outcome.terminal_deadlock);
    // The digest is over the record's canonical (compact) JSON, so it is independent of how the
    // record file was pretty-printed.
    let compact = serde_json::to_vec(&record).expect("compact");
    assert_eq!(outcome.record_digest, digest(&compact));
    let reparsed: ReplayRecord = serde_json::from_slice(&compact).expect("reparse");
    assert_eq!(
        digest(&serde_json::to_vec(&reparsed).expect("compact")),
        outcome.record_digest
    );

    // The recorded states are the ones TLC printed: one client added per step to the next
    // node in the round-robin, and every client connected at the end.
    let mut connected: std::collections::BTreeMap<&str, Vec<&str>> =
        ["n1", "n2", "n3"].iter().map(|n| (*n, Vec::new())).collect();
    let order = ["c2", "c5", "c10", "c3", "c8", "c6", "c7", "c9", "c1", "c4"];
    let nodes = ["n1", "n2", "n3"];
    for (i, step) in record.schedule.iter().enumerate() {
        connected.get_mut(nodes[i % 3]).unwrap().push(order[i]);
        let want = serde_json::json!([
            ["n1", sorted_clients(connected["n1"].clone())],
            ["n2", sorted_clients(connected["n2"].clone())],
            ["n3", sorted_clients(connected["n3"].clone())],
        ]);
        assert_eq!(step.state["connection"], want, "step {i}");
        assert_eq!(step.state["nlb_curr_node"], ((i + 1) % 3) + 1, "step {i}");
        assert_eq!(step.state["queue_clients"], serde_json::json!(["c1", "c2", "c3"]));
    }
    assert_eq!(
        outcome.terminal_state["connection"],
        serde_json::json!([
            ["n1", ["c2", "c3", "c4", "c7"]],
            ["n2", ["c5", "c8", "c9"]],
            ["n3", ["c1", "c6", "c10"]],
        ])
    );
    assert_eq!(outcome.terminal_state, record.schedule[9].state);
}

/// The record file is a strict contract: missing or extra fields, wrong types and wrong
/// version are rejected at parse time, never defaulted.
#[test]
fn record_json_rejects_missing_extra_and_mistyped_fields() {
    let raw = include_str!("fixtures/sharding_plugin.record.json");
    let value: serde_json::Value = serde_json::from_str(raw).expect("json");
    let schedule = value["schedule"].as_array().expect("schedule").clone();

    let missing = |key: &str| {
        let mut v = value.clone();
        v.as_object_mut().unwrap().remove(key);
        serde_json::from_value::<ReplayRecord>(v)
    };
    for key in [
        "version",
        "source_sha256",
        "config_sha256",
        "init",
        "next",
        "site",
        "cardinality",
        "domain",
        "draw",
        "schedule",
        "terminal_deadlock",
    ] {
        assert!(missing(key).is_err(), "missing {key} must not parse");
    }

    let extra = {
        let mut v = value.clone();
        v.as_object_mut().unwrap().insert("unexpected".into(), serde_json::json!(1));
        serde_json::from_value::<ReplayRecord>(v)
    };
    assert!(extra.is_err(), "extra field must not parse");

    let extra_step = {
        let mut v = value.clone();
        v["schedule"][0].as_object_mut().unwrap().insert("note".into(), serde_json::json!("x"));
        serde_json::from_value::<ReplayRecord>(v)
    };
    assert!(extra_step.is_err(), "extra step field must not parse");

    let missing_step_state = {
        let mut v = value.clone();
        v["schedule"][3].as_object_mut().unwrap().remove("state");
        serde_json::from_value::<ReplayRecord>(v)
    };
    assert!(missing_step_state.is_err(), "step without state must not parse");

    let mistyped = {
        let mut v = value.clone();
        v["draw"][0] = serde_json::json!({"kind": "atom", "value": 3});
        serde_json::from_value::<ReplayRecord>(v)
    };
    assert!(mistyped.is_err(), "atom with integer value must not parse");

    let unknown_kind = {
        let mut v = value.clone();
        v["draw"][0] = serde_json::json!({"kind": "rational", "value": "1/2"});
        serde_json::from_value::<ReplayRecord>(v)
    };
    assert!(unknown_kind.is_err(), "unknown scalar kind must not parse");

    let stray_scalar_key = {
        let mut v = value.clone();
        v["draw"][0] = serde_json::json!({"kind": "atom", "value": "c1", "note": "stray"});
        serde_json::from_value::<ReplayRecord>(v)
    };
    assert!(stray_scalar_key.is_err(), "stray key inside a draw member must not parse");

    let stray_domain_key = {
        let mut v = value.clone();
        v["domain"][3] = serde_json::json!({"kind": "atom", "value": "c4", "note": "stray"});
        serde_json::from_value::<ReplayRecord>(v)
    };
    assert!(stray_domain_key.is_err(), "stray key inside a domain member must not parse");

    let wrong_version = {
        let mut v = value.clone();
        v["version"] = serde_json::json!(0);
        serde_json::from_value::<ReplayRecord>(v).expect("parses as a record")
    };
    assert!(replay(SHARDING_TLA, SHARDING_CFG, &wrong_version, &MigrateOptions::default()).is_err());

    // Truncating the recorded schedule to a prefix that still parses is refused as a
    // behavior: the prefix ends with `Next` enabled while the record claims a deadlock.
    for cut in [1usize, 4, 9] {
        let mut v = value.clone();
        v["schedule"] = serde_json::json!(schedule[..cut]);
        let truncated: ReplayRecord = serde_json::from_value(v).expect("parses");
        let error =
            replay(SHARDING_TLA, SHARDING_CFG, &truncated, &MigrateOptions::default()).unwrap_err();
        assert!(error.contains("deadlock"), "cut {cut}: {error}");
    }
}

/// Replay is isolated from the check cache: it never reads or writes an entry, and the
/// outcome carries the record digest that distinguishes one sampled behavior from another.
#[test]
fn replay_never_consults_or_populates_the_check_cache() {
    let home = std::env::temp_dir().join(format!("spock-sampled-cache-{}", std::process::id()));
    let cache = home.join("cache");
    std::fs::create_dir_all(&cache).expect("cache dir");
    let previous = std::env::var_os("SPOCK_CACHE_DIR");
    unsafe { std::env::set_var("SPOCK_CACHE_DIR", &cache) };

    let record = sharding_record(&["c1", "c2", "c3"], 10, true);
    let opts = MigrateOptions::default();
    let outcome = replay(SHARDING_TLA, SHARDING_CFG, &record, &opts).expect("replay");
    assert_eq!(outcome.mode, "sampled");
    let entries = std::fs::read_dir(&cache).expect("read cache").count();
    assert_eq!(entries, 0, "replay must not write check cache entries");

    // A refused replay also leaves the cache untouched.
    let refused = ReplayRecord { version: 7, ..record.clone() };
    assert!(replay(SHARDING_TLA, SHARDING_CFG, &refused, &opts).is_err());
    assert_eq!(std::fs::read_dir(&cache).expect("read cache").count(), 0);

    match previous {
        Some(value) => unsafe { std::env::set_var("SPOCK_CACHE_DIR", value) },
        None => unsafe { std::env::remove_var("SPOCK_CACHE_DIR") },
    }
    let _ = std::fs::remove_dir_all(&home);
}

/// A second independent TLC recording (`second.txt`, same draw, different client order) is a
/// different instance of the same contract: it replays, and swapping one recording's schedule
/// onto the other is refused. Same draw, different behavior, different digest.
#[test]
fn a_second_recorded_behavior_with_the_same_draw_replays_independently() {
    let first_raw = include_str!("fixtures/sharding_plugin.record.json");
    let second_raw = include_str!("fixtures/sharding_plugin.second.record.json");
    let first: ReplayRecord = serde_json::from_str(first_raw).expect("first");
    let second: ReplayRecord = serde_json::from_str(second_raw).expect("second");
    assert_eq!(first.draw, second.draw, "both recordings drew the same cohort");
    assert_ne!(
        first.schedule, second.schedule,
        "the two recordings are different behaviors"
    );

    let opts = MigrateOptions::default();
    let a = replay(SHARDING_TLA, SHARDING_CFG, &first, &opts).expect("first");
    let b = replay(SHARDING_TLA, SHARDING_CFG, &second, &opts).expect("second");
    assert_eq!(a.mode, "sampled");
    assert_eq!(b.mode, "sampled");
    assert_eq!(a.initial_state, b.initial_state, "same draw, same initial state");
    assert_ne!(a.terminal_state, b.terminal_state, "different recorded behaviors");
    assert_ne!(a.record_digest, b.record_digest);
    assert_eq!(a.terminal_state["connection"], first.schedule[9].state["connection"]);
    assert_eq!(b.terminal_state["connection"], second.schedule[9].state["connection"]);
    assert_eq!(
        b.terminal_state["connection"],
        serde_json::json!([
            ["n1", ["c3", "c6", "c8", "c9"]],
            ["n2", ["c4", "c5", "c7"]],
            ["n3", ["c1", "c2", "c10"]],
        ])
    );

    // Steps of one behavior are not enabled with the other behavior's recorded successor.
    let mixed = ReplayRecord {
        schedule: {
            let mut steps = first.schedule.clone();
            steps[0] = second.schedule[0].clone();
            steps
        },
        ..first.clone()
    };
    let error = replay(SHARDING_TLA, SHARDING_CFG, &mixed, &opts).unwrap_err();
    assert!(error.contains("enabled successor"), "{error}");
}

const INVARIANT_TLA: &str = r#"---- MODULE Invariant ----
EXTENDS Integers, FiniteSets, Randomization
VARIABLE held, y
Init == held = RandomSubset(1, 1..3) /\ y = 1
Next == y' = y + 1 /\ UNCHANGED held
Inv == y < 4
===="#;
const INVARIANT_CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\n";

fn invariant_record(draw: i64, steps: usize) -> ReplayRecord {
    let template = template_str(INVARIANT_TLA, INVARIANT_CFG).expect("template");
    let mut schedule = Vec::new();
    for i in 0..steps {
        schedule.push(ScheduleStep {
            action: "Next".into(),
            args: Vec::new(),
            state: serde_json::json!({ "held": [draw], "y": 1 + i as i64 + 1 }),
        });
    }
    ReplayRecord {
        version: RECORD_VERSION,
        source_sha256: digest(INVARIANT_TLA.as_bytes()),
        config_sha256: digest(INVARIANT_CFG.as_bytes()),
        init: template.init,
        next: template.next,
        site: template.site,
        cardinality: template.cardinality,
        domain: template.domain,
        draw: vec![Scalar::Int(draw)],
        schedule,
        terminal_deadlock: false,
        observations: None,
    }
}

/// The configured invariants are evaluated on the recorded initial state and every recorded
/// successor, through the engine's own trace validation. A behavior that violates one is
/// refused, naming the invariant.
#[test]
fn replay_refuses_a_recorded_behavior_that_violates_a_configured_invariant() {
    let opts = MigrateOptions::default();

    // Inv holds at the initial state (y = 1) and after two steps (y = 3), and fails after the
    // third (y = 4): the behavior is refused mid-way.
    let failing = invariant_record(1, 3);
    let error = replay(INVARIANT_TLA, INVARIANT_CFG, &failing, &opts).unwrap_err();
    assert!(error.contains("Inv") || error.contains("inv"), "{error}");
    assert!(error.contains("invariant"), "{error}");

    // The same draw with one step stays within the invariant.
    let holding = invariant_record(1, 2);
    let outcome = replay(INVARIANT_TLA, INVARIANT_CFG, &holding, &opts).expect("two steps hold");
    assert_eq!(outcome.mode, "sampled");
    assert_eq!(outcome.steps_taken, 2);

    // An invariant that fails at the initial state is refused before any step runs.
    let at_init_tla = INVARIANT_TLA.replace("Inv == y < 4", "Inv == y < 0");
    let template = template_str(&at_init_tla, INVARIANT_CFG).expect("template");
    let record = ReplayRecord {
        source_sha256: digest(at_init_tla.as_bytes()),
        init: template.init,
        next: template.next,
        site: template.site,
        cardinality: template.cardinality,
        domain: template.domain,
        ..invariant_record(1, 0)
    };
    let error = replay(&at_init_tla, INVARIANT_CFG, &record, &opts).unwrap_err();
    assert!(error.contains("invariant"), "{error}");
}

/// The row-1291 configured invariants hold on every recorded state of both recordings, and a
/// terminal branch that is false is refused as an invariant violation (as TLC reports it).
#[test]
fn row_1291_invariants_hold_and_a_false_terminal_branch_is_refused() {
    let opts = MigrateOptions::default();
    for raw in [
        include_str!("fixtures/sharding_plugin.record.json"),
        include_str!("fixtures/sharding_plugin.second.record.json"),
    ] {
        let record: ReplayRecord = serde_json::from_str(raw).expect("record");
        let outcome = replay(SHARDING_TLA, SHARDING_CFG, &record, &opts).expect("invariants hold");
        assert_eq!(outcome.mode, "sampled");
        assert_eq!(outcome.steps_taken, 10);
    }

    // WellBalancedInvStatsBad's terminal branch replaced by FALSE: TLC reports an invariant
    // violation at the deadlock state, and replay refuses the same behavior by name.
    let broken = SHARDING_TLA.replace(
        "        Print(ToString(OnlyQueueConsumers), TRUE)",
        "        FALSE",
    );
    assert_ne!(broken, SHARDING_TLA, "the terminal branch must have been replaced");
    let template = template_str(&broken, SHARDING_CFG).expect("template");
    let original: ReplayRecord =
        serde_json::from_str(include_str!("fixtures/sharding_plugin.record.json")).expect("record");
    let record = ReplayRecord {
        source_sha256: digest(broken.as_bytes()),
        init: template.init,
        next: template.next,
        site: template.site,
        cardinality: template.cardinality,
        domain: template.domain,
        ..original
    };
    let error = replay(&broken, SHARDING_CFG, &record, &opts).unwrap_err();
    assert!(error.contains("invariant"), "{error}");
    assert!(error.contains("well_balanced_inv_stats_bad"), "{error}");
}

/// Integers in a sampled domain are ordered canonically with negative values before positive
/// ones, so a recorded set state written in any order canonicalizes the same way.
#[test]
fn canonical_state_sorts_negative_integers_before_positive_ones() {
    let tla = r#"---- MODULE Neg ----
EXTENDS Integers, FiniteSets, Randomization
CONSTANT Pool, Pick
VARIABLE held, count
Init ==
    /\ held = RandomSubset(Pick, Pool)
    /\ count = 0
Next ==
    /\ count < 1
    /\ count' = count + 1
    /\ UNCHANGED held
TypeOK == held \in SUBSET Pool /\ count \in 0..1
===="#;
    let cfg = "CONSTANTS Pool = {-5, -1, 0, 2, 3}\nPick = 3\nINIT Init\nNEXT Next\nINVARIANT TypeOK\n";
    let template = template_str(tla, cfg).expect("template");
    assert_eq!(
        template.domain,
        vec![
            Scalar::Int(-5),
            Scalar::Int(-1),
            Scalar::Int(0),
            Scalar::Int(2),
            Scalar::Int(3),
        ]
    );

    // Two negatives and a positive: the canonical order must place both negatives before
    // the positive and order the negatives numerically (-5 before -1).
    let draw = vec![Scalar::Int(-5), Scalar::Int(-1), Scalar::Int(3)];
    let record = ReplayRecord {
        version: RECORD_VERSION,
        source_sha256: digest(tla.as_bytes()),
        config_sha256: digest(cfg.as_bytes()),
        init: template.init.clone(),
        next: template.next.clone(),
        site: template.site.clone(),
        cardinality: template.cardinality,
        domain: template.domain.clone(),
        draw: draw.clone(),
        // The successor state is written out of order; replay matches it against the
        // canonical form of the enabled successor.
        schedule: vec![ScheduleStep {
            action: "Next".into(),
            args: Vec::new(),
            state: serde_json::json!({ "held": [3, -1, -5], "count": 1 }),
        }],
        terminal_deadlock: true,
        observations: None,
    };
    let outcome = replay(tla, cfg, &record, &MigrateOptions::default()).expect("replay");
    assert_eq!(outcome.mode, "sampled");
    assert_eq!(outcome.steps_taken, 1);
    assert_eq!(
        outcome.initial_state["held"],
        serde_json::json!([-5, -1, 3]),
        "negatives sort before positives, and negatives sort numerically (-5 before -1)"
    );
    assert_eq!(outcome.terminal_state["held"], serde_json::json!([-5, -1, 3]));

    // A different ordering of the same members canonicalizes identically, so the recorded
    // step still matches; the ordering is model-typed, not incidental JSON order.
    let mut reordered = record.clone();
    reordered.schedule[0].state = serde_json::json!({ "held": [-1, -5, 3], "count": 1 });
    let again = replay(tla, cfg, &reordered, &MigrateOptions::default()).expect("replay");
    assert_eq!(again.initial_state, outcome.initial_state);
    assert_eq!(again.terminal_state, outcome.terminal_state);
}
