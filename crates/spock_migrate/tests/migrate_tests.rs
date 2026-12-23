//! End-to-end migration, optimization, and exact state-count parity tests for `spock_migrate`.

use std::path::{Path, PathBuf};

use spock_engine::{Options, Outcome, check};
use spock_migrate::{MigrateOptions, cfg::parse_cfg, migrate_file, migrate_str};

fn check_migrated(code: &str) -> spock_engine::Report {
    let program = spock_types::load_all("migrated.spock", code, None)
        .unwrap_or_else(|errs| panic!("typecheck failed:\n{code}\nerrors: {errs:?}"));
    check(&program, &Options::exact())
}

#[test]
fn cfg_parser_handles_all_keywords_and_comments() {
    let cfg_src = r#"
\* Line comment
(* Nested (* block *) comment *)
SPECIFICATION Spec
CONSTANTS
    RM = {r1, r2, r3}
    N = 4
    None = None
    Ballot <- MCBallot
    Ballot <-[Voting] MCBallot
INVARIANTS TypeOK Safe
PROPERTIES Live1 Live2
CONSTRAINT Bound
ACTION_CONSTRAINT StepBound
SYMMETRY Perms
VIEW StateView
CHECK_DEADLOCK FALSE
ALIAS MyAlias
"#;
    let cfg = parse_cfg(cfg_src).expect("parse_cfg should succeed");
    assert_eq!(cfg.specification.as_deref(), Some("Spec"));
    assert_eq!(cfg.constants.len(), 5);
    assert_eq!(cfg.invariants, vec!["TypeOK", "Safe"]);
    assert_eq!(cfg.properties, vec!["Live1", "Live2"]);
    assert_eq!(cfg.constraints, vec!["Bound"]);
    assert_eq!(cfg.action_constraints, vec!["StepBound"]);
    assert_eq!(cfg.symmetry.as_deref(), Some("Perms"));
    assert_eq!(cfg.view.as_deref(), Some("StateView"));
    assert_eq!(cfg.check_deadlock, Some(false));
    assert_eq!(cfg.alias.as_deref(), Some("MyAlias"));
}

#[test]
fn die_hard_exact_parity_and_primed_topo_sort() {
    let tla = r#"
---- MODULE DieHard ----
EXTENDS Naturals
VARIABLES big, small

TypeOK == /\ small \in 0..3
          /\ big \in 0..5

Init == /\ big = 0
        /\ small = 0

Min(m, n) == IF m < n THEN m ELSE n

FillSmall == /\ small' = 3 /\ big' = big
FillBig   == /\ big' = 5 /\ small' = small
EmptySmall == /\ small' = 0 /\ big' = big
EmptyBig   == /\ big' = 0 /\ small' = small
SmallToBig == /\ big' = Min(big + small, 5)
              /\ small' = small - (big' - big)
BigToSmall == /\ small' = Min(big + small, 3)
              /\ big' = big - (small' - small)

Next == FillSmall \/ FillBig \/ EmptySmall \/ EmptyBig \/ SmallToBig \/ BigToSmall
Spec == Init /\ [][Next]_<<big, small>>
NotSolved == big # 4
====
"#;
    let cfg = "SPECIFICATION Spec\nINVARIANTS TypeOK NotSolved\n";
    let res = migrate_str(tla, Some(cfg), &MigrateOptions::default()).unwrap();
    assert!(res.formatted, "output must format cleanly");
    assert!(res.typecheck_errors.is_empty(), "errors: {:?}\n{}", res.typecheck_errors, res.code);
    assert!(res.code.contains("big: 0..=5"));
    assert!(res.code.contains("small: 0..=3"));
    assert!(!res.code.contains("State::type_ok"), "TypeOK should be elided statically");

    let report = check_migrated(&res.code);
    assert_eq!(report.distinct, 14);
    assert_eq!(report.depth, 7);
    match report.outcome {
        Outcome::InvariantViolated { name, trace } => {
            assert_eq!(name, "State::not_solved");
            assert_eq!(trace.len(), 7);
        }
        other => panic!("expected InvariantViolated, got {other:?}"),
    }
}

#[test]
fn two_phase_enums_tagged_messages_and_exact_parity() {
    let tla = r#"
---- MODULE TwoPhase ----
CONSTANT RM
VARIABLES rmState, tmState, tmPrepared, msgs

Message == [type : {"Prepared"}, rm : RM] \cup [type : {"Commit", "Abort"}]

TPTypeOK ==
  /\ rmState \in [RM -> {"working", "prepared", "committed", "aborted"}]
  /\ tmState \in {"init", "committed", "aborted"}
  /\ tmPrepared \subseteq RM
  /\ msgs \subseteq Message

TPInit ==
  /\ rmState = [rm \in RM |-> "working"]
  /\ tmState = "init"
  /\ tmPrepared = {}
  /\ msgs = {}

TMRcvPrepared(rm) ==
  /\ tmState = "init"
  /\ [type |-> "Prepared", rm |-> rm] \in msgs
  /\ tmPrepared' = tmPrepared \cup {rm}
  /\ UNCHANGED <<rmState, tmState, msgs>>

TMCommit ==
  /\ tmState = "init"
  /\ tmPrepared = RM
  /\ tmState' = "committed"
  /\ msgs' = msgs \cup {[type |-> "Commit"]}
  /\ UNCHANGED <<rmState, tmPrepared>>

TMAbort ==
  /\ tmState = "init"
  /\ tmState' = "aborted"
  /\ msgs' = msgs \cup {[type |-> "Abort"]}
  /\ UNCHANGED <<rmState, tmPrepared>>

RMPrepare(rm) ==
  /\ rmState[rm] = "working"
  /\ rmState' = [rmState EXCEPT ![rm] = "prepared"]
  /\ msgs' = msgs \cup {[type |-> "Prepared", rm |-> rm]}
  /\ UNCHANGED <<tmState, tmPrepared>>

RMChooseToAbort(rm) ==
  /\ rmState[rm] = "working"
  /\ rmState' = [rmState EXCEPT ![rm] = "aborted"]
  /\ UNCHANGED <<tmState, tmPrepared, msgs>>

RMRcvCommitMsg(rm) ==
  /\ [type |-> "Commit"] \in msgs
  /\ rmState' = [rmState EXCEPT ![rm] = "committed"]
  /\ UNCHANGED <<tmState, tmPrepared, msgs>>

RMRcvAbortMsg(rm) ==
  /\ [type |-> "Abort"] \in msgs
  /\ rmState' = [rmState EXCEPT ![rm] = "aborted"]
  /\ UNCHANGED <<tmState, tmPrepared, msgs>>

TPNext ==
  \/ TMCommit \/ TMAbort
  \/ \E rm \in RM :
       TMRcvPrepared(rm) \/ RMPrepare(rm) \/ RMChooseToAbort(rm)
         \/ RMRcvCommitMsg(rm) \/ RMRcvAbortMsg(rm)

TPSpec == TPInit /\ [][TPNext]_<<rmState, tmState, tmPrepared, msgs>>
====
"#;
    let cfg = "CONSTANT RM = {r1, r2, r3}\nINVARIANT TPTypeOK\nSPECIFICATION TPSpec\n";
    let res = migrate_str(tla, Some(cfg), &MigrateOptions::default()).unwrap();
    assert!(res.typecheck_errors.is_empty(), "errors: {:?}\n{}", res.typecheck_errors, res.code);
    assert!(res.code.contains("type Message ="));
    assert!(res.code.contains("all rm: RM"));

    let report = check_migrated(&res.code);
    assert!(matches!(report.outcome, Outcome::Ok), "{:?}", report.outcome);
    assert_eq!(report.distinct, 288);
    assert_eq!(report.depth, 11);
}

#[test]
fn sentinel_option_and_tag_set_splitting_opt_vs_no_opt() {
    let tla = r#"
---- MODULE MiniPaxos ----
EXTENDS Integers
CONSTANT Value, Acceptor
Ballot == 0..1
None == CHOOSE v : v \notin Value

Message ==
       [type : {"1a"}, bal : Ballot]
  \cup [type : {"1b"}, acc : Acceptor, bal : Ballot, mval : Value \cup {None}]

VARIABLES maxBal, maxVal, msgs

TypeOK ==
  /\ maxBal \in [Acceptor -> Ballot \cup {-1}]
  /\ maxVal \in [Acceptor -> Value \cup {None}]
  /\ msgs \subseteq Message

Init ==
  /\ maxBal = [a \in Acceptor |-> -1]
  /\ maxVal = [a \in Acceptor |-> None]
  /\ msgs = {}

Send(m) == msgs' = msgs \cup {m}

Phase1a(b) ==
  /\ Send([type |-> "1a", bal |-> b])
  /\ UNCHANGED <<maxBal, maxVal>>

Phase1b(a) ==
  /\ \E m \in msgs :
       /\ m.type = "1a"
       /\ m.bal > maxBal[a]
       /\ maxBal' = [maxBal EXCEPT ![a] = m.bal]
       /\ Send([type |-> "1b", acc |-> a, bal |-> m.bal, mval |-> maxVal[a]])
  /\ UNCHANGED maxVal

Next == (\E b \in Ballot : Phase1a(b)) \/ (\E a \in Acceptor : Phase1b(a))
Spec == Init /\ [][Next]_<<maxBal, maxVal, msgs>>
====
"#;
    let cfg = "CONSTANTS Acceptor = {a1, a2}\nValue = {v1}\nSPECIFICATION Spec\nINVARIANT TypeOK\n";

    // Optimized: tag-set splitting + sentinel collapse to Option<Value>
    let opt_res = migrate_str(tla, Some(cfg), &MigrateOptions::default()).unwrap();
    assert!(
        opt_res.typecheck_errors.is_empty(),
        "opt errors: {:?}\n{}",
        opt_res.typecheck_errors,
        opt_res.code
    );
    assert!(opt_res.code.contains("msgs_1a: Set<"));
    assert!(opt_res.code.contains("msgs_1b: Set<"));
    assert!(opt_res.code.contains("Option<Value>"));
    let opt_report = check_migrated(&opt_res.code);

    // Unoptimized: single tagged enum `Set<Message>` with `require let`
    let raw_opts = MigrateOptions { optimize: false, ..MigrateOptions::default() };
    let raw_res = migrate_str(tla, Some(cfg), &raw_opts).unwrap();
    assert!(
        raw_res.typecheck_errors.is_empty(),
        "raw errors: {:?}\n{}",
        raw_res.typecheck_errors,
        raw_res.code
    );
    assert!(raw_res.code.contains("msgs: Set<Message>"));
    let raw_report = check_migrated(&raw_res.code);

    // Optimization must preserve exact distinct state count and depth!
    assert_eq!(opt_report.distinct, raw_report.distinct);
    assert_eq!(opt_report.depth, raw_report.depth);
}

#[test]
fn tlaplus_examples_corpus_exact_parity() {
    let examples_dir = PathBuf::from(std::env::var("HOME").unwrap_or_default())
        .join("Developer/github.com/tlaplus/Examples/main/specifications");
    if !examples_dir.exists() {
        // CI without local tlaplus/Examples checkout skips cleanly.
        return;
    }

    // (tla_rel, cfg_rel, expected_ok, expected_distinct, expected_depth)
    let cases: &[(&str, &str, bool, u64, u32)] = &[
        ("DieHard/DieHard.tla", "DieHard/DieHard.cfg", false, 14, 7),
        (
            "SpecifyingSystems/HourClock/HourClock.tla",
            "SpecifyingSystems/HourClock/HourClock.cfg",
            true,
            12,
            1,
        ),
        ("transaction_commit/TCommit.tla", "transaction_commit/TCommit.cfg", true, 34, 7),
        ("transaction_commit/TwoPhase.tla", "transaction_commit/TwoPhase.cfg", true, 288, 11),
        ("ewd840/EWD840.tla", "ewd840/EWD840.cfg", true, 302, 9),
        ("locks_auxiliary_vars/Peterson.tla", "locks_auxiliary_vars/Peterson.cfg", true, 42, 11),
        ("locks_auxiliary_vars/Lock.tla", "locks_auxiliary_vars/Lock.cfg", true, 12, 5),
        (
            "MissionariesAndCannibals/MissionariesAndCannibals.tla",
            "MissionariesAndCannibals/MissionariesAndCannibals.cfg",
            false,
            61,
            12,
        ),
        (
            "DiningPhilosophers/DiningPhilosophers.tla",
            "DiningPhilosophers/DiningPhilosophers.cfg",
            true,
            58,
            6,
        ),
        (
            "SpecifyingSystems/AsynchronousInterface/Channel.tla",
            "SpecifyingSystems/AsynchronousInterface/Channel.cfg",
            true,
            12,
            2,
        ),
        ("allocator/SimpleAllocator.tla", "allocator/SimpleAllocator.cfg", true, 400, 6),
        ("ewd426/TokenRing.tla", "ewd426/TokenRing.cfg", true, 46656, 1),
        ("GameOfLife/GameOfLife.tla", "GameOfLife/GameOfLife.cfg", true, 65536, 1),
        ("CoffeeCan/CoffeeCan.tla", "CoffeeCan/CoffeeCan100Beans.cfg", true, 5150, 1),
        ("Paxos/MCVoting.tla", "Paxos/MCVoting.cfg", true, 77, 11),
        ("Paxos/MCPaxos.tla", "Paxos/MCPaxos.cfg", true, 25, 9),
        ("Paxos/MCConsensus.tla", "Paxos/MCConsensus.cfg", true, 4, 1),
        (
            "SpecifyingSystems/FIFO/MCInnerFIFO.tla",
            "SpecifyingSystems/FIFO/MCInnerFIFO.cfg",
            true,
            3864,
            11,
        ),
        (
            "SpecifyingSystems/AsynchronousInterface/AsynchInterface.tla",
            "SpecifyingSystems/AsynchronousInterface/AsynchInterface.cfg",
            true,
            12,
            2,
        ),
        (
            "SpecifyingSystems/TLC/ABCorrectness.tla",
            "SpecifyingSystems/TLC/ABCorrectness.cfg",
            true,
            20,
            3,
        ),
        ("ReadersWriters/MC.tla", "ReadersWriters/MC.cfg", true, 21527, 13),
        ("TeachingConcurrency/Simple.tla", "TeachingConcurrency/Simple.cfg", true, 723, 11),
        ("SpanningTree/SpanTree.tla", "SpanningTree/SpanTree.cfg", true, 1236, 5),
        (
            "DiningPhilosophers/DiningPhilosophersPCal.tla",
            "DiningPhilosophers/DiningPhilosophersPCal.cfg",
            true,
            67,
            29,
        ),
        ("byihive/VoucherLifeCycle.tla", "byihive/VoucherLifeCycle.cfg", true, 64, 7),
        (
            "Prisoners_Single_Switch/Prisoner.tla",
            "Prisoners_Single_Switch/Prisoner.cfg",
            true,
            16,
            5,
        ),
        (
            "Prisoners_Single_Switch/Prisoner.tla",
            "Prisoners_Single_Switch/PrisonerLightUnknown.cfg",
            true,
            62,
            10,
        ),
        ("StaleViewShrink/StaleShrink.tla", "StaleViewShrink/StaleShrink.cfg", true, 16848, 52),
        ("Disruptor/MCDisruptor_SPMC.tla", "Disruptor/MCDisruptor_SPMC.cfg", true, 8496, 82),
        ("bcastByz/bcastByz.tla", "bcastByz/bcastByzNoBcast.cfg", true, 45, 1),
        ("Moving_Cat_Puzzle/Cat.tla", "Moving_Cat_Puzzle/CatEvenBoxes.cfg", true, 48, 1),
        ("barriers/Barrier.tla", "barriers/Barrier.cfg", true, 64, 7),
        ("glowingRaccoon/clean.tla", "glowingRaccoon/clean.cfg", true, 63, 10),
        (
            "ewd840/SyncTerminationDetection.tla",
            "ewd840/SyncTerminationDetection.cfg",
            true,
            129,
            1,
        ),
        (
            "SpecifyingSystems/Liveness/LiveHourClock.tla",
            "SpecifyingSystems/Liveness/LiveHourClock.cfg",
            true,
            12,
            1,
        ),
        ("byihive/VoucherCancel.tla", "byihive/VoucherCancel.cfg", true, 4199, 11),
        ("DieHard/MCDieHarder.tla", "DieHard/MCDieHarder.cfg", false, 14, 7),
        ("Chameneos/Chameneos.tla", "Chameneos/Chameneos.cfg", true, 34534, 13),
        (
            "CigaretteSmokers/CigaretteSmokers.tla",
            "CigaretteSmokers/CigaretteSmokers.cfg",
            true,
            6,
            2,
        ),
        (
            "SlidingPuzzles/SlidingPuzzles.tla",
            "SlidingPuzzles/SlidingPuzzles.cfg",
            false,
            24005,
            117,
        ),
        (
            "tower_of_hanoi/Hanoi.toolbox/Model_1/MC.tla",
            "tower_of_hanoi/Hanoi.toolbox/Model_1/MC.cfg",
            false,
            233,
            32,
        ),
        ("YoYo/MCYoYoNoPruning.tla", "YoYo/MCYoYoNoPruning.cfg", true, 60, 19),
        ("YoYo/MCYoYoPruning.tla", "YoYo/MCYoYoPruning.cfg", true, 102, 31),
        (
            "N-Queens/Queens.toolbox/FourQueens/MC.tla",
            "N-Queens/Queens.toolbox/FourQueens/MC.cfg",
            false,
            40,
            5,
        ),
        (
            "N-Queens/QueensPluscal.toolbox/FourQueens/MC.tla",
            "N-Queens/QueensPluscal.toolbox/FourQueens/MC.cfg",
            false,
            40,
            5,
        ),
        ("LoopInvariance/MCBinarySearch.tla", "LoopInvariance/MCBinarySearch.cfg", true, 27953, 6),
        // TLC's 735 states (1,946 generated) use Permutations(NODE).
        // The importer stores the two nodes and fixed NoNode/Other
        // sentinels together. A type-wide permutation would be unsound.
        // Removing only SYMMETRY in sTLA+ gives 1,461 / 3,865 / 19.
        (
            "GermanProtocol/MCGermanControl.tla",
            "GermanProtocol/MCGermanControl.cfg",
            true,
            1461,
            19,
        ),
        ("allocator/SchedulingAllocator.tla", "allocator/SchedulingAllocator.cfg", true, 1690, 7),
        (
            "allocator/AllocatorImplementation.tla",
            "allocator/AllocatorImplementation.cfg",
            true,
            17701,
            16,
        ),
        ("SpecificationRefinement/bad.tla", "SpecificationRefinement/bad.cfg", false, 12, 5),
    ];

    for &(tla_rel, cfg_rel, expect_ok, exp_distinct, exp_depth) in cases {
        let tla_path = examples_dir.join(tla_rel);
        let cfg_path = examples_dir.join(cfg_rel);
        assert!(Path::new(&tla_path).exists(), "missing {}", tla_path.display());
        let res = migrate_file(&tla_path, Some(&cfg_path), &MigrateOptions::default())
            .unwrap_or_else(|e| panic!("{tla_rel}: migrate_file failed: {e}"));
        assert!(
            res.typecheck_errors.is_empty(),
            "{tla_rel}: typecheck errors: {:?}\n{}",
            res.typecheck_errors,
            res.code
        );
        let report = check_migrated(&res.code);
        if tla_rel == "GermanProtocol/MCGermanControl.tla" {
            assert_eq!(report.generated, 3865);
            assert!(report.unchecked.is_empty());
            assert!(res.code.contains("State::refinement"));
        }
        assert_eq!(
            matches!(report.outcome, Outcome::Ok),
            expect_ok,
            "{tla_rel}: unexpected outcome {:?}",
            report.outcome
        );
        assert_eq!(
            (report.distinct, report.depth),
            (exp_distinct, exp_depth),
            "{tla_rel}: state/depth mismatch"
        );
    }

    // Large-state specs verified for clean zero-error migration + typechecking.
    for &(tla_rel, cfg_rel) in &[
        ("Bakery-Boulangerie/MCBakery.tla", "Bakery-Boulangerie/MCBakery.cfg"),
        ("TeachingConcurrency/SimpleRegular.tla", "TeachingConcurrency/SimpleRegular.cfg"),
        ("barriers/Barriers.tla", "barriers/Barriers.cfg"),
    ] {
        let tla_path = examples_dir.join(tla_rel);
        let cfg_path = examples_dir.join(cfg_rel);
        let res = migrate_file(&tla_path, Some(&cfg_path), &MigrateOptions::default())
            .unwrap_or_else(|e| panic!("{tla_rel}: migrate_file failed: {e}"));
        assert!(
            res.typecheck_errors.is_empty(),
            "{tla_rel}: typecheck errors: {:?}\n{}",
            res.typecheck_errors,
            res.code
        );
    }
}

#[test]
fn sentinel_type_mismatch_does_not_fold_in_notin_guards_or_invariants_issue_76() {
    let tla = r#"
------------------------- MODULE SentinelRepro -------------------------
EXTENDS FiniteSets
CONSTANTS Users, Years, Jobs, EnforceFk
VARIABLES jobs, rows, deleted
vars == <<jobs, rows, deleted>>
Keys == Users \X Years

TypeOK ==
  /\ \A r \in rows : r.job \in Jobs /\ r.key \in Keys
  /\ deleted \subseteq Users

Init ==
  /\ jobs = [j \in Jobs |-> [phase |-> "idle", key |-> <<"none", "none">>]]
  /\ rows = {}
  /\ deleted = {}

Start(j, u, y) ==
  /\ jobs[j].phase = "idle"
  /\ u \notin deleted
  /\ jobs' = [jobs EXCEPT ![j] = [phase |-> "running", key |-> <<u, y>>]]
  /\ UNCHANGED <<rows, deleted>>

Commit(j) ==
  /\ jobs[j].phase = "running"
  /\ IF EnforceFk /\ jobs[j].key[1] \in deleted
     THEN /\ jobs' = [jobs EXCEPT ![j].phase = "failed"]
          /\ UNCHANGED rows
     ELSE /\ jobs' = [jobs EXCEPT ![j].phase = "done"]
          /\ rows' = rows \cup {[job |-> j, key |-> jobs[j].key]}
  /\ UNCHANGED deleted

Delete(u) ==
  /\ u \notin deleted
  /\ deleted' = deleted \cup {u}
  /\ rows' = {r \in rows : r.key[1] # u}
  /\ UNCHANGED jobs

Next ==
  \/ \E j \in Jobs, u \in Users, y \in Years : Start(j, u, y)
  \/ \E j \in Jobs : Commit(j)
  \/ \E u \in Users : Delete(u)

NoDeletedRows == \A r \in rows : r.key[1] \notin deleted
=============================================================================
"#;
    let cfg = r#"
CONSTANTS
  Users = {u1, u2}
  Years = {y1}
  Jobs = {j1}
  EnforceFk = TRUE
INIT Init
NEXT Next
INVARIANT TypeOK
INVARIANT NoDeletedRows
"#;
    let res = migrate_str(tla, Some(cfg), &MigrateOptions::default()).expect("migrates");
    assert!(
        !res.code.contains("ENFORCE_FK && false"),
        "Commit guard must not be silently constant-folded to false:\n{}",
        res.code
    );
    assert!(
        res.code.contains("in self.deleted"),
        "membership check against self.deleted must be preserved:\n{}",
        res.code
    );
    assert!(
        !res.code.contains("all r in self.rows {\n        true\n    }"),
        "NoDeletedRows invariant must not be folded to vacuous true:\n{}",
        res.code
    );
}

#[test]
fn migrate_int_set_membership_does_not_fold_to_false_or_narrow_range() {
    // Regression for X report (Sha256KBit31.tla): `i \in {0, 1, 2, 3}` with `i \in 0..7`
    // previously triggered heterogeneous SetLit matching (discriminant(Range) != discriminant(Int)),
    // turning membership into `false`, invariants into `false ==>`, `IF` into `if false`,
    // `TypeOK` into `&& false`, and narrowing `i` from `0..=7` to `0..=3`.
    let tla = r#"
---- MODULE Sha256KBit31 ----
EXTENDS Integers

VARIABLES i, b

KBit31(i) == IF i \in {0, 1, 2, 3} THEN 0 ELSE 1

TypeOK ==
    /\ i \in 0..7
    /\ b \in {0, 1}

Init ==
    /\ i = 0
    /\ b = KBit31(0)

Next ==
    /\ i < 7
    /\ i' = i + 1
    /\ b' = KBit31(i + 1)

LowFourBit31Clear == (i \in {0, 1, 2, 3}) => (b = 0)
HighFourBit31Set  == (i \in {4, 5, 6, 7}) => (b = 1)
====
"#;
    let cfg = r#"
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
INVARIANT TypeOK
INVARIANT LowFourBit31Clear
INVARIANT HighFourBit31Set
"#;
    for optimize in [true, false] {
        let opts = MigrateOptions { optimize, ..MigrateOptions::default() };
        let res = migrate_str(tla, Some(cfg), &opts).expect("migrates");
        assert!(
            !res.code.contains("if false"),
            "optimize={optimize}: KBit31 condition must not fold to `if false`:\n{}",
            res.code
        );
        assert!(
            !res.code.contains("false ==>"),
            "optimize={optimize}: invariant must not become vacuous `false ==>`:\n{}",
            res.code
        );
        assert!(
            !res.code.contains("&& false"),
            "optimize={optimize}: TypeOK must not fold `b \\in {{0, 1}}` to `&& false`:\n{}",
            res.code
        );
        assert!(
            !res.code.contains("i: 0..=3"),
            "optimize={optimize}: `i` must not be narrowed to `0..=3`:\n{}",
            res.code
        );
        assert!(
            res.code.contains("0..=7"),
            "optimize={optimize}: `i` must preserve `0..=7` domain:\n{}",
            res.code
        );

        // The migrated spec must parse, type-check, and pass model checking with all 8 states (i = 0..=7).
        let prog = spock_types::load_all("sha256.spock", &res.code, None).unwrap_or_else(|diags| {
            panic!("optimize={optimize}: migrated spec failed to load: {diags:?}\n{}", res.code)
        });
        let report = spock_engine::check(&prog, &spock_engine::Options::default());
        assert_eq!(
            report.outcome,
            spock_engine::Outcome::Ok,
            "optimize={optimize}: expected ok, got {:?}\n{}",
            report.outcome,
            res.code
        );
        assert_eq!(report.distinct, 8, "optimize={optimize}: expected 8 distinct states (i=0..=7)");
    }

    // Flip KBit31 to return 1 for 0..=3: LowFourBit31Clear MUST fail (proving non-vacuity!).
    let broken_tla = tla.replace("THEN 0 ELSE 1", "THEN 1 ELSE 0");
    let broken_res =
        migrate_str(&broken_tla, Some(cfg), &MigrateOptions::default()).expect("migrates");
    let broken_prog = spock_types::load_all("sha256_bad.spock", &broken_res.code, None)
        .unwrap_or_else(|diags| {
            panic!("broken spec failed to load: {diags:?}\n{}", broken_res.code)
        });
    let broken_rep = spock_engine::check(&broken_prog, &spock_engine::Options::default());
    assert!(
        matches!(broken_rep.outcome, spock_engine::Outcome::InvariantViolated { .. }),
        "LowFourBit31Clear must catch the bug, got {:?}\n{}",
        broken_rep.outcome,
        broken_res.code
    );
}

#[test]
fn recursive_higher_order_calls_stay_unexpanded() {
    // FuzzTLA tlx-015. The file loader inlines higher-order calls before inference.
    // A single-element domain keeps this regression small even without the guard.
    let tla = r#"
---- MODULE FoldLower ----
EXTENDS Integers
RECURSIVE Fold(_, _, _)
Fold(Op(_, _), v, S) == IF S = {} THEN v ELSE Fold(Op, Op(v, 1), S \ {1})
Plus(a, b) == a + b
Apply(Op(_, _), v) == Op(v, 1)
VARIABLE x
Init == x = 0
Next == x' = x
Inv == x = 0 /\ PRED
====
"#;
    let cfg = parse_cfg("INIT Init\nNEXT Next\nINVARIANT Inv\n").unwrap();
    let migrate = |pred: &str| {
        let mut m = spock_migrate::parse::parse_tla(&tla.replace("PRED", pred)).unwrap();
        spock_migrate::parse::inline_higher_order_ops(&mut m);
        let env = spock_migrate::infer::infer_module(&m, &cfg);
        spock_migrate::emit::emit_spock(&m, &cfg, &env, &MigrateOptions::default())
    };
    let recursive = migrate("Fold(Plus, x, {1}) = 1");
    assert!(
        recursive
            .typecheck_errors
            .iter()
            .any(|e| e.contains("recursive higher-order operator") && e.contains("Fold")),
        "{:?}",
        recursive.typecheck_errors
    );
    assert!(spock_types::load_all("partial.spock", &recursive.code, None).is_err());

    // A repeated call in the input is valid. The unused Fold must not poison it.
    let nested = migrate("Apply(Plus, Apply(Plus, x)) = 2");
    assert!(nested.typecheck_errors.is_empty(), "{:?}", nested.typecheck_errors);
    assert_eq!(check_migrated(&nested.code).outcome, Outcome::Ok);
}

fn migrate_and_check(tla: &str, cfg: &str) -> (String, spock_engine::Report) {
    let code = migrate_str(tla, Some(cfg), &MigrateOptions::default()).expect("migrates").code;
    let report = check_migrated(&code);
    (code, report)
}

#[test]
fn migrate_named_record_of_extreme_integers_does_not_overflow() {
    let tla = r#"
---- MODULE ExtremeRecord ----
EXTENDS Integers
VARIABLE x
Msg == [q : {0, 9223372036854775807}]
Inv == x \in Msg
Init == x = [q |-> 0]
Next == x' = [q |-> 9223372036854775807]
Spec == Init /\ [][Next]_x
====
"#;
    let cfg = "SPECIFICATION Spec\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let (code, report) = migrate_and_check(tla, cfg);
    assert_eq!(report.outcome, spock_engine::Outcome::Ok, "{code}");
    assert_eq!(report.distinct, 2, "{code}");

    // The set has only its two ends, so a value between them breaks `Inv`.
    let (code, report) =
        migrate_and_check(&tla.replace("x' = [q |-> 9223372036854775807]", "x' = [q |-> 5]"), cfg);
    assert!(
        matches!(&report.outcome, spock_engine::Outcome::InvariantViolated { name, trace }
            if name == "State::inv" && trace.len() == 2),
        "{:?}\n{code}",
        report.outcome
    );
}

#[test]
fn migrate_int_set_lit_extreme_values_does_not_overflow() {
    let tla = r#"
---- MODULE ExtremeIntSet ----
EXTENDS Integers
Big == {0, 9223372036854775807}
VARIABLE x
TypeOK == x \in Big
Init == x = 0
Next == x' = IF x = 0 THEN 9223372036854775807 ELSE 0
Spec == Init /\ [][Next]_x
====
"#;
    let cfg = "SPECIFICATION Spec\nINVARIANT TypeOK\n";
    let (code, report) = migrate_and_check(tla, cfg);
    assert_eq!(report.outcome, spock_engine::Outcome::Ok, "{code}");
    assert_eq!(report.distinct, 2, "{code}");
}

#[test]
fn union_of_record_literals_and_an_image_checks_the_inbox() {
    let tla = r#"
---- MODULE LamportMsg ----
EXTENDS Naturals, Sequences
CONSTANTS MaxNat, maxClock
NatOverride == 0..MaxNat
Clock == Nat \ {0}
VARIABLES clock, inbox, last_ack_clock
vars == <<clock, inbox, last_ack_clock>>
Req(c) == [type |-> "req", clock |-> c]
Ack == [type |-> "ack", clock |-> 0]
Rel == [type |-> "rel", clock |-> 0]
Message == {Ack, Rel} \cup {Req(c) : c \in Clock}
TypeOK == /\ clock \in Clock
          /\ inbox \in Seq(Message)
          /\ last_ack_clock \in Nat
ClockConstraint == clock <= maxClock
Init == /\ clock = 1
        /\ inbox = <<>>
        /\ last_ack_clock = 0
Send == /\ Len(inbox) = 0
        /\ inbox' = <<Req(clock), Ack, Rel>>
        /\ clock' = clock + 1
        /\ UNCHANGED last_ack_clock
Recv == /\ Len(inbox) > 0
        /\ LET m == Head(inbox) IN
           /\ last_ack_clock' = IF m.type = "ack" THEN m.clock ELSE last_ack_clock
           /\ inbox' = Tail(inbox)
        /\ UNCHANGED clock
Next == Send \/ Recv
Spec == Init /\ [][Next]_vars
====
"#;
    let cfg = "SPECIFICATION Spec\nCONSTANTS MaxNat = 7\nmaxClock = 6\nNat <- NatOverride\nINVARIANT TypeOK\nCONSTRAINT ClockConstraint\nCHECK_DEADLOCK FALSE\n";
    // Compare against Java TLC independently of the storage chosen for Message.
    let verify = |source: &str, counts, violation| {
        for optimize in [false, true] {
            let opts = MigrateOptions { optimize, ..Default::default() };
            let result = migrate_str(source, Some(cfg), &opts).unwrap();
            let context = format!("{source}\noptimize={optimize}\n{}", result.code);
            assert!(result.typecheck_errors.is_empty(), "{context}\n{:?}", result.typecheck_errors);
            let program = spock_types::load("messages.spock", &result.code, None).unwrap();
            let report = check(&program, &Options { workers: 1, ..Options::exact() });
            assert!(report.unchecked.is_empty(), "{context}\n{:?}", report.unchecked);
            assert_eq!((report.distinct, report.generated), counts, "{context}");
            match (violation, report.outcome) {
                (None, Outcome::Ok) => {}
                (Some(length), Outcome::InvariantViolated { trace, .. }) => {
                    assert_eq!(trace.len(), length, "{context}");
                }
                (_, outcome) => panic!("{context}\n{outcome:?}"),
            }
        }
    };

    // One initial state and four inbox lengths for each clock in 2..6.
    verify(tla, (21, 22), None);
    // The clock-7 successor is checked even though the constraint excludes it
    // from the queue. Narrow the source domain instead of editing emitted code.
    verify(&tla.replace(r"Clock == Nat \ {0}", "Clock == 1..6"), (21, 22), Some(22));

    // A request accepts clocks in 1..7. An acknowledgement accepts only
    // zero, even though its fields are the same as a request's.
    for (message, valid) in [
        ("Req(7)", true),
        ("Req(8)", false),
        ("Req(0)", false),
        (r#"[type |-> "ack", clock |-> 0]"#, true),
        (r#"[type |-> "ack", clock |-> 1]"#, false),
        (r#"[type |-> "other", clock |-> 0]"#, false),
    ] {
        let initial = tla.replace("inbox = <<>>", &format!("inbox = <<{message}>>"));
        let sent = tla.replace("Req(clock)", message);
        assert_ne!(initial, tla);
        assert_ne!(sent, tla);
        if valid {
            verify(&initial, (22, 23), None);
            verify(&sent, (21, 22), None);
        } else {
            verify(&initial, (1, 1), Some(1));
            verify(&sent, (2, 2), Some(2));
        }
    }
}
