use spock_engine::{Options, Outcome, check};
use spock_migrate::{MigrateOptions, migrate_str};

#[test]
fn configured_string_sentinel_with_record_and_option_field_access_migrates_cleanly() {
    let source = r#"---- MODULE StrSentinel ----
EXTENDS Naturals, Sequences
CONSTANTS Keys, Values, None
ASSUME None \notin Values
VARIABLES req, cells, log
Entry == [key : Keys, value : Values]
Init == /\ req = None
        /\ cells = [k \in Keys |-> None]
        /\ log = <<>>
Queue(k, v) ==
    /\ req = None
    /\ Len(log) < 2
    /\ req' = [key |-> k, value |-> v]
    /\ UNCHANGED <<cells, log>>
Apply ==
    /\ req # None
    /\ cells' = [cells EXCEPT ![req.key] = req.value]
    /\ log' = Append(log, req.value)
    /\ req' = None
Next == (\E k \in Keys, v \in Values : Queue(k, v)) \/ Apply \/ (Len(log) = 2 /\ UNCHANGED <<req, cells, log>>)
TypeOK == /\ req \in Entry \cup {None}
          /\ cells \in [Keys -> Values \cup {None}]
          /\ log \in Seq(Values)
===="#;
    let cfg = r#"CONSTANTS
  Keys = {"a", "b"}
  Values = {"x", "y"}
  None = "none"
INIT Init
NEXT Next
INVARIANT TypeOK
"#;
    let m = migrate_str(source, Some(cfg), &MigrateOptions::default()).unwrap();
    assert!(m.typecheck_errors.is_empty(), "{:?}\n{}", m.typecheck_errors, m.code);
    assert!(m.diagnostics.is_empty(), "{:?}", m.diagnostics);
    let p = spock_types::load("str_sentinel.spock", &m.code, None).unwrap();
    let r = check(&p, &Options { workers: 1, ..Options::exact() });
    assert_eq!(r.outcome, Outcome::Ok);
    assert!(r.distinct > 1);
    assert!(r.unchecked.is_empty());
}

#[test]
fn zero_arg_string_sentinel_op_for_sequence_state_migrates_cleanly() {
    let source = r#"---- MODULE NoArtifactOp ----
EXTENDS Naturals, Sequences
VARIABLES collected, published
NoArtifact == "unpublished"
Init == /\ collected = <<>>
        /\ published = NoArtifact
Add == /\ Len(collected) < 2
       /\ collected' = Append(collected, 1)
       /\ UNCHANGED published
Publish == /\ published = NoArtifact
           /\ published' = collected
           /\ UNCHANGED collected
Next == Add \/ Publish \/ (published # NoArtifact /\ UNCHANGED <<collected, published>>)
===="#;
    let cfg = "INIT Init\nNEXT Next\n";
    let m = migrate_str(source, Some(cfg), &MigrateOptions::default()).unwrap();
    assert!(m.typecheck_errors.is_empty(), "{:?}\n{}", m.typecheck_errors, m.code);
    let p = spock_types::load("no_artifact_op.spock", &m.code, None).unwrap();
    let r = check(&p, &Options { workers: 1, ..Options::exact() });
    assert_eq!(r.outcome, Outcome::Ok);
    assert_eq!(r.distinct, 9);
    assert!(r.unchecked.is_empty());
}

#[test]
fn uniform_record_union_with_dynamic_tag_constructor_stays_struct() {
    let source = r#"---- MODULE DynamicTagFrames ----
EXTENDS Naturals, Sequences
CONSTANTS Callbacks, None
VARIABLE stack
Frame(op, c, pc) == [op |-> op, c |-> c, pc |-> pc]
Frames ==
    [op : {"request"}, c : {None}, pc : {"rmw", "notify"}] \cup
    [op : {"body"}, c : Callbacks, pc : {"run"}]
Init == stack = <<>>
Next ==
    \/ /\ Len(stack) = 0
       /\ stack' = Append(stack, Frame("request", None, "rmw"))
    \/ /\ Len(stack) = 1
       /\ stack[1].op = "request"
       /\ \E c \in Callbacks : stack' = Append(stack, Frame("body", c, "run"))
    \/ /\ Len(stack) = 2
       /\ stack' = SubSeq(stack, 1, 1)
TypeOK == stack \in Seq(Frames)
===="#;
    let cfg = "CONSTANTS\n  c1 = c1\n  None = None\n  Callbacks = {c1}\nINIT Init\nNEXT Next\nINVARIANT TypeOK\n";
    let m = migrate_str(source, Some(cfg), &MigrateOptions::default()).unwrap();
    assert!(m.typecheck_errors.is_empty(), "{:?}\n{}", m.typecheck_errors, m.code);
    let p = spock_types::load("dynamic_tag_frames.spock", &m.code, None).unwrap();
    let r = check(&p, &Options { workers: 1, ..Options::exact() });
    assert_eq!(r.outcome, Outcome::Ok);
    assert_eq!(r.distinct, 3);
    assert!(r.unchecked.is_empty());
}
