use spock_engine::{Options, Outcome, check};
use spock_migrate::{MigrateOptions, migrate_str};

#[test]
fn empty_constant_set_unioned_with_sentinel_does_not_nest_options() {
    let source = r"---- MODULE EmptyOptSet ----
EXTENDS Naturals, Sequences
CONSTANTS Server, Value, Nil
VARIABLES log, pending
Entry == [cmd : {1, 2}, value : Value \cup {Nil}]
MkAppend(v) == [cmd |-> 1, value |-> v]
MkEmpty == [cmd |-> 2, value |-> Nil]
Sym == Permutations(Server) \cup Permutations(Value)
Init == /\ log = [s \in Server |-> <<MkEmpty>>]
        /\ pending = [s \in Server |-> {}]
ClientWrite(s, v) ==
    /\ log' = [log EXCEPT ![s] = Append(@, MkAppend(v))]
    /\ pending' = [pending EXCEPT ![s] = @ \cup {v}]
Next == (\E s \in Server : \E v \in Value : ClientWrite(s, v)) \/ UNCHANGED <<log, pending>>
TypeOK == /\ log \in [Server -> Seq(Entry)]
          /\ pending \in [Server -> SUBSET Value]
====";
    let cfg = "CONSTANTS\n  s1 = s1\n  s2 = s2\n  Nil = Nil\n  Server = {s1, s2}\n  Value = {}\nINIT Init\nNEXT Next\nINVARIANT TypeOK\n";
    let m = migrate_str(source, Some(cfg), &MigrateOptions::default()).unwrap();
    assert!(m.typecheck_errors.is_empty(), "{:?}\n{}", m.typecheck_errors, m.code);
    assert!(
        !m.code.contains("Option<Option<"),
        "nested Option emitted:\n{}",
        m.code
    );
    let p = spock_types::load("empty_opt_set.spock", &m.code, None).unwrap();
    let r = check(&p, &Options { workers: 1, ..Options::exact() });
    assert_eq!(r.outcome, Outcome::Ok);
    assert_eq!(r.distinct, 1);
    assert!(r.unchecked.is_empty());
}

#[test]
fn sentinel_set_and_optional_consumers_do_not_make_map_keys_optional() {
    let source = r"---- MODULE OptKeyGuard ----
EXTENDS Naturals
CONSTANTS Threads, None
VARIABLES owner, count
Same(t, other) ==
    IF other = t THEN count[t] >= 0 ELSE other = None \/ owner = other
SetOwner(t, who) == owner' = who /\ count' = [count EXCEPT ![t] = @]
Init == /\ owner = None
        /\ count = [t \in Threads |-> 0]
Next == \E t \in Threads :
    \/ /\ owner \in {None, t}
       /\ count[t] < 1
       /\ count' = [count EXCEPT ![t] = @ + 1]
       /\ owner' = t
    \/ /\ Same(t, owner)
       /\ SetOwner(t, None)
====";
    let cfg = "CONSTANTS\n  t1 = t1\n  t2 = t2\n  None = None\n  Threads = {t1, t2}\nINIT Init\nNEXT Next\n";
    let m = migrate_str(source, Some(cfg), &MigrateOptions::default()).unwrap();
    assert!(m.typecheck_errors.is_empty(), "{:?}\n{}", m.typecheck_errors, m.code);
    assert!(
        !m.code.contains("Map<Option<"),
        "map key polluted to Option:\n{}",
        m.code
    );
    let p = spock_types::load("opt_key_guard.spock", &m.code, None).unwrap();
    let r = check(&p, &Options { workers: 1, ..Options::exact() });
    assert_eq!(r.outcome, Outcome::Ok);
    assert_eq!(r.distinct, 8);
    assert!(r.unchecked.is_empty());
}
