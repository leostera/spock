use spock_engine::{Options, Outcome, check};
use spock_migrate::{MigrateOptions, migrate_str};

#[test]
fn record_field_mixing_string_literal_and_atom_widens_to_sum() {
    let source = r#"---- MODULE HolderSum ----
EXTENDS Naturals
CONSTANT Rids
VARIABLE rec
Target(r) == r
Rec0 == [epoch |-> 0, holder |-> "h0"]
Issue(r, e) == [epoch |-> e, holder |-> Target(r)]
Init == rec = Rec0
Next == (\E r \in Rids : rec.epoch < 1 /\ rec' = Issue(r, rec.epoch + 1)) \/ (rec.epoch = 1 /\ UNCHANGED rec)
Inv == rec.epoch = 0 \/ (\E r \in Rids : rec.holder = r)
===="#;
    let cfg = "CONSTANT Rids = {r1, r2}\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let m = migrate_str(source, Some(cfg), &MigrateOptions::default()).unwrap();
    assert!(m.typecheck_errors.is_empty(), "{:?}\n{}", m.typecheck_errors, m.code);
    let p = spock_types::load("holder_sum.spock", &m.code, None).unwrap();
    let r = check(&p, &Options { workers: 1, ..Options::exact() });
    assert_eq!(r.outcome, Outcome::Ok);
    assert_eq!(r.distinct, 3);
    assert!(r.unchecked.is_empty());
}

#[test]
fn string_indexed_except_and_mixed_string_int_frame_widen_to_sum() {
    let source = r#"---- MODULE StringIndexAndPc ----
EXTENDS Naturals
CONSTANTS Keys, Shards
VARIABLES mig, frame
MkFrame(pc) == [pc |-> pc]
Init == /\ mig = [k \in Keys |-> [donor |-> "unset"]]
        /\ frame = MkFrame("start")
Next == \/ \E k \in Keys, s \in Shards :
             /\ mig[k].donor = "unset"
             /\ mig' = [mig EXCEPT ![k]["donor"] = s]
             /\ frame' = MkFrame(1)
        \/ /\ frame.pc = 1
           /\ frame' = [frame EXCEPT !.pc = @ - 1]
           /\ UNCHANGED mig
        \/ /\ frame.pc = 0
           /\ UNCHANGED <<mig, frame>>
Inv == frame.pc \in {"start", 0, 1}
===="#;
    let cfg =
        "CONSTANTS\n  Keys = {k1}\n  Shards = {s1, s2}\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let m = migrate_str(source, Some(cfg), &MigrateOptions::default()).unwrap();
    assert!(m.typecheck_errors.is_empty(), "{:?}\n{}", m.typecheck_errors, m.code);
    let p = spock_types::load("string_index_and_pc.spock", &m.code, None).unwrap();
    let r = check(&p, &Options { workers: 1, ..Options::exact() });
    assert_eq!(r.outcome, Outcome::Ok);
    assert_eq!(r.distinct, 5);
    assert!(r.unchecked.is_empty());
}
