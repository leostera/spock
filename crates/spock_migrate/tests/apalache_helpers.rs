use spock_engine::{Options, Outcome, check};
use spock_migrate::{MigrateOptions, migrate_str};

#[test]
fn apalache_library_uses_one_based_builders_and_ordered_lazy_folds() {
    let src = r"---- MODULE Builders ----
EXTENDS Apalache, Sequences, Integers
VARIABLE x
Init == x = 0
Next == x' = 1-x
Digits(a,b) == 10*a+b
Inc(i) == i+1
SelectSum(a,b) == a+b
Read == [i \in 1..3 |-> 5+i]
Exact == /\ MkSeq(3,Inc) = <<2,3,4>>
         /\ ApaFoldSeqLeft(Digits,0,MkSeq(3,Inc)) = 234
         /\ ApaFoldSeqLeft(Digits,0,<<3,1,2>>) = 312
         /\ ApaFoldSet(SelectSum,5,{2,1,2}) = 8
         /\ FunAsSeq(Read,2,3) = <<6,7>>
         /\ Guess({4}) = 4
Bad == ApaFoldSeqLeft(Digits,0,<<2,3,4>>) = 234+x
Initial == ApaFoldSeqLeft(Digits,0,MkSeq(3,Inc)) = 235+x
Fault == FunAsSeq(Read,2,4) = <<6,7>>
GuessFail == Guess({1} \ {1}) = x
WrongOrder == ApaFoldSeqLeft(Digits,0,<<3,1,2>>) = 123+x
Empty == LET f == [i \in {} |-> i] IN FunAsSeq(f,0,0) = <<>>
LastOnly(p,q) == q
IfGood(p,q) == IF q=2 THEN q ELSE 1 \div 0
Marked(p,q) == IF q=2 THEN q ELSE p + (1 \div 0)
Lazy == ApaFoldSeqLeft(LastOnly,1 \div 0,<<1,2>>) = 2
Skip == ApaFoldSeqLeft(IfGood,0,<<1,2>>) = 2
Late == ApaFoldSeqLeft(Marked,0,<<1,2>>) = 2
EmptyFail == FunAsSeq(1 \div 0,0,0) = <<>>
Double == LET Twice(i) == i*2 IN ApaFoldSeqLeft(Digits,0,MkSeq(3,Twice))=246
SS == LET Twice(i) == i*2 IN SubSeq(MkSeq(4,Twice),2,3)= <<4,6>>
====";
    for optimize in [true, false] {
        let opts = MigrateOptions { optimize, ..Default::default() };
        for inv in [
            "Exact",
            "Bad",
            "Initial",
            "WrongOrder",
            "Fault",
            "GuessFail",
            "Empty",
            "Lazy",
            "Skip",
            "Late",
            "EmptyFail",
            "Double",
            "SS",
        ] {
            let cfg = format!("INIT Init NEXT Next INVARIANT {inv}");
            let m = migrate_str(src, Some(&cfg), &opts).unwrap();
            assert!(
                m.typecheck_errors.is_empty() && m.diagnostics.is_empty(),
                "{inv}: {:?}\n{:?}\n{}",
                m.typecheck_errors,
                m.diagnostics,
                m.code
            );
            let p = spock_types::load("builders.spock", &m.code, None).unwrap();
            let r = check(&p, &Options { workers: 1, ..Options::exact() });
            assert!(r.unchecked.is_empty());
            match (inv, &r.outcome) {
                (
                    "Exact" | "Empty" | "Lazy" | "Skip" | "Late" | "EmptyFail" | "Double" | "SS",
                    Outcome::Ok,
                ) => assert_eq!((r.distinct, r.generated), (2, 3)),
                ("Bad", Outcome::InvariantViolated { trace, .. }) => assert_eq!(trace.len(), 2),
                ("Initial" | "WrongOrder", Outcome::InvariantViolated { trace, .. }) => {
                    assert_eq!(trace.len(), 1)
                }
                ("Fault", Outcome::Error { message, .. }) => {
                    assert!(message.contains("key"), "{message}")
                }
                ("GuessFail", Outcome::Error { message, .. }) => {
                    assert!(message.contains("choose"), "{message}")
                }
                _ => panic!("{inv}: {:?}\n{}", r.outcome, m.code),
            }
        }
    }
}
