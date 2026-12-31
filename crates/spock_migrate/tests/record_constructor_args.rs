//! A constructor can receive labels in one frame and positions in another.
use spock_engine::{Options, Outcome, check};
use spock_migrate::{MigrateOptions, migrate_str};

#[test]
fn constructor_preserves_sentinels_labels_and_integer_positions() {
    // Reduced from stdexec's StopWhen. The one-based index and the label
    // must remain distinct even when constructor call order changes.
    let model = r#"---- MODULE Frames ----
EXTENDS Naturals, Sequences
CONSTANTS Threads, None, Order
OrderTwo == <<"token", "rtoken">>
VARIABLES stack, stage
Frame(f, s, pc) == [f |-> f, s |-> s, pc |-> pc]
Depth(t) == Len(stack[t])
Top(t) == stack[t][Depth(t)]
Push(t, f) == [stack EXCEPT ![t] = Append(@, f)]
Init == stack = [t \in Threads |-> <<>>] /\ stage = 0
ACTIONS
Next == \E t \in Threads : Start(t) \/ Finish(t)
Good == \A t \in Threads : /\ (Depth(t) = 1 => Top(t).f = None /\ Top(t).s = "token")
                            /\ (Depth(t) = 2 => Top(t).f = t /\ Top(t).s = None
                                /\ Top(t).pc = 2 /\ Order[Top(t).pc] = "rtoken")
BadLabel == \A t \in Threads : Depth(t) = 1 => Top(t).pc = "ret"
BadIndex == \A t \in Threads : Depth(t) = 2 => Top(t).pc = 1
===="#;
    let start =
        r#"Start(t) == stage = 0 /\ stack' = Push(t, Frame(None, "token", "rmw")) /\ stage' = 1"#;
    let finish = r#"Finish(t) == stage = 1 /\ Depth(t) = 1 /\ Top(t).pc = "rmw" /\
             stack' = Push(t, Frame(t, None, Len(Order))) /\ stage' = 2"#;
    for actions in [format!("{start}\n{finish}"), format!("{finish}\n{start}")] {
        let tla = model.replace("ACTIONS", &actions);
        for optimize in [true, false] {
            for (inv, depth) in [("Good", None), ("BadLabel", Some(2)), ("BadIndex", Some(3))] {
                let cfg = format!(
                    "CONSTANTS Threads = {{t1,t2}}\nNone = None\nOrder <- OrderTwo\nINIT Init\nNEXT Next\nINVARIANT {inv}\nCHECK_DEADLOCK FALSE\n"
                );
                let options = MigrateOptions { optimize, ..Default::default() };
                let out = migrate_str(&tla, Some(&cfg), &options).unwrap();
                assert!(
                    out.typecheck_errors.is_empty(),
                    "{:?}\n{}",
                    out.typecheck_errors,
                    out.code
                );
                let p = spock_types::load("frames.spock", &out.code, None).unwrap();
                let report = check(&p, &Options { workers: 1, ..Options::exact() });
                assert!(report.unchecked.is_empty(), "{report:?}");
                if let Some(depth) = depth {
                    assert!(
                        matches!(report.outcome, Outcome::InvariantViolated { ref trace, .. } if trace.len() == depth),
                        "{report:?}\n{}",
                        out.code
                    );
                } else {
                    assert_eq!(report.outcome, Outcome::Ok, "{}", out.code);
                    assert_eq!((report.distinct, report.generated), (5, 5));
                }
            }
        }
    }
}
