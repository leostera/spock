//! The VM's optional opcode edge bitmap is scoped to the instrumented call.

mod common;

use spock_engine::{Backend, Options, Outcome, check_on, check_vm_with_coverage};

#[test]
fn coverage_records_repeatable_edges_without_changing_a_check() {
    let program = common::load(
        r#"
        struct State { x: Int }
        impl State {
            action init() -> State { Self { x: 0 } }
            action next(self) -> State {
                if self.x < 5 { Self { x: self.x + 1 } } else { Self { x: 0 } }
            }
        }
        model m { init = State::init; next = State::next; }
    "#,
        "m",
    );
    let opts = Options { workers: 1, progress: false, ..Options::exact() };
    let mut first = [0; 65_536];
    let mut second = [0; 65_536];
    let a = check_vm_with_coverage(&program, &opts, &mut first);
    let plain = check_on(&program, &opts, Backend::Vm);
    let b = check_vm_with_coverage(&program, &opts, &mut second);
    for report in [a, plain, b] {
        assert_eq!(report.outcome, Outcome::Ok);
        assert_eq!(report.distinct, 6);
    }
    assert!(first.iter().filter(|&&n| n > 0).count() > 1);
    assert!(first.iter().any(|&n| n > 1));
    assert!(first == second);
}
