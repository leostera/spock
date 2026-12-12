//! Regression test for P1-T: a single state or small frontier emitting > 2^20 new successors
//! must grow the seen set between flushed batches instead of panicking with "the seen set is full".

mod common;

use spock_engine::{Options, Outcome, check};

const SRC: &str = r#"
struct State { phase: 0..=2, k: 0..=31, a: 0..=255, b: 0..=255 }
impl State {
    action init() -> State { State { phase: 0, k: 0, a: 0, b: 0 } }
    action burst(self) -> State {
        require self.phase == 0;
        any k in 0..=15, a in 0..=255, b in 0..=255 { State { phase: 1, k, a, b } }
    }
    action split(self) -> State {
        require self.phase == 0;
        any k in 0..=31 { State { phase: 1, k, a: 0, b: 0 } }
    }
    action fan(self) -> State {
        require self.phase == 1;
        any a in 0..=255, b in 0..=255 { Self { ..self, phase: 2, a, b } }
    }
    action fan_next(self) -> State { any { self.split(), self.fan() } }
}
model one { init = State::init; next = State::burst; deadlock = false; }
model fan { init = State::init; next = State::fan_next; deadlock = false; }
"#;

#[test]
fn p1t_seen_set_grows_mid_state_1w_and_12w() {
    for workers in [1usize, 12] {
        // Disable COI/POR so the dead range fields `k, a, b` are retained and actually stress
        // mid-state seen-set growth past 2^20 entries.
        let opts = Options { workers, coi: false, por: false, ..Options::default() };

        let one = common::load(SRC, "one");
        let rep = check(&one, &opts);
        assert_eq!(rep.outcome, Outcome::Ok, "one ({workers}w)");
        assert_eq!(rep.distinct, 1_048_577, "one ({workers}w)");
        assert_eq!(rep.depth, 2, "one ({workers}w)");

        let fan = common::load(SRC, "fan");
        let rep = check(&fan, &opts);
        assert_eq!(rep.outcome, Outcome::Ok, "fan ({workers}w)");
        assert_eq!(rep.distinct, 2_097_185, "fan ({workers}w)");
        assert_eq!(rep.depth, 3, "fan ({workers}w)");
    }
}
