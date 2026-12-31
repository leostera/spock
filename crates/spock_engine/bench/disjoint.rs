//! How fast `(A & B).is_empty()` is checked when both sets are already built (issue #122, T3).
//!
//! Each model counts `n` from 0 to `STATES`; its invariant tests `self.a` against each of the
//! 50 sets in `self.bs`, so every run does 50 disjointness checks a state. The scenarios cover
//! voiys's case (two disjoint 40-element `Set<Row>`s), overlapping sets, very different sizes,
//! `Set<Int>`, and a lazy operand that the zero-opcode lowering still streams. Prints one JSON
//! object per scenario and backend, the best of `RUNS`.
//!
//! usage: disjoint [STATES] [RUNS] [SCENARIO-SUBSTRING]

use std::time::Instant;

#[repr(C)]
struct Timespec {
    sec: i64,
    nsec: i64,
}

unsafe extern "C" {
    fn clock_gettime(clock: i32, out: *mut Timespec) -> i32;
}

/// CPU seconds this process has used, so other load on the machine skews less than wall time.
fn cpu_seconds() -> f64 {
    #[cfg(target_os = "macos")]
    const CLOCK_PROCESS_CPUTIME_ID: i32 = 12;
    #[cfg(not(target_os = "macos"))]
    const CLOCK_PROCESS_CPUTIME_ID: i32 = 2;
    let mut t = Timespec { sec: 0, nsec: 0 };
    // SAFETY: `t` is a valid, writable `timespec` for the duration of the call.
    let rc = unsafe { clock_gettime(CLOCK_PROCESS_CPUTIME_ID, &mut t) };
    assert_eq!(rc, 0, "clock_gettime");
    t.sec as f64 + t.nsec as f64 * 1e-9
}

use spock_engine::{Backend, Options, Outcome, check_on};

const SCENARIOS: [(&str, &str, &str, &str, &str); 12] = [
    // name, element type, a, each b (in terms of j), invariant body over `b`
    (
        "rows_40x40_disjoint",
        "Row",
        "{ Row { k: 2 * i, v: 0 } for i in 0..40 }",
        "{ Row { k: 2 * i + 1, v: j } for i in 0..40 }",
        "(self.a & b).is_empty()",
    ),
    (
        "rows_40x40_overlap_first",
        "Row",
        "{ Row { k: 2 * i, v: 0 } for i in 0..40 }",
        "{ Row { k: 2 * i + 1, v: j } for i in 0..39 } | { Row { k: 0, v: 0 } }",
        "!(self.a & b).is_empty()",
    ),
    (
        "rows_40x40_overlap_last",
        "Row",
        "{ Row { k: 2 * i, v: 0 } for i in 0..40 }",
        "{ Row { k: 2 * i + 1, v: j } for i in 0..39 } | { Row { k: 78, v: 0 } }",
        "!(self.a & b).is_empty()",
    ),
    (
        "rows_10x40_disjoint",
        "Row",
        "{ Row { k: 8 * i, v: 0 } for i in 0..10 }",
        "{ Row { k: 2 * i + 1, v: j } for i in 0..40 }",
        "(self.a & b).is_empty()",
    ),
    (
        "rows_10x80_disjoint",
        "Row",
        "{ Row { k: 16 * i, v: 0 } for i in 0..10 }",
        "{ Row { k: 2 * i + 1, v: j } for i in 0..80 }",
        "(self.a & b).is_empty()",
    ),
    (
        "rows_10x160_disjoint",
        "Row",
        "{ Row { k: 32 * i, v: 0 } for i in 0..10 }",
        "{ Row { k: 2 * i + 1, v: j } for i in 0..160 }",
        "(self.a & b).is_empty()",
    ),
    (
        "rows_2x400_disjoint",
        "Row",
        "{ Row { k: 400 * i, v: 0 } for i in 0..2 }",
        "{ Row { k: 2 * i + 1, v: j } for i in 0..400 }",
        "(self.a & b).is_empty()",
    ),
    (
        "rows_400x2_disjoint",
        "Row",
        "{ Row { k: 2 * i, v: 0 } for i in 0..400 }",
        "{ Row { k: 400 * i + 1, v: j } for i in 0..2 }",
        "(self.a & b).is_empty()",
    ),
    (
        "rows_1const_x40_disjoint",
        "Row",
        "{ Row { k: 2 * i, v: 0 } for i in 0..40 }",
        "{ Row { k: 2 * i + 1, v: j } for i in 0..40 }",
        "(b & { Row { k: 41, v: 99 } }).is_empty()",
    ),
    (
        "ints_40x40_disjoint",
        "Int",
        "{ 2 * i for i in 0..40 }",
        "{ 2 * i + 1 for i in j..j + 40 }",
        "(self.a & b).is_empty()",
    ),
    (
        "ints_8x8_small_disjoint",
        "Int",
        "{ 2 * i for i in 0..8 }",
        "{ 2 * i + 1 + 2 * j for i in 0..8 }",
        "(self.a & b).is_empty()",
    ),
    (
        "rows_lazy_filter_x40_disjoint",
        "Row",
        "{ Row { k: 2 * i, v: 0 } for i in 0..40 }",
        "{ Row { k: 2 * i + 1, v: j } for i in 0..40 }",
        "({ r for r in self.a if r.k >= 0 } & b).is_empty()",
    ),
];

fn source(elem: &str, a: &str, b: &str, holds: &str, states: u32) -> String {
    format!(
        "struct Row {{ k: Int, v: Int }}
        struct State {{ n: Int, a: Set<{elem}>, bs: Set<Set<{elem}>> }}
        impl State {{
            action init() -> State {{
                State {{ n: 0, a: {a}, bs: {{ {b} for j in 1..=50 }} }}
            }}
            action next(self) -> State {{ require self.n < {states}; Self {{ ..self, n: self.n + 1 }} }}
            fn holds(self) -> Bool {{ all b in self.bs {{ self.n >= 0 && {holds} }} }}
        }}
        model m {{ init = State::init; next = State::next; invariants = [State::holds]; deadlock = false; }}"
    )
}

fn main() {
    let states: u32 = std::env::args().nth(1).map_or(20_000, |n| n.parse().expect("STATES"));
    let runs: u32 = std::env::args().nth(2).map_or(5, |n| n.parse().expect("RUNS"));
    let only = std::env::args().nth(3).unwrap_or_default();
    for (name, elem, a, b, holds) in SCENARIOS.into_iter().filter(|s| s.0.contains(&only)) {
        let text = source(elem, a, b, holds, states);
        let program =
            spock_types::load("disjoint.spock", &text, Some("m")).expect("the spec loads");
        for backend in [Backend::MachineCode, Backend::Vm] {
            let options = Options { workers: 1, progress: false, ..Options::default() };
            let (mut best, mut best_cpu) = (f64::INFINITY, f64::INFINITY);
            for _ in 0..runs {
                let (started, cpu) = (Instant::now(), cpu_seconds());
                let report = check_on(&program, &options, backend);
                let seconds = started.elapsed().as_secs_f64();
                let cpu = cpu_seconds() - cpu;
                assert_eq!(report.outcome, Outcome::Ok, "{name} on {backend:?}");
                assert_eq!(report.distinct, u64::from(states) + 1, "{name} on {backend:?}");
                best = best.min(seconds);
                best_cpu = best_cpu.min(cpu);
            }
            let checks = f64::from(states + 1) * 50.0;
            println!(
                "{{\"scenario\":\"{name}\",\"backend\":\"{backend:?}\",\"states\":{},\"checks\":{checks},\"best_seconds\":{best:.6},\"best_cpu_seconds\":{best_cpu:.6},\"cpu_ns_per_check\":{:.1}}}",
                states + 1,
                best_cpu * 1e9 / checks,
            );
        }
    }
}
