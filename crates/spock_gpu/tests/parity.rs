//! 1:1 parity tests and benchmarks comparing Cranelift CPU (`spock_engine`),
//! bit-packed CPU (`spock_gpu::Backend::PackedCpu`), and native Apple Silicon Metal GPU
//! (`spock_gpu::Backend::Metal`).

use std::path::PathBuf;

use spock_engine::{Options, Outcome, Report, check as cpu_check};
use spock_gpu::{Backend, GpuCheckResult, GpuOptions, check as gpu_check, check_with_options};
use spock_ir::Program;

fn load_spec(rel: &str, model: Option<&str>) -> Program {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../specs").join(rel);
    let path_str = path.to_string_lossy().into_owned();
    let src = std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("read {path:?}: {e}"));
    spock_types::load(&path_str, &src, model)
        .unwrap_or_else(|d| panic!("{}", d.render(&path_str, &src)))
}

fn load_src(src: &str, model: &str) -> Program {
    spock_types::load("inline.spock", src, Some(model))
        .unwrap_or_else(|d| panic!("{}", d.render("inline.spock", src)))
}

fn outcome_tag(o: &Outcome) -> String {
    match o {
        Outcome::Ok => "Ok".to_owned(),
        Outcome::AssumptionViolated { name } => format!("Assumption({name})"),
        Outcome::ContractViolated { name, .. } => format!("Contract({name})"),
        Outcome::InvariantViolated { name, .. } => format!("Invariant({name})"),
        Outcome::PropertyViolated { name, .. } => format!("Property({name})"),
        Outcome::TemporalViolated { name, .. } => format!("Temporal({name})"),
        Outcome::Deadlock { .. } => "Deadlock".to_owned(),
        Outcome::Error { message, .. } => format!("Error({message})"),
    }
}

fn assert_parity(label: &str, prog: &Program) {
    let opts = Options::default();
    let cpu = cpu_check(prog, &opts);

    let packed = match gpu_check(prog, &opts, Backend::PackedCpu).expect("packed cpu") {
        GpuCheckResult::Checked { report, .. } => report,
        GpuCheckResult::Ineligible(e) => panic!("{label}: unexpectedly ineligible: {e}"),
    };
    assert_eq!(
        outcome_tag(&cpu.outcome),
        outcome_tag(&packed.outcome),
        "{label}: outcome mismatch (CPU vs PackedCpu)"
    );
    if matches!(cpu.outcome, Outcome::Ok) {
        assert_eq!(
            (cpu.distinct, cpu.generated, cpu.depth),
            (packed.distinct, packed.generated, packed.depth),
            "{label}: counts mismatch (CPU vs PackedCpu)"
        );
    }

    #[cfg(any(target_os = "macos", target_os = "linux"))]
    {
        let (metal, stats, int_bits) = match gpu_check(prog, &opts, Backend::Auto)
            .expect("native gpu")
        {
            GpuCheckResult::Checked { report, stats, int_bits, .. } => (report, stats, int_bits),
            GpuCheckResult::Ineligible(e) => panic!("{label}: ineligible on GPU: {e}"),
        };
        assert_eq!(
            outcome_tag(&cpu.outcome),
            outcome_tag(&metal.outcome),
            "{label}: outcome mismatch (CPU vs Metal)"
        );
        if matches!(cpu.outcome, Outcome::Ok) {
            assert_eq!(
                (cpu.distinct, cpu.generated, cpu.depth),
                (metal.distinct, metal.generated, metal.depth),
                "{label}: counts mismatch (CPU vs Metal)"
            );
        }
        eprintln!(
            "[PARITY OK] {label:<28} states={:<9} gen={:<10} depth={:<3} words={} acts={:<3} int={}b | cpu={:7.2}ms  gpu_jit={:5.1}ms  gpu_bfs={:7.2}ms",
            cpu.distinct,
            cpu.generated,
            cpu.depth,
            stats.state_words,
            stats.flat_actions,
            int_bits,
            cpu.elapsed.as_secs_f64() * 1000.0,
            stats.compile_ms,
            stats.bfs_ms,
        );
    }
}

#[test]
fn parity_real_specs() {
    // Check eligible real-world specs from specs/ against Cranelift CPU 1:1.
    let cases: &[(&str, Option<&str>)] = &[
        ("tcommit.spock", None),
        ("ewd998.spock", Some("small")),
        ("simple.spock", None),
        ("simple_regular.spock", None),
    ];
    for &(file, model) in cases {
        let prog = load_spec(file, model);
        assert_parity(file, &prog);
    }
}

#[test]
fn parity_inline_violations_and_features() {
    // 1. Invariant violation + replay trace parity (lost update).
    let lost_update = load_src(
        r#"
type Proc;
type Pc = | Read | Write | Done

struct State { x: Int, pc: Map<Proc, Pc>, reg: Map<Proc, Int> }

impl State {
    action init() -> State {
        State { x: 0, pc: { p -> Read for p: Proc }, reg: { p -> 0 for p: Proc } }
    }
    action read(self, p: Proc) -> State {
        require self.pc[p] == Read;
        Self { ..self, pc: self.pc.update(p, Write), reg: self.reg.update(p, self.x) }
    }
    action write(self, p: Proc) -> State {
        require self.pc[p] == Write;
        Self { ..self, x: self.reg[p] + 1, pc: self.pc.update(p, Done) }
    }
    action next(self) -> State {
        any p: Proc { any { self.read(p), self.write(p) } }
    }
    fn no_lost_update(self) -> Bool {
        all p: Proc { self.pc[p] == Done } ==> self.x == 2
    }
}

model m {
    type Proc = {a, b};
    init = State::init;
    next = State::next;
    invariants = [State::no_lost_update];
}
"#,
        "m",
    );
    assert_parity("inline/lost_update_viol", &lost_update);

    // 2. Auto-widening signed Int (> 127, triggers 8 -> 16 bit retry on GPU!).
    let widen = load_src(
        r#"
struct State { x: Int }
impl State {
    action init() -> State { State { x: 0 } }
    action next(self) -> State {
        if self.x < 300 {
            Self { x: self.x + 1 }
        } else {
            self
        }
    }
    fn bounded(self) -> Bool { self.x >= 0 && self.x <= 300 }
}
model m {
    init = State::init;
    next = State::next;
    invariants = [State::bounded];
}
"#,
        "m",
    );
    assert_parity("inline/int_auto_widen_300", &widen);

    // 3. Deadlock detection parity.
    let deadlock = load_src(
        r#"
struct State { x: 0..=3 }
impl State {
    action init() -> State { State { x: 0 } }
    action next(self) -> State {
        require self.x < 3;
        Self { x: self.x + 1 }
    }
}
model m {
    init = State::init;
    next = State::next;
}
"#,
        "m",
    );
    assert_parity("inline/deadlock", &deadlock);

    // 4. Step property violation + state constraints + BitSet64.
    let bitset_ok = load_src(
        r#"
type Node;
struct State { voted: Set<Node>, round: 0..=4 }
impl State {
    action init() -> State { State { voted: {}, round: 0 } }
    action vote(self, n: Node) -> State {
        require !(n in self.voted);
        Self { ..self, voted: self.voted | {n} }
    }
    action advance(self) -> State {
        require self.voted.len() >= 2 && self.round < 4;
        Self { voted: {}, round: self.round + 1 }
    }
    action next(self) -> State {
        any {
            any n: Node { self.vote(n) },
            self.advance(),
        }
    }
    fn monotonic_round(self, next: State) -> Bool {
        next.round >= self.round
    }
}
model m {
    type Node = {n1, n2, n3, n4};
    init = State::init;
    next = State::next;
    step_properties = [State::monotonic_round];
    deadlock = false;
}
"#,
        "m",
    );
    assert_parity("inline/bitset64_step_prop", &bitset_ok);

    // 5. SLAB tier (> 62 bits): verifies chunked h2-tagged uint2 seen_table + slab exact equality.
    let slab_84 = load_src(
        r#"
type Slot;
struct State {
    a: Map<Slot, 0..=15>,
    b: Map<Slot, 0..=15>,
    c: Map<Slot, 0..=15>,
}
impl State {
    action init() -> State {
        State {
            a: { s -> 0 for s: Slot },
            b: { s -> 0 for s: Slot },
            c: { s -> 0 for s: Slot },
        }
    }
    action next(self) -> State {
        any s: Slot {
            require self.a[s] < 1;
            Self {
                a: self.a.update(s, self.a[s] + 1),
                b: self.b.update(s, self.b[s] + 2),
                c: self.c.update(s, self.c[s] + 3),
            }
        }
    }
    fn inv(self) -> Bool {
        all s: Slot { self.c[s] == self.a[s] + self.b[s] }
    }
}
model m {
    type Slot = {s1, s2, s3, s4, s5, s6, s7};
    init = State::init;
    next = State::next;
    invariants = [State::inv];
    deadlock = false;
}
"#,
        "m",
    );
    assert_parity("inline/slab_84bit", &slab_84);
}

/// Raw-backend regression test for EVERY P0 & P2 found by red-team Audit R21:
/// checks RAW `run_packed_cpu` and RAW `run_metal` outcomes directly (NEVER masked by CPU replay!).
#[test]
fn parity_audit_r21_raw() {
    use spock_gpu::{
        eval::{PackedOutcome, run_packed_cpu},
        layout::PackError,
        lower::lower,
        run_native_gpu,
    };

    fn run_raw(src: &str, model: &str) -> (Outcome, PackedOutcome, PackedOutcome) {
        let prog = load_src(src, model);
        let opts = Options::default();
        let cpu = cpu_check(&prog, &opts);
        let seed = spock_engine::seed(&prog, &opts);
        let (consts, init_states, init_gen) = match seed {
            spock_engine::Seed::Ready { consts, init_states, init_generated } => {
                (consts, init_states, init_generated)
            }
            spock_engine::Seed::Done(_) => panic!("{model}: unexpected Seed::Done"),
        };
        let mut packed_out = PackedOutcome::IntOverflow;
        let mut metal_out = PackedOutcome::IntOverflow;
        for int_bits in [6u32, 8, 16, 32] {
            let p = lower(&prog, &consts, &init_states, int_bits, 3, false)
                .unwrap_or_else(|e| panic!("{model} unexpectedly ineligible: {e}"));
            let mut init_packed = Vec::new();
            let mut ovf = false;
            for s in &init_states {
                match p.layout.pack_state(s) {
                    Ok(w) => init_packed.push(w),
                    Err(PackError::IntOverflow { .. }) => {
                        ovf = true;
                        break;
                    }
                    Err(e) => panic!("{model}: pack err {e:?}"),
                }
            }
            if ovf {
                continue;
            }
            let po = run_packed_cpu(&p, &init_packed, init_gen, None);
            let (mo, _) = run_native_gpu(&p, &init_packed, init_gen, None)
                .unwrap_or_else(|e| panic!("{model}: gpu err: {e}"));
            if matches!(po, PackedOutcome::IntOverflow) || matches!(mo, PackedOutcome::IntOverflow)
            {
                continue;
            }
            packed_out = po;
            metal_out = mo;
            break;
        }
        (cpu.outcome, packed_out, metal_out)
    }

    // P0-P (literal + comprehension shrinking map): MUST violate invariant `full` on raw packed + metal!
    for (label, src, model) in [
        (
            "P0-P/a_totalmap",
            r#"
struct State { m: Map<0..=1, 0..=3>, done: Bool }
impl State {
    action init() -> State { State { m: {0 -> 0, 1 -> 0}, done: false } }
    action shrink(self) -> State {
        require !self.done;
        Self { ..self, m: {0 -> 1}, done: true }
    }
    action next(self) -> State { self.shrink() }
    fn full(self) -> Bool { self.m.len() == 2 }
}
model literal { init = State::init; next = State::next; invariants = [State::full]; deadlock = false; }
"#,
            "literal",
        ),
        (
            "P0-P/a2_totalmap",
            r#"
struct State { m: Map<0..=1, 0..=3>, done: Bool }
impl State {
    action init() -> State { State { m: { k -> 0 for k in 0..=1 }, done: false } }
    action shrink(self) -> State {
        require !self.done;
        Self { ..self, m: { k -> 1 for k in 0..1 }, done: true }
    }
    action next(self) -> State { self.shrink() }
    fn full(self) -> Bool { self.m.len() == 2 }
}
model comprehension { init = State::init; next = State::next; invariants = [State::full]; deadlock = false; }
"#,
            "comprehension",
        ),
        // P0-Q (runtime payload variant key/member): MUST violate invariant on raw packed + metal!
        (
            "P0-Q/b2_variant_key",
            r#"
type Opt = | No | Yes(0..=2)
struct State { s: Set<Opt>, x: Opt, done: Bool }
impl State {
    action init() -> State { State { s: {}, x: Yes(1), done: false } }
    action add(self) -> State {
        require !self.done;
        Self { ..self, s: self.s | {self.x}, done: true }
    }
    action next(self) -> State { self.add() }
    fn no_yes1(self) -> Bool { !(Yes(1) in self.s) }
}
model union { init = State::init; next = State::next; invariants = [State::no_yes1]; deadlock = false; }
"#,
            "union",
        ),
        (
            "P0-Q/b3_variant_member",
            r#"
type Opt = | No | Yes(0..=2)
struct State { s: Set<Opt>, x: Opt, done: Bool }
impl State {
    action init() -> State { State { s: {Yes(1)}, x: Yes(1), done: false } }
    action go(self) -> State { require !self.done; Self { ..self, done: true } }
    action next(self) -> State { self.go() }
    fn not_member(self) -> Bool { !self.done || !(self.x in self.s) }
}
model member { init = State::init; next = State::next; invariants = [State::not_member]; deadlock = false; }
"#,
            "member",
        ),
        // P0-R (i32 wrap + big range): MUST violate invariant on raw packed + metal!
        (
            "P0-R/c2_i32_wrap",
            r#"
struct State { x: 0..=1000000000, y: Int, bad: Bool }
impl State {
    action init() -> State { State { x: 1000000000, y: 0, bad: false } }
    action flag(self) -> State {
        require !self.bad && self.x + self.x + self.x > self.y;
        Self { ..self, bad: true }
    }
    action next(self) -> State { any { self.flag(), self } }
    fn not_bad(self) -> Bool { !self.bad }
}
model wrap { init = State::init; next = State::next; invariants = [State::not_bad]; deadlock = false; }
"#,
            "wrap",
        ),
        (
            "P0-R/d2_i32_bigrange",
            r#"
struct State { x: 3000000000..=3000000001, y: Int, flag: Bool }
impl State {
    action init() -> State { State { x: 3000000000, y: 0, flag: false } }
    action go(self) -> State { require !self.flag; Self { ..self, flag: true } }
    action next(self) -> State { any { self.go(), self } }
    fn inv(self) -> Bool { !self.flag || self.x < self.y }
}
model big { init = State::init; next = State::next; invariants = [State::inv]; deadlock = false; }
"#,
            "big",
        ),
        // P0-S (set literal out-of-type): MUST violate invariant on raw packed + metal!
        (
            "P0-S/h_set_out_of_type",
            r#"
struct State { s: Set<0..=3>, x: 0..=3 }
impl State {
    action init() -> State { State { s: {}, x: 3 } }
    action put(self) -> State {
        require self.s.len() == 0;
        Self { ..self, s: {self.x + 1} }
    }
    action next(self) -> State { self.put() }
    fn ok(self) -> Bool { true }
}
model oot { init = State::init; next = State::next; invariants = [State::ok]; deadlock = false; }
"#,
            "oot",
        ),
    ] {
        let (cpu, packed, metal) = run_raw(src, model);
        assert!(
            matches!(cpu, Outcome::InvariantViolated { .. }),
            "{label}: expected CPU InvariantViolated, got {cpu:?}"
        );
        if label.starts_with("P0-S/") {
            assert_eq!(packed, PackedOutcome::SetDomainExceeded, "{label}: RAW packed={packed:?}");
            assert_eq!(metal, PackedOutcome::SetDomainExceeded, "{label}: RAW metal={metal:?}");
        } else {
            assert!(
                matches!(packed, PackedOutcome::InvariantViolated { .. }),
                "{label}: expected RAW PackedCpu InvariantViolated, got {packed:?}"
            );
            assert!(
                matches!(metal, PackedOutcome::InvariantViolated { .. }),
                "{label}: expected RAW Metal InvariantViolated, got {metal:?}"
            );
        }
        eprintln!("[RAW R21 OK] {label:<26} packed={packed:?} metal={metal:?}");
    }

    // P2-AD (i64 overflow) & P2-AE (eager let): MUST report EvalError on raw packed + metal!
    for (label, src, model) in [
        (
            "P2-AD/e_i64_overflow",
            r#"
struct State { x: Int, flag: Bool }
impl State {
    action init() -> State { State { x: 3, flag: false } }
    action go(self) -> State { require !self.flag; Self { ..self, flag: true } }
    action next(self) -> State { any { self.go(), self } }
    fn inv(self) -> Bool { !self.flag || self.x * 3074457345618258603 != 5 }
}
model ovf { init = State::init; next = State::next; invariants = [State::inv]; deadlock = false; }
"#,
            "ovf",
        ),
        (
            "P2-AE/f_lazy_let",
            r#"
struct State { m: Map<0..=1, 0..=3>, flag: Bool, n: 0..=1 }
impl State {
    action init() -> State { State { m: {0 -> 0}, flag: false, n: 0 } }
    action a(self) -> State {
        let v = self.m[1];
        require self.flag;
        Self { ..self, m: self.m.update(0, v) }
    }
    action tick(self) -> State { require self.n == 0; Self { ..self, n: 1 } }
    action next(self) -> State { any { self.a(), self.tick() } }
    fn ok(self) -> Bool { true }
}
model lazy { init = State::init; next = State::next; invariants = [State::ok]; deadlock = false; }
"#,
            "lazy",
        ),
    ] {
        let (cpu, packed, metal) = run_raw(src, model);
        assert!(matches!(cpu, Outcome::Error { .. }), "{label}: CPU={cpu:?}");
        assert!(matches!(packed, PackedOutcome::EvalError), "{label}: RAW packed={packed:?}");
        assert!(matches!(metal, PackedOutcome::EvalError), "{label}: RAW metal={metal:?}");
        eprintln!("[RAW R21 OK] {label:<26} packed={packed:?} metal={metal:?}");
    }

    // P2-AF (PackBits in guard) & P2-AG (stuttering step prop): MUST return Ok on raw packed + metal!
    for (label, src, model, want_states) in [
        (
            "P2-AF/g_packbits_guard",
            r#"
struct State { o: Option<0..=2>, x: 0..=2 }
impl State {
    action init() -> State { State { o: Some(1), x: 0 } }
    action bump(self) -> State {
        require self.x < 2 && self.o != Some(self.x);
        Self { ..self, x: self.x + 1 }
    }
    action next(self) -> State { self.bump() }
    fn ok(self) -> Bool { self.x <= 2 }
}
model pb { init = State::init; next = State::next; invariants = [State::ok]; deadlock = false; }
"#,
            "pb",
            2u64,
        ),
        (
            "P2-AG/i_stutter_step_prop",
            r#"
struct State { x: 0..=3 }
impl State {
    action init() -> State { State { x: 0 } }
    action next(self) -> State {
        any { Self { x: (self.x + 1) % 4 }, self }
    }
    fn moves(self, next: State) -> Bool { next.x != self.x }
}
model stutter { init = State::init; next = State::next; step_properties = [State::moves]; deadlock = false; }
"#,
            "stutter",
            4u64,
        ),
    ] {
        let (cpu, packed, metal) = run_raw(src, model);
        assert!(matches!(cpu, Outcome::Ok), "{label}: CPU={cpu:?}");
        assert!(
            matches!(packed, PackedOutcome::Ok { distinct, .. } if distinct == want_states),
            "{label}: RAW packed={packed:?}"
        );
        assert!(
            matches!(metal, PackedOutcome::Ok { distinct, .. } if distinct == want_states),
            "{label}: RAW metal={metal:?}"
        );
        eprintln!("[RAW R21 OK] {label:<26} packed={packed:?} metal={metal:?}");
    }

    // Raw nested-struct Set<R> quantifier (dom.len() == 18 > 16): MUST return Ok(384) on raw packed + metal!
    {
        let src = r#"
struct P { a: 0..=2, b: Bool }
struct R { p: P, d: 0..=2 }
struct State { i: 0..=2, j: Bool, s: Set<R> }
impl State {
    action init() -> State { State { i: 0, j: false, s: {} } }
    action next(self) -> State {
        any {
            Self { ..self, i: (self.i + 1) % 3 },
            Self { ..self, j: !self.j },
            Self { ..self, s: self.s | {R { p: P { a: self.i, b: self.j }, d: self.i }} },
        }
    }
    fn one_found(self) -> Bool {
        (R { p: P { a: 1, b: false }, d: 1 } in self.s) == (exists x in self.s { x == R { p: P { a: 1, b: false }, d: 1 } })
    }
    fn runtime_member(self) -> Bool {
        !(R { p: P { a: self.i, b: self.j }, d: self.i } in self.s) || (exists x in self.s { x == R { p: P { a: self.i, b: self.j }, d: self.i } })
    }
}
model m { init = State::init; next = State::next; invariants = [State::one_found, State::runtime_member]; deadlock = false; }
"#;
        let (cpu, packed, metal) = run_raw(src, "m");
        assert!(matches!(cpu, Outcome::Ok), "set_nested: CPU={cpu:?}");
        assert!(
            matches!(packed, PackedOutcome::Ok { distinct: 384, .. }),
            "set_nested: RAW packed={packed:?}"
        );
        assert!(
            matches!(metal, PackedOutcome::Ok { distinct: 384, .. }),
            "set_nested: RAW metal={metal:?}"
        );
        eprintln!("[RAW R21 OK] rawkey/set_nested         packed={packed:?} metal={metal:?}");
    }

    // max_distinct enforcement on both PackedCpu and Metal.
    {
        let src = r#"
struct State { x: 0..=100 }
impl State {
    action init() -> State { State { x: 0 } }
    action next(self) -> State { require self.x < 100; Self { x: self.x + 1 } }
}
model m { init = State::init; next = State::next; deadlock = false; }
"#;
        let prog = load_src(src, "m");
        let opts = Options { max_distinct: Some(10), ..Options::default() };
        for backend in [Backend::PackedCpu, Backend::Auto] {
            match gpu_check(&prog, &opts, backend).unwrap() {
                GpuCheckResult::Checked { report, .. } => {
                    assert!(
                        matches!(report.outcome, Outcome::Error { ref message, .. } if message.contains("limit 10")),
                        "max_distinct ({backend:?}): got {:?}",
                        report.outcome
                    );
                }
                GpuCheckResult::Ineligible(e) => panic!("max_distinct ineligible: {e}"),
            }
        }
        eprintln!("[RAW R21 OK] options/max_distinct      enforced on PackedCpu + Metal");
    }

    // P0-S residual: constant out-of-domain set literal write -> InvViol, comparison -> Ok!
    {
        let src_viol = r#"
struct State { s: Set<0..=3>, done: Bool }
impl State {
    action init() -> State { State { s: {}, done: false } }
    action go(self) -> State { require !self.done; Self { s: self.s | {7}, done: true } }
    action next(self) -> State { self.go() }
}
model m { init = State::init; next = State::next; deadlock = false; }
"#;
        let (cpu, packed, metal) = run_raw(src_viol, "m");
        assert!(matches!(cpu, Outcome::InvariantViolated { .. }), "cs_union_lit CPU={cpu:?}");
        assert_eq!(packed, PackedOutcome::SetDomainExceeded, "cs_union_lit packed={packed:?}");
        assert_eq!(metal, PackedOutcome::SetDomainExceeded, "cs_union_lit metal={metal:?}");

        let src_cmp = r#"
struct State { s: Set<0..=3>, done: Bool }
impl State {
    action init() -> State { State { s: {1}, done: false } }
    action go(self) -> State { require !self.done && self.s != {7}; Self { ..self, done: true } }
    action next(self) -> State { self.go() }
    fn ok(self) -> Bool { self.s != {7} }
}
model m { init = State::init; next = State::next; invariants = [State::ok]; deadlock = false; }
"#;
        let (cpu2, packed2, metal2) = run_raw(src_cmp, "m");
        assert!(matches!(cpu2, Outcome::Ok), "cs_cmp CPU={cpu2:?}");
        assert!(
            matches!(packed2, PackedOutcome::Ok { distinct: 2, .. }),
            "cs_cmp packed={packed2:?}"
        );
        assert!(matches!(metal2, PackedOutcome::Ok { distinct: 2, .. }), "cs_cmp metal={metal2:?}");
        eprintln!("[RAW R21 OK] P0-S/constset_residual    write=InvViol cmp=Ok");
    }

    // Direct verification of red-team /tmp/spock-audit/r21/gpu/constset/* and seed_9088.spock if present.
    let mut extra_files: Vec<std::path::PathBuf> = Vec::new();
    let constset_dir = std::path::Path::new("/tmp/spock-audit/r21/gpu/constset");
    if constset_dir.is_dir() {
        for ent in std::fs::read_dir(constset_dir).unwrap() {
            let p = ent.unwrap().path();
            if p.extension().and_then(|s| s.to_str()) == Some("spock") {
                extra_files.push(p);
            }
        }
        extra_files.sort();
    }
    let seed_9088 = std::path::Path::new("/tmp/spock-audit/r21/gfz6/seed_9088.spock");
    if seed_9088.is_file() {
        extra_files.push(seed_9088.to_path_buf());
    }
    for path in extra_files {
        let src = std::fs::read_to_string(&path).unwrap();
        let name = path.file_name().unwrap().to_string_lossy().into_owned();
        let prog = load_src(&src, "m");
        let cpu = spock_engine::check(&prog, &spock_engine::Options::default());
        let seed = spock_engine::seed(&prog, &spock_engine::Options::default());
        let spock_engine::Seed::Ready { consts, init_states, init_generated } = seed else {
            eprintln!("[RAW R21 OK] {name:<26} Seed::Done (matches CPU)");
            continue;
        };
        let packed_res = lower(&prog, &consts, &init_states, 6, 3, false);
        let Ok(packed) = packed_res else {
            eprintln!("[RAW R21 OK] {name:<26} Ineligible ({})", packed_res.unwrap_err());
            continue;
        };
        let init_packed: Vec<Vec<u32>> =
            init_states.iter().map(|s| packed.layout.pack_state(s).unwrap()).collect();
        let cpu_ok = matches!(cpu.outcome, Outcome::Ok);
        let p_out = run_packed_cpu(&packed, &init_packed, init_generated, None);
        let (m_out, _) = run_native_gpu(&packed, &init_packed, init_generated, None).unwrap();
        let p_ok = matches!(p_out, PackedOutcome::Ok { .. });
        let m_ok = matches!(m_out, PackedOutcome::Ok { .. });
        assert_eq!(cpu_ok, p_ok, "{name}: CPU={:?} vs PackedCpu={p_out:?}", cpu.outcome);
        assert_eq!(cpu_ok, m_ok, "{name}: CPU={:?} vs Metal={m_out:?}", cpu.outcome);
        eprintln!("[RAW R21 OK] {name:<26} cpu_ok={cpu_ok} packed={p_out:?} metal={m_out:?}");
    }
}

#[test]
fn parity_bounded_seq() {
    // Auto-widening Seq (cap 3 -> 7) exercising push, head, tail, slice, concat, elements, index, update, eq.
    let seq_spec = r#"
struct State { q: Seq<0..=5>, seen: Set<0..=5>, sum: 0..=30 }
impl State {
    action init() -> State { State { q: [], seen: {}, sum: 0 } }
    action push_v(self) -> State {
        require self.q.len() < 5;
        let next_v = self.q.len();
        Self { q: self.q.push(next_v), seen: self.seen | {next_v}, sum: self.sum + next_v }
    }
    action pop_v(self) -> State {
        require !self.q.is_empty();
        let h = self.q.head();
        Self { q: self.q.tail(), seen: self.seen, sum: self.sum - h }
    }
    action drop_mid(self) -> State {
        any i in 0..self.q.len() {
            let v = self.q[i];
            let q2 = self.q.slice(0, i) ++ self.q.slice(i + 1, self.q.len());
            Self { q: q2, seen: self.seen, sum: self.sum - v }
        }
    }
    action next(self) -> State {
        any { self.push_v(), self.pop_v(), self.drop_mid() }
    }
    fn elems_subset(self) -> Bool { self.q.elements() <= self.seen }
}
model seq_test { init = State::init; next = State::next; invariants = [State::elems_subset]; deadlock = false; }
"#;
    assert_parity("inline/bounded_seq_widen", &load_src(seq_spec, "seq_test"));

    // Real spec: specs/lamport_mutex.spock::three_procs!
    assert_parity(
        "lamport_mutex::three_procs",
        &load_spec("lamport_mutex.spock", Some("three_procs")),
    );
}

#[test]
fn parity_wide_bitset() {
    // Real spec with > 64-bit Set<Struct> (Phase1b = 108 bits): specs/paxos_commit.spock::two_rms!
    assert_parity("paxos_commit::two_rms", &load_spec("paxos_commit.spock", Some("two_rms")));
}

/// Large-scale head-to-head benchmark: Cranelift 12-core CPU vs Apple M4 Pro Metal GPU.
/// Run with: `cargo gc test --release -p spock_gpu --test parity bench_gpu_vs_cpu -- --ignored --nocapture`
#[test]
#[ignore]
fn bench_gpu_vs_cpu() {
    let bench_cases: Vec<(&str, Program)> = vec![
        (
            "tcommit (RM=10)",
            load_src(
                r#"
type RM;
type RmState = | Working | Prepared | Committed | Aborted

struct State { rm_state: Map<RM, RmState> }

impl State {
    action init() -> State {
        State { rm_state: { r -> Working for r: RM } }
    }
    fn can_commit(self) -> Bool {
        all r: RM { self.rm_state[r] == Prepared || self.rm_state[r] == Committed }
    }
    fn not_committed(self) -> Bool {
        all r: RM { self.rm_state[r] != Committed }
    }
    action prepare(self, r: RM) -> State {
        require self.rm_state[r] == Working;
        Self { rm_state: self.rm_state.update(r, Prepared) }
    }
    action decide(self, r: RM) -> State {
        any {
            {
                require self.rm_state[r] == Prepared && self.can_commit();
                Self { rm_state: self.rm_state.update(r, Committed) }
            },
            {
                require (self.rm_state[r] == Working || self.rm_state[r] == Prepared)
                    && self.not_committed();
                Self { rm_state: self.rm_state.update(r, Aborted) }
            },
        }
    }
    action next(self) -> State {
        any r: RM { any { self.prepare(r), self.decide(r) } }
    }
    fn consistent(self) -> Bool {
        all r1: RM, r2: RM {
            !(self.rm_state[r1] == Aborted && self.rm_state[r2] == Committed)
        }
    }
}

model m {
    type RM = {r1, r2, r3, r4, r5, r6, r7, r8, r9, r10};
    init = State::init;
    next = State::next;
    invariants = [State::consistent];
    deadlock = false;
}
"#,
                "m",
            ),
        ),
        (
            "tcommit (RM=12)",
            load_src(
                r#"
type RM;
type RmState = | Working | Prepared | Committed | Aborted

struct State { rm_state: Map<RM, RmState> }

impl State {
    action init() -> State {
        State { rm_state: { r -> Working for r: RM } }
    }
    fn can_commit(self) -> Bool {
        all r: RM { self.rm_state[r] == Prepared || self.rm_state[r] == Committed }
    }
    fn not_committed(self) -> Bool {
        all r: RM { self.rm_state[r] != Committed }
    }
    action prepare(self, r: RM) -> State {
        require self.rm_state[r] == Working;
        Self { rm_state: self.rm_state.update(r, Prepared) }
    }
    action decide(self, r: RM) -> State {
        any {
            {
                require self.rm_state[r] == Prepared && self.can_commit();
                Self { rm_state: self.rm_state.update(r, Committed) }
            },
            {
                require (self.rm_state[r] == Working || self.rm_state[r] == Prepared)
                    && self.not_committed();
                Self { rm_state: self.rm_state.update(r, Aborted) }
            },
        }
    }
    action next(self) -> State {
        any r: RM { any { self.prepare(r), self.decide(r) } }
    }
    fn consistent(self) -> Bool {
        all r1: RM, r2: RM {
            !(self.rm_state[r1] == Aborted && self.rm_state[r2] == Committed)
        }
    }
}

model m {
    type RM = {r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12};
    init = State::init;
    next = State::next;
    invariants = [State::consistent];
    deadlock = false;
}
"#,
                "m",
            ),
        ),
        (
            "tcommit (RM=14)",
            load_src(
                r#"
type RM;
type RmState = | Working | Prepared | Committed | Aborted

struct State { rm_state: Map<RM, RmState> }

impl State {
    action init() -> State {
        State { rm_state: { r -> Working for r: RM } }
    }
    fn can_commit(self) -> Bool {
        all r: RM { self.rm_state[r] == Prepared || self.rm_state[r] == Committed }
    }
    fn not_committed(self) -> Bool {
        all r: RM { self.rm_state[r] != Committed }
    }
    action prepare(self, r: RM) -> State {
        require self.rm_state[r] == Working;
        Self { rm_state: self.rm_state.update(r, Prepared) }
    }
    action decide(self, r: RM) -> State {
        any {
            {
                require self.rm_state[r] == Prepared && self.can_commit();
                Self { rm_state: self.rm_state.update(r, Committed) }
            },
            {
                require (self.rm_state[r] == Working || self.rm_state[r] == Prepared)
                    && self.not_committed();
                Self { rm_state: self.rm_state.update(r, Aborted) }
            },
        }
    }
    action next(self) -> State {
        any r: RM { any { self.prepare(r), self.decide(r) } }
    }
    fn consistent(self) -> Bool {
        all r1: RM, r2: RM {
            !(self.rm_state[r1] == Aborted && self.rm_state[r2] == Committed)
        }
    }
}

model m {
    type RM = {r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14};
    init = State::init;
    next = State::next;
    invariants = [State::consistent];
    deadlock = false;
}
"#,
                "m",
            ),
        ),
    ];

    eprintln!("\n=== Apple M4 Pro: Cranelift 12-core CPU vs Metal 3.2 Exact-State GPU ===");
    for (label, prog) in &bench_cases {
        let opts = Options::default();
        let cpu: Report = cpu_check(prog, &opts);
        let (metal, stats) = match gpu_check(prog, &opts, Backend::Auto).expect("gpu") {
            GpuCheckResult::Checked { report, stats, .. } => (report, stats),
            GpuCheckResult::Ineligible(e) => panic!("{label}: {e}"),
        };
        assert_eq!(cpu.distinct, metal.distinct);
        assert_eq!(cpu.generated, metal.generated);
        assert_eq!(cpu.depth, metal.depth);

        let cpu_ms = cpu.elapsed.as_secs_f64() * 1000.0;
        let gpu_total_ms = metal.elapsed.as_secs_f64() * 1000.0;
        let gpu_bfs_ms = stats.bfs_ms;
        let cpu_rate = (cpu.distinct as f64) / cpu.elapsed.as_secs_f64() / 1e6;
        let gpu_bfs_rate = (metal.distinct as f64) / (gpu_bfs_ms / 1000.0) / 1e6;
        let speedup_total = cpu_ms / gpu_total_ms;
        let speedup_bfs = cpu_ms / gpu_bfs_ms;
        eprintln!(
            "{label:<18} | distinct={:<10} gen={:<11} | CPU {:8.1}ms ({:5.2}M/s) | GPU total {:7.1}ms (jit {:4.1}ms + bfs {:7.1}ms, {:6.2}M/s) | {:.2}x total / {:.2}x bfs | rehash={}",
            cpu.distinct,
            cpu.generated,
            cpu_ms,
            cpu_rate,
            gpu_total_ms,
            stats.compile_ms,
            gpu_bfs_ms,
            gpu_bfs_rate,
            speedup_total,
            speedup_bfs,
            stats.rehashes,
        );
    }
}

/// Runs `specs/ewd998.spock` model `four` (`N = 4`, 219M–248M exact states — the #1 warpspec
/// benchmark!) on Apple M4 Pro Metal GPU and prints detailed phase timings.
#[test]
#[ignore]
fn bench_ewd998_n4() {
    let mut prog = load_spec("ewd998.spock", Some("four"));
    // Match warpspec: safety invariants + state_constraint only (skip refinement/liveness).
    prog.model.properties.clear();
    prog.model.step_properties.clear();
    let opts = Options::default();
    let gpu_opts = GpuOptions { skip_liveness: true };
    let (report, stats, int_bits) =
        match check_with_options(&prog, &opts, gpu_opts, Backend::Auto).expect("gpu") {
            GpuCheckResult::Checked { report, stats, int_bits, .. } => (report, stats, int_bits),
            GpuCheckResult::Ineligible(e) => panic!("ewd998 N=4 ineligible: {e}"),
        };
    let bfs_s = stats.bfs_ms / 1000.0;
    let total_s = report.elapsed.as_secs_f64();
    eprintln!("\n=== EWD998 N=4 (EXACT STATES, Apple M4 Pro Metal GPU) ===");
    eprintln!(
        "outcome={:?} distinct={} generated={} depth={} words={} int_bits={}",
        report.outcome,
        report.distinct,
        report.generated,
        report.depth,
        stats.state_words,
        int_bits
    );
    eprintln!(
        "total={:.3}s | jit={:.1}ms | bfs={:.3}s ({:.2}M distinct/s, {:.2}M gen/s)",
        total_s,
        stats.compile_ms,
        bfs_s,
        (report.distinct as f64) / bfs_s / 1e6,
        (report.generated as f64) / bfs_s / 1e6,
    );
    eprintln!(
        "breakdown: expand={:.1}ms claim={:.1}ms commit={:.1}ms rehash={:.1}ms ({}x) grow={:.1}ms | levels={} table_cap={} slab_cap={} max_tg={} acts={}",
        stats.expand_ms,
        stats.claim_ms,
        stats.commit_ms,
        stats.rehash_ms,
        stats.rehashes,
        stats.grow_ms,
        stats.levels,
        stats.table_cap,
        stats.slab_cap,
        stats.max_tg_expand,
        stats.flat_actions,
    );
    assert_eq!(report.outcome, Outcome::Ok);
}

/// Scans EVERY `.spock` file in `specs/` to measure GPU eligibility, verify 1:1 parity against
/// Cranelift CPU on fast eligible models, and tally the top `Ineligible` reasons.
#[test]
#[ignore]
fn corpus_census() {
    use std::collections::BTreeMap;
    let specs_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../specs");
    let mut files: Vec<PathBuf> = std::fs::read_dir(&specs_dir)
        .unwrap()
        .filter_map(|e| e.ok().map(|e| e.path()))
        .filter(|p| p.extension().is_some_and(|e| e == "spock"))
        .collect();
    files.sort();

    let mut total_models = 0usize;
    let mut eligible = 0usize;
    let mut parity_checked = 0usize;
    let mut parity_failures = Vec::new();
    let mut reasons: BTreeMap<String, usize> = BTreeMap::new();
    let mut examples: BTreeMap<String, Vec<String>> = BTreeMap::new();

    for path in &files {
        let name = path.file_name().unwrap().to_string_lossy().into_owned();
        let src = std::fs::read_to_string(path).unwrap();
        // Discover model names by scanning `model <name> {` lines.
        let mut model_names: Vec<String> = Vec::new();
        for line in src.lines() {
            let t = line.trim();
            if let Some(rest) = t.strip_prefix("model ")
                && let Some(mn) = rest.split(|c: char| !c.is_alphanumeric() && c != '_').next()
                && !mn.is_empty()
            {
                model_names.push(mn.to_owned());
            }
        }
        if model_names.is_empty() {
            continue;
        }
        let path_str = path.to_string_lossy().into_owned();
        for mn in model_names {
            let Ok(prog) = spock_types::load(&path_str, &src, Some(&mn)) else {
                continue;
            };
            total_models += 1;
            let label = format!("{name}::{mn}");

            // Skip known multi-million-state models during fast census.
            if matches!(
                label.as_str(),
                "ewd998.spock::four"
                    | "ewd998_chan.spock::four"
                    | "ewd998_pcal.spock::four"
                    | "lamport_mutex.spock::four"
                    | "paxos_commit.spock::three"
                    | "flash_with_mutex.spock::small"
            ) {
                continue;
            }
            // Seed initial states only (fast!) and attempt lowering with skip_liveness=true
            // to test pure safety GPU eligibility.
            let opts = Options {
                workers: 4,
                progress: false,
                max_distinct: Some(50_000),
                ..Options::default()
            };
            let seed = spock_engine::seed(&prog, &opts);
            let (consts, init_states, _init_gen) = match seed {
                spock_engine::Seed::Done(_) => continue,
                spock_engine::Seed::Ready { consts, init_states, init_generated } => {
                    (consts, init_states, init_generated)
                }
            };
            match spock_gpu::lower::lower(&prog, &consts, &init_states, 8, 3, true) {
                Ok(packed) => {
                    eligible += 1;
                    // Run 1:1 parity on safety-only models with <= 50k states (and <= 200 actions).
                    if prog.model.properties.is_empty() && packed.actions.len() <= 200 {
                        let cpu = cpu_check(&prog, &opts);
                        if !matches!(cpu.outcome, Outcome::Error { .. }) && cpu.distinct <= 50_000 {
                            match gpu_check(&prog, &opts, Backend::Auto) {
                                Ok(GpuCheckResult::Checked { report: gpu, stats, .. }) => {
                                    parity_checked += 1;
                                    let ok = outcome_tag(&cpu.outcome) == outcome_tag(&gpu.outcome)
                                        && (!matches!(cpu.outcome, Outcome::Ok)
                                            || (cpu.distinct, cpu.generated, cpu.depth)
                                                == (gpu.distinct, gpu.generated, gpu.depth));
                                    if !ok {
                                        parity_failures.push(format!(
                                            "{label}: CPU=({},{},{},{}) GPU=({},{},{},{})",
                                            cpu.distinct,
                                            cpu.generated,
                                            cpu.depth,
                                            outcome_tag(&cpu.outcome),
                                            gpu.distinct,
                                            gpu.generated,
                                            gpu.depth,
                                            outcome_tag(&gpu.outcome),
                                        ));
                                    } else {
                                        eprintln!(
                                            "[OK] {label:<42} states={:<8} bits={:<3} acts={:<3} cpu={:6.1}ms gpu_bfs={:6.1}ms",
                                            cpu.distinct,
                                            packed.layout.total_bits,
                                            packed.actions.len(),
                                            cpu.elapsed.as_secs_f64() * 1000.0,
                                            stats.bfs_ms,
                                        );
                                    }
                                }
                                Ok(GpuCheckResult::Ineligible(e)) => {
                                    let key = normalize_reason(&e.reason);
                                    *reasons.entry(key.clone()).or_default() += 1;
                                    examples.entry(key).or_default().push(label);
                                }
                                Err(e) => {
                                    parity_failures.push(format!("{label}: Metal error: {e}"));
                                }
                            }
                        }
                    }
                }
                Err(e) => {
                    let key = normalize_reason(&e.reason);
                    *reasons.entry(key.clone()).or_default() += 1;
                    let ex = examples.entry(key).or_default();
                    if ex.len() < 4 {
                        ex.push(label);
                    }
                }
            }
        }
    }

    eprintln!("\n=== GPU CORPUS CENSUS ===");
    eprintln!(
        "total_models={total_models}  eligible={eligible} ({:.1}%)  parity_checked={parity_checked}  parity_failures={}",
        (eligible as f64) * 100.0 / (total_models.max(1) as f64),
        parity_failures.len()
    );
    let mut sorted: Vec<_> = reasons.into_iter().collect();
    sorted.sort_by_key(|a| std::cmp::Reverse(a.1));
    eprintln!("\nTop ineligibility reasons:");
    for (r, cnt) in sorted.iter().take(25) {
        let ex = examples.get(r).map(|v| v.join(", ")).unwrap_or_default();
        eprintln!("  {cnt:>3}x  {r:<62}  [{ex}]");
    }
    if !parity_failures.is_empty() {
        eprintln!("\nPARITY FAILURES:");
        for f in &parity_failures {
            eprintln!("  FAIL: {f}");
        }
        panic!("{} parity failures!", parity_failures.len());
    }
}

#[test]
#[ignore]
fn bench_key_value_store_small() {
    let prog = load_spec("key_value_store.spock", Some("small"));
    let opts = Options::default();
    let cpu = cpu_check(&prog, &opts);
    let gpu = match gpu_check(&prog, &opts, Backend::Auto).expect("gpu") {
        GpuCheckResult::Checked { report, stats, .. } => (report, stats),
        GpuCheckResult::Ineligible(e) => panic!("key_value_store::small ineligible: {e}"),
    };
    eprintln!(
        "key_value_store::small | CPU: distinct={} gen={} depth={} ({:.1} ms) | GPU: distinct={} gen={} depth={} ({:.1} ms total, bfs={:.1} ms, jit={:.1} ms, expand={:.1} ms, rehash={:.1} ms, max_tg={})",
        cpu.distinct,
        cpu.generated,
        cpu.depth,
        cpu.elapsed.as_secs_f64() * 1000.0,
        gpu.0.distinct,
        gpu.0.generated,
        gpu.0.depth,
        gpu.0.elapsed.as_secs_f64() * 1000.0,
        gpu.1.bfs_ms,
        gpu.1.compile_ms,
        gpu.1.expand_ms,
        gpu.1.rehash_ms,
        gpu.1.max_tg_expand,
    );
    assert_eq!(cpu.distinct, gpu.0.distinct);
    assert_eq!(cpu.generated, gpu.0.generated);
    assert_eq!(cpu.depth, gpu.0.depth);
}

#[test]
#[ignore]
fn bench_key_value_store_large() {
    // Custom no-symmetry k2v2t4 config (Key={k1,k2}, Val={v1,v2}, TxId={t1..t4} -> 343,576,953 exact distinct states, 40-bit QUOT32).
    let base = std::fs::read_to_string(
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../specs/key_value_store.spock"),
    )
    .unwrap();
    let src = format!(
        "{base}\nmodel large {{\n    type Key = {{k1, k2}};\n    type Val = {{v1, v2}};\n    type TxId = {{t1, t2, t3, t4}};\n    init = State::init;\n    next = State::next;\n    invariants = [State::tx_lifecycle];\n    deadlock = false;\n}}\n"
    );
    let prog = load_src(&src, "large");
    let opts = Options::default();
    let (gpu, stats) = match gpu_check(&prog, &opts, Backend::Auto).expect("gpu") {
        GpuCheckResult::Checked { report, stats, .. } => (report, stats),
        GpuCheckResult::Ineligible(e) => panic!("key_value_store::large ineligible: {e}"),
    };
    eprintln!(
        "key_value_store (k2v2t4): distinct={} gen={} depth={} outcome={:?} | total={:.3}s bfs={:.3}s jit={:.1}ms expand={:.1}ms claim={:.1}ms rehash={:.1}ms ({}x) grow={:.1}ms max_tg={} | {:.2}M distinct/s",
        gpu.distinct,
        gpu.generated,
        gpu.depth,
        gpu.outcome,
        gpu.elapsed.as_secs_f64(),
        stats.bfs_ms / 1000.0,
        stats.compile_ms,
        stats.expand_ms,
        stats.claim_ms,
        stats.rehash_ms,
        stats.rehashes,
        stats.grow_ms,
        stats.max_tg_expand,
        gpu.distinct as f64 / (stats.bfs_ms * 1000.0),
    );
    assert!(matches!(gpu.outcome, Outcome::Ok));
}

fn normalize_reason(r: &str) -> String {
    if r.starts_with("expression ") {
        let head = r.split('(').next().unwrap_or(r);
        let head = head.split('{').next().unwrap_or(head);
        return head.trim().to_owned();
    }
    if r.starts_with("builtin ") {
        return r.to_owned();
    }
    if r.starts_with("cannot write ") {
        return "cannot write complex expr into struct field".to_owned();
    }
    if r.starts_with("unsupported map write ") {
        return "unsupported map write (MapOf / Slice / non-update)".to_owned();
    }
    if r.starts_with("cannot convert ") {
        return "cannot convert composite Sym to scalar PExpr".to_owned();
    }
    if r.starts_with("non-scalar packed type ") {
        let head = r.split('{').next().unwrap_or(r);
        return head.trim().to_owned();
    }
    if r.starts_with("type ") && r.contains("finite GPU domain") {
        return "type without finite GPU domain".to_owned();
    }
    if r.starts_with("non-tail action bind") {
        return "non-tail action bind".to_owned();
    }
    if r.starts_with("recursive function ") {
        return "recursive function exceeded unroll depth".to_owned();
    }
    if r.starts_with("packed field type ") {
        let head = r.split('{').next().unwrap_or(r);
        return head.trim().to_owned();
    }
    if r.starts_with("unsupported index into ") {
        return "unsupported index into non-slice map".to_owned();
    }
    r.chars().take(60).collect()
}

/// Benchmarks `specs/lamport_mutex.spock` with `N = 4, MAX_CLOCK = 5` (561,679,480 exact states —
/// warpspec's #3 flagship benchmark: TLC 1,824s, CPU 16.55s, RTX 5090 0.473s).
#[test]
#[ignore]
fn bench_lamport_mutex_n4() {
    let base = std::fs::read_to_string(
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../specs/lamport_mutex.spock"),
    )
    .expect("read lamport_mutex.spock");
    let src = format!(
        "{base}\nmodel four_procs {{\n    const N = 4;\n    const MAX_CLOCK = 5;\n    init = State::init;\n    next = State::next;\n    assumptions = [n_type, max_clock_type];\n    invariants = [State::bounded_network, State::mutex];\n    constraints = [State::bounded_clocks];\n}}\n"
    );
    let prog = load_src(&src, "four_procs");
    let opts = Options::default();
    let res = gpu_check(&prog, &opts, Backend::Auto).expect("gpu lamport_mutex n4");
    let GpuCheckResult::Checked { report, stats, int_bits, replayed_on_cpu } = res else {
        panic!("lamport_mutex::four_procs unexpectedly ineligible");
    };
    let bfs_s = stats.bfs_ms / 1000.0;
    let m_dist_s = (report.distinct as f64) / (bfs_s * 1e6);
    let m_gen_s = (report.generated as f64) / (bfs_s * 1e6);
    eprintln!(
        "\n=== LamportMutex N=4, MAX_CLOCK=5 (EXACT STATES, Apple M4 Pro Metal GPU) ===\n\
         outcome={:?} distinct={} generated={} depth={} words={} int_bits={} replayed={}\n\
         total={:.3}s | jit={:.1}ms | bfs={:.3}s ({:.2}M distinct/s, {:.2}M gen/s)\n\
         breakdown: expand={:.1}ms claim={:.1}ms rehash={:.1}ms ({}x) grow={:.1}ms | levels={} table_cap={} slab_cap={} max_tg={} acts={}",
        report.outcome,
        report.distinct,
        report.generated,
        report.depth,
        stats.state_words,
        int_bits,
        replayed_on_cpu,
        report.elapsed.as_secs_f64(),
        stats.compile_ms,
        bfs_s,
        m_dist_s,
        m_gen_s,
        stats.expand_ms,
        stats.claim_ms,
        stats.rehash_ms,
        stats.rehashes,
        stats.grow_ms,
        stats.levels,
        stats.table_cap,
        stats.slab_cap,
        stats.max_tg_expand,
        stats.flat_actions,
    );
    assert!(matches!(report.outcome, Outcome::Ok));
    assert_eq!(report.distinct, 561_679_480);
}

#[test]
fn parity_p2ai_p2aj_and_paxos() {
    // 1. specs/paxos.spock::three_acceptors (safety-only; was 192 MB MSL OOM before WideSet/possible + PreStep CSE!)
    let mut paxos = load_spec("paxos.spock", Some("three_acceptors"));
    paxos.model.properties.clear();
    assert_parity("paxos::three_acceptors", &paxos);
    // 2. specs/tcp.spock::two_peers (P2-AJ: was >270s compile hang before per-action outlining!)
    let mut tcp = load_spec("tcp.spock", Some("two_peers"));
    tcp.model.properties.clear();
    assert_parity("tcp::two_peers", &tcp);
    // 3. P2-AI #1 repro (was Apple AGX DominatorTree SIGSEGV before noinline check_step_props!)
    let p2ai = PathBuf::from("/tmp/spock-audit/redteam/repros/gpu/p2ai_metal_compiler_crash.spock");
    if p2ai.exists() {
        let src = std::fs::read_to_string(&p2ai).expect("read p2ai repro");
        let prog = load_src(&src, "m");
        let opts = Options::default();
        let cpu = spock_engine::check(&prog, &opts);
        let gpu = gpu_check(&prog, &opts, Backend::Auto).expect("gpu p2ai");
        match gpu {
            GpuCheckResult::Checked { report, stats, .. } => {
                assert_eq!(
                    outcome_tag(&cpu.outcome),
                    outcome_tag(&report.outcome),
                    "p2ai outcome mismatch: cpu={:?} gpu={:?}",
                    cpu.outcome,
                    report.outcome
                );
                eprintln!(
                    "[PARITY OK] p2ai_metal_compiler_crash    outcome={:?} gpu_jit={:.1}ms gpu_bfs={:.2}ms",
                    report.outcome, stats.compile_ms, stats.bfs_ms
                );
            }
            GpuCheckResult::Ineligible(e) => {
                panic!("p2ai unexpectedly fell back to CPU: {e}");
            }
        }
    }
}

#[test]
fn parity_p2ah_p2ak_raw() {
    use spock_gpu::{
        eval::{PackedOutcome, run_packed_cpu},
        layout::PackError,
        lower::lower,
        run_native_gpu,
    };
    let tag_cpu = |o: &Outcome| -> &'static str {
        match o {
            Outcome::Ok => "ok",
            Outcome::ContractViolated { .. } => "contract",
            Outcome::InvariantViolated { .. } => "inv",
            Outcome::PropertyViolated { .. } => "prop",
            Outcome::Deadlock { .. } => "deadlock",
            Outcome::Error { .. } | Outcome::AssumptionViolated { .. } => "err",
            Outcome::TemporalViolated { .. } => "temp",
        }
    };
    let tag_packed = |o: &PackedOutcome| -> &'static str {
        match o {
            PackedOutcome::Ok { .. } => "ok",
            PackedOutcome::InvariantViolated { .. } => "inv",
            PackedOutcome::StepPropertyViolated { .. } => "prop",
            PackedOutcome::Deadlock { .. } => "deadlock",
            PackedOutcome::EvalError => "err",
            other => panic!("unexpected packed outcome: {other:?}"),
        }
    };
    let run_src_raw = |label: &str, src: &str| {
        let parsed = spock_syntax::parse(src).expect("parse repro");
        let models: Vec<String> = parsed
            .items
            .iter()
            .filter_map(|it| match it {
                spock_syntax::ast::Item::Model(m) => Some(m.name.text.clone()),
                _ => None,
            })
            .collect();
        for mname in models {
            let prog = load_src(src, &mname);
            let opts = Options::default();
            let cpu = spock_engine::check(&prog, &opts);
            let spock_engine::Seed::Ready { consts, init_states, init_generated } =
                spock_engine::seed(&prog, &opts)
            else {
                continue;
            };
            let mut packed_out = None;
            let mut metal_out = None;
            'widen: for seq_cap in [3u32, 7, 15] {
                for int_bits in [6u32, 8, 16, 32] {
                    let Ok(pp) = lower(&prog, &consts, &init_states, int_bits, seq_cap, false)
                    else {
                        break 'widen;
                    };
                    let mut init_packed = Vec::new();
                    let mut ovf = false;
                    for st in &init_states {
                        match pp.layout.pack_state(st) {
                            Ok(w) => init_packed.push(w),
                            Err(PackError::IntOverflow { .. } | PackError::SeqOverflow { .. }) => {
                                ovf = true;
                                break;
                            }
                            Err(e) => panic!("{label}::{mname} pack err {e:?}"),
                        }
                    }
                    if ovf {
                        continue;
                    }
                    let po = run_packed_cpu(&pp, &init_packed, init_generated, None);
                    let (mo, _) =
                        run_native_gpu(&pp, &init_packed, init_generated, None).expect("run gpu");
                    if matches!(po, PackedOutcome::IntOverflow | PackedOutcome::SeqOverflow)
                        || matches!(mo, PackedOutcome::IntOverflow | PackedOutcome::SeqOverflow)
                    {
                        continue;
                    }
                    packed_out = Some(po);
                    metal_out = Some(mo);
                    break 'widen;
                }
            }
            let (Some(packed), Some(metal)) = (packed_out, metal_out) else {
                eprintln!("[RAW AH/AK] {label}::{mname} -> Ineligible");
                continue;
            };
            assert_eq!(
                tag_cpu(&cpu.outcome),
                tag_packed(&packed),
                "{label}::{mname} cpu={:?} packed={packed:?}",
                cpu.outcome
            );
            assert_eq!(
                tag_packed(&packed),
                tag_packed(&metal),
                "{label}::{mname} packed={packed:?} metal={metal:?}",
            );
            eprintln!(
                "[RAW AH/AK OK] {label}::{mname:<14} cpu={} packed={} metal={}",
                tag_cpu(&cpu.outcome),
                tag_packed(&packed),
                tag_packed(&metal),
            );
        }
    };

    // Always-run inline P2-AH (runtime composite/variant compare) & P2-AK (statically false guard).
    run_src_raw(
        "inline_p2ah",
        r#"
struct Pair { a: 0..=2, b: 0..=2 }
type Val = Empty | One(0..=2);
struct State { x: 0..=2, p: Pair, v: Val }
impl State {
    action init() -> State { State { x: 0, p: Pair { a: 0, b: 0 }, v: One(0) } }
    action step(self) -> State {
        require (self.x + 1, self.x) != (self.x, self.x);
        require Pair { a: self.x + 1, b: 0 } != self.p;
        require One(self.x + 1) != self.v;
        if self.x < 2 { Self { x: self.x + 1, p: Pair { a: self.x + 1, b: 0 }, v: One(self.x + 1) } }
        else { self }
    }
    fn inv(self) -> Bool {
        (self.x + 1, 0) != (self.x, 0)
            && Pair { a: self.x + 1, b: 0 } != self.p
            && One(self.x + 1) != self.v
    }
}
model m { init = State::init; next = State::step; invariants = [State::inv]; }
"#,
    );
    run_src_raw(
        "inline_p2ak",
        r#"
struct State { s: Seq<0..=3>, n: 0..=3, z: 0..=0, m: Map<0..=2, 0..=3> }
impl State {
    action init() -> State { State { s: [], n: 0, z: 0, m: { 0 -> 1 } } }
    action tick(self) -> State { require self.n < 3; Self { ..self, n: self.n + 1 } }
    action bad_idx(self) -> State { require self.s[1] > 0; require self.n > 5; Self { ..self, n: 0 } }
    action bad_div(self) -> State { require 6 / self.z > 0; require self.n > 5; Self { ..self, n: 0 } }
    action bad_key(self) -> State { require self.m[2] > 0; require self.n > 5; Self { ..self, n: 0 } }
    action bad_and(self) -> State { require self.s[1] > 0 && self.n > 5; Self { ..self, n: 0 } }
    action n_idx(self) -> State { any { self.tick(), self.bad_idx() } }
    action n_div(self) -> State { any { self.tick(), self.bad_div() } }
    action n_key(self) -> State { any { self.tick(), self.bad_key() } }
    action n_and(self) -> State { any { self.tick(), self.bad_and() } }
}
model idx { init = State::init; next = State::n_idx; deadlock = false; }
model div { init = State::init; next = State::n_div; deadlock = false; }
model key { init = State::init; next = State::n_key; deadlock = false; }
model and { init = State::init; next = State::n_and; deadlock = false; }
"#,
    );

    let run_file_raw = |path: &std::path::Path| {
        let src = std::fs::read_to_string(path).expect("read repro");
        let label = path.file_name().unwrap().to_string_lossy().into_owned();
        run_src_raw(&label, &src);
    };

    let mut paths: Vec<PathBuf> = Vec::new();
    for single in [
        "/tmp/spock-audit/redteam/repros/gpu/p2ah_runtime_composite_compare.spock",
        "/tmp/spock-audit/redteam/repros/gpu/p2ak_static_false_guard_drops_error.spock",
        "/tmp/spock-audit/r21/gfz8s/seed_20025.spock",
        "/tmp/spock-audit/r21/gfz10/seed_22309.spock",
    ] {
        let p = PathBuf::from(single);
        if p.exists() {
            paths.push(p);
        }
    }
    for dir in ["/tmp/spock-audit/r21/gpu/cmp", "/tmp/spock-audit/r21/gpu/guardfold"] {
        let d = PathBuf::from(dir);
        if d.is_dir() {
            let mut entries: Vec<_> = std::fs::read_dir(d)
                .unwrap()
                .filter_map(|e| e.ok().map(|e| e.path()))
                .filter(|p| p.extension().is_some_and(|x| x == "spock"))
                .collect();
            entries.sort();
            paths.extend(entries);
        }
    }
    for p in paths {
        run_file_raw(&p);
    }
}

#[test]
fn parity_p0u_p2am_p2an_raw() {
    use spock_gpu::{
        eval::{PackedOutcome, run_packed_cpu},
        lower::lower,
        run_native_gpu,
    };
    let run_raw_one = |src: &str,
                       mname: &str|
     -> (Outcome, PackedOutcome, PackedOutcome, GpuCheckResult) {
        let prog = load_src(src, mname);
        let opts = Options::default();
        let cpu = spock_engine::check(&prog, &opts);
        let spock_engine::Seed::Ready { consts, init_states, init_generated } =
            spock_engine::seed(&prog, &opts)
        else {
            panic!("{mname}: unexpected Seed::Done");
        };
        let pp = lower(&prog, &consts, &init_states, 6, 3, false)
            .unwrap_or_else(|e| panic!("{mname}: unexpectedly ineligible: {e}"));
        let init_packed: Vec<Vec<u32>> =
            init_states.iter().map(|s| pp.layout.pack_state(s).unwrap()).collect();
        let packed = run_packed_cpu(&pp, &init_packed, init_generated, None);
        let (metal, _) = run_native_gpu(&pp, &init_packed, init_generated, None).expect("run gpu");
        let api = gpu_check(&prog, &opts, Backend::Auto).expect("gpu_check");
        (cpu.outcome, packed, metal, api)
    };

    // P0-U: WideSet temporary with out-of-domain element MUST bail out with SetDomainExceeded
    // (and `gpu_check` MUST return Ineligible for CPU fallback), NEVER silent Ok!
    let p0u_src = r#"
struct State { s: Set<0..=99>, k: 0..=1, r: 0..=9 }
impl State {
    action init() -> State { State { s: {0, 49, 96}, k: 0, r: 0 } }
    action runtime_elem(self) -> State {
        require self.k == 0;
        any x in self.s {
            require (x * 2) in (self.s | {x * 2});
            Self { ..self, k: 1, r: x % 10 }
        }
    }
    action const_elem(self) -> State {
        require self.k == 0;
        any x in self.s {
            require 150 in (self.s | {x + 54});
            Self { ..self, k: 1, r: x % 10 }
        }
    }
    fn r_not_6(self) -> Bool { self.r != 6 }
}
model runtime_elem { init = State::init; next = State::runtime_elem; invariants = [State::r_not_6]; deadlock = false; }
model const_elem { init = State::init; next = State::const_elem; invariants = [State::r_not_6]; deadlock = false; }
"#;
    for m in ["runtime_elem", "const_elem"] {
        let (cpu, packed, metal, api) = run_raw_one(p0u_src, m);
        assert!(matches!(cpu, Outcome::InvariantViolated { .. }), "P0-U {m}: cpu={cpu:?}");
        assert_eq!(packed, PackedOutcome::SetDomainExceeded, "P0-U {m}: packed={packed:?}");
        assert_eq!(metal, PackedOutcome::SetDomainExceeded, "P0-U {m}: metal={metal:?}");
        assert!(matches!(api, GpuCheckResult::Ineligible(_)), "P0-U {m}: api={api:?}");
        eprintln!(
            "[RAW P0-U OK] {m:<16} cpu=InvViol packed=SetDomainExceeded metal=SetDomainExceeded api=Ineligible"
        );
    }

    // P2-AN: Out-of-type elements in temporary sets MUST return SetDomainExceeded on BOTH raw
    // packed and metal (ZERO false violations, ZERO packed/metal mismatch, api=Ineligible)!
    let p2an_path = std::path::Path::new(
        "/tmp/spock-audit/redteam/repros/gpu/p2an_out_of_type_temp_set_flagged.spock",
    );
    let p2an_src = if p2an_path.is_file() {
        std::fs::read_to_string(p2an_path).unwrap()
    } else {
        r#"
struct State { s: Set<0..=20>, k: 0..=1, r: 0..=9 }
impl State {
    action init() -> State { State { s: {0, 7, 15}, k: 0, r: 0 } }
    action inter(self) -> State { require self.k == 0; any x in self.s { Self { ..self, s: {x} & (self.s | {x * 2}), k: 1 } } }
    action minus(self) -> State { require self.k == 0; any x in self.s { Self { ..self, s: (self.s | {x * 2}) - {x * 2}, k: 1 } } }
    action len_val(self) -> State { require self.k == 0; any x in self.s { Self { ..self, k: 1, r: (self.s | {x * 2}).len() } } }
    action len_guard(self) -> State { require self.k == 0; any x in self.s { require (self.s | {x * 2}).len() == 4; Self { ..self, k: 1, r: x % 10 } } }
    action member(self) -> State { require self.k == 0; any x in self.s { require (x * 2) in (self.s | {x * 2}); Self { ..self, k: 1, r: x % 10 } } }
    action all_tmp(self) -> State { require self.k == 0; any x in self.s { require all y in (self.s | {x * 2}) { y < 150 }; Self { ..self, k: 1, r: x % 10 } } }
    action eq_tmp(self) -> State { require self.k == 0; any x in self.s { require (self.s | {x * 2}) == (self.s | {x * 2}); Self { ..self, k: 1, r: x % 10 } } }
}
model inter { init = State::init; next = State::inter; deadlock = false; }
model minus { init = State::init; next = State::minus; deadlock = false; }
model len_val { init = State::init; next = State::len_val; deadlock = false; }
model len_guard { init = State::init; next = State::len_guard; deadlock = false; }
model member { init = State::init; next = State::member; deadlock = false; }
model all_tmp { init = State::init; next = State::all_tmp; deadlock = false; }
model eq_tmp { init = State::init; next = State::eq_tmp; deadlock = false; }
"#
        .to_owned()
    };
    for m in ["inter", "minus", "len_val", "len_guard", "member", "all_tmp", "eq_tmp"] {
        let (cpu, packed, metal, api) = run_raw_one(&p2an_src, m);
        assert!(matches!(cpu, Outcome::Ok), "P2-AN {m}: cpu={cpu:?}");
        assert_eq!(packed, PackedOutcome::SetDomainExceeded, "P2-AN {m}: packed={packed:?}");
        assert_eq!(metal, PackedOutcome::SetDomainExceeded, "P2-AN {m}: metal={metal:?}");
        assert!(matches!(api, GpuCheckResult::Ineligible(_)), "P2-AN {m}: api={api:?}");
        eprintln!(
            "[RAW P2-AN OK] {m:<15} cpu=Ok packed=SetDomainExceeded metal=SetDomainExceeded api=Ineligible"
        );
    }

    // P2-AM: lower_quant static-mask collapse MUST preserve ascending evaluation order so
    // division-by-zero at x = 5 wins over later statically false/true elements!
    let p2am_path = std::path::Path::new(
        "/tmp/spock-audit/redteam/repros/gpu/p2am_quant_static_mask_order.spock",
    );
    let p2am_src = if p2am_path.is_file() {
        std::fs::read_to_string(p2am_path).unwrap()
    } else {
        r#"
struct P { a: 0..=9, b: Bool }
struct State { w: Set<0..=99>, n: Set<0..=15>, p: Set<P>, k: 0..=1 }
impl State {
    action init() -> State {
        State { w: {5, 70}, n: {5, 13}, p: {P { a: 5, b: false }, P { a: 8, b: true }}, k: 0 }
    }
    action step(self) -> State { require self.k == 0; Self { ..self, k: 1 } }
    action guarded(self) -> State {
        require self.k == 1 && (all x in self.w { 10 / (x - 5) > 0 });
        Self { ..self }
    }
    action next_guard(self) -> State { any { self.step(), self.guarded() } }
    fn wide_all(self) -> Bool { self.k == 0 || (all x in self.w { 10 / (x - 5) > 0 }) }
    fn wide_any(self) -> Bool { self.k == 0 || (exists x in self.w { 10 / (x - 5) == 0 }) }
    fn small_all(self) -> Bool { self.k == 0 || (all x in self.n { 10 / (x - 5) > 3 }) }
    fn small_any(self) -> Bool { self.k == 0 || (exists x in self.n { 10 / (x - 5) == 1 }) }
    fn struct_all(self) -> Bool { self.k == 0 || (all x in self.p { 10 / (x.a - 5) > 3 }) }
    fn struct_any(self) -> Bool { self.k == 0 || (exists x in self.p { 10 / (x.a - 5) == 3 }) }
    fn const_chunk(self) -> Bool { self.k == 0 || (exists x in ({ y for y in self.w if y < 64 } | {70}) { 10 / (x - 5) == 0 }) }
}
model wide_all { init = State::init; next = State::step; invariants = [State::wide_all]; deadlock = false; }
model wide_any { init = State::init; next = State::step; invariants = [State::wide_any]; deadlock = false; }
model wide_guard { init = State::init; next = State::next_guard; deadlock = false; }
model small_all { init = State::init; next = State::step; invariants = [State::small_all]; deadlock = false; }
model small_any { init = State::init; next = State::step; invariants = [State::small_any]; deadlock = false; }
model struct_all { init = State::init; next = State::step; invariants = [State::struct_all]; deadlock = false; }
model struct_any { init = State::init; next = State::step; invariants = [State::struct_any]; deadlock = false; }
model const_chunk { init = State::init; next = State::step; invariants = [State::const_chunk]; deadlock = false; }
"#
        .to_owned()
    };
    for m in [
        "wide_all",
        "wide_any",
        "wide_guard",
        "small_all",
        "small_any",
        "struct_all",
        "struct_any",
        "const_chunk",
    ] {
        let (cpu, packed, metal, _api) = run_raw_one(&p2am_src, m);
        assert!(matches!(cpu, Outcome::Error { .. }), "P2-AM {m}: cpu={cpu:?}");
        assert_eq!(packed, PackedOutcome::EvalError, "P2-AM {m}: packed={packed:?}");
        assert_eq!(metal, PackedOutcome::EvalError, "P2-AM {m}: metal={metal:?}");
        eprintln!("[RAW P2-AM OK] {m:<15} cpu=Error packed=EvalError metal=EvalError");
    }

    // P1-AD: inlined into `run_actions`, Metal's compiler dropped the error flag `write` sets
    // when `self.me.len() % self.d()` divides by zero, so `m` came out ok on Metal. Every
    // action is outlined on Metal now; `c_const_else` was the control that always passed.
    let p1ad_src = r#"
struct Pt { x: -1..=1, y: 0..=1 }
struct State { a: -1..=2, me: Map<0..=1, Bool>, mp: Map<0..=1, Pt>, t: -3..=4 }
impl State {
    action init() -> State { State { a: 0, me: {}, mp: {}, t: 0 } }
    action set_a(self) -> State { let v = one_of(-1..=2); Self { ..self, a: v } }
    action put_me(self) -> State { let key = one_of(0..=1); let v = one_of({false, true}); Self { ..self, me: self.me.update(key, v) } }
    action rm_me(self) -> State { let key = one_of(0..=1); Self { ..self, me: self.me.remove(key) } }
    action put_mp(self) -> State { let key = one_of(0..=1); let x = one_of(-1..=1); let y = one_of(0..=1); Self { ..self, mp: self.mp.update(key, Pt { x: x, y: y }) } }
    action rm_mp(self) -> State { let key = one_of(0..=1); Self { ..self, mp: self.mp.remove(key) } }
    fn d(self) -> Int { if self.mp.contains_key(0) { self.mp[0].x } else { 3 } }
    fn val(self) -> Int { self.a / (if (self.me.len() % self.d()) == 0 { 1 } else { (self.me.len() % self.d()) }) }
    fn val_c(self) -> Int { self.a / (if (self.me.len() % self.d()) == 0 { 1 } else { 2 }) }
    action write(self) -> State { Self { ..self, t: self.val() } }
    action write_c(self) -> State { Self { ..self, t: self.val_c() } }
    action next(self) -> State { any { self.set_a(), self.put_me(), self.rm_me(), self.put_mp(), self.rm_mp(), self.write() } }
    action next_c(self) -> State { any { self.set_a(), self.put_me(), self.rm_me(), self.put_mp(), self.rm_mp(), self.write_c() } }
    fn inv(self) -> Bool { true }
}
model m { init = State::init; next = State::next; invariants = [State::inv]; deadlock = false; }
model c_const_else { init = State::init; next = State::next_c; invariants = [State::inv]; deadlock = false; }
"#;
    for m in ["m", "c_const_else"] {
        let (cpu, packed, metal, _api) = run_raw_one(p1ad_src, m);
        assert!(matches!(cpu, Outcome::Error { .. }), "P1-AD {m}: cpu={cpu:?}");
        assert_eq!(packed, PackedOutcome::EvalError, "P1-AD {m}: packed={packed:?}");
        assert_eq!(metal, PackedOutcome::EvalError, "P1-AD {m}: metal={metal:?}");
    }
}

#[test]
fn parity_coverage_set_elems_and_dyn_nested_map() {
    // 1. Constant Set<Int> literal `{0}`, runtime diff `(0..4) - {self.i}`, and `{self.a, self.b}.flatten()`.
    let set_elems_spec = r#"
struct State { i: 0..=3, a: Set<0..=3>, b: Set<0..=3>, merged: Set<0..=3> }
impl State {
    action init() -> State { State { i: 0, a: {0}, b: {1}, merged: {} } }
    action pick_other(self) -> State {
        any j in (0..4) - {self.i} {
            Self {
                i: j,
                a: {j},
                b: self.b,
                merged: {self.a, self.b}.flatten(),
            }
        }
    }
    action pick_nonzero(self) -> State {
        any j in (0..4) - {0} {
            Self { ..self, b: {j}, merged: {self.a, self.b}.flatten() }
        }
    }
    action next(self) -> State { any { self.pick_other(), self.pick_nonzero() } }
}
model m { init = State::init; next = State::next; deadlock = false; }
"#;
    assert_parity("inline/set_elems_diff_flatten", &load_src(set_elems_spec, "m"));

    // 2. Dynamic-key chained nested map update (`[m with [k].a = ..., [k].b = ...]`) + real `elevator::safety_small`.
    let dyn_nested_spec = r#"
struct Entry { a: 0..=3, b: Bool }
struct State { idx: 0..=2, m: Map<0..=2, Entry> }
impl State {
    action init() -> State {
        State { idx: 0, m: { k -> Entry { a: 0, b: false } for k in 0..=2 } }
    }
    action step(self) -> State {
        let k = self.idx;
        let cur = self.m[k];
        let m1 = self.m.update(k, Entry { ..cur, a: (cur.a + 1) % 4 });
        let m2 = m1.update(k, Entry { ..m1[k], b: !cur.b });
        Self { idx: (k + 1) % 3, m: m2 }
    }
}
model m { init = State::init; next = State::step; deadlock = false; }
"#;
    assert_parity("inline/dyn_nested_map", &load_src(dyn_nested_spec, "m"));
    assert_parity("elevator::safety_small", &load_spec("elevator.spock", Some("safety_small")));

    // 3. Deep narrow chains exercising QUOT32 indirect multi-level batching (both ok & mid-batch violation depth!).
    let deep_spec = r#"
struct State { x: 0..=400, flag: Bool }
impl State {
    action init() -> State { State { x: 0, flag: false } }
    action next(self) -> State {
        if self.x < 400 { Self { x: self.x + 1, flag: !self.flag } } else { self }
    }
    fn inv_ok(self) -> Bool { self.x <= 400 }
    fn inv_fail(self) -> Bool { self.x < 173 }
}
model ok_m { init = State::init; next = State::next; invariants = [State::inv_ok]; deadlock = false; }
model fail_m { init = State::init; next = State::next; invariants = [State::inv_fail]; deadlock = false; }
"#;
    assert_parity("inline/deep_batch_ok", &load_src(deep_spec, "ok_m"));
    assert_parity("inline/deep_batch_mid_viol", &load_src(deep_spec, "fail_m"));
}

#[test]
fn parity_p1s_large_constant_ranges() {
    let src = r#"
struct State { x: 0..=3 }
impl State {
    action init() -> State { State { x: 0 } }
    action step(self) -> State { require self.x < 2; Self { x: self.x + 1 } }
    action len_big(self) -> State { require self.x == 3; Self { x: (0..2147483647).len() % 4 } }
    action choose_big(self) -> State { require self.x == 3; Self { x: choose i in 0..2147483647 { i == 1 } } }
    action bind_big(self) -> State { require self.x == 3; any i in 0..2147483647 { Self { x: 0 } } }
    action n_len(self) -> State { any { self.step(), self.len_big() } }
    action n_choose(self) -> State { any { self.step(), self.choose_big() } }
    action n_bind(self) -> State { any { self.step(), self.bind_big() } }
    fn all_1e6(self) -> Bool { all i in 0..=1000000 { i >= 0 } }
    fn any_30k(self) -> Bool { exists i in 0..=30000 { i == self.x + 30000 } }
}
model all_1e6 { init = State::init; next = State::step; invariants = [State::all_1e6]; deadlock = false; }
model any_30k { init = State::init; next = State::step; invariants = [State::any_30k]; deadlock = false; }
model len_2e31 { init = State::init; next = State::n_len; deadlock = false; }
model choose_2e31 { init = State::init; next = State::n_choose; deadlock = false; }
model bind_2e31 { init = State::init; next = State::n_bind; deadlock = false; }
"#;
    // any_30k (QuantRange loop) and len_2e31 (folded range .len()) run directly on Metal GPU!
    assert_parity("p1s/any_30k", &load_src(src, "any_30k"));
    assert_parity("p1s/len_2e31", &load_src(src, "len_2e31"));

    // all_1e6, choose_2e31, bind_2e31 must cleanly return Ineligible without OOM or stack overflow!
    for m in ["all_1e6", "choose_2e31", "bind_2e31"] {
        let prog = load_src(src, m);
        let opts = Options::default();
        let res = gpu_check(&prog, &opts, Backend::PackedCpu).expect("check must not error");
        assert!(
            matches!(res, GpuCheckResult::Ineligible(_)),
            "expected clean Ineligible CPU fallback for {m}, got {res:?}"
        );
    }
}

#[test]
fn parity_p0v_canonical_constant_sets() {
    use spock_gpu::eval::{PackedOutcome, run_packed_cpu};
    use spock_gpu::lower::lower;
    use spock_gpu::run_native_gpu;

    let src = r#"
type Phase = | A | B | C
struct State { a: 0..=7, k: 0..=1 }
impl State {
    action init() -> State { State { a: 0, k: 0 } }
    action step(self) -> State { require self.k == 0; Self { ..self, k: 1 } }
    action step_choose(self) -> State { require self.k == 0; Self { ..self, k: 1, a: choose q in {3, 1, 2} { true } } }
    fn enum_lit(self) -> Bool { self.k == 0 || (choose q in {C, A, B} { true }) != A }
    fn int_lit(self) -> Bool { self.k == 0 || (choose q in {4, 1, 0} { true }) != 0 }
    fn pred(self) -> Bool { self.k == 0 || (choose q in {6, 2, 5, 3} { q > 2 }) != 3 }
    fn union(self) -> Bool { self.k == 0 || (choose q in ({3} | {1}) { true }) != 1 }
    fn diff(self) -> Bool { self.k == 0 || (choose q in ({3, 2, 1} - {2}) { true }) != 1 }
    fn not_one(self) -> Bool { self.a != 1 }
    fn any_err(self) -> Bool { self.k == 0 || (exists q in {4, 1, -1} { 10 / (q + 1) >= 0 }) }
    fn subset_order(self) -> Bool {
        self.k == 0 || (choose s: Set<0..=3> { s.len() == 2 && s != {0, 1} && s != {0, 2} }) == {0, 3}
    }
    fn struct_set_eq(self) -> Bool {
        self.k == 0 || ({3, 1}, 0) == ({1, 3}, 0)
    }
}
model enum_lit { init = State::init; next = State::step; invariants = [State::enum_lit]; deadlock = false; }
model int_lit { init = State::init; next = State::step; invariants = [State::int_lit]; deadlock = false; }
model pred { init = State::init; next = State::step; invariants = [State::pred]; deadlock = false; }
model union { init = State::init; next = State::step; invariants = [State::union]; deadlock = false; }
model diff { init = State::init; next = State::step; invariants = [State::diff]; deadlock = false; }
model succ { init = State::init; next = State::step_choose; invariants = [State::not_one]; deadlock = false; }
model any_err { init = State::init; next = State::step; invariants = [State::any_err]; deadlock = false; }
model subset_order { init = State::init; next = State::step; invariants = [State::subset_order]; deadlock = false; }
model struct_set_eq { init = State::init; next = State::step; invariants = [State::struct_set_eq]; deadlock = false; }
"#;
    let run_raw = |mname: &str| -> (Outcome, PackedOutcome, PackedOutcome) {
        let prog = load_src(src, mname);
        let opts = Options::default();
        let cpu = spock_engine::check(&prog, &opts);
        let spock_engine::Seed::Ready { consts, init_states, init_generated } =
            spock_engine::seed(&prog, &opts)
        else {
            panic!("{mname}: unexpected Seed::Done");
        };
        let pp = lower(&prog, &consts, &init_states, 6, 3, false)
            .unwrap_or_else(|e| panic!("{mname}: unexpectedly ineligible: {e}"));
        let init_packed: Vec<Vec<u32>> =
            init_states.iter().map(|s| pp.layout.pack_state(s).unwrap()).collect();
        let packed = run_packed_cpu(&pp, &init_packed, init_generated, None);
        let metal = run_native_gpu(&pp, &init_packed, init_generated, None).expect("run gpu").0;
        (cpu.outcome, packed, metal)
    };

    for m in ["enum_lit", "int_lit", "pred", "union", "diff", "succ"] {
        let (cpu, packed, metal) = run_raw(m);
        assert!(matches!(cpu, Outcome::InvariantViolated { .. }), "P0-V {m}: cpu={cpu:?}");
        assert!(
            matches!(packed, PackedOutcome::InvariantViolated { .. }),
            "P0-V {m}: packed={packed:?}"
        );
        assert!(
            matches!(metal, PackedOutcome::InvariantViolated { .. }),
            "P0-V {m}: metal={metal:?}"
        );
    }
    {
        let (cpu, packed, metal) = run_raw("any_err");
        assert!(matches!(cpu, Outcome::Error { .. }), "P0-V any_err: cpu={cpu:?}");
        assert_eq!(packed, PackedOutcome::EvalError, "P0-V any_err: packed={packed:?}");
        assert_eq!(metal, PackedOutcome::EvalError, "P0-V any_err: metal={metal:?}");
    }
    for m in ["subset_order", "struct_set_eq"] {
        assert_parity(&format!("p0v/{m}"), &load_src(src, m));
    }
}

/// Regression test for P2-AP: when `spock_engine::seed` decides a check at the initial states
/// (invariant violation, eval error, or `--max-distinct`), `Seed::Done` must preserve
/// `report.unchecked` AND `spock_gpu::check` must return `Ineligible` so the CLI falls back
/// to the CPU path cleanly instead of dropping `unchecked` or printing "checked on Metal GPU".
#[test]
fn parity_p2ap_seed_done_unchecked() {
    let src = r#"
struct State { x: 0..=3 }
impl State {
    action init() -> State { any v in 0..=2 { State { x: v } } }
    action step(self) -> State { require self.x < 3; Self { x: self.x + 1 } }
    fn inv(self) -> Bool { self.x != 2 }
    fn inv_err(self) -> Bool { 10 / (self.x - 1) >= 0 }
    fn ok_inv(self) -> Bool { self.x <= 3 }
    fn reach3() -> Temporal { eventually(fn(s: State) { s.x == 3 }) }
}
model viol { init = State::init; next = State::step; invariants = [State::inv]; properties = [State::reach3]; fairness = [weakly_fair(State::step)]; deadlock = false; }
model err { init = State::init; next = State::step; invariants = [State::inv_err]; properties = [State::reach3]; fairness = [weakly_fair(State::step)]; deadlock = false; }
model limit { init = State::init; next = State::step; invariants = [State::ok_inv]; properties = [State::reach3]; fairness = [weakly_fair(State::step)]; deadlock = false; }
"#;
    for (mname, max_d) in [("viol", None), ("err", None), ("limit", Some(2))] {
        let prog = load_src(src, mname);
        let opts = Options { max_distinct: max_d, ..Options::default() };
        let cpu = cpu_check(&prog, &opts);
        assert_eq!(cpu.unchecked, vec!["State::reach3".to_owned()], "P2-AP cpu {mname}");
        let spock_engine::Seed::Done(seed_rep) = spock_engine::seed(&prog, &opts) else {
            panic!("P2-AP {mname}: expected Seed::Done");
        };
        assert_eq!(seed_rep.unchecked, cpu.unchecked, "P2-AP seed {mname}");
        let gpu = gpu_check(&prog, &opts, Backend::Auto).expect("gpu_check");
        assert!(
            matches!(gpu, GpuCheckResult::Ineligible(_)),
            "P2-AP {mname}: expected Ineligible so CLI does not print checked on GPU, got {gpu:?}"
        );
    }
}

/// Regression test for P0-W (CUDA INLINE63/QUOT32/SLAB burst table overflow), nested QuantRange
/// trip-count product budgeting, and out-of-domain map update key TypeOK reporting (d_oob_key).
#[test]
fn parity_p0w_burst_and_p3_fixes() {
    use spock_gpu::{eval::PackedOutcome, lower::lower, run_native_gpu};

    // 1. P0-W: 55-bit (INLINE63/INLINE62), 23-bit (QUOT32), and 71-bit (SLAB) fanout burst models.
    //    Sudden 128x burst at depth 13 produces 528,459 distinct states; must NEVER drop states or
    //    miss violations on either Metal or CUDA!
    let mk_burst = |pad_fields: &str, pad_init: &str| {
        format!(
            r#"
struct State {{ phase: 0..=15, a: 0..=63, b: 0..=63, c: 0..=63, g: 0..=1{pad_fields} }}
impl State {{
    action init() -> State {{ State {{ phase: 0, a: 0, b: 0, c: 0, g: 0{pad_init} }} }}
    action walk(self) -> State {{ require self.phase < 10; Self {{ ..self, phase: self.phase + 1 }} }}
    action fan_a(self) -> State {{ require self.phase == 10; any a in 0..=63 {{ Self {{ ..self, phase: 11, a }} }} }}
    action fan_b(self) -> State {{ require self.phase == 11; any b in 0..=63 {{ Self {{ ..self, phase: 12, b }} }} }}
    action fan_c(self) -> State {{ require self.phase == 12; any c in 0..=63, g in 0..=1 {{ Self {{ ..self, phase: 13, c, g }} }} }}
    action next(self) -> State {{ any {{ self.walk(), self.fan_a(), self.fan_b(), self.fan_c() }} }}
    fn inv(self) -> Bool {{ true }}
    fn one(self) -> Bool {{ !(self.phase == 13 && self.a == 41 && self.b == 23 && self.c == 57 && self.g == 1) }}
    fn many(self) -> Bool {{ !(self.phase == 13 && self.c == 57 && self.g == 1) }}
}}
model m {{ init = State::init; next = State::next; invariants = [State::inv]; deadlock = false; }}
model one_viol {{ init = State::init; next = State::next; invariants = [State::one]; deadlock = false; }}
model many_viol {{ init = State::init; next = State::next; invariants = [State::many]; deadlock = false; }}
"#
        )
    };
    let variants = [
        ("q32_23b", mk_burst("", "")),
        (
            "i63_55b",
            mk_burst(
                ", p1: 0..=255, p2: 0..=255, p3: 0..=255, p4: 0..=255",
                ", p1: 0, p2: 0, p3: 0, p4: 0",
            ),
        ),
        (
            "slab_71b",
            mk_burst(
                ", p1: 0..=255, p2: 0..=255, p3: 0..=255, p4: 0..=255, p5: 0..=255, p6: 0..=255",
                ", p1: 0, p2: 0, p3: 0, p4: 0, p5: 0, p6: 0",
            ),
        ),
    ];
    for (tag, src) in &variants {
        let opts = Options::default();
        // Raw native GPU check on m, one_viol, many_viol
        for (mname, expect_ok) in [("m", true), ("one_viol", false), ("many_viol", false)] {
            let prog = load_src(src, mname);
            let spock_engine::Seed::Ready { consts, init_states, init_generated } =
                spock_engine::seed(&prog, &opts)
            else {
                panic!("P0-W {tag}/{mname}: unexpected Seed::Done");
            };
            let pp = lower(&prog, &consts, &init_states, 6, 3, false)
                .unwrap_or_else(|e| panic!("P0-W {tag}/{mname}: ineligible: {e}"));
            let init_packed: Vec<Vec<u32>> =
                init_states.iter().map(|s| pp.layout.pack_state(s).unwrap()).collect();
            let (raw_out, _) = run_native_gpu(&pp, &init_packed, init_generated, None)
                .unwrap_or_else(|e| panic!("P0-W {tag}/{mname}: gpu err: {e}"));
            if expect_ok {
                assert_eq!(
                    raw_out,
                    PackedOutcome::Ok { distinct: 528_459, generated: 528_459, depth: 14 },
                    "P0-W {tag}/{mname} raw GPU dropped states!"
                );
            } else {
                assert!(
                    matches!(raw_out, PackedOutcome::InvariantViolated { depth: 14, .. }),
                    "P0-W {tag}/{mname} raw GPU missed violation: {raw_out:?}"
                );
            }
        }
        // High-level API check on one_viol
        let prog = load_src(src, "one_viol");
        match gpu_check(&prog, &opts, Backend::Auto).expect("gpu_check") {
            GpuCheckResult::Checked { report, replayed_on_cpu, .. } => {
                assert!(
                    matches!(report.outcome, Outcome::InvariantViolated { .. }),
                    "P0-W {tag}/one_viol api missed violation: {:?}",
                    report.outcome
                );
                assert!(replayed_on_cpu, "P0-W {tag}/one_viol expected cpu replay");
            }
            GpuCheckResult::Ineligible(e) => panic!("P0-W {tag}/one_viol ineligible: {e}"),
        }
    }

    // 2. P3 nested QuantRange trip-count budget: 1000 x 1000 = 1,000,000 > 65,536 -> Ineligible.
    let nested_src = r#"
struct State { x: 0..=1 }
impl State {
    action init() -> State { State { x: 0 } }
    action step(self) -> State { Self { x: 1 - self.x } }
    fn inv(self) -> Bool {
        all i in 1..=1000 { all j in 1..=1000 { i + j >= self.x } }
    }
}
model m { init = State::init; next = State::step; invariants = [State::inv]; deadlock = false; }
"#;
    let prog = load_src(nested_src, "m");
    let res = gpu_check(&prog, &Options::default(), Backend::Auto).expect("nested quant");
    assert!(
        matches!(res, GpuCheckResult::Ineligible(_)),
        "nested 1000x1000 QuantRange must be Ineligible, got {res:?}"
    );

    // 3. P3 d_oob_key: out-of-domain map update key must report InvariantViolated (TypeOK), not EvalError.
    let oob_src = r#"
struct State { i: 0..=2, j: 0..=2, m: Map<0..=2, 0..=3>, k: 0..=1 }
impl State {
    action init() -> State {
        any i in 0..=2 { any j in 0..=2 {
            State { i, j, k: 0, m: { q -> q for q in 0..=2 } }
        } }
    }
    action step(self) -> State {
        require self.k == 0;
        Self { ..self, k: 1, m: self.m.update(self.i + self.j, 1) }
    }
    fn inv(self) -> Bool { true }
}
model m { init = State::init; next = State::step; invariants = [State::inv]; deadlock = false; }
"#;
    let prog = load_src(oob_src, "m");
    let opts = Options::default();
    let spock_engine::Seed::Ready { consts, init_states, init_generated } =
        spock_engine::seed(&prog, &opts)
    else {
        panic!("d_oob_key: unexpected Seed::Done");
    };
    let pp = lower(&prog, &consts, &init_states, 6, 3, false).expect("d_oob_key lower");
    let init_packed: Vec<Vec<u32>> =
        init_states.iter().map(|s| pp.layout.pack_state(s).unwrap()).collect();
    let packed = spock_gpu::eval::run_packed_cpu(&pp, &init_packed, init_generated, None);
    let (gpu, _) = run_native_gpu(&pp, &init_packed, init_generated, None).expect("d_oob_key gpu");
    assert!(
        matches!(packed, PackedOutcome::InvariantViolated { .. }),
        "d_oob_key PackedCpu expected InvariantViolated, got {packed:?}"
    );
    assert!(
        matches!(gpu, PackedOutcome::InvariantViolated { .. }),
        "d_oob_key GPU expected InvariantViolated, got {gpu:?}"
    );
}

#[test]
fn parity_big2_partitioned_burst() {
    use spock_gpu::{eval::PackedOutcome, lower::lower, run_native_gpu};
    // Regression test for the Metal GPU watchdog hang on massive 64x fanout bursts:
    // 19 doubling levels -> 2^19 frontier -> 64x burst = 33.55M new states (34,603,007 total)
    // overflows QUOT32 into INLINE62 partitioned mode where table_cap=4M << 34.6M.
    let src = r#"
struct State { lvl: 0..=20, path: 0..=524287, d: 0..=63 }
impl State {
    action init() -> State { State { lvl: 0, path: 0, d: 0 } }
    action grow(self) -> State {
        require self.lvl < 19;
        any v in 0..=1 { Self { ..self, lvl: self.lvl + 1, path: self.path * 2 + v } }
    }
    action burst(self) -> State {
        require self.lvl == 19;
        any d in 0..=63 { Self { ..self, lvl: 20, d } }
    }
    action next(self) -> State { any { self.grow(), self.burst() } }
    fn inv(self) -> Bool { true }
    fn one_bad(self) -> Bool { !(self.lvl == 20 && self.path == 524287 && self.d == 63) }
}
model m { init = State::init; next = State::next; invariants = [State::inv]; deadlock = false; }
model one_viol { init = State::init; next = State::next; invariants = [State::one_bad]; deadlock = false; }
"#;
    let opts = Options::default();
    let prog = load_src(src, "m");
    let spock_engine::Seed::Ready { consts, init_states, init_generated } =
        spock_engine::seed(&prog, &opts)
    else {
        panic!("big2: unexpected Seed::Done");
    };
    let pp = lower(&prog, &consts, &init_states, 6, 3, false).expect("big2 lower");
    let init_packed: Vec<Vec<u32>> =
        init_states.iter().map(|s| pp.layout.pack_state(s).unwrap()).collect();
    let (raw_out, _) = run_native_gpu(&pp, &init_packed, init_generated, None).expect("big2 gpu");
    assert_eq!(
        raw_out,
        PackedOutcome::Ok { distinct: 34_603_007, generated: 34_603_007, depth: 21 },
        "big2 burst must produce exact 34,603,007 states"
    );

    let prog_v = load_src(src, "one_viol");
    match gpu_check(&prog_v, &opts, Backend::Auto).expect("big2 one_viol") {
        GpuCheckResult::Checked { report, replayed_on_cpu, .. } => {
            assert!(
                matches!(report.outcome, Outcome::InvariantViolated { .. }),
                "big2 one_viol missed violation: {:?}",
                report.outcome
            );
            assert!(replayed_on_cpu);
        }
        GpuCheckResult::Ineligible(e) => panic!("big2 one_viol ineligible: {e}"),
    }
}

#[test]
fn parity_p1u_slab_frontier_growth() {
    use spock_gpu::{eval::PackedOutcome, lower::lower, run_native_gpu};
    // Regression test for P1-U: CUDA SLAB kept a single `front_cap` across frontier_a/frontier_b,
    // writing 3.2 MB past the smaller buffer after a level grew frontier_b and swapped buffers.
    let src = r#"
struct State { lvl: 0..=4, a: 0..=63, b: 0..=63, c: 0..=146, e: 0..=1, p1: 0..=255, p2: 0..=255, p3: 0..=255, p4: 0..=255, p5: 0..=255, p6: 0..=255 }
impl State {
    action init() -> State { State { lvl: 0, a: 0, b: 0, c: 0, e: 0, p1: 0, p2: 0, p3: 0, p4: 0, p5: 0, p6: 0 } }
    action fan_a(self) -> State { require self.lvl == 0; any a in 0..=63 { Self { ..self, lvl: 1, a } } }
    action fan_b(self) -> State { require self.lvl == 1; any b in 0..=63 { Self { ..self, lvl: 2, b } } }
    action fan_c1(self) -> State { require self.lvl == 2; any c in 0..=63 { Self { ..self, lvl: 3, c } } }
    action fan_c2(self) -> State { require self.lvl == 2; any c in 64..=127 { Self { ..self, lvl: 3, c } } }
    action fan_c3(self) -> State { require self.lvl == 2; any c in 128..=146 { Self { ..self, lvl: 3, c } } }
    action step_d(self) -> State { require self.lvl == 3; Self { ..self, lvl: 4 } }
    action step_e(self) -> State { require self.lvl == 3 && self.c < 64; Self { ..self, lvl: 4, e: 1 } }
    action next(self) -> State { any { self.fan_a(), self.fan_b(), self.fan_c1(), self.fan_c2(), self.fan_c3(), self.step_d(), self.step_e() } }
    fn inv(self) -> Bool { true }
    fn many(self) -> Bool { !(self.lvl == 4 && self.e == 1) }
}
model m { init = State::init; next = State::next; invariants = [State::inv]; deadlock = false; }
model many_viol { init = State::init; next = State::next; invariants = [State::many]; deadlock = false; }
"#;
    let opts = Options::default();
    let prog = load_src(src, "m");
    let spock_engine::Seed::Ready { consts, init_states, init_generated } =
        spock_engine::seed(&prog, &opts)
    else {
        panic!("P1-U: unexpected Seed::Done");
    };
    let pp = lower(&prog, &consts, &init_states, 6, 3, false).expect("P1-U lower");
    assert!(pp.layout.total_bits > 63, "P1-U test must exercise SLAB tier");
    let init_packed: Vec<Vec<u32>> =
        init_states.iter().map(|s| pp.layout.pack_state(s).unwrap()).collect();
    let (raw_out, _) = run_native_gpu(&pp, &init_packed, init_generated, None).expect("P1-U gpu");
    assert_eq!(
        raw_out,
        PackedOutcome::Ok { distinct: 1_470_529, generated: 1_470_529, depth: 5 },
        "P1-U SLAB frontier growth mismatch"
    );

    let prog_v = load_src(src, "many_viol");
    match gpu_check(&prog_v, &opts, Backend::Auto).expect("P1-U many_viol") {
        GpuCheckResult::Checked { report, replayed_on_cpu, .. } => {
            assert!(
                matches!(report.outcome, Outcome::InvariantViolated { .. }),
                "P1-U many_viol missed violation: {:?}",
                report.outcome
            );
            assert!(replayed_on_cpu);
        }
        GpuCheckResult::Ineligible(e) => panic!("P1-U many_viol ineligible: {e}"),
    }
}

/// P1-V: quantifiers over multi-word sets (65 to 512 elements) lower to one runtime loop over
/// the words instead of one body per element, keep the CPU's ascending order across words
/// (so a lower element's error still beats a later `false`, and vice versa), and nested or
/// binder-free bodies stay small. Each model must match the CPU engine exactly.
#[test]
fn parity_p1v_wide_quantifiers() {
    let src = r#"
struct State { f: Set<0..=99>, k: 0..=4 }
impl State {
    action init() -> State { State { f: {5, 64}, k: 0 } }
    action init1() -> State { State { f: {1}, k: 0 } }
    action grow(self) -> State {
        require self.k < 4;
        Self { f: self.f | {(self.k * 31 + 7) % 100}, k: self.k + 1 }
    }
    action shrink(self) -> State {
        require self.k < 4;
        if self.k == 3 { Self { f: {}, k: 4 } } else { Self { f: self.f | {(self.k * 31 + 7) % 100}, k: self.k + 1 } }
    }
    action go(self) -> State { require self.k == 0; Self { f: {5, 64, 70}, k: 1 } }
    fn below_69(self) -> Bool { all x in self.f { x != 69 } }
    fn has_high(self) -> Bool { exists x in self.f { x >= 64 } }
    fn has_max(self) -> Bool { all x in self.f { exists y in self.f { y >= x } } }
    fn sums(self) -> Bool { all x in self.f { all y in self.f { x + y <= 198 } } }
    fn unused_all(self) -> Bool { all x in self.f { self.k < 4 } }
    fn unused_any(self) -> Bool { !(exists x in self.f { self.k == 4 }) }
    fn nested_unused(self) -> Bool { exists x in self.f { all y in self.f { self.k <= 4 } } || self.f.is_empty() }
    fn error_first(self) -> Bool { all x in self.f { x != 64 && 100 / (x - 5) > -1000 } }
    fn false_first(self) -> Bool { all x in self.f { x != 5 && 100 / (x - 64) > -1000 } }
}
model viol { init = State::init; next = State::grow; invariants = [State::below_69]; deadlock = false; }
model holds { init = State::init; next = State::grow; invariants = [State::has_high, State::has_max, State::sums, State::nested_unused]; deadlock = false; }
model unused_viol { init = State::init; next = State::grow; invariants = [State::unused_all]; deadlock = false; }
model unused_empty { init = State::init; next = State::shrink; invariants = [State::unused_all, State::unused_any, State::nested_unused]; deadlock = false; }
model error_first { init = State::init1; next = State::go; invariants = [State::error_first]; deadlock = false; }
model false_first { init = State::init1; next = State::go; invariants = [State::false_first]; deadlock = false; }
"#;
    for m in ["viol", "holds", "unused_viol", "unused_empty", "error_first", "false_first"] {
        assert_parity(&format!("p1v::{m}"), &load_src(src, m));
    }

    // The bound-binder models must really take the multi-word loop, not an unrolled tree.
    let opts = Options::default();
    for m in ["viol", "holds", "error_first"] {
        let prog = load_src(src, m);
        let spock_engine::Seed::Ready { consts, init_states, .. } =
            spock_engine::seed(&prog, &opts)
        else {
            panic!("p1v::{m}: unexpected Seed::Done");
        };
        let pp = spock_gpu::lower::lower(&prog, &consts, &init_states, 6, 3, false)
            .unwrap_or_else(|e| panic!("p1v::{m}: ineligible: {e}"));
        let msl = spock_gpu::msl::emit_msl(&pp).expect("p1v msl");
        assert!(msl.contains("_w[2] = {"), "p1v::{m}: no multi-word quantifier loop");
    }
}

/// P1-V: lowering is bounded. Nested quantifiers that would unroll into millions of bodies, or
/// a program past the source cap, are rejected for the CPU in about a second instead of
/// growing until memory runs out, and the CPU answer is unchanged.
#[test]
fn p1v_unbounded_unroll_is_ineligible() {
    let src = r#"
type R = 0..=63;
struct State { f: Set<0..=99>, k: 0..=3 }
impl State {
    action init() -> State { State { f: {0, 49, 63, 95}, k: 0 } }
    action b(self) -> State { require self.k < 3; Self { k: self.k + 1, f: (self.f - {49}) | {self.k + 10} } }
    fn wide4(self) -> Bool { all a in self.f { all b in self.f { all c in self.f { all d in self.f { a + b + c + d >= 0 } } } } }
    fn type4(self) -> Bool { all a: R { all b: R { all c: R { all d: R { a + b + c + d + self.k >= 0 } } } } }
    fn type3(self) -> Bool { all a: R { all b: R { all c: R { a + b + c + self.k >= 0 } } } }
}
model wide4 { init = State::init; next = State::b; invariants = [State::wide4]; deadlock = false; }
model type4 { init = State::init; next = State::b; invariants = [State::type4]; deadlock = false; }
model type3 { init = State::init; next = State::b; invariants = [State::type3]; deadlock = false; }
"#;
    let opts = Options::default();
    for (m, why) in
        [("wide4", "trip product"), ("type4", "quantifier unrolling"), ("type3", "compile cap")]
    {
        let prog = load_src(src, m);
        let t = std::time::Instant::now();
        let res = gpu_check(&prog, &opts, Backend::Auto).expect("p1v gpu_check");
        let elapsed = t.elapsed();
        match res {
            // The visit budget may stop a nested unroll before the node budget does.
            GpuCheckResult::Ineligible(e) => assert!(
                e.reason.contains(why) || e.reason.contains("expression visits"),
                "p1v::{m}: wrong reason: {e}"
            ),
            GpuCheckResult::Checked { .. } => panic!("p1v::{m}: unexpectedly ran on the GPU"),
        }
        assert_gave_up_within(&format!("p1v::{m}"), elapsed, 30.0);
        let cpu = cpu_check(&prog, &opts);
        assert!(matches!(cpu.outcome, Outcome::Ok), "p1v::{m}: cpu {:?}", cpu.outcome);
    }
}

/// Lowers `model` for the GPU without running it, returning how long that took and the reason
/// it is ineligible, if it is. Used for specs that must never reach a GPU dispatch. Lowering
/// runs on a 256 MiB thread, as `spock_gpu::check` runs it: a test thread's 2 MiB stack
/// overflows on these specs in a debug build.
fn lower_only(src: &str, model: &str) -> (std::time::Duration, Option<String>) {
    let prog = load_src(src, model);
    let opts = Options::default();
    let (consts, init_states) = match spock_engine::seed(&prog, &opts) {
        spock_engine::Seed::Ready { consts, init_states, .. } => (consts, init_states),
        spock_engine::Seed::Done(_) => panic!("{model}: unexpected Seed::Done"),
    };
    std::thread::scope(|s| {
        std::thread::Builder::new()
            .stack_size(256 << 20)
            .spawn_scoped(s, || {
                let t = std::time::Instant::now();
                let res = spock_gpu::lower::lower(&prog, &consts, &init_states, 8, 3, true);
                (t.elapsed(), res.err().map(|e| e.reason))
            })
            .expect("spawn lowering thread")
            .join()
            .expect("lowering thread")
    })
}

/// Fails if giving up on the GPU took more than `secs`. Release builds only: a debug build
/// lowers several times slower, and these bounds catch unbounded lowering, not a slow machine.
fn assert_gave_up_within(label: &str, elapsed: std::time::Duration, secs: f64) {
    if !cfg!(debug_assertions) {
        assert!(elapsed.as_secs_f64() < secs, "{label}: took {elapsed:?} to give up");
    }
}

/// P2-AX: the engine builds a range to count it, and refuses one of more elements than it
/// builds (2^24). The lowering folds `(lo..=hi).len()` to `hi - lo + 1` without building
/// anything, and said ok where the engine reports the error: an invariant that counts such a
/// range only after the initial states was enough. A range of 2^24 elements is counted, and
/// membership builds nothing on either.
#[test]
fn p2ax_counting_a_range_too_big_to_build_is_an_error() {
    let src = r#"
struct State { x: 0..=3, big: 0..=1073741823 }
impl State {
    action init() -> State { State { x: 0, big: 20000000 } }
    action step(self) -> State { require self.x < 3; Self { ..self, x: self.x + 1 } }
    fn rt_len(self) -> Bool { self.x < 2 || (self.x..=self.big).len() > 0 }
    fn rt_len_excl(self) -> Bool { self.x < 2 || (self.x..self.big).len() > 0 }
    fn const_len_late(self) -> Bool { self.x < 2 || (0..=20000000).len() > 0 }
    fn at_limit(self) -> Bool { self.x < 2 || (0..=16777215).len() > 0 }
    fn rt_at_limit(self) -> Bool { self.x < 2 || (self.x..=self.big - 3222783).len() > 0 }
    fn member(self) -> Bool { self.x < 2 || self.x in 0..=self.big }
}
model rt_len { init = State::init; next = State::step; invariants = [State::rt_len]; deadlock = false; }
model rt_len_excl { init = State::init; next = State::step; invariants = [State::rt_len_excl]; deadlock = false; }
model const_len_late { init = State::init; next = State::step; invariants = [State::const_len_late]; deadlock = false; }
model at_limit { init = State::init; next = State::step; invariants = [State::at_limit]; deadlock = false; }
model rt_at_limit { init = State::init; next = State::step; invariants = [State::rt_at_limit]; deadlock = false; }
model member { init = State::init; next = State::step; invariants = [State::member]; deadlock = false; }
"#;
    for model in ["rt_len", "rt_len_excl", "const_len_late"] {
        let prog = load_src(src, model);
        let cpu = cpu_check(&prog, &Options::default());
        assert!(
            matches!(cpu.outcome, Outcome::Error { .. }),
            "P2-AX {model}: cpu={:?}",
            cpu.outcome
        );
        assert_parity(&format!("P2-AX {model}"), &prog);
    }
    for model in ["at_limit", "rt_at_limit", "member"] {
        let prog = load_src(src, model);
        let cpu = cpu_check(&prog, &Options::default());
        assert_eq!(cpu.outcome, Outcome::Ok, "P2-AX {model}");
        assert_parity(&format!("P2-AX {model}"), &prog);
    }
}

/// P1-W: per-state work is bounded whatever the loop shape: one-word set loops share the trip
/// budget, unrolled bodies inside a loop count once per trip, and loops in sequence add up.
/// Lowered only: on Metal, heavy2 alone would hold one dispatch for about 17 s.
#[test]
fn p1w_per_thread_work_is_bounded() {
    let src = r#"
type R64 = 0..=63;
struct State { k: 0..=1, s: Set<0..=63>, z: 0..=20000 }
impl State {
    action init() -> State { State { k: 0, s: {}, z: 15000 } }
    action fill(self) -> State { require self.k == 0; Self { ..self, k: 1, s: {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63} } }
    fn heavy1(self) -> Bool { all i in 0..=65535 { all a in self.s { a + i >= 0 } } }
    fn heavy2(self) -> Bool { all i in 0..=65535 { all a in self.s { all b in self.s { a + b + i >= 0 } } } }
    fn ta2(self) -> Bool { all i in 0..=65535 { all a: R64 { all b: R64 { (a * 31 + b * 17 + i) % 9973 != self.z } } } }
    fn seq5(self) -> Bool { (all i in 0..=60000 { (i * 3 + self.z) % 7 != 100 && (i * 5 - self.z) % 11 != 100 }) && (all i in 0..=60000 { (i * 3 + self.z) % 7 != 100 && (i * 5 - self.z) % 11 != 100 }) && (all i in 0..=60000 { (i * 3 + self.z) % 7 != 100 && (i * 5 - self.z) % 11 != 100 }) && (all i in 0..=60000 { (i * 3 + self.z) % 7 != 100 && (i * 5 - self.z) % 11 != 100 }) && (all i in 0..=60000 { (i * 3 + self.z) % 7 != 100 && (i * 5 - self.z) % 11 != 100 }) }
}
model heavy1 { init = State::init; next = State::fill; invariants = [State::heavy1]; deadlock = false; }
model heavy2 { init = State::init; next = State::fill; invariants = [State::heavy2]; deadlock = false; }
model ta2 { init = State::init; next = State::fill; invariants = [State::ta2]; deadlock = false; }
model seq5 { init = State::init; next = State::fill; invariants = [State::seq5]; deadlock = false; }
"#;
    for (m, why) in [
        ("heavy1", "trip product"),
        ("heavy2", "trip product"),
        ("ta2", "per-thread limit"),
        ("seq5", "per-thread limit"),
    ] {
        let (elapsed, reason) = lower_only(src, m);
        let reason = reason.unwrap_or_else(|| panic!("p1w::{m}: lowered for the GPU"));
        assert!(reason.contains(why), "p1w::{m}: wrong reason: {reason}");
        assert_gave_up_within(&format!("p1w::{m}"), elapsed, 30.0);
    }
}

/// P1-W: a loop whose bounds are only known at runtime faults to the CPU when its span is over
/// the per-thread budget, on the packed CPU and on the GPU alike, and runs when it is not.
#[test]
fn p1w_runtime_loop_span_falls_back_to_cpu() {
    use spock_gpu::{
        eval::{PackedOutcome, run_packed_cpu},
        lower::lower,
        run_native_gpu,
    };
    let src = r#"
struct State { k: 0..=1, z: 0..=100000 }
impl State {
    action init() -> State { State { k: 0, z: 1000 } }
    action grow(self) -> State { require self.k == 0; Self { k: 1, z: 70000 } }
    fn spans(self) -> Bool { all i in 0..=self.z { i >= 0 } }
}
model spans { init = State::init; next = State::grow; invariants = [State::spans]; deadlock = false; }
"#;
    let prog = load_src(src, "spans");
    let opts = Options::default();
    let (consts, init_states, init_gen) = match spock_engine::seed(&prog, &opts) {
        spock_engine::Seed::Ready { consts, init_states, init_generated } => {
            (consts, init_states, init_generated)
        }
        spock_engine::Seed::Done(_) => panic!("spans: unexpected Seed::Done"),
    };
    let p = lower(&prog, &consts, &init_states, 32, 3, false).expect("spans lowers");
    let init_packed: Vec<Vec<u32>> =
        init_states.iter().map(|s| p.layout.pack_state(s).expect("pack")).collect();
    let po = run_packed_cpu(&p, &init_packed, init_gen, None);
    assert!(matches!(po, PackedOutcome::LoopBudgetExceeded), "packed: {po:?}");
    let (mo, _) = run_native_gpu(&p, &init_packed, init_gen, None).expect("gpu runs");
    assert!(matches!(mo, PackedOutcome::LoopBudgetExceeded), "gpu: {mo:?}");
    match gpu_check(&prog, &opts, Backend::Auto).expect("gpu_check") {
        GpuCheckResult::Ineligible(e) => assert!(e.reason.contains("loop budget"), "{e}"),
        GpuCheckResult::Checked { .. } => panic!("spans: a 70,001-step loop ran on the GPU"),
    }
    let cpu = cpu_check(&prog, &opts);
    assert!(matches!(cpu.outcome, Outcome::Ok), "cpu {:?}", cpu.outcome);
    // Under the budget the same loop stays on the GPU and agrees with the CPU.
    assert_parity("spans_small", &load_src(&src.replace("z: 70000", "z: 60000"), "spans"));
}

/// P1-V residual: nested set loops hit the trip budget, and the unroll or
/// visit budget stops constant-argument recursion.
#[test]
fn p1v_residual_relowering_is_bounded() {
    let src = r#"
struct State { f: Set<0..=99>, x: Int, k: 0..=3 }
impl State {
    action init() -> State { State { f: {0, 49, 63, 95}, x: 1, k: 0 } }
    action b(self) -> State { require self.k < 3; Self { ..self, k: self.k + 1 } }
    fn ch4(self) -> Bool { (choose a in self.f { (choose b in self.f { (choose c in self.f { (choose d in self.f { d >= c }) >= b }) >= a }) >= a }) >= 0 }
    fn so4(self) -> Bool { ({ a for a in self.f if ({ b for b in self.f if ({ c for c in self.f if ({ d for d in self.f if d >= c }).len() > 0 && c >= b }).len() > 0 && b >= a }).len() > 0 }).len() >= 0 }
    fn t4(self, n: 0..=15) -> Int { if n == 0 { self.x } else { self.t4(n - 1) + self.t4(n - 1) + self.t4(n - 1) + self.t4(n - 1) } }
    fn q13(self) -> Bool { self.t4(13) >= 0 }
}
model ch4 { init = State::init; next = State::b; invariants = [State::ch4]; deadlock = false; }
model so4 { init = State::init; next = State::b; invariants = [State::so4]; deadlock = false; }
model q13 { init = State::init; next = State::b; invariants = [State::q13]; deadlock = false; }
"#;
    for m in ["ch4", "so4", "q13"] {
        let (elapsed, reason) = lower_only(src, m);
        let reason = reason.unwrap_or_else(|| panic!("p1v residual::{m}: lowered for the GPU"));
        assert!(
            if m == "q13" {
                reason.contains("unrolling") || reason.contains("expression visits")
            } else {
                reason.contains("set loop trip product")
            },
            "p1v residual::{m}: wrong reason: {reason}"
        );
        assert_gave_up_within(&format!("p1v residual::{m}"), elapsed, 30.0);
    }
}

/// P2-AU: lowering is symbolic, so a part of a literal, an operand or an argument is emitted only
/// where its value is used, while the engine evaluates them eagerly. Each model drops a failing
/// `1 / self.k` (k = 0) a different way, and the GPU must report the CPU's error; the `ctl_*`
/// controls (`||`, `&&`, `if` and `==>`, lazy in the engine too) must stay ok.
#[test]
fn parity_p2au_dropped_parts_keep_errors() {
    let src = r#"
type Opt = | No | Yes(0..=3)
struct Q { a: 0..=4, c: 0..=4 }
struct State { k: 0..=2, x: 0..=3, s: Set<0..=3>, q: Seq<0..=3> }
impl State {
    action init() -> State { State { k: 0, x: 0, s: {1, 2}, q: [1] } }
    action init1() -> State { State { k: 1, x: 0, s: {1, 2}, q: [1] } }
    action dec(self) -> State { require self.k > 0; Self { ..self, k: self.k - 1, x: 1 } }
    fn ign(self, v: 0..=3) -> Bool { true }
    fn igq(self, q: Q) -> Bool { true }
    fn igt(self, t: (Int, Int)) -> Bool { true }
    action use_arg(self, v: 0..=3) -> State { Self { ..self, x: 2 } }
    fn letc(self) -> Bool { let v = 1 / self.k; true }
    fn lets(self) -> Bool { let q = [1, (1 / self.k)]; q.len() == 2 }
    fn mwild(self) -> Bool { match Opt::Yes(1 / self.k) { Yes(_) => true, No => false } }
    fn inv_set(self) -> Bool { 1 in {1, (1 / self.k)} }
    fn inv_rin(self) -> Bool { !((0 - 1) in 4..=(1 / self.k)) }
    fn inv_proj(self) -> Bool { Q { a: 1, c: (1 / self.k) }.a == 1 }
    fn inv_ign(self) -> Bool { self.ign(1 / self.k) }
    action p_rin_hi(self) -> State { require (0 - 1) in 4..=(1 / self.k); Self { ..self, x: 1 } }
    action p_rin_ex(self) -> State { require (0 - 1) in 4..(1 / self.k); Self { ..self, x: 1 } }
    action p_rin_var(self) -> State { require self.x in (self.x + 1)..=(1 / self.k); Self { ..self, x: 1 } }
    action p_rin_lo(self) -> State { require 9 in (1 / self.k)..=4; Self { ..self, x: 1 } }
    action p_setlit(self) -> State { require 1 in {1, (1 / self.k)}; Self { ..self, x: 1 } }
    action p_setlit2(self) -> State { require 3 in {1, (1 / self.k)}; Self { ..self, x: 1 } }
    action p_structeq(self) -> State { require !(Q { a: 0, c: (1 / self.k) } == Q { a: 1, c: 0 }); Self { ..self, x: 1 } }
    action p_tupproj(self) -> State { require (1, (1 / self.k)).0 == 1; Self { ..self, x: 1 } }
    action p_fieldproj(self) -> State { require Q { a: 1, c: (1 / self.k) }.a == 1; Self { ..self, x: 1 } }
    action p_updover(self) -> State { require Q { ..Q { a: 0, c: (1 / self.k) }, c: 1 }.c == 1; Self { ..self, x: 1 } }
    action p_ctoreq(self) -> State { require !(Opt::Yes((1 / self.k)) == Opt::No); Self { ..self, x: 1 } }
    action p_maplit(self) -> State { require {0 -> 1, 1 -> (1 / self.k)}[0] == 1; Self { ..self, x: 1 } }
    action p_ifsame(self) -> State { require (if (1 / self.k) == 0 { 1 } else { 1 }) == 1; Self { ..self, x: 1 } }
    action p_fnarg(self) -> State { require self.ign((1 / self.k)); Self { ..self, x: 1 } }
    action p_enab(self) -> State { require enabled(self.use_arg((1 / self.k))); Self { ..self, x: 1 } }
    action p_letc(self) -> State { require self.letc(); Self { ..self, x: 1 } }
    action p_lets(self) -> State { require self.lets(); Self { ..self, x: 1 } }
    action p_mwild(self) -> State { require self.mwild(); Self { ..self, x: 1 } }
    action p_seqidx(self) -> State { require [1, (1 / self.k)][0] == 1; Self { ..self, x: 1 } }
    action p_seqlen(self) -> State { require [1, (1 / self.k)].len() == 2; Self { ..self, x: 1 } }
    action p_head(self) -> State { require [1, (1 / self.k)].head() == 1; Self { ..self, x: 1 } }
    action p_tail(self) -> State { require [(1 / self.k), 1].tail().len() == 1; Self { ..self, x: 1 } }
    action p_slice(self) -> State { require [1, (1 / self.k), 2].slice(0, 1).len() == 1; Self { ..self, x: 1 } }
    action p_keys(self) -> State { require { i -> (1 / self.k) for i: 0..=1 }.keys().len() == 2; Self { ..self, x: 1 } }
    action p_tupne(self) -> State { require (1, (1 / self.k)) != (2, 0); Self { ..self, x: 1 } }
    action p_nested(self) -> State { require ((1, (1 / self.k)), 2).1 == 2; Self { ..self, x: 1 } }
    action p_structarg(self) -> State { require self.igq(Q { a: 1, c: (1 / self.k) }); Self { ..self, x: 1 } }
    action p_tuparg(self) -> State { require self.igt((1, (1 / self.k))); Self { ..self, x: 1 } }
    action p_ifstruct(self) -> State { require (if (1 / self.k) == 0 { Q { a: 1, c: 1 } } else { Q { a: 1, c: 1 } }).a == 1; Self { ..self, x: 1 } }
    action p_setin_struct(self) -> State { require Q { a: 1, c: 1 } in {Q { a: 1, c: 1 }, Q { a: 2, c: (1 / self.k) }}; Self { ..self, x: 1 } }
    action p_seteq(self) -> State { require self.s != {3, (1 / self.k)}; Self { ..self, x: 1 } }
    action p_cat(self) -> State { require (self.q ++ [(1 / self.k)]).len() == 2; Self { ..self, x: 1 } }
    action p_ctl_or(self) -> State { require (self.k == 0) || ((1 / self.k) == 0); Self { ..self, x: 1 } }
    action p_ctl_and(self) -> State { require (self.k > 0) && ((1 / self.k) == 0); Self { ..self, x: 1 } }
    action p_ctl_if(self) -> State { require if self.k == 0 { true } else { (1 / self.k) == 0 }; Self { ..self, x: 1 } }
    action p_ctl_impl(self) -> State { require (self.k > 0) ==> ((1 / self.k) == 1); Self { ..self, x: 1 } }
    action p_ctl_qtail(self) -> State { require self.q.len() > 0 && self.q.tail().len() == 0; Self { ..self, q: [] } }
}
model inv_set { init = State::init1; next = State::dec; invariants = [State::inv_set]; deadlock = false; }
model inv_rin { init = State::init1; next = State::dec; invariants = [State::inv_rin]; deadlock = false; }
model inv_proj { init = State::init1; next = State::dec; invariants = [State::inv_proj]; deadlock = false; }
model inv_ign { init = State::init1; next = State::dec; invariants = [State::inv_ign]; deadlock = false; }
"#;
    let actions = [
        "rin_hi",
        "rin_ex",
        "rin_var",
        "rin_lo",
        "setlit",
        "setlit2",
        "structeq",
        "tupproj",
        "fieldproj",
        "updover",
        "ctoreq",
        "maplit",
        "ifsame",
        "fnarg",
        "enab",
        "letc",
        "lets",
        "mwild",
        "seqidx",
        "seqlen",
        "head",
        "tail",
        "slice",
        "keys",
        "tupne",
        "nested",
        "structarg",
        "tuparg",
        "ifstruct",
        "setin_struct",
        "seteq",
        "cat",
        "ctl_or",
        "ctl_and",
        "ctl_if",
        "ctl_impl",
        "ctl_qtail",
    ];
    let mut src = src.to_owned();
    for a in actions {
        src.push_str(&format!(
            "model {a} {{ init = State::init; next = State::p_{a}; deadlock = false; }}\n"
        ));
    }
    let opts = Options::default();
    for m in actions.into_iter().chain(["inv_set", "inv_rin", "inv_proj", "inv_ign"]) {
        let prog = load_src(&src, m);
        let cpu = cpu_check(&prog, &opts);
        let expect_error = !m.starts_with("ctl_");
        assert_eq!(
            matches!(cpu.outcome, Outcome::Error { .. }),
            expect_error,
            "p2au::{m}: cpu {:?}",
            cpu.outcome
        );
        assert_parity(&format!("p2au::{m}"), &prog);
    }
}

/// P1-Y: lowering recurses once per level of nesting, so a long `else if` or `||` chain
/// overflowed the lowering thread's stack and aborted the process. Past the nesting limit the
/// spec falls back to the CPU; below it, it still runs on the GPU.
#[test]
fn p1y_deep_nesting_falls_back_to_cpu() {
    fn spec(f: &str) -> String {
        format!(
            "struct State {{ x: 0..=7 }}
impl State {{
    action init() -> State {{ State {{ x: 0 }} }}
    action step(self) -> State {{ Self {{ x: (self.x + 1) % 8 }} }}
    fn f(self) -> Bool {{ {f} }}
}}
model m {{ init = State::init; next = State::step; invariants = [State::f]; deadlock = false; }}
"
        )
    }
    fn elif(n: usize) -> String {
        let mut f = String::new();
        for i in 0..n {
            f.push_str(&format!("if self.x == {} {{ {} }} else ", i % 8, i % 8 != 7 || i < 8));
        }
        f.push_str("{ true }");
        f
    }
    fn or(n: usize) -> String {
        (0..n).map(|i| format!("self.x == {}", i % 9)).collect::<Vec<_>>().join(" || ")
    }
    // The front end recurses too: give it the engine's stack.
    std::thread::Builder::new()
        .stack_size(256 << 20)
        .spawn(|| {
            let opts = Options::default();
            for (shape, f) in [("elif", elif(3_000)), ("or", or(3_000))] {
                let prog = load_src(&spec(&f), "m");
                match gpu_check(&prog, &opts, Backend::PackedCpu).expect("packed cpu") {
                    GpuCheckResult::Ineligible(e) => {
                        assert!(e.reason.contains("nest"), "p1y::{shape}: wrong reason: {e}")
                    }
                    GpuCheckResult::Checked { .. } => panic!("p1y::{shape}: lowered for the GPU"),
                }
                assert!(matches!(cpu_check(&prog, &opts).outcome, Outcome::Ok), "p1y::{shape}");
            }
            assert_parity("p1y::elif_1500", &load_src(&spec(&elif(1_500)), "m"));
        })
        .expect("spawn")
        .join()
        .expect("p1y thread");
}

/// P2-AU residual: a duplicate map-literal key replaced the earlier value, error check and all;
/// `enabled()` and a non-tail bind dropped a `let` or argument that fails before a dead end,
/// which `lower_step` keeps as a never-enabled branch (P2-AK); and an action call's ignored
/// argument was never evaluated. The `ctl_*` and `dup_last`/`false_first` controls must stay as
/// the CPU has them.
#[test]
fn parity_p2au_residual_dupkey_enabled_let() {
    let src = r#"
struct Q { a: 0..=4, c: 0..=4 }
struct State { k: 0..=2, x: 0..=3 }
impl State {
    action init() -> State { State { k: 0, x: 0 } }
    action let_then_false(self) -> State { let t = 1 / self.k; require false; Self { ..self, x: 3 } }
    action req_true_let_false(self) -> State { require self.x == 0; let t = 1 / self.k; require false; Self { ..self, x: 3 } }
    action false_then_let(self) -> State { require false; let t = 1 / self.k; Self { ..self, x: 3 } }
    action step(self) -> State { require self.x == 0; Self { ..self, x: 1 } }
    action use_arg(self, v: 0..=3) -> State { Self { ..self, x: 2 } }
    action use_q(self, q: Q) -> State { Self { ..self, x: 2 } }
    action arg_false(self, v: 0..=3) -> State { require false; Self { ..self, x: 2 } }
    action letq(self) -> State { let q = Q { a: 1, c: (1 / self.k) }; Self { ..self, x: 3 } }
    action p_dupkey(self) -> State { require self.x == 0 && ({0 -> (1 / self.k), 0 -> 1}[0] == 1); Self { ..self, x: 1 } }
    action p_dup_last(self) -> State { require self.x == 0 && ({0 -> 1, 0 -> (1 / self.k)}[0] == 1); Self { ..self, x: 1 } }
    action p_enab_let(self) -> State { require self.x == 0 && !enabled(self.let_then_false()); Self { ..self, x: 1 } }
    action p_enab_req_let(self) -> State { require self.x == 0 && !enabled(self.req_true_let_false()); Self { ..self, x: 1 } }
    action p_ctl_false_first(self) -> State { require self.x == 0 && !enabled(self.false_then_let()); Self { ..self, x: 1 } }
    action p_next_let(self) -> State { any { self.step(), self.let_then_false() } }
    action p_tailarg(self) -> State { self.use_arg(1 / self.k) }
    action p_tailq(self) -> State { self.use_q(Q { a: 1, c: (1 / self.k) }) }
    action p_tailfalse(self) -> State { self.arg_false(1 / self.k) }
    action p_bindarg(self) -> State { let s = self.use_arg(1 / self.k); Self { ..s, x: 1 } }
    action p_enab_bind(self) -> State { require !enabled(self.p_tailfalse()); Self { ..self, x: 1 } }
    action p_enab_letq(self) -> State { require enabled(self.letq()); Self { ..self, x: 1 } }
    action p_ctl_tail(self) -> State { require self.k > 0; self.use_arg(1 / self.k) }
}
"#;
    let actions = [
        "dupkey",
        "dup_last",
        "enab_let",
        "enab_req_let",
        "ctl_false_first",
        "next_let",
        "tailarg",
        "tailq",
        "tailfalse",
        "bindarg",
        "enab_bind",
        "enab_letq",
        "ctl_tail",
    ];
    let mut src = src.to_owned();
    for a in actions {
        src.push_str(&format!(
            "model {a} {{ init = State::init; next = State::p_{a}; deadlock = false; }}\n"
        ));
    }
    let opts = Options::default();
    for m in actions {
        let prog = load_src(&src, m);
        let cpu = cpu_check(&prog, &opts);
        assert_eq!(
            matches!(cpu.outcome, Outcome::Error { .. }),
            !m.starts_with("ctl_"),
            "p2au residual::{m}: cpu {:?}",
            cpu.outcome
        );
        assert_parity(&format!("p2au residual::{m}"), &prog);
    }
}

/// P1-AC: every `let` copied the whole environment of symbolic values, which stays alive down
/// the recursion. A nested tuple pattern lowers to one `let` per level, so lowering took memory
/// cubic in the depth (1.3 GB at 200 levels, past 4 GB at 300); a chain of `let`s that passes a
/// record along took n² copies of it (6.0 GB for 1,900 lets of 32 fields, in a fn or an
/// action). The environment now shares its values.
#[test]
fn p1ac_nested_tuple_pattern_lowers_in_linear_memory() {
    fn chain(fields: usize, n: usize, in_action: bool) -> String {
        let decl = (0..fields).map(|i| format!("f{i}: 0..=3")).collect::<Vec<_>>().join(", ");
        let lit = (0..fields).map(|i| format!("f{i}: self.x")).collect::<Vec<_>>().join(", ");
        let lets: String = (1..n).map(|i| format!("let a{i} = a{}; ", i - 1)).collect();
        let lets = format!("let a0 = R {{ {lit} }}; {lets}");
        let last = n - 1;
        let (step, inv) = if in_action {
            (format!("{lets}require a{last}.f0 <= 3; "), "true".to_owned())
        } else {
            (String::new(), format!("{lets}a{last}.f0 <= 3"))
        };
        format!(
            "struct R {{ {decl} }}
struct State {{ x: 0..=3 }}
impl State {{
    action init() -> State {{ State {{ x: 0 }} }}
    action step(self) -> State {{ {step}Self {{ x: (self.x + 1) % 4 }} }}
    fn inv(self) -> Bool {{ {inv} }}
}}
model m {{ init = State::init; next = State::step; invariants = [State::inv]; deadlock = false; }}
"
        )
    }
    fn spec(n: usize) -> String {
        let pat = format!("{}a{}", "(".repeat(n), ", _)".repeat(n));
        let val = format!("{}self.x{}", "(".repeat(n), ", 0)".repeat(n));
        format!(
            "struct State {{ x: 0..=3 }}
impl State {{
    action init() -> State {{ State {{ x: 0 }} }}
    action step(self) -> State {{ Self {{ x: (self.x + 1) % 4 }} }}
    fn inv(self) -> Bool {{ let {pat} = {val}; a <= 3 }}
}}
model m {{ init = State::init; next = State::step; invariants = [State::inv]; deadlock = false; }}
"
        )
    }
    // The front end recurses too: give it the engine's stack.
    std::thread::Builder::new()
        .stack_size(256 << 20)
        .spawn(|| {
            let (elapsed, reason) = lower_only(&spec(400), "m");
            assert_eq!(reason, None, "p1ac: 400 levels are ineligible");
            assert_gave_up_within("p1ac::400", elapsed, 30.0);
            assert_parity("p1ac::400", &load_src(&spec(400), "m"));
            for (shape, in_action) in [("fn", false), ("action", true)] {
                let src = chain(32, 1_900, in_action);
                let (elapsed, reason) = lower_only(&src, "m");
                assert_eq!(reason, None, "p1ac::{shape}_lets: 1,900 lets are ineligible");
                assert_gave_up_within(&format!("p1ac::{shape}_lets"), elapsed, 30.0);
                assert_parity(&format!("p1ac::{shape}_lets"), &load_src(&src, "m"));
            }
        })
        .expect("spawn")
        .join()
        .expect("p1ac thread");
}

/// P2-AV: a sequence's new length (a tail's, with its empty-sequence error, or a push's) was
/// copied into the write of every slot, and every slot's write was range-checked with an early
/// return. Metal's back end took 13 s to compile two copies of push and tail at capacity 15 and
/// 50 s for three, past the 20 s deadline. The length is now bound once, and a write whose value
/// provably fits its field has no check: the capacity adds no early returns to a kernel.
#[test]
fn p2av_seq_capacity_adds_no_early_returns() {
    let src = r#"
type Node;
struct State { q: Seq<-1..=1>, x: 0..=1 }
impl State {
    action init() -> State { State { q: [], x: 0 } }
    action put(self, n: Node) -> State { Self { ..self, q: self.q.push(0) } }
    action get(self, n: Node) -> State { require self.q.len() > 0; Self { ..self, q: self.q.tail() } }
    action next(self) -> State { any { any n: Node { self.put(n) }, any n: Node { self.get(n) } } }
    fn short8(self) -> Bool { self.q.len() <= 8 }
    fn inv(self) -> Bool { self.q.len() == 0 || (exists n: Node { enabled(self.get(n)) }) }
}
model k1 { type Node = {n1}; init = State::init; next = State::next; invariants = [State::inv]; constraints = [State::short8]; deadlock = false; }
model k3 { type Node = {n1, n2, n3}; init = State::init; next = State::next; invariants = [State::inv]; constraints = [State::short8]; deadlock = false; }
"#;
    for model in ["k1", "k3"] {
        let prog = load_src(src, model);
        let opts = Options::default();
        let (consts, init_states) = match spock_engine::seed(&prog, &opts) {
            spock_engine::Seed::Ready { consts, init_states, .. } => (consts, init_states),
            spock_engine::Seed::Done(_) => panic!("{model}: unexpected Seed::Done"),
        };
        let returns: Vec<usize> = [3, 7, 15, 31]
            .into_iter()
            .map(|cap| {
                let lowered = spock_gpu::lower::lower(&prog, &consts, &init_states, 6, cap, false)
                    .unwrap_or_else(|e| panic!("p2av::{model}: cap {cap} ineligible: {e}"));
                let msl = spock_gpu::msl::emit_msl(&lowered).expect("msl");
                msl.matches("return false").count()
            })
            .collect();
        // Past two state words the kernel drops its two-word variant, and some returns with it.
        assert!(
            returns.iter().all(|&r| r <= returns[0]),
            "p2av::{model}: early returns per capacity 3, 7, 15, 31: {returns:?}"
        );
        assert_parity(&format!("p2av::{model}"), &prog);
    }
}

#[test]
fn parity_traits_sroa_and_commit_rule_cond_folding() {
    let src = r#"
const N: Int;
type Id = 0..N;

trait Counter {
    fn new() -> Self;
    action bump(self, id: Id) -> (Self, Bool);
    spec fn total(self) -> Int;
}

struct FlipCounter {
    seen: Map<Id, Bool>,
    phase: 0..=1,
    ticks: 0..=4,
}

impl Counter for FlipCounter {
    fn new() -> Self {
        Self { seen: { i -> false for i: Id }, phase: 0, ticks: 0 }
    }
    action bump(self, id: Id) -> (Self, Bool) {
        if self.phase == 0 {
            (
                Self {
                    seen: self.seen.update(id, true),
                    phase: 1,
                    ticks: if self.ticks < 4 { self.ticks + 1 } else { 4 },
                },
                true,
            )
        } else {
            (
                Self {
                    seen: self.seen,
                    phase: 0,
                    ticks: if self.ticks < 4 { self.ticks + 1 } else { 4 },
                },
                false,
            )
        }
    }

    spec fn total(self) -> Int {
        self.ticks
    }
}

struct State {
    c: any Counter,
    done: Map<Id, Bool>,
}

impl State {
    action init() -> State {
        State { c: Counter::new(), done: { i -> false for i: Id } }
    }

    action step_id(self, id: Id) -> State {
        require !self.done[id];
        let (c, ok) = self.c.bump(id);
        if ok {
            State { c, done: self.done.update(id, true) }
        } else {
            State { c, done: self.done }
        }
    }

    action next(self) -> State {
        any id: Id { self.step_id(id) }
    }

    fn inv(self) -> Bool {
        self.c.total() <= 4
    }
}

spec main { init = State::init; next = State::next; }

model m {
    const N = 3;
    type Counter = FlipCounter;
    spec = main;
    invariants = [State::inv];
    deadlock = false;
}
"#;
    let prog = load_src(src, "m");
    assert_parity("traits_sroa_cond_fold", &prog);

    // Verify commit-rule folding keeps 1 FlatAction per Id (3 total, not 6).
    let flat = spock_ir::sroa::flatten_opaque_fields(&prog).expect("sroa flattens c");
    let opts = Options::default();
    let (consts, init_states) = match spock_engine::seed(&flat.program, &opts) {
        spock_engine::Seed::Ready { consts, init_states, .. } => (consts, init_states),
        spock_engine::Seed::Done(_) => panic!("unexpected Seed::Done"),
    };
    let lowered = spock_gpu::lower::lower(&flat.program, &consts, &init_states, 6, 8, false)
        .expect("flattened trait model is GPU-eligible");
    assert_eq!(
        lowered.actions.len(),
        3,
        "deterministic-total post-commit `if` must fold into 1 FlatAction per Id (got {})",
        lowered.actions.len()
    );
}

#[test]
fn parity_slush_small_and_boulanger_gpu_unlocked() {
    // 1. Slush (small): constant-folded `others.subsets()` unlocks full GPU execution.
    let slush = load_spec("slush.spock", Some("small"));
    let opts = Options::default();
    let cpu = cpu_check(&slush, &opts);
    assert_eq!(cpu.distinct, 274_678);
    let gpu = match gpu_check(&slush, &opts, Backend::Auto).expect("slush gpu") {
        GpuCheckResult::Checked { report, .. } => report,
        GpuCheckResult::Ineligible(reason) => panic!("slush small ineligible: {reason}"),
    };
    assert_eq!(outcome_tag(&cpu.outcome), outcome_tag(&gpu.outcome));
    assert_eq!(cpu.distinct, gpu.distinct);
    assert_eq!(cpu.generated, gpu.generated);
    assert_eq!(cpu.depth, gpu.depth);

    // 2. Boulanger (three_procs): `WideSet` over `Set<Int>` const-set `if` & `- {i}` unlocks GPU.
    let boul = load_spec("boulanger.spock", Some("three_procs"));
    let gpu = match gpu_check(&boul, &opts, Backend::Auto).expect("boulanger gpu") {
        GpuCheckResult::Checked { report, .. } => report,
        GpuCheckResult::Ineligible(reason) => panic!("boulanger three_procs ineligible: {reason}"),
    };
    assert_eq!(outcome_tag(&gpu.outcome), "Ok");
    assert_eq!(gpu.distinct, 7_866_982);
    assert_eq!(gpu.generated, 63_482_135);
    assert_eq!(gpu.depth, 84);
}

#[test]
fn parity_gpu_slush_boulanger_adversarial_errors_and_out_of_domain() {
    // 1. Fallible `if` over two empty constant `Set<Int>`s written to a `Set<1..=3>` field:
    //    `possible[0] == 0`, yet `1 / self.x` MUST still error when `self.x == 0`!
    let src_empty_if = r#"
struct State { x: 0..=1, s: Set<1..=3> }
impl State {
    action init() -> State { State { x: 0, s: {} } }
    action next(self) -> State {
        let chosen: Set<Int> = if (1 / self.x) == 0 { {} } else { {} };
        State { x: 1, s: chosen }
    }
}
model m { init = State::init; next = State::next; }
"#;
    assert_parity("adversarial_fallible_empty_set_if", &load_src(src_empty_if, "m"));

    // 2. Disjoint constant-set diff `{99} - r` where `r` is fallible:
    //    `99` is not in `r`'s domain `1..=3`, yet `r`'s div-by-zero MUST still fire!
    let src_disjoint_diff = r#"
struct State { x: 0..=1, s: Set<1..=3> }
impl State {
    action init() -> State { State { x: 0, s: {1} } }
    action next(self) -> State {
        let r: Set<1..=3> = if (1 / self.x) == 0 { self.s } else { {} };
        let d = (10..=11) - r;
        State { x: if 10 in d { 1 } else { 0 }, s: self.s }
    }
}
model m { init = State::init; next = State::next; }
"#;
    assert_parity("adversarial_fallible_disjoint_const_diff", &load_src(src_disjoint_diff, "m"));

    // 3a. `WideSet` over `Set<Int>` containing an out-of-domain element (`99`) in an untaken
    //     branch written to `Set<1..=3>`: succeeds on GPU with exact 1:1 CPU parity (`{1}`).
    let src_oob_untaken = r#"
struct State { x: 0..=1, s: Set<1..=3> }
impl State {
    action init() -> State { State { x: 0, s: {} } }
    action next(self) -> State {
        let chosen: Set<Int> = if self.x == 1 { {1, 99} } else { {1} };
        State { x: 0, s: chosen }
    }
}
model m { init = State::init; next = State::next; }
"#;
    assert_parity("adversarial_wideset_oob_untaken", &load_src(src_oob_untaken, "m"));

    // 3b. When the `{1, 99}` branch IS taken (`x == 1`), GPU trips RANGE_VIOL and falls back
    //     to CPU (`Ineligible`), NEVER silently dropping `99` and falsely reporting `Ok`!
    let src_oob_taken = r#"
struct State { x: 0..=1, s: Set<1..=3> }
impl State {
    action init() -> State { State { x: 0, s: {} } }
    action next(self) -> State {
        let chosen: Set<Int> = if self.x == 1 { {1, 99} } else { {1} };
        State { x: 1, s: chosen }
    }
}
model m { init = State::init; next = State::next; }
"#;
    let prog_taken = load_src(src_oob_taken, "m");
    let cpu_taken = cpu_check(&prog_taken, &Options::default());
    assert!(
        matches!(cpu_taken.outcome, Outcome::InvariantViolated { ref name, .. } if name.contains("State.s")),
        "CPU must report type-invariant violation on out-of-domain 99 in Set<1..=3>, got {:?}",
        cpu_taken.outcome
    );
    match gpu_check(&prog_taken, &Options::default(), Backend::Auto).expect("gpu check") {
        GpuCheckResult::Ineligible(_) => {}
        GpuCheckResult::Checked { report, .. } => assert!(
            matches!(report.outcome, Outcome::Error { .. }),
            "GPU must never report Ok when out-of-domain 99 is written to Set<1..=3>, got {:?}",
            report.outcome
        ),
    }
}

#[cfg(any(target_os = "macos", all(target_os = "linux", not(target_env = "musl"))))]
#[cfg_attr(target_os = "linux", ignore = "requires an NVIDIA GPU and CUDA-capable clang++")]
#[test]
fn native_liveness_parity() {
    fn assert_native_live(label: &str, prog: &Program, expect_ok: bool) -> Report {
        let opts = Options { por: false, ..Options::default() };
        let cpu = cpu_check(prog, &opts);
        let res = gpu_check(prog, &opts, Backend::Auto).expect("native liveness check");
        let GpuCheckResult::Checked { report: gpu, replayed_on_cpu, .. } = res else {
            panic!("{label}: expected native liveness to run on GPU, got Ineligible");
        };
        assert_eq!(gpu.unchecked, cpu.unchecked, "{label}: unchecked properties");
        assert_eq!(
            matches!(cpu.outcome, Outcome::Ok),
            expect_ok,
            "{label}: unexpected CPU outcome {:?}",
            cpu.outcome
        );
        assert_eq!(
            std::mem::discriminant(&gpu.outcome),
            std::mem::discriminant(&cpu.outcome),
            "{label}: GPU vs CPU outcome mismatch: gpu={:?} cpu={:?}",
            gpu.outcome,
            cpu.outcome
        );
        assert_eq!(
            gpu.distinct, cpu.distinct,
            "{label}: distinct mismatch (gpu={} cpu={})",
            gpu.distinct, cpu.distinct
        );
        if expect_ok {
            assert!(
                !replayed_on_cpu,
                "{label}: passing liveness model must be decided on GPU without CPU replay"
            );
            assert_eq!(
                gpu.generated, cpu.generated,
                "{label}: generated mismatch (gpu={} cpu={})",
                gpu.generated, cpu.generated
            );
            assert_eq!(
                gpu.depth, cpu.depth,
                "{label}: depth mismatch (gpu={} cpu={})",
                gpu.depth, cpu.depth
            );
        } else {
            assert!(
                replayed_on_cpu,
                "{label}: failing liveness model must replay on CPU for exact shortest lasso"
            );
        }
        gpu
    }

    // 1. Passing weakly-fair liveness (real spec: token_ring).
    let tr = load_spec("token_ring.spock", Some("six"));
    assert_native_live("token_ring_six", &tr, true);

    // 2. Passing multi-part LTL + weakly_fair (real spec: cf1s_folklore scaled to 2 procs for fast test).
    let cf1s_src = format!(
        "{}\nmodel two_procs {{ const N = 2; const T = 0; const F = 0; init = State::init; next = State::next; fairness = [weakly_fair(State::next)]; properties = [State::one_step0, State::one_step1]; deadlock = false; }}\n",
        std::fs::read_to_string(
            std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
                .join("../../specs/cf1s_folklore.spock")
        )
        .unwrap()
    );
    assert_native_live("cf1s_two_procs", &load_src(&cf1s_src, "two_procs"), true);

    // 3. Failing liveness (unfair stutter violates eventually(x == 2)).
    let unfair_fail = r#"
struct State { x: 0..=2 }
impl State {
    action init() -> State { State { x: 0 } }
    action step(self) -> State {
        require self.x < 2;
        State { x: self.x + 1 }
    }
    action next(self) -> State { self.step() }
    fn is_two(self) -> Bool { self.x == 2 }
    fn reaches_two() -> Temporal { eventually(State::is_two) }
}
model m {
    init = State::init;
    next = State::next;
    properties = [State::reaches_two];
    deadlock = false;
}
"#;
    assert_native_live("unfair_fail", &load_src(unfair_fail, "m"), false);

    // 4. Same spec WITH weakly_fair(State::step) -> passes on GPU!
    let wf_pass = r#"
struct State { x: 0..=2 }
impl State {
    action init() -> State { State { x: 0 } }
    action step(self) -> State {
        require self.x < 2;
        State { x: self.x + 1 }
    }
    action next(self) -> State { self.step() }
    fn is_two(self) -> Bool { self.x == 2 }
    fn reaches_two() -> Temporal { eventually(State::is_two) }
}
model m {
    init = State::init;
    next = State::next;
    fairness = [weakly_fair(State::step)];
    properties = [State::reaches_two];
    deadlock = false;
}
"#;
    assert_native_live("wf_pass", &load_src(wf_pass, "m"), true);

    // 5. Strong fairness (Emerson-Lei): `toggle` flips `ready` 0 <-> 1, `done` only enabled when
    //    `ready == 1`. Under WF(done), `toggle` can starve `done` (fails); under SF(done),
    //    `done` is infinitely often enabled so it MUST fire (passes via Emerson-Lei GPU pruning!).
    let sf_base = r#"
struct State { ready: 0..=1, done: Bool }
impl State {
    action init() -> State { State { ready: 0, done: false } }
    action toggle(self) -> State {
        require !self.done;
        State { ready: 1 - self.ready, done: false }
    }
    action finish(self) -> State {
        require !self.done && self.ready == 1;
        State { ready: 1, done: true }
    }
    action next(self) -> State {
        any { self.toggle(), self.finish() }
    }
    fn is_done(self) -> Bool { self.done }
    fn finishes() -> Temporal { eventually(State::is_done) }
}
"#;
    let sf_wf_fails = format!(
        "{sf_base}\nmodel m {{ init = State::init; next = State::next; fairness = [weakly_fair(State::toggle), weakly_fair(State::finish)]; properties = [State::finishes]; deadlock = false; }}"
    );
    let sf_passes = format!(
        "{sf_base}\nmodel m {{ init = State::init; next = State::next; fairness = [weakly_fair(State::toggle), strongly_fair(State::finish)]; properties = [State::finishes]; deadlock = false; }}"
    );
    assert_native_live("sf_needed_wf_fails", &load_src(&sf_wf_fails, "m"), false);
    assert_native_live("sf_emerson_lei_passes", &load_src(&sf_passes, "m"), true);

    // 6. Safety invariant violated during liveness BFS (must detect at exact shortest depth).
    let live_inv_fail = r#"
struct State { x: 0..=3 }
impl State {
    action init() -> State { State { x: 0 } }
    action inc(self) -> State {
        require self.x < 3;
        State { x: self.x + 1 }
    }
    action next(self) -> State { self.inc() }
    fn safe(self) -> Bool { self.x < 2 }
    fn is_three(self) -> Bool { self.x == 3 }
    fn done() -> Temporal { eventually(State::is_three) }
}
model m {
    init = State::init;
    next = State::next;
    invariants = [State::safe];
    fairness = [weakly_fair(State::inc)];
    properties = [State::done];
    deadlock = false;
}
"#;
    assert_native_live("live_inv_fail", &load_src(live_inv_fail, "m"), false);

    // 7. 0-edge stuttering-only spec (passes for always(eventually(x == 0)), fails for eventually(x == 1)).
    let zero_edge_ok = r#"
struct State { x: 0..=1 }
impl State {
    action init() -> State { State { x: 0 } }
    action next(self) -> State { self }
    fn is_zero(self) -> Bool { self.x == 0 }
    fn p() -> Temporal { always(eventually(State::is_zero)) }
}
model m { init = State::init; next = State::next; properties = [State::p]; deadlock = false; }
"#;
    let zero_edge_fail = r#"
struct State { x: 0..=1 }
impl State {
    action init() -> State { State { x: 0 } }
    action next(self) -> State { self }
    fn is_one(self) -> Bool { self.x == 1 }
    fn p() -> Temporal { eventually(State::is_one) }
}
model m { init = State::init; next = State::next; properties = [State::p]; deadlock = false; }
"#;
    assert_native_live("zero_edge_ok", &load_src(zero_edge_ok, "m"), true);
    assert_native_live("zero_edge_fail", &load_src(zero_edge_fail, "m"), false);

    // Init covers every state. The precheck can rule out a recurrent bad state
    // in the first graph, but must admit both a fair two-cycle and an isolated
    // bad state where Next is disabled. All three have the same property.
    for (label, step, expected_ok) in [
        ("transient", "Self { x: 1 }", true),
        ("cycle", "Self { x: 1 - (self.x % 2) }", false),
        ("disabled", "require self.x > 0; Self { x: 1 }", false),
    ] {
        let src = format!(
            r#"
            struct State {{ x: 0..4096 }}
            impl State {{
                action init() -> State {{ any x in 0..4096 {{ State {{ x }} }} }}
                action next(self) -> State {{ {step} }}
                fn good(self) -> Bool {{ self.x != 0 }}
                fn stable() -> Temporal {{ eventually(always(State::good)) }}
            }}
            model m {{
                init = State::init; next = State::next; properties = [State::stable];
                fairness = [weakly_fair(State::next)]; deadlock = false;
            }}
        "#
        );
        assert_native_live(label, &load_src(&src, "m"), expected_ok);
    }

    // Four parents reach each new state. Replay duplicate claims across table
    // growth with 74-bit states and check that all three words survive.
    let wide = r#"
struct State { phase: 0..4, v: 0..4096, p1: 0..1048576, p2: 0..1048576, p3: 0..1048576 }
impl State {
    action init() -> State {
        any x in 0..4096 { State { phase: 0, v: x, p1: x, p2: x, p3: x } }
    }
    action next(self) -> State {
        require self.phase < 3;
        any k in 0..4 {
            State {
                phase: self.phase + 1,
                v: (self.v + k) % 4096,
                p1: (self.v + k) % 4096,
                p2: (self.v + k) % 4096,
                p3: (self.v + k) % 4096,
            }
        }
    }
    fn good(self) -> Bool {
        self.phase == 3 && self.v == self.p1 && self.p1 == self.p2 && self.p2 == self.p3
    }
    fn finishes() -> Temporal { eventually(State::good) }
}
model fair {
    init = State::init; next = State::next; properties = [State::finishes];
    fairness = [weakly_fair(State::next)]; deadlock = false;
}
model unfair {
    init = State::init; next = State::next; properties = [State::finishes]; deadlock = false;
}
"#;
    for (model, expect_ok) in [("fair", true), ("unfair", false)] {
        let report = assert_native_live(model, &load_src(wide, model), expect_ok);
        assert_eq!((report.distinct, report.generated, report.depth), (16_384, 53_248, 4));
        assert!(report.unchecked.is_empty());
        if !expect_ok {
            assert!(matches!(
                report.outcome,
                Outcome::TemporalViolated { ending: spock_engine::Ending::Stutters, .. }
            ));
        }
    }
}

#[cfg(target_os = "macos")]
#[test]
fn typed_compaction_and_dense_variant_parity() {
    // 1. Constant map-diagonal + immutable field compaction preserves exact parity while shrinking
    //    `total_bits`.
    let const_diag = r#"
type Node = 1..=3;
struct State {
    fixed_cfg: 0..=15,
    ch: Map<Node, Map<Node, 0..=3>>,
}
impl State {
    action init() -> State {
        State {
            fixed_cfg: 7,
            ch: { p -> { q -> 0 for q: Node } for p: Node },
        }
    }
    action send(self, p: Node, q: Node) -> State {
        require p != q && self.ch[p][q] < 3;
        State {
            ..self,
            ch: self.ch.update(p, self.ch[p].update(q, self.ch[p][q] + 1)),
        }
    }
    action next(self) -> State {
        any p: Node { any q: Node { self.send(p, q) } }
    }
    fn cfg_ok(self) -> Bool { self.fixed_cfg == 7 }
}
model m { init = State::init; next = State::next; invariants = [State::cfg_ok]; deadlock = false; }
"#;
    assert_parity("compact_const_diag", &load_src(const_diag, "m"));

    // 2. Soundness guard: a field initialized nondeterministically across initial states and
    //    never read or written MUST NOT be eliminated (distinct count must stay 4, not 1).
    let nondet_unread = r#"
struct State { tag: 0..=3, x: 0..=1 }
impl State {
    action init() -> State {
        any t: 0..=3 { State { tag: t, x: 0 } }
    }
    action next(self) -> State {
        State { ..self, x: 1 - self.x }
    }
}
model m { init = State::init; next = State::next; }
"#;
    let prog_nondet = load_src(nondet_unread, "m");
    let no_coi = Options { coi: false, por: false, ..Options::default() };
    let cpu_nd = cpu_check(&prog_nondet, &no_coi);
    assert_eq!(cpu_nd.distinct, 8, "nondet_unread without COI must have 4*2 = 8 distinct states");
    let GpuCheckResult::Checked { report: gpu_nd, .. } =
        gpu_check(&prog_nondet, &no_coi, Backend::Metal).expect("gpu check")
    else {
        panic!("expected GPU check");
    };
    assert_eq!(gpu_nd.distinct, 8, "compact.rs must NOT eliminate nondet unread initial bits");

    // 3. Dead-bit BitSet64 compaction: only even elements are ever inserted into `s`.
    let sparse_bitset = r#"
type Elem = 0..=15;
struct State { s: Set<Elem>, step: 0..=3 }
impl State {
    action init() -> State { State { s: {0}, step: 0 } }
    action add_even(self) -> State {
        require self.step < 3;
        any {
            State { s: self.s | {2}, step: self.step + 1 },
            State { s: self.s | {6}, step: self.step + 1 },
            State { s: self.s - {0}, step: self.step + 1 },
        }
    }
    action next(self) -> State { self.add_even() }
    fn only_even(self) -> Bool { !(1 in self.s) && !(15 in self.s) }
}
model m { init = State::init; next = State::next; invariants = [State::only_even]; deadlock = false; }
"#;
    assert_parity("compact_sparse_bitset", &load_src(sparse_bitset, "m"));

    // 4. Dense sum-type packing (`Msg = | Data(0..=5) | Ack | Rel`: 6+1+1 = 8 values = 3 bits vs
    //    naive 2+3 = 5 bits), exercising construction, match destructuring, and equality.
    let dense_sum = r#"
type Msg = | Data(0..=5) | Ack | Rel;
struct State { m: Msg, count: 0..=5 }
impl State {
    action init() -> State { State { m: Ack, count: 0 } }
    action next(self) -> State {
        match self.m {
            Ack => State { m: Data(self.count), count: self.count },
            Data(v) => if v < 5 {
                State { m: Rel, count: v + 1 }
            } else {
                State { m: Ack, count: 0 }
            },
            Rel => State { m: Ack, count: self.count },
        }
    }
    fn inv(self) -> Bool { self.m != Data(5) || self.count == 5 }
}
model m { init = State::init; next = State::next; invariants = [State::inv]; }
"#;
    assert_parity("dense_sum_variant", &load_src(dense_sum, "m"));
}

/// Exercise the raw GPU, so CPU replay cannot conceal a missed or late error.
#[cfg(any(target_os = "macos", all(target_os = "linux", not(target_env = "musl"))))]
#[test]
fn narrow_direct_batches_match_exact_bfs() {
    use spock_gpu::{eval::run_packed_cpu, lower::lower, run_native_gpu};

    let run = |src: &str, model: &str, limit, batched| {
        let prog = load_src(src, model);
        let spock_engine::Seed::Ready { consts, init_states, init_generated } =
            spock_engine::seed(&prog, &Options::default())
        else {
            panic!("unexpected Seed::Done");
        };
        let pp = lower(&prog, &consts, &init_states, 8, 3, false).unwrap();
        assert_eq!(
            pp.layout.total_bits,
            match model {
                "q" => 16,
                "i" => 56,
                _ => 72,
            }
        );
        let states: Vec<_> = init_states.iter().map(|s| pp.layout.pack_state(s).unwrap()).collect();
        let expected = run_packed_cpu(&pp, &states, init_generated, limit);
        let (got, stats) = run_native_gpu(&pp, &states, init_generated, limit).unwrap();
        eprintln!(
            "{model} ({} bits), {got:?}, {} batches, {} ms",
            pp.layout.total_bits, stats.levels, stats.bfs_ms
        );
        assert_eq!(got, expected, "{model}");
        if batched {
            assert!(stats.levels < 1000, "{model} did not batch narrow levels: {stats:?}");
        }
    };
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../redteam/gpu/models/chain_tiers.spock");
    let chains = std::fs::read_to_string(path).unwrap();
    // Two parents each emit 33 candidates after an odd number of batched steps.
    // Repeat just this level with the regular growth path and the right input buffer.
    let widens = chains.replace("require self.c < 20000; any",
        "require self.c < 100; if self.c == 30 { any v in 1..=33 { Self { ..self, c: self.c + v } } } else { any")
        .replace("b: !self.b } } }", "b: !self.b } } } }");
    for m in ["q", "i", "s"] {
        run(&chains, m, None, true);
        run(&chains, m, Some(35), false);
        run(&chains.replace("self.c <= 20000", "self.c < 173"), m, None, false);
        run(&widens, m, None, false);
    }
}

/// The oversized invariant must refuse GPU lowering before an initial state
/// is evaluated. CPU fallback still has to report the first predicate error.
#[test]
fn reject_oversized_invariants_before_seeding() {
    let src = r#"
struct State { x: 0..=2 }
impl State {
    action init() -> State { State { x: 0 } }
    action step(self) -> State { self }
    fn bad(self) -> Bool { 1 / self.x == 0 }
    fn large(self) -> Bool { all n in 0..=70000 { self.x <= n } }
}
model check_it {
    init = State::init;
    next = State::step;
    invariants = [State::bad, State::large];
}"#;
    let program = load_src(src, "check_it");
    let options = Options::default();
    let result = gpu_check(&program, &options, Backend::PackedCpu).unwrap();
    let GpuCheckResult::Ineligible(why) = result else {
        panic!("oversized GPU check: {result:?}");
    };
    assert!(why.to_string().contains("range"), "{why}");
    let report = cpu_check(&program, &options);
    assert!(
        matches!(report.outcome, Outcome::Error { ref message, .. } if message.contains("division by zero")),
        "{:?}",
        report.outcome
    );

    // A successful lowering cannot bypass a fault discovered by the seed.
    let fits = src.replace("70000", "2");
    let program = load_src(&fits, "check_it");
    let result = gpu_check(&program, &options, Backend::PackedCpu).unwrap();
    let GpuCheckResult::Ineligible(why) = result else {
        panic!("missed the bad initial state");
    };
    assert!(why.to_string().contains("initial states"), "{why}");

    let valid = fits
        .replace("x: 0..=2", "x: 0..=12")
        .replace("x: 0 }", "x: 12 }")
        .replace("self.x <= n", "self.x >= n");
    let program = load_src(&valid, "check_it");
    let result = gpu_check(&program, &options, Backend::PackedCpu).unwrap();
    let GpuCheckResult::Checked { report, replayed_on_cpu, .. } = result else {
        panic!("expected a packed check");
    };
    assert!(!replayed_on_cpu);
    assert!(matches!(report.outcome, Outcome::Ok));
    assert_eq!((report.distinct, report.generated, report.depth), (1, 2, 1));
}

/// Skipping liveness still checks the safety conjuncts lowered by the seed.
/// Exercise the packed API without requiring a device or a CLI fallback.
#[test]
fn safety_only_keeps_temporal_invariants_and_step_checks() {
    let src = r#"
struct State { x: 0..=3 }
impl State {
    action init() -> State { State { x: 0 } }
    action step(self) -> State { require self.x < 3; Self { x: self.x + 1 } }
    fn safe() -> Temporal { always(fn(s: State) { s.x != 2 }) }
    fn step_limit() -> Temporal { always(fn(s: State, n: State) { n.x != 2 }) }
    fn err() -> Temporal { always(fn(s: State) { 1 / (2 - s.x) >= 0 }) }
    fn live() -> Temporal { eventually(fn(s: State) { s.x == 3 }) }
    fn mixed() -> Temporal {
        always(fn(s: State) { s.x <= 3 })
        && eventually(fn(s: State) { s.x == 3 })
        && eventually(fn(s: State) { s.x == 2 })
    }
}
model violation { init = State::init; next = State::step; properties = [State::safe, State::live]; deadlock = false; }
model step_bad { init = State::init; next = State::step; properties = [State::step_limit, State::live]; deadlock = false; }
model error { init = State::init; next = State::step; properties = [State::err, State::live]; deadlock = false; }
model passes { init = State::init; next = State::step; properties = [State::mixed]; deadlock = false; }
"#;
    for model in ["violation", "step_bad", "error", "passes"] {
        let program = load_src(src, model);
        let options = Options::exact();
        let result = check_with_options(
            &program,
            &options,
            GpuOptions { skip_liveness: true },
            Backend::PackedCpu,
        )
        .unwrap();
        let GpuCheckResult::Checked { report, replayed_on_cpu, .. } = result else {
            panic!("{model}: {result:?}");
        };
        if model == "passes" {
            assert!(matches!(report.outcome, Outcome::Ok));
            assert!(!replayed_on_cpu);
            assert_eq!(report.unchecked, ["State::mixed"]);
        } else {
            let cpu = cpu_check(&program, &options);
            assert!(!matches!(cpu.outcome, Outcome::Ok));
            assert!(replayed_on_cpu, "{model}");
            assert_eq!(report.outcome, cpu.outcome, "{model}");
            assert_eq!(report.unchecked, ["State::live"]);
        }
    }
}

#[test]
fn generated_state_limit_requires_cpu_enforcement() {
    let program = load_src(
        r#"
struct State { x: 0..=3 }
impl State {
    action init() -> State { State { x: 0 } }
    action step(self) -> State { require self.x < 3; Self { x: self.x + 1 } }
}
model budget { init = State::init; next = State::step; deadlock = false; }
"#,
        "budget",
    );
    let options = Options { max_generated: Some(2), ..Options::exact() };
    let result = gpu_check(&program, &options, Backend::PackedCpu).unwrap();
    assert!(matches!(result, GpuCheckResult::Ineligible(_)));
    let report = cpu_check(&program, &options);
    assert!(
        matches!(report.outcome, Outcome::Error {ref message,..} if message.contains("generated states"))
    );
}

#[test]
fn explicit_memory_budget_requires_a_backend_that_enforces_it() {
    let program = load_spec("hour_clock.spock", Some("hc"));
    let options = Options { max_memory_bytes: Some(1), ..Options::exact() };
    for backend in [Backend::PackedCpu, Backend::Cuda, Backend::Auto] {
        if backend == Backend::Auto && cfg!(target_os = "macos") {
            continue;
        }
        let result = gpu_check(&program, &options, backend).unwrap();
        assert!(matches!(result, GpuCheckResult::Ineligible(_)), "{backend:?}");
    }
}

#[test]
fn automatic_symmetry_uses_the_cpu_orbit_table() {
    let program = load_src(
        r#"
        type Node;
        struct State { active: Set<Node> }
        impl State {
            action init() -> State { State { active: {} } }
            action next(self) -> State { any n: Node { State { active: self.active | {n} } } }
            fn ok(self) -> Bool { self.active.len() <= 4 }
        }
        model m {
            type Node = {n1, n2, n3, n4};
            init = State::init; next = State::next;
            invariants = [State::ok];
        }
    "#,
        "m",
    );
    let options = Options { auto_symmetry: true, max_distinct: Some(5), ..Options::exact() };
    let GpuCheckResult::Ineligible(reason) =
        gpu_check(&program, &options, Backend::PackedCpu).unwrap()
    else {
        panic!("GPU must not count concrete states against an orbit limit");
    };
    assert!(reason.to_string().contains("automatic symmetry"));
    let report = cpu_check(&program, &options);
    assert!(matches!(report.outcome, Outcome::Ok));
    assert_eq!(report.distinct, 5);
}

#[test]
fn parity_repeated_recursive_constant_calls() {
    // A naive tree exceeds the lowering visit budget even though each
    // function takes only twelve distinct argument lists.
    let src = r#"
fn leaves(n: Int) -> Int {
    if n == 0 { 1 } else { leaves(n - 1) + leaves(n - 1) + leaves(n - 1) }
}
fn twice(n: Int) -> Int {
    if n == 0 { 2 } else { twice(n - 1) + twice(n - 1) + twice(n - 1) }
}
struct State { done: Bool }
impl State {
    action init() -> State { State { done: false } }
    action next(self) -> State { State { done: leaves(11) == 177147 && twice(11) == 354294 } }
    fn valid(self) -> Bool { !self.done || leaves(2) == 9 }
}
model m { init = State::init; next = State::next; invariants = [State::valid]; }
"#;
    let (elapsed, reason) = lower_only(src, "m");
    assert!(reason.is_none(), "{reason:?}");
    eprintln!("constant tree lowered in {elapsed:?}");
    assert_parity("recursive constant calls", &load_src(src, "m"));
}

#[test]
fn fairness_extracted_from_a_property_is_not_deferred() {
    let src = r#"
        struct State { x: Int }
        impl State {
            action init() -> State { Self { x: 0 } }
            action next(self) -> State { Self { x: 1 - self.x } }
            fn progress() -> Temporal { eventually(fn(s: State) { s.x == 1 }) }
            fn guarded() -> Temporal { weakly_fair(State::next) ==> State::progress() }
        }
        model declared {
            init = State::init; next = State::next;
            fairness = [weakly_fair(State::next)]; properties = [State::progress];
        }
        model extracted {
            init = State::init; next = State::next;
            properties = [State::guarded];
        }
    "#;
    for (model, deferred) in [("declared", true), ("extracted", false)] {
        let program = load_src(src, model);
        spock_engine::seed_with(&program, &Options::default(), |seed| {
            let spock_engine::RawSeedResult::Ready(raw) = seed else { panic!("no live plan") };
            let packed = spock_gpu::lower::lower_with_total_maps_and_live(
                raw.lowered_program(),
                raw.consts(),
                vec![false],
                8,
                3,
                false,
                raw.live_plan(),
            )
            .unwrap();
            let live = packed.liveness.unwrap();
            let [fair] = &live.parts[0].fair[..] else { panic!("expected one fairness clause") };
            let mask = u32::from(deferred);
            assert_eq!(live.deferred_states, mask << fair.enabled, "{model}");
            assert_eq!(live.deferred_steps, mask << fair.taken, "{model}");
        });
    }
}

#[cfg(any(target_os = "macos", all(target_os = "linux", not(target_env = "musl"))))]
#[cfg_attr(target_os = "linux", ignore = "requires an NVIDIA GPU and CUDA-capable clang++")]
#[test]
fn native_liveness_fairness_demand() {
    // Match the CPU's candidate SCC coverage, including across parts and properties.
    let src = r#"
        struct State { x: Int }
        impl State {
            action init() -> State { Self { x: 0 } }
            action next(self) -> State { any x in 0..=2 { Self { x } } }
            action advance(self) -> State { Self { x: (self.x + 1) % 3 } }
            action reverse(self) -> State { Self { x: (self.x + 2) % 3 } }
            action partial(self) -> State {
                require 1 / self.x == 1;
                Self { x: 0 }
            }
            action reverse_or_partial(self) -> State { any { self.reverse(), self.partial() } }
            action to_two(self) -> State {
                require 1 / (2 - self.x) >= 0;
                Self { x: 2 }
            }
        }
        fn forward() -> Temporal {
            always(eventually(fn(s: State, t: State) { t.x == (s.x + 1) % 3 }))
        }
        fn backward() -> Temporal {
            always(eventually(fn(s: State, t: State) { t.x == (s.x + 2) % 3 }))
        }
        fn twice() -> Temporal { forward() && forward() }
        fn both() -> Temporal { forward() && backward() }
        fn seen_two() -> Temporal { always(eventually(fn(s: State) { s.x == 2 })) }
        fn seen_zero() -> Temporal { always(eventually(fn(s: State) { s.x == 0 })) }
        fn initial() -> Temporal { eventually(fn(s: State) { s.x == 0 }) }
        fn extracted() -> Temporal { weakly_fair(State::to_two) ==> seen_two() }
        model early {
            init = State::init;
            next = State::next;
            fairness = [strongly_fair(State::advance), weakly_fair(State::reverse_or_partial)];
            properties = [twice];
        }
        model late_edge { ..early; properties = [forward, backward]; }
        model late_part { ..early; properties = [both]; }
        model forward_only { ..late_edge; fairness = [strongly_fair(State::advance)]; }
        model states { ..early; fairness = [weakly_fair(State::to_two)]; properties = [seen_two]; }
        model strong { ..states; fairness = [strongly_fair(State::to_two)]; }
        model late_state { ..states; properties = [seen_two, seen_zero]; }
        model none { ..states; properties = [initial]; }
        model formula { ..states; fairness = []; properties = [extracted]; }
    "#;
    let opts = Options { workers: 1, por: false, ..Options::default() };
    let run = |model: &str| {
        let prog = load_src(src, model);
        let cpu = cpu_check(&prog, &opts);
        let GpuCheckResult::Checked { report, replayed_on_cpu, .. } =
            gpu_check(&prog, &opts, Backend::Auto).expect("native liveness")
        else {
            panic!("{model}: expected a native GPU check");
        };
        assert_eq!(report.outcome, cpu.outcome, "{model}");
        assert_eq!(report.unchecked, cpu.unchecked, "{model}");
        assert_eq!(
            (report.distinct, report.generated, report.depth),
            (cpu.distinct, cpu.generated, cpu.depth),
            "{model}"
        );
        assert_eq!(replayed_on_cpu, !matches!(cpu.outcome, Outcome::Ok), "{model}");

        // A false-positive GPU lasso also causes replay, which can mask a missed fault.
        // Check the raw classification in addition to the public report.
        use spock_gpu::{
            eval::PackedOutcome, lower::lower_with_total_maps_and_live, run_native_gpu,
        };
        if !matches!(cpu.outcome, Outcome::Ok) {
            let (mut packed, init, generated) = spock_engine::seed_with(&prog, &opts, |seed| {
                let spock_engine::RawSeedResult::Ready(raw) = seed else {
                    panic!("{model}: missing live seed");
                };
                let packed = lower_with_total_maps_and_live(
                    raw.lowered_program(),
                    raw.consts(),
                    vec![false],
                    6,
                    3,
                    false,
                    raw.live_plan(),
                )
                .expect("lower live model");
                let init: Vec<_> = (0..raw.len())
                    .map(|i| packed.layout.pack_state_raw(&raw, i, &[false]).unwrap())
                    .collect();
                (packed, init, raw.init_generated())
            });
            // With 32 predicates bit 31 is a real value. Set it eagerly:
            // treating it as "ready" would skip the demanded partial labels.
            if matches!(model, "late_state" | "late_edge") {
                let live = packed.liveness.as_mut().unwrap();
                live.state_preds.resize(32, spock_gpu::lower::PExpr::Bool(true));
                live.step_preds.resize(32, spock_gpu::lower::PExpr::Bool(true));
            }
            let (outcome, _) = run_native_gpu(&packed, &init, generated, None).unwrap();
            match cpu.outcome {
                Outcome::Error { .. } => assert_eq!(outcome, PackedOutcome::EvalError, "{model}"),
                Outcome::TemporalViolated { .. } => assert!(
                    matches!(outcome, PackedOutcome::LivenessViolation { .. }),
                    "{model}: {outcome:?}"
                ),
                _ => panic!("{model}: unexpected outcome {:?}", cpu.outcome),
            }
        }

        report
    };

    // !seen_two omits 2. !forward visits all states but only reverse edges and
    // stutters, so reverse_or_partial never needs its second arm from state 0.
    for model in ["none", "states", "strong", "early"] {
        assert_eq!(run(model).outcome, Outcome::Ok, "{model}");
    }
    // New states and new edges between already-seen states must both be checked.
    // Fairness in the formula itself is evaluated with the formula.
    for (model, unchecked, context) in [
        ("late_state", "seen_zero", "the fairness"),
        ("late_edge", "backward", "the fairness"),
        ("late_part", "both", "the fairness"),
        ("formula", "extracted", "extracted"),
    ] {
        let report = run(model);
        assert_eq!(report.unchecked, [unchecked], "{model}");
        let Outcome::Error { message, .. } = report.outcome else {
            panic!("{model}: expected the demanded fairness fault");
        };
        assert_eq!(message, format!("evaluating {context}: division by zero"), "{model}");
    }
    assert!(matches!(
        run("forward_only").outcome,
        Outcome::TemporalViolated { name, .. } if name == "backward"
    ));
}

#[cfg(any(target_os = "macos", all(target_os = "linux", not(target_env = "musl"))))]
#[cfg_attr(target_os = "linux", ignore = "requires an NVIDIA GPU and CUDA-capable clang++")]
#[test]
fn native_liveness_recurrence_respects_fairness_demand() {
    // All states are initial. The only accepting stutter for !stable is
    // at zero, where the non-stuttering action is required for fairness.
    let src = r#"
        struct State { x: 0..4096 }
        impl State {
            action init() -> State { any x in 0..4096 { State { x } } }
            action next(self) -> State { require self.x < 4095; Self { x: self.x + 1 } }
            action partial(self) -> State {
                require 1 / (BAD - self.x) != 0;
                self.next()
            }
            fn good(self) -> Bool { self.x != 0 }
            fn stable() -> Temporal { eventually(always(State::good)) }
        }
        model m {
            init = State::init; next = State::next; deadlock = false;
            fairness = [weakly_fair(State::partial)]; properties = [State::stable];
        }
    "#;
    let opts = Options { workers: 1, por: false, ..Options::default() };
    for bad in ["1", "0"] {
        let p = load_src(&src.replace("BAD", bad), "m");
        let cpu = cpu_check(&p, &opts);
        if bad == "1" {
            assert_eq!(cpu.outcome, Outcome::Ok);
        } else {
            assert!(matches!(cpu.outcome, Outcome::Error { .. }));
        }
        let GpuCheckResult::Checked { report, replayed_on_cpu, .. } =
            gpu_check(&p, &opts, Backend::Auto).unwrap()
        else {
            panic!("expected native liveness")
        };
        assert_eq!(report.outcome, cpu.outcome);
        assert_eq!(replayed_on_cpu, bad == "0");
    }
}

/// A non-tail action bind evaluates its yielded state before the caller's
/// next guard, even when the caller drops the state. A disabled callee still
/// skips the update. Cover both top-level and nested symbolic binds.
#[test]
fn parity_dropped_action_result_preserves_errors_before_later_guards() {
    let source = r#"
struct State { i: 0..=1, s: Seq<0..=1> }
impl State {
    action init() -> State { State { i: 1, s: [0] } }
    action bad(self) -> State { Self { ..self, s: self.s.update(self.i, 1) } }
    action direct(self) -> State { let _ = self.bad(); require false; self }
    action nested(self) -> State { let _ = self.direct(); self }
    action disabled(self) -> State { require self.i == 0; self.bad() }
    action safe(self) -> State { let _ = self.disabled(); self }
}
model direct { init = State::init; next = State::direct; deadlock = false; }
model nested { init = State::init; next = State::nested; deadlock = false; }
model safe { init = State::init; next = State::safe; deadlock = false; }
"#;
    for m in ["direct", "nested", "safe"] {
        let prog = load_src(source, m);
        let cpu = cpu_check(&prog, &Options::exact());
        if m == "safe" {
            assert_eq!(cpu.outcome, Outcome::Ok);
        } else {
            assert!(
                matches!(&cpu.outcome, Outcome::Error { message, .. }
                    if message.contains("index 1 is out of range for a sequence of length 1")),
                "{m}: {:?}",
                cpu.outcome
            );
        }
        assert_parity(m, &prog);
    }
}
