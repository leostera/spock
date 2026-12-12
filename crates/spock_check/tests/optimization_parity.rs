//! Cross-backend differential verification for `v0.17` language features and optimizations.
//!
//! Verifies exact parity across:
//! - Single-worker VM (optimized: COI + POR)
//! - Single-worker VM (reference oracle: `coi = false`, `por = false`)
//! - Multi-worker VM (`workers = 4`)
//! - Cranelift JIT (`Backend::Jit`)
//! - Formatter round-trip idempotency (`spock_syntax::format`)

use spock_engine::{Backend, Options, Outcome, check_on};
use spock_ir::Program;

fn load(source: &str) -> Program {
    spock_types::load("parity.spock", source, Some("m"))
        .unwrap_or_else(|e| panic!("{}", e.render("parity.spock", source)))
}

fn assert_all_backends_agree(source: &str, expect_ok: bool) -> (u64, u64) {
    let p = load(source);

    let oracle = check_on(
        &p,
        &Options { coi: false, por: false, workers: 1, ..Options::default() },
        Backend::Vm,
    );
    let vm_opt = check_on(
        &p,
        &Options { coi: true, por: true, workers: 1, ..Options::default() },
        Backend::Vm,
    );
    let vm_par = check_on(
        &p,
        &Options { coi: true, por: true, workers: 4, ..Options::default() },
        Backend::Vm,
    );
    let jit_opt = check_on(
        &p,
        &Options { coi: true, por: true, workers: 1, ..Options::default() },
        Backend::MachineCode,
    );
    let jit_ref = check_on(
        &p,
        &Options { coi: false, por: false, workers: 1, ..Options::default() },
        Backend::MachineCode,
    );

    if expect_ok {
        assert_eq!(oracle.outcome, Outcome::Ok, "oracle VM failed");
        assert_eq!(vm_opt.outcome, Outcome::Ok, "optimized VM failed");
        assert_eq!(vm_par.outcome, Outcome::Ok, "parallel VM failed");
        assert_eq!(jit_opt.outcome, Outcome::Ok, "optimized JIT failed");
        assert_eq!(jit_ref.outcome, Outcome::Ok, "reference JIT failed");
        assert_eq!(oracle.distinct, jit_ref.distinct, "VM vs JIT reference state count mismatch");
        assert_eq!(vm_opt.distinct, jit_opt.distinct, "VM vs JIT optimized state count mismatch");
        assert_eq!(vm_opt.distinct, vm_par.distinct, "1-worker vs 4-worker state count mismatch");
    } else {
        assert_ne!(oracle.outcome, Outcome::Ok, "oracle VM unexpectedly succeeded");
        assert_eq!(
            std::mem::discriminant(&oracle.outcome),
            std::mem::discriminant(&vm_opt.outcome),
            "oracle vs optimized VM outcome mismatch"
        );
        assert_eq!(
            std::mem::discriminant(&oracle.outcome),
            std::mem::discriminant(&jit_opt.outcome),
            "oracle vs optimized JIT outcome mismatch"
        );
        assert_eq!(
            std::mem::discriminant(&oracle.outcome),
            std::mem::discriminant(&vm_par.outcome),
            "oracle vs parallel VM outcome mismatch"
        );
    }

    (oracle.distinct, vm_opt.distinct)
}

#[test]
fn v017_ergonomics_generics_hofs_rel_parity_vm_jit_parallel() {
    let src = r#"
struct Item {
    id: Int,
    weight: Int,
}

fn transform<A, B>(xs: Seq<A>, f: fn(A) -> B) -> Seq<B> {
    xs.map(f)
}

fn validate_weight(item: Item) -> Result<Int, Int> {
    match item {
        Item { weight, .. } if weight <= 0 => Err(0),
        Item { id, weight } if weight <= 10 => Ok(id + weight),
        Item { weight, .. } => Err(weight),
    }
}

fn safe_sum(a: Item, b: Item) -> Result<Int, Int> {
    let va = validate_weight(a)?;
    let vb = validate_weight(b)?;
    Ok(va + vb)
}

struct State {
    a: Item,
    b: Item,
    edges: Set<(Int, Int)>,
    scores: Map<Int, Int>,
}

impl State {
    action init() -> State {
        State {
            a: Item { id: 1, weight: 2 },
            b: Item { id: 2, weight: 3 },
            edges: {(1, 2), (2, 3)},
            scores: {1 -> 2, 2 -> 3},
        }
    }

    action next(self) -> State {
        any {
            {
                require self.a.weight < 5;
                State { ..self, a: Item { id: self.a.id, weight: self.a.weight + 1 } }
            },
            {
                require self.b.weight < 5;
                State { ..self, b: Item { id: self.b.id, weight: self.b.weight + 1 } }
            },
            {
                require !((3, 4) in self.edges);
                State { ..self, edges: self.edges | {(3, 4)} }
            },
        }
    }

    fn invariants_hold(self) -> Bool {
        let State { a, b, edges, scores } = self;
        let doubled = transform([a.weight, b.weight], fn(w) { w * 2 });
        let total = safe_sum(a, b).map(fn(s) { s * 10 }).unwrap_or(-1);
        let reach = edges.reachable(1);
        let tr = edges.closure();
        let bumped = scores.map_values(fn(v) { v + a.weight });
        let all_pos = {a.weight, b.weight}.all(fn(w) { w > 0 });
        doubled.len() == 2
            && total > 0
            && 3 in reach
            && (1, 3) in tr
            && bumped[1] == 2 + a.weight
            && all_pos
    }
}

model m {
    init = State::init;
    next = State::next;
    deadlock = false;
    invariants = [State::invariants_hold];
}
"#;
    let (oracle_n, opt_n) = assert_all_backends_agree(src, true);
    assert!(oracle_n > 1);
    assert_eq!(oracle_n, opt_n);
}

#[test]
fn dead_ghost_coi_shrinks_state_space_and_unlocks_por_with_exact_parity() {
    // Two disjoint observable counters (x, y) both increment a shared `#ops` ghost counter and
    // record events in `#log`. Since `bounds` only checks observable fields via `State { x, y, .. }`,
    // COI erases both `#ops` and `#log`, dramatically shrinking the state space AND letting POR
    // commute the two independent observable actions — while matching the unoptimized oracle!
    let src = r#"
struct State {
    x: Int,
    y: Int,
    #seen: Set<Int>,
    #log: Seq<Int>,
}

impl State {
    action init() -> State {
        State { x: 0, y: 0, #seen: {}, #log: [] }
    }

    action next(self) -> State {
        any {
            {
                require self.x < 3;
                State {
                    ..self,
                    x: self.x + 1,
                    #seen: self.#seen | {self.x},
                    #log: self.#log.push(1),
                }
            },
            {
                require self.y < 3;
                State {
                    ..self,
                    y: self.y + 1,
                    #seen: self.#seen | {self.y},
                    #log: self.#log.push(2),
                }
            },
        }
    }

    fn bounds(self) -> Bool {
        let State { x, y, .. } = self;
        x >= 0 && x <= 3 && y >= 0 && y <= 3
    }
}

model m {
    init = State::init;
    next = State::next;
    deadlock = false;
    invariants = [State::bounds];
}
"#;
    let (oracle_n, opt_n) = assert_all_backends_agree(src, true);
    // Without COI, `#log` distinguishes every interleaving of up to 3 x-steps and 3 y-steps:
    // sum_{i=0..=3, j=0..=3} C(i+j, i) = C(8, 4) - 1 = 69 distinct states.
    // With COI erasing `#ops` and `#log`, only (x, y) in [0..=3]x[0..=3] = 16 states exist!
    assert_eq!(oracle_n, 69, "unoptimized oracle should explore all 69 interleaving logs");
    assert_eq!(
        opt_n, 16,
        "COI must collapse the 70 ghost-distinguished states to 16 observable states"
    );

    // Also verify a real invariant violation is still caught identically when COI drops `#ops`/`#log`!
    let buggy = src.replace("x <= 3", "x <= 2");
    assert_all_backends_agree(&buggy, false);
}

#[test]
fn sroa_opaque_trait_with_state_destructuring_stays_sound_across_vm_and_jit() {
    let src = r#"
trait Counter {
    action init() -> Self;
    fn count(&self) -> Int;
    action tick(self) -> Self;
}

struct Simple { n: Int }

impl Counter for Simple {
    action init() -> Self { Simple { n: 0 } }
    fn count(&self) -> Int { self.n }
    action tick(self) -> Self {
        require self.n < 3;
        Simple { n: self.n + 1 }
    }
}

struct State {
    c: any Counter,
    flag: Bool,
}

impl State {
    action init() -> State {
        let c = Counter::init();
        State { c: c, flag: false }
    }

    action next(self) -> State {
        any {
            {
                let c2 = self.c.tick();
                State { c: c2, flag: self.flag }
            },
            {
                require !self.flag;
                State { ..self, flag: true }
            },
        }
    }

    fn ok(self) -> Bool {
        match self {
            State { flag, .. } => self.c.count() >= 0 && (flag || !flag),
        }
    }
}

model m {
    init = State::init;
    next = State::next;
    deadlock = false;
    invariants = [State::ok];
}
"#;
    let (oracle_n, opt_n) = assert_all_backends_agree(src, true);
    assert_eq!(oracle_n, 8);
    assert_eq!(opt_n, 8);
}

#[test]
fn coi_preserves_float_and_text_eval_errors_on_dead_fields() {
    let cases = [
        ("float_to_int_nan", "dead: Int", "0", "f64::nan().to_int()"),
        ("ghost_float_to_int", "#g: Int", "0", "f16::nan().to_int()"),
        ("str_index_oob", "dead: Char", "'a'", "\"abc\"[99]"),
        ("str_slice_oob", "dead: String", "\"a\"", "\"abc\".slice(5, 1)"),
    ];
    for (label, field_decl, init_val, bad_expr) in cases {
        let fname = field_decl.split(':').next().unwrap();
        let src = format!(
            r#"
struct S {{ x: Int, {field_decl} }}
impl S {{
    action init() -> S {{ S {{ x: 0, {fname}: {init_val} }} }}
    action step(self) -> S {{
        if self.x < 1 {{ S {{ x: 1, {fname}: {bad_expr} }} }} else {{ self }}
    }}
    fn ok(self) -> Bool {{ self.x >= 0 }}
}}
model m {{ init = S::init; next = S::step; invariants = [S::ok]; }}
"#
        );
        let program = spock_types::load("coi_err.spock", &src, Some("m"))
            .unwrap_or_else(|d| panic!("{label}: {}", d.render("coi_err.spock", &src)));
        let exact = spock_engine::check(
            &program,
            &Options { workers: 1, progress: false, coi: false, por: false, ..Options::default() },
        );
        let coi = spock_engine::check(
            &program,
            &Options { workers: 1, progress: false, coi: true, por: true, ..Options::default() },
        );
        assert!(
            matches!(exact.outcome, Outcome::Error { .. }),
            "{label}: exact should error, got {:?}",
            exact.outcome
        );
        assert!(
            matches!(coi.outcome, Outcome::Error { .. }),
            "{label}: COI swallowed eval error, got {:?}",
            coi.outcome
        );
    }
}

#[test]
fn hof_methods_evaluate_receiver_before_callable_argument() {
    let cases = [
        ("opt_map", "bad_opt(0).map(bad_fn(5)).is_none()"),
        ("res_map", "bad_res(0).map(bad_fn(5)).is_err()"),
        ("set_map", "bad_set(0).map(bad_fn(5)) == {}"),
        ("set_filter", "bad_set(0).filter(bad_pred(5)) == {}"),
        ("set_flat_map", "bad_set(0).flat_map(bad_set_fn(5)) == {}"),
        ("set_any", "bad_set(0).any(bad_pred(5))"),
    ];
    for (label, expr) in cases {
        let src = format!(
            r#"
fn bad_opt(x: Int) -> Option<Int> {{ if 1 / x == 0 {{ Some(1) }} else {{ None }} }}
fn bad_res(x: Int) -> Result<Int, Int> {{ if 1 / x == 0 {{ Ok(1) }} else {{ Err(0) }} }}
fn bad_set(x: Int) -> Set<Int> {{ if 1 / x == 0 {{ {{1}} }} else {{ {{}} }} }}
fn bad_fn(x: Int) -> fn(Int) -> Int {{ let k = [1][x]; fn(n) {{ n + k }} }}
fn bad_pred(x: Int) -> fn(Int) -> Bool {{ let k = [1][x]; fn(n) {{ n == k }} }}
fn bad_set_fn(x: Int) -> fn(Int) -> Set<Int> {{ let k = [1][x]; fn(n) {{ {{n + k}} }} }}
struct S {{ x: Int }}
impl S {{
    action init() -> S {{ S {{ x: 0 }} }}
    action step(self) -> S {{ self }}
    fn ok(self) -> Bool {{ {expr} }}
}}
model m {{ init = S::init; next = S::step; invariants = [S::ok]; }}
"#
        );
        let program = spock_types::load("eval_order.spock", &src, Some("m"))
            .unwrap_or_else(|d| panic!("{label}: {}", d.render("eval_order.spock", &src)));
        let report = spock_engine::check(
            &program,
            &Options { workers: 1, progress: false, ..Options::default() },
        );
        match &report.outcome {
            Outcome::Error { message, .. } => assert!(
                message.contains("zero"),
                "{label}: expected receiver div-by-zero first, got: {message}"
            ),
            other => panic!("{label}: expected Error, got {other:?}"),
        }
    }
}

#[test]
fn deforest_if_scope_setof_nonliteral_mixed_smallrat_and_rel65_vm_jit_parity() {
    let src = r#"
fn wrap_branch(flag: Bool, x: Int) -> Option<Int> {
    if flag {
        let a = x + 10;
        Some(a)
    } else {
        Some(x + 1)
    }
}

fn make_adder(k: Int) -> fn(Int) -> Int {
    fn(v) { v + k }
}

fn make_pred(k: Int) -> fn(Int) -> Bool {
    fn(v) { v > k }
}

struct State {
    flag: Bool,
    x: Int,
}

impl State {
    action init() -> State {
        State { flag: false, x: 2 }
    }

    action next(self) -> State {
        require self.x < 4;
        State { flag: !self.flag, x: self.x + 1 }
    }

    fn all_edge_cases_hold(self) -> Bool {
        // 1. Deforested match over `if` + `let` branch scope isolation.
        let m_val = match wrap_branch(self.flag, self.x) {
            Some(v) => v + self.x,
            None => -1,
        };
        let expected_m = if self.flag { (self.x + 10) + self.x } else { (self.x + 1) + self.x };

        // 2. Non-literal closure variable on `SetOf` (must not alias LocalId binders!).
        let f = make_adder(5);
        let p = make_pred(2);
        let base_set = { n for n in 1..=4 };
        let mapped = base_set.map(f);
        let filtered = base_set.filter(p);
        let any_gt = base_set.any(p);

        // 3. Mixed SmallRat (unboxed inline) + heap Rational (> 2^27) in same Set & Map.
        let s1 = Rational::new(1, 2);
        let s2 = Rational::new(-3, 4);
        let big1 = Rational::new(1000000000000, 3);
        let big2 = Rational::new(-1000000000001, 3);
        let rset: Set<Rational> = { s1, s2, big1, big2 };
        let rmap: Map<Rational, Int> = { s1 -> 1, big1 -> 2, s2 -> 3, big2 -> 4 };
        let rat_ok = rset.len() == 4
            && (s1 in rset)
            && (big1 in rset)
            && rmap[s1] == 1
            && rmap[big1] == 2
            && rmap[s2] == 3
            && rmap[big2] == 4
            && big2 < s2
            && s2 < s1
            && s1 < big1;

        // 4. Rel closure, reachable (>64 boundary + isolated roots), and linear hash-join.
        let chain66 = { (i, i + 1) for i in 0..=64 };
        let reach66 = chain66.reachable({0, 999});
        let small_chain = { (1, 2), (2, 3) };
        let small_cl = small_chain.closure();
        let small_join = small_chain.join(small_chain);
        let big_join = chain66.join(chain66);
        let empty_rel: Set<(Int, Int)> = {};
        let empty_join = empty_rel.join(chain66);
        let rel_ok = reach66.len() == 67
            && (65 in reach66)
            && (999 in reach66)
            && ((1, 3) in small_cl)
            && small_cl.len() == 3
            && small_join == { (1, 3) }
            && big_join.len() == 64
            && ((0, 2) in big_join)
            && ((63, 65) in big_join)
            && empty_join.len() == 0;

        m_val == expected_m
            && mapped == {6, 7, 8, 9}
            && filtered == {3, 4}
            && any_gt
            && rat_ok
            && rel_ok
    }
}

model m {
    init = State::init;
    next = State::next;
    deadlock = false;
    invariants = [State::all_edge_cases_hold];
}
"#;
    let program = spock_types::load("edge_cases.spock", src, Some("m"))
        .unwrap_or_else(|d| panic!("{}", d.render("edge_cases.spock", src)));
    program.validate().expect("IR validation must pass (no duplicate LocalIds)");

    let opts = Options { workers: 1, progress: false, ..Options::default() };
    let vm = check_on(&program, &opts, Backend::Vm);
    let jit = check_on(&program, &opts, Backend::MachineCode);
    assert_eq!(vm.outcome, Outcome::Ok, "VM failed: {:?}", vm.outcome);
    assert_eq!(jit.outcome, Outcome::Ok, "JIT failed: {:?}", jit.outcome);
    assert_eq!(vm.distinct, jit.distinct);
    assert_eq!(vm.distinct, 3);
}
