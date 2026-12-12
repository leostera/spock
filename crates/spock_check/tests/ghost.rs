//! End-to-end tests for `#field` ghost fields, non-interference enforcement,
//! explicit `#` syntax, and trace checking with unobserved ghost fields.

use spock_engine::{Options, Outcome, check};
use spock_ir::Program;

fn load(source: &str, model: &str) -> Program {
    spock_types::load("ghost.spock", source, Some(model))
        .unwrap_or_else(|d| panic!("{}", d.render("ghost.spock", source)))
}

fn check_ok(source: &str, model: &str) -> spock_engine::Report {
    let program = load(source, model);
    let report = check(&program, &Options { workers: 1, progress: false, ..Options::default() });
    assert_eq!(report.outcome, Outcome::Ok, "unexpected outcome: {report:?}");
    report
}

fn type_error(source: &str) -> String {
    match spock_types::load("ghost.spock", source, Some("M")) {
        Ok(_) => panic!("expected type error, but spec succeeded"),
        Err(d) => d.message,
    }
}

#[test]
fn ghost_fields_history_invariants_shorthand_and_destructuring() {
    let src = r#"
struct Bank {
    bal: Int,
    #total_deposited: Int,
    #ops: Int,
}

fn next_ops(b: Bank) -> Int {
    b.#ops + 1
}

impl Bank {
    action init() -> Bank {
        Bank { bal: 0, #total_deposited: 0, #ops: 0 }
    }

    action deposit(self, amt: Int) -> Bank {
        require self.bal + amt <= 6;
        let ops = next_ops(self);
        Bank {
            bal: self.bal + amt,
            #total_deposited: self.#total_deposited + amt,
            #ops,
        }
    }

    action withdraw(self, amt: Int) -> Bank {
        require self.bal >= amt;
        let ops = self.#ops + 1;
        Bank { ..self, bal: self.bal - amt, #ops }
    }

    action step(self) -> Bank {
        require self.bal < 4;
        any {
            self.deposit(2),
            self.withdraw(1),
        }
    }

    fn bounded_ops(self) -> Bool {
        self.#ops <= 3
    }

    fn conservation(self) -> Bool {
        let Bank { bal, #total_deposited, #ops } = self;
        bal >= 0 && bal <= total_deposited && ops >= 0
    }
}

model M {
    init = Bank::init;
    next = Bank::step;
    deadlock = false;
    constraints = [Bank::bounded_ops];
    invariants = [Bank::conservation];
}
"#;
    let report = check_ok(src, "M");
    assert!(report.distinct > 1);
}

#[test]
fn ghost_noninterference_rejects_guards_branches_and_observable_writes() {
    // 1. Guard depending on ghost field.
    let guard_leak = r#"
struct S { x: Int, #g: Int }
impl S {
    action init() -> S { S { x: 0, #g: 0 } }
    action step(self) -> S {
        require self.#g < 5;
        S { x: self.x + 1, #g: self.#g + 1 }
    }
}
model M { init = S::init; next = S::step; }
"#;
    let err = type_error(guard_leak);
    assert!(err.contains("ghost `#field`"), "got: {err}");

    // 2. Direct write of ghost field into non-ghost field.
    let field_leak = r#"
struct S { x: Int, #g: Int }
impl S {
    action init() -> S { S { x: 0, #g: 0 } }
    action step(self) -> S {
        S { x: self.#g, #g: self.#g + 1 }
    }
}
model M { init = S::init; next = S::step; }
"#;
    let err = type_error(field_leak);
    assert!(err.contains("non-ghost field `x`"), "got: {err}");

    // 3. Indirect write via `let` and destructuring.
    let let_leak = r#"
struct S { x: Int, #g: Int }
impl S {
    action init() -> S { S { x: 0, #g: 0 } }
    action step(self) -> S {
        let S { #g, .. } = self;
        S { ..self, x: g }
    }
}
model M { init = S::init; next = S::step; }
"#;
    let err = type_error(let_leak);
    assert!(err.contains("ghost `#field`"), "got: {err}");

    // 4. Indirect flow via pure helper fn.
    let fn_leak = r#"
struct S { x: Int, #g: Int }
fn read_g(s: S) -> Int { s.#g }
impl S {
    action init() -> S { S { x: 0, #g: 0 } }
    action step(self) -> S {
        S { ..self, x: read_g(self) }
    }
}
model M { init = S::init; next = S::step; }
"#;
    let err = type_error(fn_leak);
    assert!(err.contains("ghost `#field`"), "got: {err}");

    // 5. Action `if` branch depending on ghost field.
    let if_leak = r#"
struct S { x: Int, #g: Int }
impl S {
    action init() -> S { S { x: 0, #g: 0 } }
    action step(self) -> S {
        if self.#g == 0 {
            S { x: 1, #g: 1 }
        } else {
            S { x: 2, #g: 2 }
        }
    }
}
model M { init = S::init; next = S::step; }
"#;
    let err = type_error(if_leak);
    assert!(err.contains("ghost `#field`"), "got: {err}");
}

#[test]
fn ghost_field_explicit_hash_and_duplicate_diagnostics() {
    let missing_hash = r#"
struct S { x: Int, #g: Int }
impl S {
    action init() -> S { S { x: 0, #g: 0 } }
    action step(self) -> S { self }
    fn ok(self) -> Bool { self.g == 0 }
}
model M { init = S::init; next = S::step; invariants = [S::ok]; }
"#;
    let err = type_error(missing_hash);
    assert!(err.contains("ghost field `#g`"), "got: {err}");

    let extra_hash = r#"
struct S { x: Int, #g: Int }
impl S {
    action init() -> S { S { x: 0, #g: 0 } }
    action step(self) -> S { self }
    fn ok(self) -> Bool { self.#x == 0 }
}
model M { init = S::init; next = S::step; invariants = [S::ok]; }
"#;
    let err = type_error(extra_hash);
    assert!(err.contains("not a ghost field"), "got: {err}");

    let dup = r#"
struct S { x: Int, #x: Int }
impl S {
    action init() -> S { S { x: 0, #x: 0 } }
    action step(self) -> S { self }
}
model M { init = S::init; next = S::step; }
"#;
    let err = type_error(dup);
    assert!(err.contains("both `x` and `#x`"), "got: {err}");
}

#[test]
fn trace_checking_evolves_omitted_ghost_fields() {
    let src = r#"
struct Bank {
    bal: Int,
    #total_deposited: Int,
}

impl Bank {
    action init() -> Bank { Bank { bal: 0, #total_deposited: 0 } }

    action deposit(self, amt: Int) -> Bank {
        Bank { bal: self.bal + amt, #total_deposited: self.#total_deposited + amt }
    }

    action withdraw(self, amt: Int) -> Bank {
        require self.bal >= amt;
        Bank { ..self, bal: self.bal - amt }
    }

    action step(self) -> Bank {
        any amt in {1, 2, 5} {
            any {
                self.deposit(amt),
                self.withdraw(amt),
            }
        }
    }

    fn conservation(self) -> Bool {
        self.bal <= self.#total_deposited
    }
}

model M {
    init = Bank::init;
    next = Bank::step;
    invariants = [Bank::conservation];
}
"#;
    let program = load(src, "M");
    // Trace observes ONLY `bal` (no `#total_deposited` anywhere in the trace).
    let trace_json = concat!(
        r#"{"state": {"bal": 0}}"#,
        "\n",
        r#"{"action": "deposit", "args": [5], "state": {"bal": 5}}"#,
        "\n",
        r#"{"action": "withdraw", "args": [2], "state": {"bal": 3}}"#,
        "\n",
    );
    let trace = spock_types::trace(&program, "t.jsonl", trace_json).expect("trace parse");
    let report = spock_engine::validate(&program, &trace, &spock_engine::trace::Options::default());
    match report.outcome {
        spock_engine::trace::Outcome::Matches { behavior } => {
            let last = behavior.last().expect("final state");
            // Fields: [bal, #total_deposited] => [3, 5] evolved automatically!
            assert_eq!(last.state.fields, vec![spock_ir::Value::Int(3), spock_ir::Value::Int(5)]);
        }
        other => panic!("expected trace Matches, got: {other:?}"),
    }
}

#[test]
fn ghost_noninterference_blocks_closures_fn_refs_and_hofs() {
    let closure_leak = r#"
struct S { x: Int, #g: Int }
impl S {
    action init() -> S { S { x: 0, #g: 0 } }
    action step(self) -> S {
        let f: fn(Int) -> Int = fn(k) { k + self.#g };
        S { x: f(1), #g: self.#g + 1 }
    }
}
model M { init = S::init; next = S::step; }
"#;
    assert!(type_error(closure_leak).contains("ghost"));

    let stored_closure_leak = r#"
struct S { f: fn(Int) -> Int, #g: Int }
impl S {
    action init() -> S { S { f: fn(k) { k }, #g: 0 } }
    action step(self) -> S { S { f: fn(k) { k + self.#g }, #g: 1 } }
}
model M { init = S::init; next = S::step; }
"#;
    assert!(type_error(stored_closure_leak).contains("ghost"));

    let fn_ref_leak = r#"
struct S { x: Int, #g: Int }
fn read_g(s: S) -> Int { s.#g }
impl S {
    action init() -> S { S { x: 0, #g: 0 } }
    action step(self) -> S {
        let f: fn(S) -> Int = read_g;
        S { x: f(self), #g: self.#g + 1 }
    }
}
model M { init = S::init; next = S::step; }
"#;
    assert!(type_error(fn_ref_leak).contains("ghost"));

    let hof_map_leak = r#"
struct S { xs: Set<Int>, #g: Int }
impl S {
    action init() -> S { S { xs: {}, #g: 0 } }
    action step(self) -> S { S { xs: {0}.map(fn(k) { k + self.#g }), #g: 1 } }
}
model M { init = S::init; next = S::step; }
"#;
    assert!(type_error(hof_map_leak).contains("ghost"));
}

#[test]
fn ghost_noninterference_blocks_set_map_choose_and_elements_on_ghost_structs() {
    let set_dedup = r#"
struct Inner { a: Int, #h: Int }
struct S { x: Int, #g: Int }
impl S {
    action init() -> S { S { x: 0, #g: 0 } }
    action step(self) -> S {
        let s = { Inner { a: 0, #h: 0 }, Inner { a: 0, #h: self.#g } };
        S { x: s.len(), #g: self.#g + 1 }
    }
}
model M { init = S::init; next = S::step; }
"#;
    assert!(type_error(set_dedup).contains("ghost"));

    let set_in = r#"
struct Inner { a: Int, #h: Int }
struct S { x: Int, inner: Inner }
impl S {
    action init() -> S { S { x: 0, inner: Inner { a: 0, #h: 0 } } }
    action step(self) -> S {
        let hit = Inner { a: 0, #h: 0 } in { self.inner };
        S { x: if hit { 1 } else { 2 }, inner: Inner { a: 0, #h: self.inner.#h + 1 } }
    }
}
model M { init = S::init; next = S::step; }
"#;
    assert!(type_error(set_in).contains("ghost"));

    let map_key = r#"
struct K { a: Int, #h: Int }
struct S { x: Int, #g: Int }
impl S {
    action init() -> S { S { x: 0, #g: 0 } }
    action step(self) -> S {
        let m = { K { a: 0, #h: 0 } -> 1, K { a: 0, #h: 1 } -> 2 };
        S { x: m[K { a: 0, #h: self.#g }], #g: 1 }
    }
}
model M { init = S::init; next = S::step; }
"#;
    assert!(type_error(map_key).contains("ghost"));

    let seq_elements = r#"
struct Inner { a: Int, #h: Int }
struct S { x: Int, log: Seq<Inner>, #g: Int }
impl S {
    action init() -> S { S { x: 0, log: [Inner { a: 0, #h: 0 }], #g: 0 } }
    action step(self) -> S { S { x: self.log.elements().len(), log: self.log, #g: self.#g + 1 } }
}
model M { init = S::init; next = S::step; }
"#;
    assert!(type_error(seq_elements).contains("ghost"));
}

#[test]
fn ghost_noninterference_allows_clean_closure_alongside_invariant_ghost_closure() {
    let src = r#"
struct Inner { a: Int, #h: Int }
struct S { x: Int, log: Seq<Inner>, #g: Int }
impl S {
    action init() -> S { S { x: 0, log: [Inner { a: 1, #h: 0 }], #g: 0 } }
    action step(self) -> S {
        require self.x < 2;
        let f: fn(Int) -> Int = fn(k) { k + 1 };
        S {
            x: f(self.x),
            log: self.log.push(Inner { a: self.log[0].a, #h: self.#g }),
            #g: self.#g + 1,
        }
    }
    fn ok(self) -> Bool {
        let h: fn(Int) -> Int = fn(k) { k + self.#g };
        h(0) == self.x && self.log.len() == self.x + 1
    }
}
model M { init = S::init; next = S::step; invariants = [S::ok]; deadlock = false; }
"#;
    let report = check_ok(src, "M");
    assert_eq!(report.distinct, 3);
}

#[test]
fn ghost_fields_roundtrip_in_json_and_text_traces() {
    let src = r#"
struct Inner { v: Int, #ig: Int }
struct S { m: Map<Rational, Int>, inner: Inner, #g: Int }
impl S {
    action init() -> S {
        S { m: { Rational::new(1, 3) -> 1 }, inner: Inner { v: 0, #ig: 10 }, #g: 0 }
    }
    action step(self) -> S {
        S {
            m: self.m.update(Rational::new(1, 3), 2),
            inner: Inner { v: 1, #ig: 20 },
            #g: self.#g + 1,
        }
    }
    fn ok(self) -> Bool { self.#g < 1 }
}
model M { init = S::init; next = S::step; invariants = [S::ok]; }
"#;
    let p = load(src, "M");
    let jsonl = concat!(
        "{\"state\": {\"m\": [[\"1/3\", 1]], \"inner\": {\"v\": 0, \"#ig\": 10}, \"#g\": 0}}\n",
        "{\"action\": \"step\", \"state\": {\"m[1/3]\": 2, \"inner.#ig\": 20, \"#g\": 1}}\n",
    );
    let jtrace = spock_types::trace(&p, "g.jsonl", jsonl).expect("json trace parses");
    let jrep = spock_engine::validate(&p, &jtrace, &spock_engine::trace::Options::default());
    assert!(
        matches!(jrep.outcome, spock_engine::trace::Outcome::InvariantViolated { .. }),
        "expected invariant violation for json ghost trace, got: {:?}",
        jrep.outcome
    );
    let text = "S::init\n  m = {1/3 -> 1}\n  inner = Inner { v: 0, #ig: 10 }\n  #g = 0\nS::step\n  m[1/3] = 2\n  inner.v = 1\n  inner.#ig = 20\n  #g = 1\n";
    let ttrace = spock_types::trace(&p, "g.trace", text).expect("text trace parses");
    let trep = spock_engine::validate(&p, &ttrace, &spock_engine::trace::Options::default());
    assert!(
        matches!(trep.outcome, spock_engine::trace::Outcome::InvariantViolated { .. }),
        "expected invariant violation for text ghost trace, got: {:?}",
        trep.outcome
    );
}
