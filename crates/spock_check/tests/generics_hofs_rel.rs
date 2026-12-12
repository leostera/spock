//! End-to-end tests for generic `fn`s, built-in collection / Option / Result HOFs,
//! and relational / transitive-closure operations on `Set<(A, B)>`.

use spock_engine::{Options, Outcome, check};
use spock_ir::Program;

fn load(source: &str, model: &str) -> Program {
    spock_types::load("generics_hofs_rel.spock", source, Some(model))
        .unwrap_or_else(|d| panic!("{}", d.render("generics_hofs_rel.spock", source)))
}

fn check_ok(source: &str, model: &str) -> spock_engine::Report {
    let program = load(source, model);
    let report = check(&program, &Options { workers: 1, progress: false, ..Options::default() });
    assert_eq!(report.outcome, Outcome::Ok, "unexpected outcome: {report:?}");
    report
}

fn type_error(source: &str) -> String {
    let full = format!(
        "{source}\nstruct __D {{ v: Int }}\nimpl __D {{ action init() -> __D {{ __D {{ v: 0 }} }} action step(self) -> __D {{ self }} }}\nmodel __M {{ init = __D::init; next = __D::step; }}\n"
    );
    match spock_types::load("generics_hofs_rel.spock", &full, Some("__M")) {
        Ok(_) => panic!("expected type error, but spec succeeded"),
        Err(d) => d.message,
    }
}

#[test]
fn generic_fns_inference_turbofish_recursion_and_first_class_values() {
    let src = r#"
fn id<T>(x: T) -> T { x }

fn swap<A, B>(p: (A, B)) -> (B, A) {
    let (a, b) = p;
    (b, a)
}

fn map_seq<A, B>(xs: Seq<A>, f: fn(A) -> B) -> Seq<B> {
    if xs.len() == 0 {
        []
    } else {
        [f(xs.head())] ++ map_seq(xs.tail(), f)
    }
}

fn double(x: Int) -> Int { x * 2 }

fn apply_int(f: fn(Int) -> Int, x: Int) -> Int { f(x) }

fn unwrap_pair<A, B, E>(a: Result<A, E>, b: Result<B, E>) -> Result<(A, B), E> {
    Ok((a?, b?))
}

struct S {
    a: Int,
    b: String,
    swapped: (Bool, Int),
    mapped1: Seq<Int>,
    mapped2: Seq<Int>,
    applied: Int,
    res: Result<(Int, String), String>,
}

impl S {
    action init() -> S {
        let f_id = id::<Int>;
        S {
            a: id(42),
            b: id::<String>("ok"),
            swapped: swap((7, true)),
            mapped1: map_seq([1, 2, 3], fn(x) { x + 10 }),
            mapped2: map_seq([1, 2, 3], double),
            applied: apply_int(id, 5) + f_id(6),
            res: unwrap_pair(Ok(1), Ok("a")),
        }
    }
    action step(self) -> S { self }
    fn ok(self) -> Bool {
        self.a == 42
            && self.b == "ok"
            && self.swapped == (true, 7)
            && self.mapped1 == [11, 12, 13]
            && self.mapped2 == [2, 4, 6]
            && self.applied == 11
            && self.res == Ok((1, "a"))
    }
}

model M {
    init = S::init;
    next = S::step;
    invariants = [S::ok];
}
"#;
    let report = check_ok(src, "M");
    assert_eq!(report.distinct, 1);

    let err = type_error(
        r#"
fn phantom<T>() -> Int { 1 }
fn use_it() -> Int { phantom() }
"#,
    );
    assert!(err.contains("cannot infer type parameter `T`"), "got {err}");
}

#[test]
fn collection_hofs_set_seq_map() {
    let src = r#"
fn is_even(x: Int) -> Bool { x % 2 == 0 }

struct S {
    set_mapped: Set<Int>,
    set_filtered: Set<Int>,
    set_flat: Set<Int>,
    set_any: Bool,
    set_all: Bool,
    set_count: Int,
    seq_mapped: Seq<Int>,
    seq_filtered: Seq<Int>,
    seq_sum: Int,
    seq_flat: Seq<Int>,
    seq_found: Option<Int>,
    seq_any: Bool,
    seq_all: Bool,
    seq_count: Int,
    map_vals: Map<Int, Int>,
    map_filt: Map<Int, Int>,
    map_any: Bool,
    map_all: Bool,
}

impl S {
    action init() -> S {
        let s = {1, 2, 3, 4};
        let xs = [1, 2, 3, 4];
        let m = {1 -> 10, 2 -> 20, 3 -> 30};
        S {
            set_mapped: s.map(fn(x) { x * 2 }),
            set_filtered: s.filter(is_even),
            set_flat: {1, 2}.flat_map(fn(x) { {x, x + 10} }),
            set_any: s.any(fn(x) { x > 3 }),
            set_all: s.all(fn(x) { x > 0 }),
            set_count: s.count(is_even),
            seq_mapped: xs.map(fn(x) { x * 3 }),
            seq_filtered: xs.filter(is_even),
            seq_sum: xs.fold(0, fn(acc, x) { acc + x }),
            seq_flat: [1, 2].flat_map(fn(x) { [x, x * 10] }),
            seq_found: xs.find(fn(x) { x > 2 }),
            seq_any: xs.any(fn(x) { x == 4 }),
            seq_all: xs.all(fn(x) { x <= 4 }),
            seq_count: xs.count(fn(x) { x >= 2 }),
            map_vals: m.map_values(fn(v) { v + 1 }),
            map_filt: m.filter(fn(k, v) { k >= 2 && v <= 25 }),
            map_any: m.any(fn(k, v) { k == 3 && v == 30 }),
            map_all: m.all(fn(k, v) { v == k * 10 }),
        }
    }
    action step(self) -> S { self }
    fn ok(self) -> Bool {
        self.set_mapped == {2, 4, 6, 8}
            && self.set_filtered == {2, 4}
            && self.set_flat == {1, 2, 11, 12}
            && self.set_any
            && self.set_all
            && self.set_count == 2
            && self.seq_mapped == [3, 6, 9, 12]
            && self.seq_filtered == [2, 4]
            && self.seq_sum == 10
            && self.seq_flat == [1, 10, 2, 20]
            && self.seq_found == Some(3)
            && self.seq_any
            && self.seq_all
            && self.seq_count == 3
            && self.map_vals == {1 -> 11, 2 -> 21, 3 -> 31}
            && self.map_filt == {2 -> 20}
            && self.map_any
            && self.map_all
    }
}

model M {
    init = S::init;
    next = S::step;
    invariants = [S::ok];
}
"#;
    let report = check_ok(src, "M");
    assert_eq!(report.distinct, 1);
}

#[test]
fn option_and_result_combinator_methods() {
    let src = r#"
struct S {
    o_map: Option<Int>,
    o_then: Option<Int>,
    o_filt: Option<Int>,
    o_unwrap: Int,
    o_flags: (Bool, Bool),
    r_map: Result<Int, String>,
    r_err: Result<Int, Int>,
    r_then: Result<Int, String>,
    r_unwrap: Int,
    r_flags: (Bool, Bool),
}

impl S {
    action init() -> S {
        let o: Option<Int> = Some(5);
        let n: Option<Int> = None;
        let ok_v: Result<Int, String> = Ok(10);
        let err_v: Result<Int, String> = Err("bad");
        S {
            o_map: o.map(fn(x) { x + 2 }),
            o_then: o.and_then(fn(x) { if x > 0 { Some(x * 3) } else { None } }),
            o_filt: o.filter(fn(x) { x > 10 }),
            o_unwrap: n.unwrap_or(99),
            o_flags: (o.is_some(), n.is_none()),
            r_map: ok_v.map(fn(x) { x + 5 }),
            r_err: err_v.map_err(fn(e) { e.len() }),
            r_then: ok_v.and_then(fn(x) -> Result<Int, String> { Ok(x * 2) }),
            r_unwrap: err_v.unwrap_or(42),
            r_flags: (ok_v.is_ok(), err_v.is_err()),
        }
    }
    action step(self) -> S { self }
    fn ok(self) -> Bool {
        self.o_map == Some(7)
            && self.o_then == Some(15)
            && self.o_filt == None
            && self.o_unwrap == 99
            && self.o_flags == (true, true)
            && self.r_map == Ok(15)
            && self.r_err == Err(3)
            && self.r_then == Ok(20)
            && self.r_unwrap == 42
            && self.r_flags == (true, true)
    }
}

model M {
    init = S::init;
    next = S::step;
    invariants = [S::ok];
}
"#;
    let report = check_ok(src, "M");
    assert_eq!(report.distinct, 1);
}

#[test]
fn relational_and_transitive_closure_ops() {
    let src = r#"
struct Graph {
    edges: Set<(Int, Int)>,
}

impl Graph {
    action init() -> Graph {
        Graph { edges: {(1, 2), (2, 3), (3, 4)} }
    }
    action step(self) -> Graph { self }

    fn ok(self) -> Bool {
        let r = self.edges;
        let dom = r.domain();
        let rng = r.range();
        let inv = r.transpose();
        let joined = r.join(r);
        let tc = r.closure();
        let rtc = r.rclosure({1, 2, 3, 4, 5});
        let reach_one = r.reachable(2);
        let reach_set = r.reachable({1, 5});
        let cyclic = {(1, 2), (2, 3), (3, 1)}.closure();
        dom == {1, 2, 3}
            && rng == {2, 3, 4}
            && inv == {(2, 1), (3, 2), (4, 3)}
            && joined == {(1, 3), (2, 4)}
            && tc == {(1, 2), (2, 3), (3, 4), (1, 3), (2, 4), (1, 4)}
            && (5, 5) in rtc
            && (1, 4) in rtc
            && reach_one == {2, 3, 4}
            && reach_set == {1, 2, 3, 4, 5}
            && (1, 1) in cyclic
            && (2, 2) in cyclic
            && !((1, 1) in tc)
    }
}

model M {
    init = Graph::init;
    next = Graph::step;
    invariants = [Graph::ok];
}
"#;
    let report = check_ok(src, "M");
    assert_eq!(report.distinct, 1);
}

#[test]
fn polymorphic_recursion_hits_monomorphization_limit_cleanly() {
    let poly_fn = r#"
fn poly<T>(x: T, n: Int) -> Int {
    if n <= 0 { 0 } else { poly((x, x), n - 1) }
}
struct S { x: Int }
impl S {
    action init() -> S { S { x: 0 } }
    action step(self) -> S { S { x: poly(0, 2) } }
}
model M { init = S::init; next = S::step; }
"#;
    let err = spock_types::load("poly_fn.spock", poly_fn, Some("M")).unwrap_err();
    assert!(err.render("poly_fn.spock", poly_fn).contains("monomorphization limit"));

    let poly_type = r#"
type Nest<T> = Leaf(T) | Wrap(Nest<(T, T)>)
struct S { x: Nest<Int> }
impl S {
    action init() -> S { S { x: Leaf(0) } }
    action step(self) -> S { self }
}
model M { init = S::init; next = S::step; }
"#;
    let err = spock_types::load("poly_ty.spock", poly_type, Some("M")).unwrap_err();
    assert!(err.render("poly_ty.spock", poly_type).contains("monomorphization limit"));
}

#[test]
fn relational_reachable_accepts_empty_set_literal() {
    let src = r#"
struct S { ok_flag: Bool }
impl S {
    action init() -> S { S { ok_flag: true } }
    action step(self) -> S { self }
    fn ok(self) -> Bool {
        let g: Set<(Int, Int)> = {(1, 2)};
        g.reachable({}) == {}
    }
}
model M { init = S::init; next = S::step; invariants = [S::ok]; }
"#;
    let report = check_ok(src, "M");
    assert_eq!(report.distinct, 1);
}
