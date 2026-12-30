//! Differential PBT, lazy HML rendering, symmetry/view, and memory-footprint regression tests
//! for compact `ExploredGraph` and representative-based `spock_diff::canonical`.

use std::sync::atomic::{AtomicUsize, Ordering};

use rustc_hash::FxHashMap;
use spock_diff::{
    bisim::{BisimLabels, BisimResult, check_bisimulation},
    canonical::{CanonicalValue, CommonFields, project_labels},
};
use spock_engine::{ExploredGraph, GraphOptions, Value, explore_graph};
use spock_ir::Program;

fn load_model(src: &str, model: &str) -> Program {
    spock_types::load("compact_test.spock", src, Some(model))
        .unwrap_or_else(|d| panic!("{}", d.render("compact_test.spock", src)))
}

/// Independent eager reference matching the pre-optimization `HashMap<Vec<CanonicalValue>, u32>`
/// + eager `Vec<String>` predicate table.
fn eager_project_reference(
    common: &CommonFields,
    prog_a: &Program,
    graph_a: &ExploredGraph,
    prog_b: &Program,
    graph_b: &ExploredGraph,
) -> (Vec<u32>, Vec<u32>, Vec<String>) {
    let mut table: FxHashMap<Vec<CanonicalValue>, u32> = FxHashMap::default();
    let mut predicates: Vec<String> = Vec::new();
    let mut intern = |prog: &Program, graph: &ExploredGraph, id: usize, idxs: &[usize]| -> u32 {
        let state = graph.decode_state(id);
        let vals: Vec<Value> = idxs.iter().map(|&f| state[f].clone()).collect();
        let key: Vec<CanonicalValue> =
            vals.iter().map(|v| CanonicalValue::from_ir(prog, v)).collect();
        if let Some(&lbl) = table.get(&key) {
            return lbl;
        }
        let lbl = predicates.len() as u32;
        let pred = common
            .names
            .iter()
            .zip(&vals)
            .map(|(n, v)| format!("{n} == {}", v.show(prog)))
            .collect::<Vec<_>>()
            .join(" && ");
        predicates.push(pred);
        table.insert(key, lbl);
        lbl
    };
    let a_labels = (0..graph_a.state_count())
        .map(|id| intern(prog_a, graph_a, id, &common.a_indices))
        .collect();
    let b_labels = (0..graph_b.state_count())
        .map(|id| intern(prog_b, graph_b, id, &common.b_indices))
        .collect();
    (a_labels, b_labels, predicates)
}

fn assert_csr_and_decode_invariants(prog: &Program, g: &ExploredGraph) {
    let expected_names: Vec<String> = prog.state_fields().iter().map(|f| f.name.clone()).collect();
    assert_eq!(g.field_names(), expected_names.as_slice());

    let mut edge_sum = 0usize;
    for u in 0..g.state_count() {
        assert_eq!(g.state_words(u).len(), g.word_width());
        let succs = g.successors(u);
        edge_sum += succs.len();
        for w in succs.windows(2) {
            assert!(w[0] < w[1], "CSR successors must be strictly sorted at state {u}");
        }
        let decoded = g.decode_state(u);
        assert_eq!(decoded.len(), expected_names.len());
        for (f, val) in decoded.iter().enumerate() {
            assert_eq!(g.decode_field(u, f).as_ref(), Some(val));
        }
    }
    assert_eq!(edge_sum, g.edge_count());
}

struct Rng(u64);

impl Rng {
    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }

    fn range(&mut self, bound: usize) -> usize {
        (self.next_u64() as usize) % bound
    }
}

fn build_rich_spec(
    rng: &mut Rng,
    reverse_fields: bool,
    extra_field: Option<&str>,
    use_symmetry: bool,
    use_view: bool,
) -> String {
    let max_x = 1 + rng.range(3);
    let init_flag = if rng.range(2) == 0 { "false" } else { "true" };
    let tags = ["\"a\"", "\"b\"", "\"c\""];
    let init_tag = tags[rng.range(tags.len())];
    let next_tag = tags[rng.range(tags.len())];
    let map_val = 1 + rng.range(5);

    let mut field_decls = vec![
        "x: Int".to_owned(),
        "flag: Bool".to_owned(),
        "tag: String".to_owned(),
        "seen: Set<Int>".to_owned(),
        "hist: Seq<Int>".to_owned(),
        "slotted: Map<Proc, Int>".to_owned(),
        "unslotted: Map<Int, Int>".to_owned(),
        "meta: Meta".to_owned(),
        "choice: Tag".to_owned(),
        "pair: (Int, Proc)".to_owned(),
        "#shadow: Int".to_owned(),
    ];
    if let Some(extra) = extra_field {
        field_decls.push(format!("{extra}: Int"));
    }
    if reverse_fields {
        field_decls.reverse();
    }

    let extra_init = extra_field.map(|e| format!(", {e}: 0")).unwrap_or_default();
    let extra_next = extra_field.map(|e| format!(", {e}: self.{e} + 1")).unwrap_or_default();
    let sym_clause = if use_symmetry { "symmetry = [Proc];" } else { "" };
    let view_clause = if use_view { "view = State::proj_view;" } else { "" };

    format!(
        r#"
type Proc;
type Tag = | Empty | Held(Int)
struct Meta {{ b: Bool, n: Int }}
struct State {{
    {fields}
}}
impl State {{
    action init() -> State {{
        any p: Proc {{
            State {{
                x: 0,
                flag: {init_flag},
                tag: {init_tag},
                seen: {{}},
                hist: [],
                slotted: {{ q -> 0 for q: Proc }},
                unslotted: {{ 0 -> 1 }},
                meta: Meta {{ b: {init_flag}, n: 0 }},
                choice: Empty,
                pair: (0, p),
                #shadow: 0{extra_init}
            }}
        }}
    }}
    action next(self) -> State {{
        any p: Proc {{
            require self.x < {max_x};
            State {{
                x: self.x + 1,
                flag: !self.flag,
                tag: {next_tag},
                seen: self.seen | {{self.x}},
                hist: self.hist.push(self.x),
                slotted: self.slotted.update(p, self.x + {map_val}),
                unslotted: self.unslotted.update(self.x + 1, self.x + {map_val}),
                meta: Meta {{ b: !self.flag, n: self.x + 1 }},
                choice: Held(self.x),
                pair: (self.x + 1, p),
                #shadow: self.#shadow + 7{extra_next}
            }}
        }}
    }}
    fn proj_view(self) -> (Int, Bool) {{ (self.x, self.flag) }}
}}
model m {{
    type Proc = {{p1, p2}};
    init = State::init;
    next = State::next;
    {sym_clause}
    {view_clause}
}}
"#,
        fields = field_decls.join(",\n    ")
    )
}

#[test]
fn randomized_differential_pbt_representative_vs_eager_across_rich_types() {
    let mut rng = Rng(0xD1FF_C0DE_5EED_9999);
    let opts = GraphOptions::default();

    for case in 0..32 {
        let reverse_b = (case & 1) == 1;
        let extra_a = if case % 3 == 1 { Some("only_a") } else { None };
        let extra_b = if case % 4 == 2 { Some("only_b") } else { None };
        let sym_a = case % 5 == 0;
        let sym_b = case % 5 == 1;
        let view_a = case % 7 == 0;
        let view_b = case % 7 == 2;

        let src_a = build_rich_spec(&mut rng, false, extra_a, sym_a, view_a);
        let src_b = build_rich_spec(&mut rng, reverse_b, extra_b, sym_b, view_b);

        let prog_a = load_model(&src_a, "m");
        let prog_b = load_model(&src_b, "m");
        let ga = explore_graph(&prog_a, &opts).expect("explore A");
        let gb = explore_graph(&prog_b, &opts).expect("explore B");

        assert_csr_and_decode_invariants(&prog_a, &ga);
        assert_csr_and_decode_invariants(&prog_b, &gb);

        let common = CommonFields::compute(&prog_a, &prog_b);
        assert_eq!(common.names.len(), 10, "all 10 non-ghost common fields must match");
        assert!(!common.names.iter().any(|n| n == "shadow"), "ghost field must be excluded");

        let proj = project_labels(&common, &prog_a, &ga, &prog_b, &gb);
        let (eager_a, eager_b, eager_preds) =
            eager_project_reference(&common, &prog_a, &ga, &prog_b, &gb);

        assert_eq!(proj.a_labels, eager_a, "a_labels mismatch in PBT case {case}");
        assert_eq!(proj.b_labels, eager_b, "b_labels mismatch in PBT case {case}");
        assert_eq!(proj.label_count(), eager_preds.len(), "label count mismatch in case {case}");
        for (lbl, expected) in eager_preds.iter().enumerate() {
            assert_eq!(
                proj.render_predicate(lbl as u32, &common, &prog_a, &ga, &prog_b, &gb),
                *expected,
                "predicate mismatch for label {lbl} in PBT case {case}"
            );
        }
    }
}

#[test]
fn lazy_hml_rendering_matches_eager_and_avoids_unused_predicate_formatting() {
    // 1. Bisimilar pair: lazy predicate renderer MUST be invoked 0 times.
    let bisim_a = r#"
struct State { x: Int }
impl State {
    action init() -> State { State { x: 0 } }
    action next(self) -> State { State { x: 1 - self.x } }
}
model m { init = State::init; next = State::next; }
"#;
    let bisim_b = r#"
struct State { x: Int, copy: Int }
impl State {
    action init() -> State { State { x: 0, copy: 0 } }
    action next(self) -> State {
        any {
            State { x: 1 - self.x, copy: 0 },
            State { x: 1 - self.x, copy: 1 },
        }
    }
}
model m { init = State::init; next = State::next; }
"#;
    let pa = load_model(bisim_a, "m");
    let pb = load_model(bisim_b, "m");
    let ga = explore_graph(&pa, &GraphOptions::default()).expect("explore bisim A");
    let gb = explore_graph(&pb, &GraphOptions::default()).expect("explore bisim B");
    let common = CommonFields::compute(&pa, &pb);
    let proj = project_labels(&common, &pa, &ga, &pb, &gb);

    let bisim_calls = AtomicUsize::new(0);
    let render_bisim = |id: u32| {
        bisim_calls.fetch_add(1, Ordering::Relaxed);
        proj.render_predicate(id, &common, &pa, &ga, &pb, &gb)
    };
    let res = check_bisimulation(
        &ga,
        &gb,
        Some(BisimLabels {
            a_labels: &proj.a_labels,
            b_labels: &proj.b_labels,
            render_label: &render_bisim,
        }),
    );
    assert_eq!(res, BisimResult::Bisimilar);
    assert_eq!(bisim_calls.load(Ordering::Relaxed), 0, "bisimilar check must render 0 predicates");

    // 2. Non-bisimilar branching pair with many extra labels: lazy rendering must match eager
    //    HML output byte-for-byte while formatting strictly fewer labels than total label count.
    let branch_a = r#"
struct State { obs: Int, hidden: Int }
impl State {
    action init() -> State { State { obs: 0, hidden: 0 } }
    action next(self) -> State {
        any {
            {
                require self.obs == 0 && self.hidden == 0;
                State { obs: 1, hidden: 1 }
            },
            {
                require self.obs == 1 && self.hidden == 1;
                any {
                    State { obs: 2, hidden: 2 },
                    State { obs: 3, hidden: 3 },
                }
            },
            {
                require self.obs >= 3 && self.obs < 15;
                State { obs: self.obs + 1, hidden: self.hidden + 1 }
            },
        }
    }
}
model m { init = State::init; next = State::next; }
"#;
    let branch_b = r#"
struct State { obs: Int, hidden: Int }
impl State {
    action init() -> State { State { obs: 0, hidden: 0 } }
    action next(self) -> State {
        any {
            {
                require self.obs == 0 && self.hidden == 0;
                any {
                    State { obs: 1, hidden: 1 },
                    State { obs: 1, hidden: 2 },
                }
            },
            {
                require self.obs == 1 && self.hidden == 1;
                State { obs: 2, hidden: 3 }
            },
            {
                require self.obs == 1 && self.hidden == 2;
                State { obs: 3, hidden: 4 }
            },
            {
                require self.obs >= 3 && self.obs < 15;
                State { obs: self.obs + 1, hidden: self.hidden + 1 }
            },
        }
    }
}
model m { init = State::init; next = State::next; }
"#;
    let pba = load_model(branch_a, "m");
    let pbb = load_model(branch_b, "m");
    let gba = explore_graph(&pba, &GraphOptions::default()).expect("explore branch A");
    let gbb = explore_graph(&pbb, &GraphOptions::default()).expect("explore branch B");
    let b_common = CommonFields::compute(&pba, &pbb);
    let b_proj = project_labels(&b_common, &pba, &gba, &pbb, &gbb);
    let (eager_a, eager_b, eager_preds) =
        eager_project_reference(&b_common, &pba, &gba, &pbb, &gbb);
    assert_eq!(b_proj.a_labels, eager_a);
    assert_eq!(b_proj.b_labels, eager_b);
    assert!(b_proj.label_count() >= 15);

    let lazy_calls = AtomicUsize::new(0);
    let render_lazy = |id: u32| {
        lazy_calls.fetch_add(1, Ordering::Relaxed);
        b_proj.render_predicate(id, &b_common, &pba, &gba, &pbb, &gbb)
    };
    let render_eager =
        |id: u32| eager_preds.get(id as usize).cloned().unwrap_or_else(|| format!("label#{id}"));
    let lazy_res = check_bisimulation(
        &gba,
        &gbb,
        Some(BisimLabels {
            a_labels: &b_proj.a_labels,
            b_labels: &b_proj.b_labels,
            render_label: &render_lazy,
        }),
    );
    let eager_res = check_bisimulation(
        &gba,
        &gbb,
        Some(BisimLabels { a_labels: &eager_a, b_labels: &eager_b, render_label: &render_eager }),
    );
    assert_eq!(lazy_res, eager_res);
    assert!(
        matches!(lazy_res, BisimResult::NotBisimilar { distinguishing: Some(_) }),
        "expected HML distinguisher, got {lazy_res:?}"
    );
    assert!(
        lazy_calls.load(Ordering::Relaxed) < b_proj.label_count(),
        "lazy renderer formatted {} labels out of {}",
        lazy_calls.load(Ordering::Relaxed),
        b_proj.label_count()
    );
}

#[test]
fn compact_graph_and_canonical_memory_footprint_25k_states() {
    // 50 * 50 * 10 = 25,000 reachable states with compound slotted-map, set, and seq fields.
    let source = r#"
type Proc;
const P1: Proc;
const P2: Proc;
struct State {
    x: 0..=49,
    y: 0..=49,
    z: 0..=9,
    scores: Map<Proc, Int>,
    tags: Set<Int>,
    hist: Seq<Int>,
}
impl State {
    action init() -> State {
        State {
            x: 0,
            y: 0,
            z: 0,
            scores: { p -> 0 for p: Proc },
            tags: {},
            hist: [],
        }
    }
    action next(self) -> State {
        any {
            {
                require self.x < 49;
                let nx = self.x + 1;
                State {
                    x: nx,
                    y: self.y,
                    z: self.z,
                    scores: self.scores.update(P1, nx),
                    tags: {nx % 4, self.y % 4},
                    hist: [nx % 5, self.z],
                }
            },
            {
                require self.y < 49;
                let ny = self.y + 1;
                State {
                    x: self.x,
                    y: ny,
                    z: self.z,
                    scores: self.scores.update(P2, ny),
                    tags: {self.x % 4, ny % 4},
                    hist: [self.x % 5, self.z],
                }
            },
            {
                require self.z < 9;
                let nz = self.z + 1;
                State {
                    x: self.x,
                    y: self.y,
                    z: nz,
                    scores: self.scores,
                    tags: {self.x % 4, self.y % 4},
                    hist: [self.x % 5, nz],
                }
            },
        }
    }
}
model m {
    type Proc = {p1, p2};
    const P1 = p1;
    const P2 = p2;
    init = State::init;
    next = State::next;
}
"#;
    let prog = load_model(source, "m");
    let ga = explore_graph(&prog, &GraphOptions::default()).expect("explore 25k graph A");
    let gb = explore_graph(&prog, &GraphOptions::default()).expect("explore 25k graph B");

    assert_eq!(ga.state_count(), 25_000);
    assert_eq!(gb.state_count(), 25_000);
    assert!(!ga.truncated);

    // Compact per-state storage must stay tiny (flat word arena + CSR + depth/parent),
    // far below the old eager Vec<Vec<Value>> footprint.
    let graph_bytes_per_state = ga.compact_storage_bytes() / ga.state_count();
    assert!(
        graph_bytes_per_state < 256,
        "expected < 256 bytes/state in ExploredGraph compact storage, got {graph_bytes_per_state}"
    );

    let common = CommonFields::compute(&prog, &prog);
    let proj = project_labels(&common, &prog, &ga, &prog, &gb);
    assert_eq!(proj.label_count(), 25_000);
    assert_eq!(proj.a_labels, proj.b_labels);

    // ProjectedLabels keeps only 4 bytes/state (a_labels, b_labels) + 8 bytes/label (reps).
    let proj_bytes_per_state = proj.compact_storage_bytes() / (ga.state_count() + gb.state_count());
    assert!(
        proj_bytes_per_state <= 16,
        "expected <= 16 bytes/state in ProjectedLabels, got {proj_bytes_per_state}"
    );

    // Spot-check lazy decoding and lazy predicate rendering across sampled states.
    for sample in [0usize, 1, 12_345, 24_999] {
        let dec_a = ga.decode_state(sample);
        let dec_b = gb.decode_state(sample);
        assert_eq!(dec_a, dec_b);
        assert_eq!(dec_a.len(), 6);
        let lbl = proj.a_labels[sample];
        let pred = proj.render_predicate(lbl, &common, &prog, &ga, &prog, &gb);
        assert!(pred.contains("x == ") && pred.contains("scores == "), "{pred}");
    }
}
