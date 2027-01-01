//! CUDA actions that differ only in an affine or power-of-two choice index
//! share one function parameterized by `_choice`. clang
//! optimizing the emitted action bodies is the cold-start cost, so the shared
//! form must shrink the source and still visit every ground action in order.
use spock_engine::{Options, Seed};
use spock_gpu::{
    cuda::emit_cuda,
    lower::{PackedProgram, lower},
    msl::emit_msl,
};

fn program(src: &str) -> PackedProgram {
    let p = spock_types::load("actions.spock", src, None)
        .unwrap_or_else(|d| panic!("{}", d.render("actions.spock", src)));
    let Seed::Ready { consts, init_states, .. } = spock_engine::seed(&p, &Options::exact()) else {
        panic!("unexpected empty frontier");
    };
    lower(&p, &consts, &init_states, 8, 3, false).unwrap()
}

#[test]
fn cuda_repeated_choices_share_one_function() {
    let pp = program(include_str!("../../../redteam/gpu/regress/slab_flat/dup_wide.spock"));
    let cuda = emit_cuda(&pp).unwrap();
    assert_eq!(pp.actions.len(), 192);
    assert_eq!(cuda.matches("bool try_action_").count(), 3);
    // The shared function takes the choice index, and the loop passes it.
    assert!(cuda.contains(", uint _choice) {"));
    assert!(cuda.contains("_act - 0u + 0u"));
    assert!(cuda.contains("_act - 64u + 0u"));
    // Outlined: clang optimizes one copy per distinct action.
    assert_eq!(cuda.matches("__attribute__((noinline)) bool try_action_").count(), 3);
    // Metal keeps its exact emitted shape.
    let msl = emit_msl(&pp).unwrap();
    assert_eq!(msl.matches("bool try_action_").count(), 3);
    assert!(msl.contains("switch (_act / 64u)"));
}

#[test]
fn cuda_affine_offsets_share_a_function() {
    // `any k in 0..=3` sets a different bit of the same field and writes a
    // different value; the emitted bodies differ only in affine numbers.
    let pp = program(
        r#"
struct State { a: 0..=3, b: 0..=3, x: 0..=3 }
impl State {
    action init() -> State { State { a: 0, b: 0, x: 0 } }
    action next(self) -> State {
        any k in 0..=3 { Self { ..self, a: 1, b: k, x: k + 1 } }
    }
}
model m { init = State::init; next = State::next; deadlock = false; }
"#,
    );
    assert_eq!(pp.actions.len(), 4);
    let cuda = emit_cuda(&pp).unwrap();
    // `x = k + 1` reaches 4 for k = 3, so that action has a different body.
    assert_eq!(cuda.matches("bool try_action_").count(), 2);
    assert!(cuda.contains("Val((0 + Val(_choice) * 1))"), "{cuda}");
    // Straight-line emission (few total bits) passes the constant choice.
    for k in 0..4 {
        let call = if k < 3 {
            format!("try_action_0(cur, next, flags, range_id, {k}u)")
        } else {
            "try_action_3(cur, next, flags, range_id)".to_owned()
        };
        assert!(cuda.contains(&call), "missing call {call}");
    }
}

#[test]
fn cuda_interleaved_groups_keep_ground_action_order() {
    // A flattened `any` inside a larger `any`: the group is not contiguous,
    // so the runner must still visit each ground action in order with the
    // right choice index.
    let pp = program(
        r#"
struct State { a: 0..=3, b: 0..=3, x: 0..=3 }
impl State {
    action init() -> State { State { a: 0, b: 0, x: 0 } }
    action reset(self) -> State { require self.a > 0; Self { ..self, a: 0 } }
    action next(self) -> State {
        require self.a == 0;
        any { any k in 0..=3 { Self { ..self, a: 1, b: k } }, self.reset() }
    }
}
model m { init = State::init; next = State::next; deadlock = false; }
"#,
    );
    let cuda = emit_cuda(&pp).unwrap();
    assert!(cuda.contains("switch (_act)"), "{cuda}");
    // The group is emitted once and its cases pass `_act - first`.
    assert_eq!(pp.actions.len(), 5);
    assert_eq!(cuda.matches("bool try_action_").count(), 2);
    assert!(cuda.contains("case 0u: case 1u: case 2u: case 3u: _fired = try_action_0(cur, next, flags, range_id, _act - 0u + 0u); break;"), "{cuda}");
    assert!(
        cuda.contains("case 4u: _fired = try_action_4(cur, next, flags, range_id); break;"),
        "{cuda}"
    );
}

#[test]
fn cuda_two_flattened_choices_share_one_function() {
    // A per-thread loop over a 4-bit set: `k` is the loop index and `i` the
    // bit, so the emitted bodies differ by `k` and `i` at once. The shared
    // function reads them back as `_choice / 4` and `_choice % 4`.
    let pp = program(
        r#"
struct State { a: 0..=3, b: 0..=3, x: 0..=7 }
impl State {
    action init() -> State { State { a: 0, b: 0, x: 0 } }
    action next(self) -> State {
        require self.a == 0;
        any k in 0..=1 {
            any i in 0..=3 { Self { ..self, a: 1, b: i, x: k + i * 2 } }
        }
    }
}
model m { init = State::init; next = State::next; deadlock = false; }
"#,
    );
    assert_eq!(pp.actions.len(), 8);
    let cuda = emit_cuda(&pp).unwrap();
    assert_eq!(cuda.matches("bool try_action_").count(), 1);
    assert!(cuda.contains("_choice % 4u"), "{cuda}");
    assert!(cuda.contains("_choice / 4u"), "{cuda}");
    assert!(cuda.contains("case 0u: case 1u: case 2u: case 3u: case 4u: case 5u: case 6u: case 7u: _fired = try_action_0(cur, next, flags, range_id, _act - 0u + 0u); break;"), "{cuda}");
    // Metal keeps its exact emitted shape: no two-digit sharing.
    let msl = emit_msl(&pp).unwrap();
    assert!(!msl.contains("_choice % 4u"), "{msl}");
    assert!(!msl.contains("_choice / 4u"), "{msl}");
}

#[test]
fn cuda_non_affine_literal_prevents_sharing() {
    let pp = program(
        r#"
struct State { d: 0..=11, c: 0..=1, x: Int }
impl State {
    action init() -> State { State { d: 11, c: 0, x: 0 } }
    action next(self) -> State {
        require self.c == 0;
        any k in 0..=11 { Self { ..self, c: 1, d: k, x: k * k } }
    }
}
model m { init = State::init; next = State::next; deadlock = false; }
"#,
    );
    let cuda = emit_cuda(&pp).unwrap();
    assert_eq!(pp.actions.len(), 12);
    assert_eq!(cuda.matches("bool try_action_").count(), 12);
    assert!(!cuda.contains("_choice"), "{cuda}");
}
