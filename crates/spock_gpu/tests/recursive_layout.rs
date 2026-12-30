use spock_engine::{Options, Outcome};
use spock_gpu::layout::{IntHint, StateLayout, finite_domain, initial_seq_caps};
use spock_gpu::{Backend, GpuCheckResult};
use spock_ir::TypeDefKind;

#[test]
fn recursive_payloads_fall_back_before_layout_or_domain_expansion() {
    // SmartWALRecovery has a variant containing a record whose crc field has
    // the original variant type. Every concrete state can still be finite.
    let src = r"
type Entry =
    | Empty
    | Full { record: Record }

struct Record { crc: Entry }
struct State { entry: Entry }
impl State {
    action init() -> State { State { entry: Empty } }
    action next(self) -> State { Self { entry: Full { record: Record { crc: Empty } } } }
    fn intact(self) -> Bool { self.entry == Empty }
}
model recursive_payload {
    init = State::init;
    next = State::next;
    invariants = [State::intact];
}";
    let program = spock_types::load("recursive.spock", src, None).unwrap();
    let TypeDefKind::Struct(fields) = &program.def(program.state).kind else { unreachable!() };
    let entry = fields[0].ty;
    assert_eq!(initial_seq_caps(&program, &[], &[], 6), [3, 7, 15, 31]);
    assert!(finite_domain(&program, &[], entry, 8).unwrap_err().reason.contains("recursive"));
    let layout = StateLayout::build(&program, &[], 6, IntHint::Signed(6), 3, &[], &[]);
    assert!(layout.unwrap_err().reason.contains("recursive"));
    let result = spock_gpu::check(&program, &Options::exact(), Backend::PackedCpu).unwrap();
    assert!(matches!(result, GpuCheckResult::Ineligible(_)));
    let cpu = spock_engine::check(&program, &Options::exact());
    assert!(matches!(cpu.outcome, Outcome::InvariantViolated { trace, .. } if trace.len() == 2));
}

#[test]
fn shared_record_fields_are_not_a_cycle() {
    let src = r"
struct Flag { value: Bool }
struct Pair { left: Flag, right: Flag }
struct State { pair: Pair }
impl State {
    action init() -> State {
        State { pair: Pair { left: Flag { value: false }, right: Flag { value: true } } }
    }
    action next(self) -> State { self }
}
model shared { init = State::init; next = State::next; }";
    let program = spock_types::load("shared.spock", src, None).unwrap();
    let TypeDefKind::Struct(fields) = &program.def(program.state).kind else { unreachable!() };
    assert_eq!(finite_domain(&program, &[], fields[0].ty, 8).unwrap().len(), 4);
    let layout = StateLayout::build(&program, &[], 6, IntHint::Signed(6), 3, &[], &[]).unwrap();
    assert_eq!(layout.total_bits, 2);
}
