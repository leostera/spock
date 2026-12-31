//! Machine code for the bytecode, by Cranelift (RFD0004, slice 5).
//!
//! The whole of a model's code becomes one function, which starts at any entry the search
//! runs, and so does each constant's. Each instruction a jump can reach starts a block, so
//! nothing dispatches on instructions. Registers live in the VM's register file, so the code
//! and the runtime share them. Moves, constants, the state's slots, tests, equality, loops,
//! building values and the arithmetic and comparisons of small integers are machine code,
//! among others. Everything else calls a helper below, which does the instruction with the
//! VM's own state and the runtime.
//!
//! A subroutine's return goes back through a jump table over the places a `Call` or a
//! `CallFn` returns to, numbered densely, and so does the start of a run: the VM's stack holds
//! those numbers, not instruction indexes, while machine code runs.
//!
//! Helpers never unwind into machine code: a panic is caught, kept, and raised again once the
//! code has returned, so the search reports it as it reports any panic.

use std::{
    any::Any,
    ffi::c_void,
    panic::{AssertUnwindSafe, catch_unwind},
};

use cranelift_codegen::{
    Context,
    ir::{
        AbiParam, AliasRegionData, Block, BlockArg, FuncRef, InstBuilder, JumpTableData,
        MemFlagsData, SourceLoc, Value,
        condcodes::IntCC,
        types::{I8, I64},
    },
    settings::{self, Configurable},
};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_jit::{JITBuilder, JITModule};
use cranelift_module::{FuncId, Linkage, Module, default_libcall_names};

use super::{Builder, Iter, Sink, Vm, op1, op2, op3};
use crate::{
    code::*,
    layout::Immediate,
    rt::{Error, Heap, Result},
    split::Enter,
    store::Store,
    word::{Tag, Word},
};

/// The most pairs a map has for machine code to scan it for a key's word.
const SCAN: usize = 64;
/// The most elements a set has for machine code to scan it for a word: as many as the
/// helper scans before it searches.
const SCAN_SET: usize = 128;

/// A constant set as a bit mask, when its elements allow one.
enum Bits {
    /// Atoms or constructors of one type, whose words' high 32 bits are `high`, with
    /// indexes below 64.
    Named { high: u64, mask: u64 },
    /// Small integers from `lo`, below `lo + 64`.
    Small { lo: i64, mask: u64 },
}

/// The set of `elements`, sorted, as a bit mask, if it can be one.
fn bits(elements: &[Word]) -> Option<Bits> {
    let first = *elements.first()?;
    if let Some(lo) = first.as_small() {
        let mut mask = 0u64;
        for e in elements {
            let i = e.as_small()?.checked_sub(lo)?;
            mask |= 1u64.checked_shl(u32::try_from(i).ok()?)?;
        }
        return Some(Bits::Small { lo, mask });
    }
    if !matches!(first.tag(), Tag::Atom | Tag::Ctor) {
        return None;
    }
    let high = first.raw() >> 32;
    let mut mask = 0u64;
    for e in elements {
        if e.raw() >> 32 != high {
            return None;
        }
        mask |= 1u64.checked_shl(e.index())?;
    }
    Some(Bits::Named { high, mask })
}

/// `Word::ABSENT`'s bits, as machine code compares them.
const ABSENT: i64 = Word::ABSENT.raw() as i64;

/// What a run returns: what `exec` returns, or that a helper failed or panicked.
const RETURNED: i64 = 0;
const STOPPED: i64 = 1;
const FAILED: i64 = -1;
const PANICKED: i64 = -2;

/// What machine code and its helpers share during a run. The code reads the first three
/// fields at fixed offsets.
#[repr(C)]
struct Ctx {
    regs: *mut Word,
    cur: *const Word,
    next: *mut Word,
    iters: *mut Iter<'static>,
    epochs: *const u64,
    /// Whether the current and the next state may hold a map field whole: then a slot isn't
    /// where the field's value is ([`Overflow`](super::Overflow)).
    cur_any: *const bool,
    next_any: *const bool,
    tables: *const *const std::sync::atomic::AtomicPtr<u64>,
    builders: *mut Builder,
    cur_len: usize,
    /// The VM, the heap and the sink of the run, with their lifetimes erased: a helper uses
    /// them only while the run lasts.
    vm: *mut c_void,
    heap: *mut c_void,
    emit: *mut c_void,
    /// The subroutine stack's depth when the run began.
    base: usize,
    error: Option<Error>,
    panic: Option<Box<dyn Any + Send>>,
}

const REGS: i32 = 0;
const CUR: i32 = 8;
const NEXT: i32 = 16;
const ITERS: i32 = 24;
const EPOCHS: i32 = 32;
const CUR_ANY: i32 = 40;
const NEXT_ANY: i32 = 48;
const TABLES: i32 = 56;
const BUILDERS: i32 = 64;

// Machine code pushes to a builder at these offsets.
const BUILDER_SIZE: i64 = 48;
const BUILDER_PTR: i32 = 0;
const BUILDER_LEN: i32 = 8;
const BUILDER_CAP: i32 = 16;

// Machine code steps through a loop at these offsets of its `Iter`.
const ITER_SIZE: i64 = 32;
const ITER_POS: i32 = 0;
const ITER_N: i32 = 8;
const ITER_WORDS: i32 = 16;
const ITER_LO: i32 = 24;
const _: () = {
    assert!(std::mem::size_of::<Iter>() == ITER_SIZE as usize);
    assert!(std::mem::offset_of!(Iter, pos) == ITER_POS as usize);
    assert!(std::mem::offset_of!(Iter, n) == ITER_N as usize);
    assert!(std::mem::offset_of!(Iter, words) == ITER_WORDS as usize);
    assert!(std::mem::offset_of!(Iter, lo) == ITER_LO as usize);
    assert!(std::mem::offset_of!(Ctx, iters) == ITERS as usize);
    assert!(std::mem::offset_of!(Ctx, epochs) == EPOCHS as usize);
    assert!(std::mem::offset_of!(Ctx, cur_any) == CUR_ANY as usize);
    assert!(std::mem::offset_of!(Ctx, next_any) == NEXT_ANY as usize);
    assert!(std::mem::offset_of!(Ctx, tables) == TABLES as usize);
    assert!(std::mem::offset_of!(Ctx, builders) == BUILDERS as usize);
    assert!(std::mem::size_of::<Builder>() == BUILDER_SIZE as usize);
    assert!(std::mem::offset_of!(Builder, ptr) == BUILDER_PTR as usize);
    assert!(std::mem::offset_of!(Builder, len) == BUILDER_LEN as usize);
    assert!(std::mem::offset_of!(Builder, cap) == BUILDER_CAP as usize);
};

/// A model's machine code.
pub(crate) struct Native {
    module: Option<JITModule>,
    func: extern "C" fn(*mut Ctx, i64) -> i64,
    /// The number each instruction a run may start at is dispatched by, or `u32::MAX`.
    ids: Vec<u32>,
}

// SAFETY: the code is finished and never written again; any number of threads may run it,
// each with its own VM. The module is only dropped, with the `Native`.
unsafe impl Send for Native {}
unsafe impl Sync for Native {}

impl Drop for Native {
    fn drop(&mut self) {
        if let Some(module) = self.module.take() {
            // SAFETY: nothing runs the code once the `Native` goes.
            unsafe { module.free_memory() };
        }
    }
}

impl Native {
    /// Machine code for `code`, which runs start at `entries`, instruction indexes.
    /// `store` holds the constants' values, which the code may be specialized to.
    pub(crate) fn compile(
        code: &Code,
        entries: &[usize],
        store: &Store,
    ) -> std::result::Result<Native, String> {
        let mut flags = settings::builder();
        // Cranelift's ion register allocator is superlinear on huge monolithic CFGs;
        // use fastalloc ("none") above 2,500 bytecode instructions so compile stays <30ms.
        let opt = if code.insts.len() > 6_000 { "none" } else { "speed" };
        flags.set("opt_level", opt).map_err(|e| e.to_string())?;
        let isa = cranelift_native::builder()
            .map_err(|e| e.to_string())?
            .finish(settings::Flags::new(flags))
            .map_err(|e| e.to_string())?;
        let mut jit = JITBuilder::with_isa(isa, default_libcall_names());
        for (name, ptr, _) in HELPERS {
            jit.symbol(*name, *ptr);
        }
        let mut module = JITModule::new(jit);
        let ptr = module.target_config().pointer_type();
        let mut helpers = Vec::with_capacity(HELPERS.len());
        for (name, _, params) in HELPERS {
            let mut sig = module.make_signature();
            sig.params.push(AbiParam::new(ptr));
            sig.params.extend((0..*params).map(|_| AbiParam::new(I64)));
            sig.returns.push(AbiParam::new(I64));
            helpers.push(
                module.declare_function(name, Linkage::Import, &sig).map_err(|e| e.to_string())?,
            );
        }
        let mut sig = module.make_signature();
        sig.params.push(AbiParam::new(ptr));
        sig.params.push(AbiParam::new(I64));
        sig.returns.push(AbiParam::new(I64));
        let id = module
            .declare_function("spock_code", Linkage::Local, &sig)
            .map_err(|e| e.to_string())?;
        let mut ctx = module.make_context();
        ctx.func.signature = sig;
        let ids = translate(&mut module, &mut ctx, code, entries, &helpers, store);
        module.define_function(id, &mut ctx).map_err(|e| format!("{e:?}"))?;
        module.finalize_definitions().map_err(|e| e.to_string())?;
        let code_ptr = module.get_finalized_function(id);
        if std::env::var_os("SPOCK_PERF_MAP").is_some() {
            perf_map(code, &ctx, code_ptr);
        }
        // SAFETY: the function was declared with this signature.
        let func = unsafe {
            std::mem::transmute::<*const u8, extern "C" fn(*mut Ctx, i64) -> i64>(code_ptr)
        };
        Ok(Native { module: Some(module), func, ids })
    }

    /// Runs the code from instruction `pc`, as `Vm::exec` does.
    pub(super) fn run<'c, 's>(
        &self,
        vm: &mut Vm<'c, 's>,
        heap: &mut Heap<'s>,
        pc: usize,
        cur: &[Word],
        mut emit: Sink<'_, 's>,
        base: usize,
    ) -> Result<bool> {
        let id = self.ids[pc];
        assert_ne!(id, u32::MAX, "machine code doesn't start at instruction {pc}");
        let mut ctx = Ctx {
            regs: vm.regs.as_mut_ptr(),
            cur: cur.as_ptr(),
            next: vm.next.as_mut_ptr(),
            iters: vm.iters.as_mut_ptr().cast(),
            epochs: vm.epochs.as_ptr(),
            cur_any: &vm.cur_overflow.any,
            next_any: &vm.next_overflow.any,
            tables: heap.store.chunk_tables(),
            builders: vm.builders.as_mut_ptr(),
            cur_len: cur.len(),
            vm: std::ptr::from_mut(vm).cast(),
            heap: std::ptr::from_mut(heap).cast(),
            emit: std::ptr::from_mut(&mut emit).cast(),
            base,
            error: None,
            panic: None,
        };
        let r = (self.func)(&mut ctx, i64::from(id));
        if let Some(panic) = ctx.panic.take() {
            std::panic::resume_unwind(panic);
        }
        match r {
            RETURNED => Ok(true),
            STOPPED => Ok(false),
            FAILED => Err(ctx.error.take().expect("a failed helper's error")),
            other => unreachable!("machine code returned {other}"),
        }
    }
}

/// Writes where each instruction's machine code is to `/tmp/perf-<pid>.map`, the format
/// profilers read for code made at run time, so a profile names the instructions that take
/// the time. Each instruction's code is tagged with its index plus one, as its source
/// location, while translating. Code without one, which Cranelift adds (moves, spills, and
/// values it moved out of their instruction) goes with the instruction before it, but for
/// the dispatch's at the start.
fn perf_map(code: &Code, ctx: &Context, start: *const u8) {
    use std::io::Write;
    let Some(compiled) = ctx.compiled_code() else { return };
    let base = ctx.func.params.base_srcloc();
    let mut lines = String::new();
    let mut last: Option<(u32, u32, u32)> = None;
    let flush = |range: (u32, u32, u32), lines: &mut String| {
        let (from, to, loc) = range;
        let name = match loc.checked_sub(1) {
            Some(pc) => format!("spock {pc} {:?}", code.insts[pc as usize]),
            None => "spock dispatch".to_string(),
        };
        let at = start as usize + from as usize;
        lines.push_str(&format!("{at:x} {:x} {name}\n", to - from));
    };
    for src in compiled.buffer.get_srclocs_sorted() {
        let loc = if src.loc.is_abs() { src.loc.as_abs() } else { src.loc.relocate(base) };
        let loc = match (loc.is_default(), last) {
            (false, _) => loc.bits(),
            (true, Some((_, _, before))) => before,
            (true, None) => 0,
        };
        last = match last {
            Some((from, to, l)) if l == loc && to == src.start => Some((from, src.end, l)),
            Some(range) => {
                flush(range, &mut lines);
                Some((src.start, src.end, loc))
            }
            None => Some((src.start, src.end, loc)),
        };
    }
    if let Some(range) = last {
        flush(range, &mut lines);
    }
    let path = format!("/tmp/perf-{}.map", std::process::id());
    let file = std::fs::OpenOptions::new().create(true).append(true).open(&path);
    if let Ok(mut file) = file {
        let _ = file.write_all(lines.as_bytes());
    }
    // The code itself, after its address, for a disassembler to annotate a profile with.
    let bytes = compiled.code_buffer();
    let mut dump = format!("{:x}\n", start as usize).into_bytes();
    dump.extend_from_slice(bytes);
    let _ = std::fs::write(format!("/tmp/perf-{}.code", std::process::id()), dump);
}

/// The places a run may start or a return may go: entries, and the instruction after each
/// `Call` and `CallFn`. Each gets a number, in order.
fn dispatched(code: &Code, entries: &[usize]) -> Vec<u32> {
    let mut ids = vec![u32::MAX; code.insts.len() + 1];
    let mut n = 0;
    let mut add = |pc: usize, ids: &mut Vec<u32>| {
        if ids[pc] == u32::MAX {
            ids[pc] = n;
            n += 1;
        }
    };
    for &pc in entries {
        add(pc, &mut ids);
    }
    for (pc, inst) in code.insts.iter().enumerate() {
        if matches!(inst, Inst::Call { .. } | Inst::CallFn { .. }) {
            add(pc + 1, &mut ids);
        }
    }
    ids
}

/// The instructions that start a block: those a jump, a return or a run can reach, and those
/// after a branch.
fn leaders(code: &Code, ids: &[u32]) -> Vec<bool> {
    let n = code.insts.len();
    let mut lead = vec![false; n + 1];
    lead[0] = true;
    for (pc, id) in ids.iter().enumerate() {
        lead[pc] |= *id != u32::MAX;
    }
    for f in &code.functions {
        lead[code.pos(f.at)] = true;
    }
    for (pc, inst) in code.insts.iter().enumerate() {
        let target = match *inst {
            Inst::Jump { to } | Inst::Test { to, .. } | Inst::Call { to } => Some(to),
            Inst::IterNext { done, .. } => Some(done),
            Inst::Cached { to, .. } => Some(to),
            Inst::Split { skip, .. } => Some(skip),
            _ => None,
        };
        if let Some(to) = target {
            lead[to.0 as usize] = true;
            lead[pc + 1] = true;
        }
        if matches!(inst, Inst::Ret | Inst::RetFn { .. } | Inst::Fail { .. } | Inst::CallFn { .. })
        {
            lead[pc + 1] = true;
        }
    }
    lead
}

/// Static iterator mode inferred once per iterator slot `0..code.iters` before lowering,
/// eliminating dynamic mode dispatch inside `IterNext`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum IterKind {
    /// Unknown / mixed: 3-way dispatch (slice / bitset / small-int range).
    Dynamic,
    /// Guaranteed heap slice (or empty `pos == n == 0`): zero `words` mode branch.
    Slice,
    /// Guaranteed unboxed bitset (`pos` = remaining mask, `lo` = elem_base): zero mode branch.
    Bitset,
    /// Compile-time contiguous small set (`pos = 0..n`, `w = lo + pos`, zero memory loads).
    /// Soundness mechanized in `TypedTLA.contiguous_word_step_exact`.
    WordStep,
}

/// Returns `(first_word, count)` when `w` is a non-empty contiguous small bitset.
fn contiguous_small_set(w: Word) -> Option<(u64, u64)> {
    let (mask, base, _) = w.small_set_parts()?;
    if mask == 0 {
        return None;
    }
    let first = mask.trailing_zeros() as u64;
    let cnt = mask.count_ones() as u64;
    if cnt < 64 && mask == (((1u64 << cnt) - 1) << first) {
        Some((base | first, cnt))
    } else {
        None
    }
}

/// Pre-pass classifying each iterator slot `0..code.iters` from static `SetDom` hints and
/// compile-time constant sets. Any slot initialized by two incompatible modes falls back to
/// `IterKind::Dynamic`.
fn compute_iter_kinds(code: &Code, consts: &std::collections::HashMap<Reg, Word>) -> Vec<IterKind> {
    let mut kinds: Vec<Option<IterKind>> = vec![None; code.iters as usize];
    let mut record = |it: u32, kind: IterKind| {
        let slot = &mut kinds[it as usize];
        *slot = match *slot {
            None => Some(kind),
            Some(prev) if prev == kind => Some(prev),
            Some(_) => Some(IterKind::Dynamic),
        };
    };
    for (pc, inst) in code.insts.iter().enumerate() {
        match *inst {
            Inst::IterStart { it, src } => {
                let kind = if let Some(&w) = consts.get(&src) {
                    if let Some((mask, _, _)) = w.small_set_parts() {
                        if mask == 0 {
                            IterKind::Slice
                        } else if contiguous_small_set(w).is_some() {
                            IterKind::WordStep
                        } else {
                            IterKind::Bitset
                        }
                    } else {
                        IterKind::Slice
                    }
                } else {
                    match code.set_dom(pc) {
                        SetDom::NeverBitset | SetDom::EmptyOnly => IterKind::Slice,
                        SetDom::AlwaysAtom(_) | SetDom::AlwaysCtor(_) => IterKind::Bitset,
                        _ => IterKind::Dynamic,
                    }
                };
                record(it, kind);
            }
            Inst::IterRange { it, .. }
            | Inst::IterMaps { it, .. }
            | Inst::IterSubsets { it, .. } => {
                record(it, IterKind::Dynamic);
            }
            _ => {}
        }
    }
    kinds.into_iter().map(|k| k.unwrap_or(IterKind::Dynamic)).collect()
}

struct Gen<'f, 'c> {
    b: FunctionBuilder<'f>,
    code: &'c Code,
    blocks: Vec<Option<Block>>,
    helpers: Vec<FuncRef>,
    ctx: Value,
    regs: Value,
    cur: Value,
    next: Value,
    iters: Value,
    epochs: Value,
    cur_any: Value,
    next_any: Value,
    tables: Value,
    builders: Value,
    exit: Block,
    dispatch: Block,
    /// Each instruction's dispatch number, or `u32::MAX`.
    ids: Vec<u32>,
    /// The registers that hold constants, which no instruction writes, and their words.
    consts: std::collections::HashMap<Reg, Word>,
    /// Where the constants' values are, for code specialized to them.
    store: &'c Store,
    /// Static iterator mode per iterator slot `0..code.iters`.
    iter_kinds: Vec<IterKind>,
    mem: Mem,
}

/// How many alias regions the registers take, each register in the one of its number modulo
/// this.
const REG_REGIONS: usize = 64;

/// What memory each kind of access touches, for Cranelift's alias analysis. An access in one
/// region never touches memory an access in another does. So a store leaves what loads in
/// the other regions read alone, and a load after a store to the same place in a region,
/// with no store to the region between, is the value stored: a register written by one
/// instruction and read by the next isn't read from memory. A helper may touch any of it,
/// and Cranelift knows a call may.
#[derive(Clone, Copy)]
struct Mem {
    /// The registers, by their number modulo [`REG_REGIONS`].
    regs: [MemFlagsData; REG_REGIONS],
    /// The context's fields, which machine code only reads.
    ctx: MemFlagsData,
    /// The current state, which no one writes during a run. It isn't always there to read:
    /// code of the constants runs without one.
    cur: MemFlagsData,
    next: MemFlagsData,
    iters: MemFlagsData,
    epochs: MemFlagsData,
    /// The `Builder`s.
    builders: MemFlagsData,
    /// The words the builders hold.
    built: MemFlagsData,
    /// Whether each state holds a map field whole.
    any: MemFlagsData,
    /// The store's chunk tables and entries: an entry never changes once its word exists.
    store: MemFlagsData,
    /// `Code::hits`, which only `Inst::Hit` writes and machine code never reads except to skip
    /// redundant stores.
    hits: MemFlagsData,
}

impl Mem {
    fn new(func: &mut cranelift_codegen::ir::Function) -> Mem {
        let mut region = |user_id: u32, description: &'static str| {
            let data = AliasRegionData { user_id, description: description.into() };
            MemFlagsData::trusted().with_alias_region(Some(func.dfg.alias_regions.insert(data)))
        };
        let (ctx, cur, next) = (region(0, "ctx"), region(1, "cur"), region(2, "next"));
        let (iters, epochs) = (region(3, "iters"), region(4, "epochs"));
        let (builders, built) = (region(5, "builders"), region(6, "built"));
        let (any, store) = (region(7, "any"), region(8, "store"));
        let hits = region(9, "hits");
        let regs = std::array::from_fn(|i| region(16 + i as u32, "registers"));
        Mem {
            regs,
            ctx: ctx.with_readonly(true),
            cur: cur.with_readonly(true),
            next,
            iters,
            epochs,
            builders,
            built,
            any,
            hits,
            store: store.with_readonly(true),
        }
    }

    fn reg(&self, r: Reg) -> MemFlagsData {
        self.regs[r as usize % REG_REGIONS]
    }

    fn state(&self, src: Src) -> MemFlagsData {
        match src {
            Src::Cur => self.cur,
            Src::Next => self.next,
        }
    }
}

fn translate(
    module: &mut JITModule,
    ctx: &mut Context,
    code: &Code,
    entries: &[usize],
    helper_ids: &[FuncId],
    store: &Store,
) -> Vec<u32> {
    let ids = dispatched(code, entries);
    let lead = leaders(code, &ids);
    let mut fctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(&mut ctx.func, &mut fctx);
    let helpers = helper_ids.iter().map(|id| module.declare_func_in_func(*id, b.func)).collect();
    let start = b.create_block();
    b.append_block_params_for_function_params(start);
    let exit = b.create_block();
    b.append_block_param(exit, I64);
    let dispatch = b.create_block();
    b.append_block_param(dispatch, I64);
    let blocks = lead.iter().map(|l| l.then(|| b.create_block())).collect();
    b.switch_to_block(start);
    let ctx_v = b.block_params(start)[0];
    let first = b.block_params(start)[1];
    let mem = Mem::new(b.func);
    let flags = mem.ctx;
    let regs = b.ins().load(I64, flags, ctx_v, REGS);
    let cur = b.ins().load(I64, flags, ctx_v, CUR);
    let next = b.ins().load(I64, flags, ctx_v, NEXT);
    let iters = b.ins().load(I64, flags, ctx_v, ITERS);
    let epochs = b.ins().load(I64, flags, ctx_v, EPOCHS);
    let cur_any = b.ins().load(I64, flags, ctx_v, CUR_ANY);
    let next_any = b.ins().load(I64, flags, ctx_v, NEXT_ANY);
    let tables = b.ins().load(I64, flags, ctx_v, TABLES);
    let builders = b.ins().load(I64, flags, ctx_v, BUILDERS);
    b.ins().jump(dispatch, &[BlockArg::Value(first)]);
    let consts: std::collections::HashMap<Reg, Word> = code.consts.iter().copied().collect();
    let iter_kinds = compute_iter_kinds(code, &consts);
    let mut g = Gen {
        b,
        code,
        blocks,
        helpers,
        ctx: ctx_v,
        regs,
        cur,
        next,
        iters,
        epochs,
        cur_any,
        next_any,
        tables,
        builders,
        exit,
        dispatch,
        ids: ids.clone(),
        consts,
        store,
        iter_kinds,
        mem,
    };
    g.exit_block();
    g.dispatch_block(&ids);
    let mut open = false;
    for (pc, inst) in code.insts.iter().enumerate() {
        if let Some(block) = g.blocks[pc] {
            if open {
                g.b.ins().jump(block, &[]);
            }
            g.b.switch_to_block(block);
            open = true;
        }
        if !open {
            // Unreachable: nothing jumps here, and the instruction before doesn't go on.
            continue;
        }
        g.b.set_srcloc(SourceLoc::new(pc as u32 + 1));
        open = g.inst(pc, *inst);
    }
    if open {
        // The code ends without a return: nothing runs past it in a finished program.
        g.b.ins().trap(cranelift_codegen::ir::TrapCode::unwrap_user(1));
    }
    if let Some(block) = g.blocks[code.insts.len()] {
        g.b.switch_to_block(block);
        g.b.ins().trap(cranelift_codegen::ir::TrapCode::unwrap_user(1));
    }
    g.b.seal_all_blocks();
    g.b.finalize(module.target_config());
    ids
}

impl Gen<'_, '_> {
    fn exit_block(&mut self) {
        self.b.switch_to_block(self.exit);
        let r = self.b.block_params(self.exit)[0];
        self.b.ins().return_(&[r]);
    }

    fn dispatch_block(&mut self, ids: &[u32]) {
        self.b.switch_to_block(self.dispatch);
        let id = self.b.block_params(self.dispatch)[0];
        let mut targets: Vec<(u32, usize)> = ids
            .iter()
            .enumerate()
            .filter(|(_, id)| **id != u32::MAX)
            .map(|(pc, id)| (*id, pc))
            .collect();
        targets.sort_unstable();
        let bad = self.b.create_block();
        let calls: Vec<_> = targets
            .iter()
            .map(|(_, pc)| {
                let block = self.blocks[*pc].expect("a dispatched instruction starts a block");
                self.b.func.dfg.block_call(block, &[])
            })
            .collect();
        let default = self.b.func.dfg.block_call(bad, &[]);
        let table = self.b.create_jump_table(JumpTableData::new(default, &calls));
        let index = self.b.ins().ireduce(cranelift_codegen::ir::types::I32, id);
        self.b.ins().br_table(index, table);
        self.b.switch_to_block(bad);
        self.b.ins().trap(cranelift_codegen::ir::TrapCode::unwrap_user(2));
    }

    fn block(&self, pc: u32) -> Block {
        self.blocks[pc as usize].expect("a jump target starts a block")
    }

    fn load(&mut self, flags: MemFlagsData, base: Value, slot: u32) -> Value {
        self.b.ins().load(I64, flags, base, (slot * 8) as i32)
    }

    fn reg(&mut self, r: Reg) -> Value {
        self.load(self.mem.reg(r), self.regs, r)
    }

    fn set(&mut self, r: Reg, v: Value) {
        self.b.ins().store(self.mem.reg(r), v, self.regs, (r * 8) as i32);
    }

    /// A block to end an instruction that sets `dst` on more than one path, which each path
    /// jumps to with the value: so the code after it has the value in a machine register,
    /// and reads it from no memory (RFD0004, "Registers").
    fn join(&mut self) -> Block {
        let done = self.b.create_block();
        self.b.append_block_param(done, I64);
        done
    }

    /// Jumps to the join `done` with `v`.
    fn give(&mut self, done: Block, v: Value) {
        self.b.ins().jump(done, &[BlockArg::Value(v)]);
    }

    /// Jumps to the join `done` with the value a helper just set `dst` to.
    fn give_back(&mut self, done: Block, dst: Reg) {
        let v = self.reg(dst);
        self.give(done, v);
    }

    /// Goes on in the join `done`, and sets `dst` to its value.
    fn joined(&mut self, done: Block, dst: Reg) {
        self.b.switch_to_block(done);
        let v = self.b.block_params(done)[0];
        self.set(dst, v);
    }

    fn imm(&mut self, n: impl Into<i64>) -> Value {
        self.b.ins().iconst(I64, n.into())
    }

    /// Calls helper `h` with the context and `args`, returning its result.
    fn call(&mut self, h: H, args: &[i64]) -> Value {
        let mut vals = vec![self.ctx];
        for a in args {
            vals.push(self.imm(*a));
        }
        let call = self.b.ins().call(self.helpers[h as usize], &vals);
        self.b.inst_results(call)[0]
    }

    /// Calls helper `h` with the context and pre-evaluated SSA `Value`s, returning its result
    /// directly in a register (zero `vm.regs` traffic, zero error branch for infallible ops).
    fn call_vals(&mut self, h: H, args: &[Value]) -> Value {
        let mut vals = Vec::with_capacity(args.len() + 1);
        vals.push(self.ctx);
        vals.extend_from_slice(args);
        let call = self.b.ins().call(self.helpers[h as usize], &vals);
        self.b.inst_results(call)[0]
    }

    /// Leaves the run with `r` if it is negative: a helper failed or panicked.
    fn check(&mut self, r: Value) {
        let cont = self.b.create_block();
        let bad = self.b.ins().icmp_imm_s(IntCC::SignedLessThan, r, 0);
        self.b.ins().brif(bad, self.exit, &[BlockArg::Value(r)], cont, &[]);
        self.b.switch_to_block(cont);
    }

    /// Calls a helper that may fail, and leaves the run if it did.
    fn fallible(&mut self, h: H, args: &[i64]) -> Value {
        let r = self.call(h, args);
        self.check(r);
        r
    }

    fn bool_word(&mut self, cond: Value) -> Value {
        self.b.ins().uextend(I64, cond)
    }

    /// Whether `w` is a small integer, its tag `Int`.
    fn is_small(&mut self, w: Value) -> Value {
        let tag = self.b.ins().ushr_imm_u(w, 56);
        self.b.ins().icmp_imm_s(IntCC::Equal, tag, crate::word::Tag::Int as i64)
    }

    /// The integer in a small integer's payload.
    fn small(&mut self, w: Value) -> Value {
        let up = self.b.ins().ishl_imm_u(w, 8);
        self.b.ins().sshr_imm_u(up, 8)
    }

    /// Translates the instruction at `pc`. Returns whether the code goes on to the next one.
    fn inst(&mut self, pc: usize, inst: Inst) -> bool {
        let at = pc as i64;
        let r = |reg: Reg| i64::from(reg);
        match inst {
            Inst::Const { dst, w } => {
                let v = self.imm(w.raw() as i64);
                self.set(dst, v);
            }
            Inst::Move { dst, src } => {
                let v = self.reg(src);
                self.set(dst, v);
            }
            Inst::LoadCur { dst, var } => {
                let v = self.load(self.mem.cur, self.cur, var);
                self.set(dst, v);
            }
            Inst::LoadNext { dst, var } => {
                let v = self.load(self.mem.next, self.next, var);
                self.set(dst, v);
            }
            Inst::StoreNext { var, src } => {
                let v = self.reg(src);
                self.b.ins().store(self.mem.next, v, self.next, (var * 8) as i32);
            }
            Inst::Fresh => {
                self.call(H::Fresh, &[]);
            }
            Inst::GetSlot { dst, src, field, key } => {
                let (slow, done) = (self.b.create_block(), self.join());
                if let Some((addr, off)) = self.slot(src, field, key, slow) {
                    let w = self.b.ins().load(I64, self.mem.state(src), addr, off);
                    let absent = self.b.ins().icmp_imm_s(IntCC::Equal, w, ABSENT);
                    self.b.ins().brif(absent, slow, &[], done, &[BlockArg::Value(w)]);
                } else {
                    self.b.ins().jump(slow, &[]);
                }
                self.b.switch_to_block(slow);
                self.fallible(H::GetSlot, &[r(dst), src as i64, field.into(), r(key), at]);
                self.give_back(done, dst);
                self.joined(done, dst);
            }
            Inst::HasSlot { dst, src, field, key } => {
                let (slow, done) = (self.b.create_block(), self.join());
                if let Some((addr, off)) = self.slot(src, field, key, slow) {
                    let w = self.b.ins().load(I64, self.mem.state(src), addr, off);
                    let has = self.b.ins().icmp_imm_s(IntCC::NotEqual, w, ABSENT);
                    let has = self.bool_word(has);
                    self.give(done, has);
                } else {
                    self.b.ins().jump(slow, &[]);
                }
                self.b.switch_to_block(slow);
                self.call(H::HasSlot, &[r(dst), src as i64, field.into(), r(key)]);
                self.give_back(done, dst);
                self.joined(done, dst);
            }
            Inst::PutSlot { field, key, src } => {
                let (slow, done) = (self.b.create_block(), self.b.create_block());
                if let Some((addr, off)) = self.slot(Src::Next, field, key, slow) {
                    let v = self.reg(src);
                    self.b.ins().store(self.mem.next, v, addr, off);
                    self.b.ins().jump(done, &[]);
                } else {
                    self.b.ins().jump(slow, &[]);
                }
                self.b.switch_to_block(slow);
                self.call(H::PutSlot, &[field.into(), r(key), r(src)]);
                self.b.ins().jump(done, &[]);
                self.b.switch_to_block(done);
            }
            Inst::LoadField { dst, src, field } => {
                self.call(H::LoadField, &[r(dst), src as i64, field.into()]);
            }
            Inst::StoreField { field, src } => {
                self.call(H::StoreField, &[field.into(), r(src)]);
            }
            Inst::StoreMapAt { field, keys, vals, idx } => {
                self.call(H::StoreMapAt, &[field.into(), r(keys), r(vals), r(idx)]);
            }
            Inst::CopyField { field } => {
                // Slot by slot. The field isn't held whole in the next state: `Fresh` let go
                // of every field held whole, and a field is copied before anything writes
                // it (`start_field` in compile.rs).
                let code = self.code;
                let layout = &code.layout;
                let first = layout.fields[field as usize].slot;
                let width = layout.width(field as usize) as u32;
                for slot in first..first + width {
                    let w = self.load(self.mem.cur, self.cur, slot);
                    self.b.ins().store(self.mem.next, w, self.next, (slot * 8) as i32);
                }
            }
            Inst::Jump { to } => {
                let block = self.block(to.0);
                self.b.ins().jump(block, &[]);
                return false;
            }
            Inst::Test { cond, when, to } => {
                let c = self.reg(cond);
                let is_true = self.b.ins().icmp_imm_s(IntCC::Equal, c, Word::TRUE.raw() as i64);
                let (target, fall) = (self.block(to.0), self.block(pc as u32 + 1));
                if when {
                    self.b.ins().brif(is_true, target, &[], fall, &[]);
                } else {
                    self.b.ins().brif(is_true, fall, &[], target, &[]);
                }
                return false;
            }
            Inst::Call { to } => {
                let ret = self.code_id(pc + 1);
                self.call(H::Push, &[ret]);
                let block = self.block(to.0);
                self.b.ins().jump(block, &[]);
                return false;
            }
            Inst::Ret => {
                let id = self.call(H::Ret, &[]);
                let done = self.b.ins().icmp_imm_s(IntCC::SignedLessThan, id, 0);
                let ret = self.imm(RETURNED);
                self.b.ins().brif(
                    done,
                    self.exit,
                    &[BlockArg::Value(ret)],
                    self.dispatch,
                    &[BlockArg::Value(id)],
                );
                return false;
            }
            Inst::Emit { mask, site } => {
                // The slots the action left as they were, which machine code copies itself.
                let code = self.code;
                for &v in &code.masks[mask as usize] {
                    let w = self.load(self.mem.cur, self.cur, v);
                    self.b.ins().store(self.mem.next, w, self.next, (v * 8) as i32);
                }
                let s = self.fallible(H::Emit, &[site.into(), at]);
                let cont = self.b.create_block();
                let stop = self.b.ins().icmp_imm_s(IntCC::Equal, s, STOPPED);
                self.b.ins().brif(stop, self.exit, &[BlockArg::Value(s)], cont, &[]);
                self.b.switch_to_block(cont);
            }
            Inst::Split { it, nested, skip } => {
                let s = self.call(H::Split, &[it.into(), nested.into()]);
                let (run, not_run) = (self.b.create_block(), self.b.create_block());
                let go = self.b.ins().icmp_imm_s(IntCC::Equal, s, 0);
                self.b.ins().brif(go, run, &[], not_run, &[]);
                self.b.switch_to_block(not_run);
                let skips = self.b.ins().icmp_imm_s(IntCC::Equal, s, 1);
                let stopped = self.imm(STOPPED);
                let skip = self.block(skip.0);
                self.b.ins().brif(skips, skip, &[], self.exit, &[BlockArg::Value(stopped)]);
                self.b.switch_to_block(run);
            }
            Inst::Unsplit => {
                self.call(H::Unsplit, &[]);
            }
            Inst::Hit { arm } => {
                let flag = self.code.hits[arm as usize].as_ptr() as i64;
                let addr = self.imm(flag);
                let was = self.b.ins().load(I8, self.mem.hits, addr, 0);
                let (set, done) = (self.b.create_block(), self.b.create_block());
                self.b.ins().brif(was, done, &[], set, &[]);
                self.b.switch_to_block(set);
                let one = self.b.ins().iconst(I8, 1);
                self.b.ins().store(self.mem.hits, one, addr, 0);
                self.b.ins().jump(done, &[]);
                self.b.switch_to_block(done);
            }
            Inst::Fail { message } => {
                let s = self.call(H::Fail, &[message.into(), at]);
                self.b.ins().jump(self.exit, &[BlockArg::Value(s)]);
                return false;
            }
            Inst::IterStart { it, src } => {
                // Static-type-specialized iterator initialization:
                // - compile-time constant sets: WordStep / Bitset / Slice with zero runtime tag work
                // - Seq / Map (`NeverBitset`): direct `entry(w)`
                // - Set<Compound> (`EmptyOnly`): single `EMPTY_SET` check, else `entry(w)`
                // - Set<Atom/Enum <= 32> (`AlwaysAtom`/`AlwaysCtor`): branchless bitset
                // - `MaybeInt` / `MaybeAtom` / `MaybeCtor` / `Dynamic`: specialized fast path
                self.next_epoch(it);
                let flags = self.mem.iters;
                let iter = self.b.ins().iadd_imm_s(self.iters, i64::from(it) * ITER_SIZE);
                if let Some(&cw) = self.consts.get(&src) {
                    if let Some((mask, base, _)) = cw.small_set_parts() {
                        if mask == 0 {
                            let zero = self.b.ins().iconst(I64, 0);
                            self.start_iter(it, zero, zero, zero);
                        } else if let Some((first_word, cnt)) = contiguous_small_set(cw) {
                            let n = self.b.ins().iconst(I64, cnt as i64);
                            let zero = self.b.ins().iconst(I64, 0);
                            let lo = self.b.ins().iconst(I64, first_word as i64);
                            self.start_iter(it, n, zero, lo);
                        } else {
                            let m = self.b.ins().iconst(I64, mask as i64);
                            let zero = self.b.ins().iconst(I64, 0);
                            let sentinel =
                                self.b.ins().iconst(I64, i64::MIN | i64::from(mask.count_ones()));
                            let base_v = self.b.ins().iconst(I64, base as i64);
                            self.b.ins().store(flags, m, iter, ITER_POS);
                            self.b.ins().store(flags, zero, iter, ITER_N);
                            self.b.ins().store(flags, sentinel, iter, ITER_WORDS);
                            self.b.ins().store(flags, base_v, iter, ITER_LO);
                        }
                    } else {
                        let w = self.reg(src);
                        let (entry, len) = self.entry(w);
                        let words = self.b.ins().iadd_imm_s(entry, 8);
                        let zero = self.b.ins().iconst(I64, 0);
                        self.start_iter(it, len, words, zero);
                    }
                } else {
                    let w = self.reg(src);
                    match self.code.set_dom(pc) {
                        SetDom::NeverBitset => {
                            let (entry, len) = self.entry(w);
                            let words = self.b.ins().iadd_imm_s(entry, 8);
                            let zero = self.b.ins().iconst(I64, 0);
                            self.start_iter(it, len, words, zero);
                        }
                        SetDom::EmptyOnly => {
                            let is_empty = self.b.ins().icmp_imm_u(
                                IntCC::Equal,
                                w,
                                Word::EMPTY_SET.raw() as i64,
                            );
                            let (empty_blk, heap_blk, done_blk) = (
                                self.b.create_block(),
                                self.b.create_block(),
                                self.b.create_block(),
                            );
                            self.b.ins().brif(is_empty, empty_blk, &[], heap_blk, &[]);
                            self.b.switch_to_block(empty_blk);
                            let zero = self.b.ins().iconst(I64, 0);
                            self.start_iter(it, zero, zero, zero);
                            self.b.ins().jump(done_blk, &[]);
                            self.b.switch_to_block(heap_blk);
                            let (entry, len) = self.entry(w);
                            let words = self.b.ins().iadd_imm_s(entry, 8);
                            let zero = self.b.ins().iconst(I64, 0);
                            self.start_iter(it, len, words, zero);
                            self.b.ins().jump(done_blk, &[]);
                            self.b.switch_to_block(done_blk);
                        }
                        dom @ (SetDom::AlwaysAtom(_) | SetDom::AlwaysCtor(_)) => {
                            let (base_c, _) = dom.named_words().unwrap();
                            let mask = self.b.ins().band_imm_u(w, 0xFFFF_FFFFi64);
                            let cnt = self.b.ins().popcnt(mask);
                            let sign_bit = self.b.ins().iconst(I64, i64::MIN);
                            let sentinel = self.b.ins().bor(sign_bit, cnt);
                            let zero = self.b.ins().iconst(I64, 0);
                            let base_v = self.b.ins().iconst(I64, base_c as i64);
                            self.b.ins().store(flags, mask, iter, ITER_POS);
                            self.b.ins().store(flags, zero, iter, ITER_N);
                            self.b.ins().store(flags, sentinel, iter, ITER_WORDS);
                            self.b.ins().store(flags, base_v, iter, ITER_LO);
                        }
                        SetDom::MaybeInt => {
                            let tag = self.b.ins().ushr_imm_u(w, 56);
                            let is_small =
                                self.b.ins().icmp_imm_u(IntCC::Equal, tag, Tag::SmallIntSet as i64);
                            let (small_blk, heap_blk, done_blk) = (
                                self.b.create_block(),
                                self.b.create_block(),
                                self.b.create_block(),
                            );
                            self.b.ins().brif(is_small, small_blk, &[], heap_blk, &[]);
                            self.b.switch_to_block(small_blk);
                            let mask = self.b.ins().band_imm_u(w, ((1u64 << 56) - 1) as i64);
                            let cnt = self.b.ins().popcnt(mask);
                            let sign_bit = self.b.ins().iconst(I64, i64::MIN);
                            let sentinel = self.b.ins().bor(sign_bit, cnt);
                            let zero = self.b.ins().iconst(I64, 0);
                            let base_v = self.b.ins().iconst(I64, (Tag::Int as i64) << 56);
                            self.b.ins().store(flags, mask, iter, ITER_POS);
                            self.b.ins().store(flags, zero, iter, ITER_N);
                            self.b.ins().store(flags, sentinel, iter, ITER_WORDS);
                            self.b.ins().store(flags, base_v, iter, ITER_LO);
                            self.b.ins().jump(done_blk, &[]);
                            self.b.switch_to_block(heap_blk);
                            let (entry, len) = self.entry(w);
                            let words = self.b.ins().iadd_imm_s(entry, 8);
                            let zero = self.b.ins().iconst(I64, 0);
                            self.start_iter(it, len, words, zero);
                            self.b.ins().jump(done_blk, &[]);
                            self.b.switch_to_block(done_blk);
                        }
                        _ => {
                            let tag = self.b.ins().ushr_imm_u(w, 56);
                            let is_small = self.b.ins().icmp_imm_u(
                                IntCC::UnsignedGreaterThanOrEqual,
                                tag,
                                Tag::SmallIntSet as i64,
                            );
                            let (small_blk, heap_blk, done_blk) = (
                                self.b.create_block(),
                                self.b.create_block(),
                                self.b.create_block(),
                            );
                            self.b.ins().brif(is_small, small_blk, &[], heap_blk, &[]);

                            self.b.switch_to_block(small_blk);
                            let (mask, base, _) = self.small_set_parts(w, tag);
                            let cnt = self.b.ins().popcnt(mask);
                            let sign_bit = self.b.ins().iconst(I64, i64::MIN);
                            let sentinel = self.b.ins().bor(sign_bit, cnt);
                            let zero = self.b.ins().iconst(I64, 0);
                            self.b.ins().store(flags, mask, iter, ITER_POS);
                            self.b.ins().store(flags, zero, iter, ITER_N);
                            self.b.ins().store(flags, sentinel, iter, ITER_WORDS);
                            self.b.ins().store(flags, base, iter, ITER_LO);
                            self.b.ins().jump(done_blk, &[]);

                            self.b.switch_to_block(heap_blk);
                            let (entry, len) = self.entry(w);
                            let words = self.b.ins().iadd_imm_s(entry, 8);
                            let zero = self.b.ins().iconst(I64, 0);
                            self.start_iter(it, len, words, zero);
                            self.b.ins().jump(done_blk, &[]);

                            self.b.switch_to_block(done_blk);
                        }
                    }
                }
            }
            Inst::IterRange { it, lo, hi, inclusive } => {
                // As `Iter::range` when both ends are small integers, and the helper, which
                // makes the set, otherwise.
                let (l, h) = (self.reg(lo), self.reg(hi));
                let (small, slow, done) =
                    (self.b.create_block(), self.b.create_block(), self.b.create_block());
                let (small_l, small_h) = (self.is_small(l), self.is_small(h));
                let ok = self.b.ins().band(small_l, small_h);
                self.b.ins().brif(ok, small, &[], slow, &[]);
                self.b.switch_to_block(small);
                self.next_epoch(it);
                let (l, h) = (self.small(l), self.small(h));
                let span = self.b.ins().isub(h, l);
                let (n, empty) = if inclusive {
                    (
                        self.b.ins().iadd_imm_s(span, 1),
                        self.b.ins().icmp(IntCC::SignedLessThan, h, l),
                    )
                } else {
                    (span, self.b.ins().icmp(IntCC::SignedLessThanOrEqual, h, l))
                };
                let zero = self.b.ins().iconst(I64, 0);
                let n = self.b.ins().select(empty, zero, n);
                self.start_iter(it, n, zero, l);
                self.b.ins().jump(done, &[]);
                self.b.switch_to_block(slow);
                self.fallible(H::IterRange, &[it.into(), r(lo), r(hi), i64::from(inclusive), at]);
                self.b.ins().jump(done, &[]);
                self.b.switch_to_block(done);
            }
            Inst::IterMaps { it, keys, vals } => {
                self.fallible(H::IterMaps, &[it.into(), r(keys), r(vals), at]);
            }
            Inst::IterSubsets { it, src } => {
                self.fallible(H::IterSubsets, &[it.into(), r(src), at]);
            }
            Inst::IterNext { it, dst, done } => {
                // Static-mode-specialized iterator step: Slice / WordStep / Bitset emit zero
                // mode branches; Dynamic falls back to the 3-way dispatch.
                let flags = self.mem.iters;
                let iter = self.b.ins().iadd_imm_s(self.iters, i64::from(it) * ITER_SIZE);
                let pos = self.b.ins().load(I64, flags, iter, ITER_POS);
                let (target, fall) = (self.block(done.0), self.block(pc as u32 + 1));
                match self.iter_kinds[it as usize] {
                    IterKind::Slice => {
                        let n = self.b.ins().load(I64, flags, iter, ITER_N);
                        let step = self.b.create_block();
                        let finished = self.b.ins().icmp(IntCC::Equal, pos, n);
                        self.b.ins().brif(finished, target, &[], step, &[]);
                        self.b.switch_to_block(step);
                        let after = self.b.ins().iadd_imm_s(pos, 1);
                        self.b.ins().store(flags, after, iter, ITER_POS);
                        let words = self.b.ins().load(I64, flags, iter, ITER_WORDS);
                        let at = self.b.ins().ishl_imm_u(pos, 3);
                        let at = self.b.ins().iadd(words, at);
                        let w = self.b.ins().load(I64, self.mem.store, at, 0);
                        self.set(dst, w);
                        self.b.ins().jump(fall, &[]);
                    }
                    IterKind::WordStep => {
                        let n = self.b.ins().load(I64, flags, iter, ITER_N);
                        let step = self.b.create_block();
                        let finished = self.b.ins().icmp(IntCC::Equal, pos, n);
                        self.b.ins().brif(finished, target, &[], step, &[]);
                        self.b.switch_to_block(step);
                        let after = self.b.ins().iadd_imm_s(pos, 1);
                        self.b.ins().store(flags, after, iter, ITER_POS);
                        let lo = self.b.ins().load(I64, flags, iter, ITER_LO);
                        let w = self.b.ins().iadd(lo, pos);
                        self.set(dst, w);
                        self.b.ins().jump(fall, &[]);
                    }
                    IterKind::Bitset => {
                        let step = self.b.create_block();
                        let finished = self.b.ins().icmp_imm_u(IntCC::Equal, pos, 0);
                        self.b.ins().brif(finished, target, &[], step, &[]);
                        self.b.switch_to_block(step);
                        let idx = self.b.ins().ctz(pos);
                        let dec = self.b.ins().iadd_imm_s(pos, -1);
                        let next_mask = self.b.ins().band(pos, dec);
                        self.b.ins().store(flags, next_mask, iter, ITER_POS);
                        let base = self.b.ins().load(I64, flags, iter, ITER_LO);
                        let w = self.b.ins().bor(base, idx);
                        self.set(dst, w);
                        self.b.ins().jump(fall, &[]);
                    }
                    IterKind::Dynamic => {
                        let n = self.b.ins().load(I64, flags, iter, ITER_N);
                        let (step, special, bitset, slice, range) = (
                            self.b.create_block(),
                            self.b.create_block(),
                            self.b.create_block(),
                            self.b.create_block(),
                            self.b.create_block(),
                        );
                        let finished = self.b.ins().icmp(IntCC::Equal, pos, n);
                        self.b.ins().brif(finished, target, &[], step, &[]);
                        self.b.switch_to_block(step);
                        let words = self.b.ins().load(I64, flags, iter, ITER_WORDS);
                        let is_slice = self.b.ins().icmp_imm_s(IntCC::SignedGreaterThan, words, 0);
                        self.b.ins().brif(is_slice, slice, &[], special, &[]);

                        self.b.switch_to_block(special);
                        self.b.ins().brif(words, bitset, &[], range, &[]);

                        self.b.switch_to_block(bitset);
                        let idx = self.b.ins().ctz(pos);
                        let dec = self.b.ins().iadd_imm_s(pos, -1);
                        let next_mask = self.b.ins().band(pos, dec);
                        self.b.ins().store(flags, next_mask, iter, ITER_POS);
                        let base = self.b.ins().load(I64, flags, iter, ITER_LO);
                        let w = self.b.ins().bor(base, idx);
                        self.set(dst, w);
                        self.b.ins().jump(fall, &[]);

                        self.b.switch_to_block(slice);
                        let after = self.b.ins().iadd_imm_s(pos, 1);
                        self.b.ins().store(flags, after, iter, ITER_POS);
                        let at = self.b.ins().ishl_imm_u(pos, 3);
                        let at = self.b.ins().iadd(words, at);
                        let w = self.b.ins().load(I64, self.mem.store, at, 0);
                        self.set(dst, w);
                        self.b.ins().jump(fall, &[]);

                        self.b.switch_to_block(range);
                        let after = self.b.ins().iadd_imm_s(pos, 1);
                        self.b.ins().store(flags, after, iter, ITER_POS);
                        let lo = self.b.ins().load(I64, flags, iter, ITER_LO);
                        let v = self.b.ins().iadd(lo, pos);
                        let w = self.small_word(v);
                        self.set(dst, w);
                        self.b.ins().jump(fall, &[]);
                    }
                }
                return false;
            }
            Inst::Cached { epoch, it, to } => {
                let e = self.load(self.mem.epochs, self.epochs, it);
                let cached = self.reg(epoch);
                let hit = self.b.ins().icmp(IntCC::Equal, cached, e);
                let (target, fall) = (self.block(to.0), self.block(pc as u32 + 1));
                self.b.ins().brif(hit, target, &[], fall, &[]);
                return false;
            }
            Inst::Cache { dst, src, epoch, it } => {
                let v = self.reg(src);
                self.set(dst, v);
                let e = self.load(self.mem.epochs, self.epochs, it);
                self.set(epoch, e);
            }
            Inst::BuildStart { b } => {
                let builder = self.b.ins().iadd_imm_s(self.builders, i64::from(b) * BUILDER_SIZE);
                let zero = self.b.ins().iconst(I64, 0);
                self.b.ins().store(self.mem.builders, zero, builder, BUILDER_LEN);
            }
            Inst::BuildPush { b, src } => {
                // The word goes after the others while there is room, and the helper makes
                // room otherwise.
                let flags = self.mem.builders;
                let builder = self.b.ins().iadd_imm_s(self.builders, i64::from(b) * BUILDER_SIZE);
                let len = self.b.ins().load(I64, flags, builder, BUILDER_LEN);
                let cap = self.b.ins().load(I64, flags, builder, BUILDER_CAP);
                let (room, full, done) =
                    (self.b.create_block(), self.b.create_block(), self.b.create_block());
                let has_room = self.b.ins().icmp(IntCC::UnsignedLessThan, len, cap);
                self.b.ins().brif(has_room, room, &[], full, &[]);
                self.b.switch_to_block(room);
                let w = self.reg(src);
                let ptr = self.b.ins().load(I64, flags, builder, BUILDER_PTR);
                let slot = self.b.ins().ishl_imm_u(len, 3);
                let slot = self.b.ins().iadd(ptr, slot);
                self.b.ins().store(self.mem.built, w, slot, 0);
                let len = self.b.ins().iadd_imm_s(len, 1);
                self.b.ins().store(flags, len, builder, BUILDER_LEN);
                self.b.ins().jump(done, &[]);
                self.b.switch_to_block(full);
                self.fallible(H::BuildPush, &[b.into(), r(src), at]);
                self.b.ins().jump(done, &[]);
                self.b.switch_to_block(done);
            }
            Inst::BuildFinish { b, dst, kind } => {
                if kind != Build::Map && self.code.limited[b as usize].is_none() {
                    let h = match kind {
                        Build::Tuple => H::BuildTuple,
                        Build::Data => H::BuildData,
                        Build::Seq => H::BuildSeq,
                        Build::SortedMap => H::BuildSortedMap,
                        Build::Set => H::BuildSet,
                        Build::Map => unreachable!(),
                    };
                    let w = self.call(h, &[b.into()]);
                    self.set(dst, w);
                } else {
                    self.fallible(H::BuildFinish, &[b.into(), r(dst), kind as i64, at]);
                }
            }
            Inst::Op1 { op: Op1::Not, dst, a } => {
                let v = self.reg(a);
                let c = self.b.ins().icmp_imm_s(IntCC::NotEqual, v, Word::TRUE.raw() as i64);
                let w = self.bool_word(c);
                self.set(dst, w);
            }
            Inst::Op1 { op: Op1::Neg, dst, a } => {
                let v = self.reg(a);
                let (fast, slow, done) =
                    (self.b.create_block(), self.b.create_block(), self.join());
                let is_sm = self.is_small(v);
                self.b.ins().brif(is_sm, fast, &[], slow, &[]);
                self.b.switch_to_block(fast);
                let n = self.small(v);
                let neg = self.b.ins().ineg(n);
                let back = self.small(neg);
                let fits = self.b.ins().icmp(IntCC::Equal, back, neg);
                let ok = self.b.create_block();
                self.b.ins().brif(fits, ok, &[], slow, &[]);
                self.b.switch_to_block(ok);
                let w = self.small_word(neg);
                self.give(done, w);
                self.b.switch_to_block(slow);
                self.fallible(H::Op1, &[Op1::Neg as i64, r(dst), r(a), at]);
                self.give_back(done, dst);
                self.joined(done, dst);
            }
            Inst::Op1 { op: Op1::Len, dst, a } => {
                // Static-type-specialized cardinality: branchless popcnt for `AlwaysAtom`/`AlwaysCtor`,
                // zero tag checks for `Seq`/`Map`, single `EMPTY_SET` check for `Set<Compound>`.
                let w = self.reg(a);
                match self.code.set_dom(pc) {
                    SetDom::NeverBitset => {
                        let (_, len) = self.entry(w);
                        let tag = self.b.ins().ushr_imm_u(w, 56);
                        let map = self.b.ins().icmp_imm_s(IntCC::Equal, tag, Tag::Map as i64);
                        let keys = self.b.ins().ushr_imm_u(len, 1);
                        let n = self.b.ins().select(map, keys, len);
                        let n = self.small_word(n);
                        self.set(dst, n);
                    }
                    SetDom::EmptyOnly => {
                        let is_empty =
                            self.b.ins().icmp_imm_u(IntCC::Equal, w, Word::EMPTY_SET.raw() as i64);
                        let (empty_blk, heap_blk, done) =
                            (self.b.create_block(), self.b.create_block(), self.join());
                        self.b.ins().brif(is_empty, empty_blk, &[], heap_blk, &[]);
                        self.b.switch_to_block(empty_blk);
                        let z = self.b.ins().iconst(I64, Word::int(0).raw() as i64);
                        self.give(done, z);
                        self.b.switch_to_block(heap_blk);
                        let (_, len) = self.entry(w);
                        let n = self.small_word(len);
                        self.give(done, n);
                        self.joined(done, dst);
                    }
                    SetDom::AlwaysAtom(_) | SetDom::AlwaysCtor(_) => {
                        let mask = self.b.ins().band_imm_u(w, 0xFFFF_FFFFi64);
                        let n = self.b.ins().popcnt(mask);
                        let n = self.small_word(n);
                        self.set(dst, n);
                    }
                    SetDom::MaybeInt => {
                        let tag = self.b.ins().ushr_imm_u(w, 56);
                        let is_small =
                            self.b.ins().icmp_imm_u(IntCC::Equal, tag, Tag::SmallIntSet as i64);
                        let (small_blk, heap_blk, done) =
                            (self.b.create_block(), self.b.create_block(), self.join());
                        self.b.ins().brif(is_small, small_blk, &[], heap_blk, &[]);
                        self.b.switch_to_block(small_blk);
                        let mask = self.b.ins().band_imm_u(w, ((1u64 << 56) - 1) as i64);
                        let n = self.b.ins().popcnt(mask);
                        let n = self.small_word(n);
                        self.give(done, n);
                        self.b.switch_to_block(heap_blk);
                        let (_, len) = self.entry(w);
                        let n = self.small_word(len);
                        self.give(done, n);
                        self.joined(done, dst);
                    }
                    _ => {
                        let tag = self.b.ins().ushr_imm_u(w, 56);
                        let is_small = self.b.ins().icmp_imm_u(
                            IntCC::UnsignedGreaterThanOrEqual,
                            tag,
                            Tag::SmallIntSet as i64,
                        );
                        let (small_blk, heap_blk, done) =
                            (self.b.create_block(), self.b.create_block(), self.join());
                        self.b.ins().brif(is_small, small_blk, &[], heap_blk, &[]);

                        self.b.switch_to_block(small_blk);
                        let (mask, _, _) = self.small_set_parts(w, tag);
                        let n = self.b.ins().popcnt(mask);
                        let n = self.small_word(n);
                        self.give(done, n);

                        self.b.switch_to_block(heap_blk);
                        let (_, len) = self.entry(w);
                        let map = self.b.ins().icmp_imm_s(IntCC::Equal, tag, Tag::Map as i64);
                        let keys = self.b.ins().ushr_imm_u(len, 1);
                        let n = self.b.ins().select(map, keys, len);
                        let n = self.small_word(n);
                        self.give(done, n);
                        self.joined(done, dst);
                    }
                }
            }
            Inst::Op1 { op: Op1::CtorOf, dst, a } => {
                // A constructor's `Ctor` word: the word itself without a payload, unpacked inline
                // from `SmallCtor1`, or the store entry's first word for heap `Data`.
                let w = self.reg(a);
                let (non_bare, small, entry, done) = (
                    self.b.create_block(),
                    self.b.create_block(),
                    self.b.create_block(),
                    self.b.create_block(),
                );
                self.b.append_block_param(done, I64);
                let tag = self.b.ins().ushr_imm_u(w, 56);
                let bare = self.b.ins().icmp_imm_s(IntCC::Equal, tag, Tag::Ctor as i64);
                self.b.ins().brif(bare, done, &[BlockArg::Value(w)], non_bare, &[]);

                self.b.switch_to_block(non_bare);
                let is_small = self.b.ins().icmp_imm_s(IntCC::Equal, tag, Tag::SmallCtor1 as i64);
                self.b.ins().brif(is_small, small, &[], entry, &[]);

                self.b.switch_to_block(small);
                let ty = self.b.ins().ushr_imm_u(w, 42);
                let ty = self.b.ins().band_imm_u(ty, 0x3FFFi64);
                let idx = self.b.ins().ushr_imm_u(w, 36);
                let idx = self.b.ins().band_imm_u(idx, 0x3Fi64);
                let ty_sh = self.b.ins().ishl_imm_u(ty, 32);
                let hdr = self.b.ins().iconst(I64, (Tag::Ctor as i64) << 56);
                let c1 = self.b.ins().bor(hdr, ty_sh);
                let c2 = self.b.ins().bor(c1, idx);
                self.b.ins().jump(done, &[BlockArg::Value(c2)]);

                self.b.switch_to_block(entry);
                let ctor = self.entry_word(w, 1);
                self.b.ins().jump(done, &[BlockArg::Value(ctor)]);

                self.b.switch_to_block(done);
                let ctor = self.b.block_params(done)[0];
                self.set(dst, ctor);
            }
            Inst::Op1 { op: op @ (Op1::Head | Op1::Min | Op1::Max), dst, a } => {
                let w = self.reg(a);
                let (slow, done) = (self.b.create_block(), self.join());
                if op != Op1::Head {
                    let tag = self.b.ins().ushr_imm_u(w, 56);
                    let is_small = self.b.ins().icmp_imm_u(
                        IntCC::UnsignedGreaterThanOrEqual,
                        tag,
                        Tag::SmallIntSet as i64,
                    );
                    let (small_blk, small_ok, heap_blk, fast) = (
                        self.b.create_block(),
                        self.b.create_block(),
                        self.b.create_block(),
                        self.b.create_block(),
                    );
                    self.b.ins().brif(is_small, small_blk, &[], heap_blk, &[]);

                    self.b.switch_to_block(small_blk);
                    let (mask, base, _) = self.small_set_parts(w, tag);
                    let nonempty = self.b.ins().icmp_imm_u(IntCC::NotEqual, mask, 0);
                    self.b.ins().brif(nonempty, small_ok, &[], slow, &[]);
                    self.b.switch_to_block(small_ok);
                    let idx = if op == Op1::Max {
                        let lz = self.b.ins().clz(mask);
                        let c63 = self.b.ins().iconst(I64, 63);
                        self.b.ins().isub(c63, lz)
                    } else {
                        self.b.ins().ctz(mask)
                    };
                    let v = self.b.ins().bor(base, idx);
                    self.give(done, v);

                    self.b.switch_to_block(heap_blk);
                    let (entry, len) = self.entry(w);
                    let ok = self.b.ins().icmp_imm_u(IntCC::NotEqual, len, 0);
                    self.b.ins().brif(ok, fast, &[], slow, &[]);
                    self.b.switch_to_block(fast);
                    let v = if op == Op1::Max {
                        let at = self.b.ins().ishl_imm_u(len, 3);
                        let at = self.b.ins().iadd(entry, at);
                        self.b.ins().load(I64, self.mem.store, at, 0)
                    } else {
                        self.b.ins().load(I64, self.mem.store, entry, 8)
                    };
                    self.give(done, v);
                } else {
                    let fast = self.b.create_block();
                    let (entry, len) = self.entry(w);
                    let ok = self.b.ins().icmp_imm_u(IntCC::NotEqual, len, 0);
                    self.b.ins().brif(ok, fast, &[], slow, &[]);
                    self.b.switch_to_block(fast);
                    let v = self.b.ins().load(I64, self.mem.store, entry, 8);
                    self.give(done, v);
                }
                self.b.switch_to_block(slow);
                self.fallible(H::Op1, &[op as i64, r(dst), r(a), at]);
                self.give_back(done, dst);
                self.joined(done, dst);
            }
            Inst::Op1 { op: Op1::ToNat, dst, a } => {
                let w = self.reg(a);
                let (fast, slow, done) =
                    (self.b.create_block(), self.b.create_block(), self.join());
                let is_sm = self.is_small(w);
                let n = self.small(w);
                let non_neg = self.b.ins().icmp_imm_s(IntCC::SignedGreaterThanOrEqual, n, 0);
                let ok = self.b.ins().band(is_sm, non_neg);
                self.b.ins().brif(ok, fast, &[], slow, &[]);
                self.b.switch_to_block(fast);
                self.give(done, w);
                self.b.switch_to_block(slow);
                self.fallible(H::Op1, &[Op1::ToNat as i64, r(dst), r(a), at]);
                self.give_back(done, dst);
                self.joined(done, dst);
            }
            Inst::Op1 { op: Op1::Keys, dst, a } => {
                let va = self.reg(a);
                let w = self.call_vals(H::Op1Keys, &[va]);
                self.set(dst, w);
            }
            Inst::Op1 { op: Op1::Elements, dst, a } => {
                let va = self.reg(a);
                let w = self.call_vals(H::Op1Elements, &[va]);
                self.set(dst, w);
            }
            Inst::Op1 { op: Op1::UnionAll, dst, a } => {
                let va = self.reg(a);
                let w = self.call_vals(H::Op1UnionAll, &[va]);
                self.set(dst, w);
            }
            Inst::Op1 { op, dst, a } => {
                self.fallible(H::Op1, &[op as i64, r(dst), r(a), at]);
            }
            Inst::Op2 { op: op @ (Op2::Eq | Op2::Ne), dst, a, b } => {
                let (x, y) = (self.reg(a), self.reg(b));
                let cc = if op == Op2::Eq { IntCC::Equal } else { IntCC::NotEqual };
                let c = self.b.ins().icmp(cc, x, y);
                let w = self.bool_word(c);
                self.set(dst, w);
            }
            Inst::Op2 {
                op:
                    op @ (Op2::Lt
                    | Op2::Le
                    | Op2::Gt
                    | Op2::Ge
                    | Op2::Add
                    | Op2::Sub
                    | Op2::Mul
                    | Op2::Div
                    | Op2::Rem),
                dst,
                a,
                b,
            } => self.small_op(op, dst, a, b, at),
            Inst::Op2 { op: Op2::Index, dst, a, b } => {
                let (seq, idx) = (self.reg(a), self.reg(b));
                let (fast, slow, done) =
                    (self.b.create_block(), self.b.create_block(), self.join());
                let is_sm = self.is_small(idx);
                let i = self.small(idx);
                let (entry, len) = self.entry(seq);
                // Unsigned `<` checks `0 <= i < len` in a single compare.
                let in_bounds = self.b.ins().icmp(IntCC::UnsignedLessThan, i, len);
                let ok = self.b.ins().band(is_sm, in_bounds);
                self.b.ins().brif(ok, fast, &[], slow, &[]);
                self.b.switch_to_block(fast);
                let off = self.b.ins().ishl_imm_u(i, 3);
                let ptr = self.b.ins().iadd(entry, off);
                let v = self.b.ins().load(I64, self.mem.store, ptr, 8);
                self.give(done, v);
                self.b.switch_to_block(slow);
                self.fallible(H::Op2, &[Op2::Index as i64, r(dst), r(a), r(b), at]);
                self.give_back(done, dst);
                self.joined(done, dst);
            }
            Inst::Op2 { op: Op2::Ctor1, dst, a, b } => {
                // Fast unboxed `SmallCtor1` packing for `Option<T>` / 1-field variants when
                // `ty < 2^14`, `idx < 2^6`, and payload is Bool / 34-bit Int / Atom / Ctor0.
                let (c, p) = (self.reg(a), self.reg(b));
                let (chk_pay, pack_bool, chk_int, pack_int, chk_named, pack_named, slow, done) = (
                    self.b.create_block(),
                    self.b.create_block(),
                    self.b.create_block(),
                    self.b.create_block(),
                    self.b.create_block(),
                    self.b.create_block(),
                    self.b.create_block(),
                    self.join(),
                );
                let ty = self.b.ins().ushr_imm_u(c, 32);
                let ty = self.b.ins().band_imm_u(ty, 0xFF_FFFFi64);
                let idx = self.b.ins().band_imm_u(c, 0xFFFF_FFFFi64);
                let ty_ok = self.b.ins().icmp_imm_u(IntCC::UnsignedLessThan, ty, 1 << 14);
                let idx_ok = self.b.ins().icmp_imm_u(IntCC::UnsignedLessThan, idx, 1 << 6);
                let hdr_ok = self.b.ins().band(ty_ok, idx_ok);
                self.b.ins().brif(hdr_ok, chk_pay, &[], slow, &[]);

                self.b.switch_to_block(chk_pay);
                let tag_bits = self.b.ins().iconst(I64, (Tag::SmallCtor1 as i64) << 56);
                let ty_sh = self.b.ins().ishl_imm_u(ty, 42);
                let idx_sh = self.b.ins().ishl_imm_u(idx, 36);
                let hdr0 = self.b.ins().bor(tag_bits, ty_sh);
                let hdr = self.b.ins().bor(hdr0, idx_sh);
                let ptag = self.b.ins().ushr_imm_u(p, 56);
                let is_bool = self.b.ins().icmp_imm_u(IntCC::Equal, ptag, Tag::Bool as i64);
                self.b.ins().brif(is_bool, pack_bool, &[], chk_int, &[]);

                self.b.switch_to_block(pack_bool);
                let bv = self.b.ins().band_imm_u(p, 1);
                let w_bool = self.b.ins().bor(hdr, bv);
                self.give(done, w_bool);

                self.b.switch_to_block(chk_int);
                let is_int = self.b.ins().icmp_imm_u(IntCC::Equal, ptag, Tag::Int as i64);
                self.b.ins().brif(is_int, pack_int, &[], chk_named, &[]);

                self.b.switch_to_block(pack_int);
                let sh8 = self.b.ins().ishl_imm_u(p, 8);
                let n = self.b.ins().sshr_imm_u(sh8, 8);
                let bias = self.b.ins().iconst(I64, 1i64 << 33);
                let shifted = self.b.ins().iadd(n, bias);
                let lim34 = self.b.ins().iconst(I64, 1i64 << 34);
                let fits = self.b.ins().icmp(IntCC::UnsignedLessThan, shifted, lim34);
                let int_ok = self.b.create_block();
                self.b.ins().brif(fits, int_ok, &[], slow, &[]);

                self.b.switch_to_block(int_ok);
                let mask34 = self.b.ins().iconst(I64, (1i64 << 34) - 1);
                let pay_i = self.b.ins().band(n, mask34);
                let pk1 = self.b.ins().iconst(I64, 1i64 << 34);
                let w1 = self.b.ins().bor(hdr, pk1);
                let w_int = self.b.ins().bor(w1, pay_i);
                self.give(done, w_int);

                self.b.switch_to_block(chk_named);
                let is_atom = self.b.ins().icmp_imm_u(IntCC::Equal, ptag, Tag::Atom as i64);
                let is_ctor = self.b.ins().icmp_imm_u(IntCC::Equal, ptag, Tag::Ctor as i64);
                let is_named = self.b.ins().bor(is_atom, is_ctor);
                self.b.ins().brif(is_named, pack_named, &[], slow, &[]);

                self.b.switch_to_block(pack_named);
                let nty = self.b.ins().ushr_imm_u(p, 32);
                let nty = self.b.ins().band_imm_u(nty, 0xFF_FFFFi64);
                let nidx = self.b.ins().band_imm_u(p, 0xFFFF_FFFFi64);
                let nty_ok = self.b.ins().icmp_imm_u(IntCC::UnsignedLessThan, nty, 1 << 14);
                let nidx_ok = self.b.ins().icmp_imm_u(IntCC::UnsignedLessThan, nidx, 1 << 20);
                let named_ok = self.b.ins().band(nty_ok, nidx_ok);
                let emit_named = self.b.create_block();
                self.b.ins().brif(named_ok, emit_named, &[], slow, &[]);

                self.b.switch_to_block(emit_named);
                let pk2 = self.b.ins().iconst(I64, 2i64 << 34);
                let pk3 = self.b.ins().iconst(I64, 3i64 << 34);
                let pk = self.b.ins().select(is_atom, pk2, pk3);
                let nty_sh = self.b.ins().ishl_imm_u(nty, 20);
                let w_n1 = self.b.ins().bor(hdr, pk);
                let w_n2 = self.b.ins().bor(w_n1, nty_sh);
                let w_named = self.b.ins().bor(w_n2, nidx);
                self.give(done, w_named);

                self.b.switch_to_block(slow);
                let w_slow = self.call_vals(H::Op2Ctor1, &[c, p]);
                self.give(done, w_slow);
                self.joined(done, dst);
            }
            Inst::Op2 { op: Op2::In, dst, a, b } => self.member(pc, dst, a, b, at),
            Inst::Op2 { op: op @ (Op2::Get | Op2::HasKey), dst, a, b } => {
                self.lookup(op, dst, a, b, at)
            }
            Inst::Op2 { op: op @ (Op2::With | Op2::Without), dst, a, b } => {
                let (s, x) = (self.reg(a), self.reg(b));
                let h = if op == Op2::With { H::Op2With } else { H::Op2Without };
                match self.code.set_dom(pc) {
                    SetDom::EmptyOnly => {
                        let w = self.call_vals(h, &[s, x]);
                        self.set(dst, w);
                    }
                    dom @ (SetDom::AlwaysAtom(_) | SetDom::AlwaysCtor(_)) => {
                        // Branchless O(1) update (every value of type `Set<T>` is unboxed).
                        let (base_c, hdr_c) = dom.named_words().unwrap();
                        let base_v = self.b.ins().iconst(I64, base_c as i64);
                        let d = self.b.ins().bxor(x, base_v);
                        let one = self.b.ins().iconst(I64, 1);
                        let bit = self.b.ins().ishl(one, d);
                        let mask = self.b.ins().band_imm_u(s, 0xFFFF_FFFFi64);
                        let hdr_v = self.b.ins().iconst(I64, hdr_c as i64);
                        let w = if op == Op2::With {
                            let next_m = self.b.ins().bor(mask, bit);
                            self.b.ins().bor(hdr_v, next_m)
                        } else {
                            let not_bit = self.b.ins().bnot(bit);
                            let next_m = self.b.ins().band(mask, not_bit);
                            let combined = self.b.ins().bor(hdr_v, next_m);
                            let is_empty = self.b.ins().icmp_imm_u(IntCC::Equal, next_m, 0);
                            let empty = self.b.ins().iconst(I64, Word::EMPTY_SET.raw() as i64);
                            self.b.ins().select(is_empty, empty, combined)
                        };
                        self.set(dst, w);
                    }
                    SetDom::MaybeInt => {
                        let tag = self.b.ins().ushr_imm_u(s, 56);
                        let is_small =
                            self.b.ins().icmp_imm_u(IntCC::Equal, tag, Tag::SmallIntSet as i64);
                        let (small_blk, slow, done) =
                            (self.b.create_block(), self.b.create_block(), self.join());
                        self.b.ins().brif(is_small, small_blk, &[], slow, &[]);
                        self.b.switch_to_block(small_blk);
                        let base_v = self.b.ins().iconst(I64, (Tag::Int as i64) << 56);
                        let d = self.b.ins().bxor(x, base_v);
                        let in_lim = self.b.ins().icmp_imm_u(IntCC::UnsignedLessThan, d, 56);
                        if op == Op2::With {
                            let hit = self.b.create_block();
                            self.b.ins().brif(in_lim, hit, &[], slow, &[]);
                            self.b.switch_to_block(hit);
                            let one = self.b.ins().iconst(I64, 1);
                            let bit = self.b.ins().ishl(one, d);
                            let w = self.b.ins().bor(s, bit);
                            self.give(done, w);
                        } else {
                            let one = self.b.ins().iconst(I64, 1);
                            let bit = self.b.ins().ishl(one, d);
                            let not_bit = self.b.ins().bnot(bit);
                            let cleared = self.b.ins().band(s, not_bit);
                            let w = self.b.ins().select(in_lim, cleared, s);
                            self.give(done, w);
                        }
                        self.b.switch_to_block(slow);
                        let w = self.call_vals(h, &[s, x]);
                        self.give(done, w);
                        self.joined(done, dst);
                    }
                    _ => {
                        let tag = self.b.ins().ushr_imm_u(s, 56);
                        let is_small = self.b.ins().icmp_imm_u(
                            IntCC::UnsignedGreaterThanOrEqual,
                            tag,
                            Tag::SmallIntSet as i64,
                        );
                        let (small_blk, slow, done) =
                            (self.b.create_block(), self.b.create_block(), self.join());
                        self.b.ins().brif(is_small, small_blk, &[], slow, &[]);

                        self.b.switch_to_block(small_blk);
                        let (mask, base, limit) = self.small_set_parts(s, tag);
                        let d = self.b.ins().bxor(x, base);
                        let in_lim = self.b.ins().icmp(IntCC::UnsignedLessThan, d, limit);
                        if op == Op2::With {
                            let hit = self.b.create_block();
                            self.b.ins().brif(in_lim, hit, &[], slow, &[]);
                            self.b.switch_to_block(hit);
                            let one = self.b.ins().iconst(I64, 1);
                            let bit = self.b.ins().ishl(one, d);
                            let w = self.b.ins().bor(s, bit);
                            self.give(done, w);
                        } else {
                            let one = self.b.ins().iconst(I64, 1);
                            let bit = self.b.ins().ishl(one, d);
                            let not_bit = self.b.ins().bnot(bit);
                            let cleared = self.b.ins().band(mask, not_bit);
                            let new_mask = self.b.ins().select(in_lim, cleared, mask);
                            let hdr = self.b.ins().bxor(s, mask);
                            let combined = self.b.ins().bor(hdr, new_mask);
                            let is_empty = self.b.ins().icmp_imm_u(IntCC::Equal, new_mask, 0);
                            let empty = self.b.ins().iconst(I64, Word::EMPTY_SET.raw() as i64);
                            let w = self.b.ins().select(is_empty, empty, combined);
                            self.give(done, w);
                        }

                        self.b.switch_to_block(slow);
                        let w = self.call_vals(h, &[s, x]);
                        self.give(done, w);
                        self.joined(done, dst);
                    }
                }
            }
            Inst::Op2 {
                op: op @ (Op2::Union | Op2::Intersect | Op2::Diff | Op2::Subset | Op2::Disjoint),
                dst,
                a,
                b,
            } => {
                // Static-type-specialized boolean algebra: branchless O(1) for `AlwaysAtom`/`AlwaysCtor`,
                // zero wasted bitset code for `Set<Compound>` (`EmptyOnly`).
                let (va, vb) = (self.reg(a), self.reg(b));
                let h = match op {
                    Op2::Union => H::Op2Union,
                    Op2::Intersect => H::Op2Intersect,
                    Op2::Diff => H::Op2Diff,
                    Op2::Subset => H::Op2Subset,
                    Op2::Disjoint => H::Op2Disjoint,
                    _ => unreachable!(),
                };
                match self.code.set_dom(pc) {
                    SetDom::EmptyOnly => {
                        let w = self.call_vals(h, &[va, vb]);
                        self.set(dst, w);
                    }
                    dom @ (SetDom::AlwaysAtom(_) | SetDom::AlwaysCtor(_)) => {
                        let (_, hdr_c) = dom.named_words().unwrap();
                        let empty = self.b.ins().iconst(I64, Word::EMPTY_SET.raw() as i64);
                        let w = match op {
                            Op2::Union => {
                                let raw = self.b.ins().bor(va, vb);
                                let m = self.b.ins().band_imm_u(raw, 0xFFFF_FFFFi64);
                                let hdr_v = self.b.ins().iconst(I64, hdr_c as i64);
                                let combined = self.b.ins().bor(hdr_v, m);
                                let is_empty = self.b.ins().icmp_imm_u(IntCC::Equal, m, 0);
                                self.b.ins().select(is_empty, empty, combined)
                            }
                            Op2::Intersect => {
                                let raw = self.b.ins().band(va, vb);
                                let m = self.b.ins().band_imm_u(raw, 0xFFFF_FFFFi64);
                                let hdr_v = self.b.ins().iconst(I64, hdr_c as i64);
                                let combined = self.b.ins().bor(hdr_v, m);
                                let is_empty = self.b.ins().icmp_imm_u(IntCC::Equal, m, 0);
                                self.b.ins().select(is_empty, empty, combined)
                            }
                            Op2::Diff => {
                                let not_b = self.b.ins().bnot(vb);
                                let raw = self.b.ins().band(va, not_b);
                                let m = self.b.ins().band_imm_u(raw, 0xFFFF_FFFFi64);
                                let hdr_v = self.b.ins().iconst(I64, hdr_c as i64);
                                let combined = self.b.ins().bor(hdr_v, m);
                                let is_empty = self.b.ins().icmp_imm_u(IntCC::Equal, m, 0);
                                self.b.ins().select(is_empty, empty, combined)
                            }
                            Op2::Subset => {
                                let ma = self.b.ins().band_imm_u(va, 0xFFFF_FFFFi64);
                                let mb = self.b.ins().band_imm_u(vb, 0xFFFF_FFFFi64);
                                let inter = self.b.ins().band(ma, mb);
                                let sub = self.b.ins().icmp(IntCC::Equal, inter, ma);
                                self.bool_word(sub)
                            }
                            Op2::Disjoint => {
                                let raw = self.b.ins().band(va, vb);
                                let m = self.b.ins().band_imm_u(raw, 0xFFFF_FFFFi64);
                                let none = self.b.ins().icmp_imm_u(IntCC::Equal, m, 0);
                                self.bool_word(none)
                            }
                            _ => unreachable!(),
                        };
                        self.set(dst, w);
                    }
                    SetDom::MaybeInt => {
                        let ta = self.b.ins().ushr_imm_u(va, 56);
                        let tb = self.b.ins().ushr_imm_u(vb, 56);
                        let sa = self.b.ins().icmp_imm_u(IntCC::Equal, ta, Tag::SmallIntSet as i64);
                        let sb = self.b.ins().icmp_imm_u(IntCC::Equal, tb, Tag::SmallIntSet as i64);
                        let both = self.b.ins().band(sa, sb);
                        let (fast, slow, done) =
                            (self.b.create_block(), self.b.create_block(), self.join());
                        self.b.ins().brif(both, fast, &[], slow, &[]);
                        self.b.switch_to_block(fast);
                        let w = match op {
                            Op2::Union => self.b.ins().bor(va, vb),
                            Op2::Intersect => self.b.ins().band(va, vb),
                            Op2::Diff => {
                                let not_b = self.b.ins().bnot(vb);
                                let d = self.b.ins().band(va, not_b);
                                let p = self.b.ins().band_imm_u(d, ((1u64 << 56) - 1) as i64);
                                let hdr = self.b.ins().iconst(I64, Word::EMPTY_SET.raw() as i64);
                                self.b.ins().bor(hdr, p)
                            }
                            Op2::Subset => {
                                let inter = self.b.ins().band(va, vb);
                                let sub = self.b.ins().icmp(IntCC::Equal, inter, va);
                                self.bool_word(sub)
                            }
                            Op2::Disjoint => {
                                let inter = self.b.ins().band(va, vb);
                                let p = self.b.ins().band_imm_u(inter, ((1u64 << 56) - 1) as i64);
                                let none = self.b.ins().icmp_imm_u(IntCC::Equal, p, 0);
                                self.bool_word(none)
                            }
                            _ => unreachable!(),
                        };
                        self.give(done, w);
                        self.b.switch_to_block(slow);
                        let w = self.call_vals(h, &[va, vb]);
                        self.give(done, w);
                        self.joined(done, dst);
                    }
                    _ => {
                        let tag_a = self.b.ins().ushr_imm_u(va, 56);
                        let is_small = self.b.ins().icmp_imm_u(
                            IntCC::UnsignedGreaterThanOrEqual,
                            tag_a,
                            Tag::SmallIntSet as i64,
                        );
                        let (check_dom, fast, slow, done) = (
                            self.b.create_block(),
                            self.b.create_block(),
                            self.b.create_block(),
                            self.join(),
                        );
                        self.b.ins().brif(is_small, check_dom, &[], slow, &[]);

                        self.b.switch_to_block(check_dom);
                        let is_int =
                            self.b.ins().icmp_imm_u(IntCC::Equal, tag_a, Tag::SmallIntSet as i64);
                        let hdr_int = self.b.ins().iconst(I64, 0xFF00_0000_0000_0000u64 as i64);
                        let hdr_named = self.b.ins().iconst(I64, 0xFFFF_FFFF_0000_0000u64 as i64);
                        let hdr_mask = self.b.ins().select(is_int, hdr_int, hdr_named);
                        let ha = self.b.ins().band(va, hdr_mask);
                        let hb = self.b.ins().band(vb, hdr_mask);
                        let same_dom = self.b.ins().icmp(IntCC::Equal, ha, hb);
                        self.b.ins().brif(same_dom, fast, &[], slow, &[]);

                        self.b.switch_to_block(fast);
                        let empty = self.b.ins().iconst(I64, Word::EMPTY_SET.raw() as i64);
                        let w = match op {
                            Op2::Union => self.b.ins().bor(va, vb),
                            Op2::Intersect => {
                                let r = self.b.ins().band(va, vb);
                                let payload_mask = self.b.ins().bnot(hdr_mask);
                                let payload = self.b.ins().band(r, payload_mask);
                                let is_empty = self.b.ins().icmp_imm_u(IntCC::Equal, payload, 0);
                                self.b.ins().select(is_empty, empty, r)
                            }
                            Op2::Diff => {
                                let not_b = self.b.ins().bnot(vb);
                                let diff = self.b.ins().band(va, not_b);
                                let payload_mask = self.b.ins().bnot(hdr_mask);
                                let payload = self.b.ins().band(diff, payload_mask);
                                let combined = self.b.ins().bor(ha, payload);
                                let is_empty = self.b.ins().icmp_imm_u(IntCC::Equal, payload, 0);
                                self.b.ins().select(is_empty, empty, combined)
                            }
                            Op2::Subset => {
                                let inter = self.b.ins().band(va, vb);
                                let sub = self.b.ins().icmp(IntCC::Equal, inter, va);
                                self.bool_word(sub)
                            }
                            Op2::Disjoint => {
                                let inter = self.b.ins().band(va, vb);
                                let payload_mask = self.b.ins().bnot(hdr_mask);
                                let payload = self.b.ins().band(inter, payload_mask);
                                let none = self.b.ins().icmp_imm_u(IntCC::Equal, payload, 0);
                                self.bool_word(none)
                            }
                            _ => unreachable!(),
                        };
                        self.give(done, w);

                        self.b.switch_to_block(slow);
                        let w = self.call_vals(h, &[va, vb]);
                        self.give(done, w);
                        self.joined(done, dst);
                    }
                }
            }
            Inst::Op2 { op: op @ (Op2::Push | Op2::Concat | Op2::Remove), dst, a, b } => {
                let (va, vb) = (self.reg(a), self.reg(b));
                let h = match op {
                    Op2::Push => H::Op2Push,
                    Op2::Concat => H::Op2Concat,
                    Op2::Remove => H::Op2Remove,
                    _ => unreachable!(),
                };
                let w = self.call_vals(h, &[va, vb]);
                self.set(dst, w);
            }
            Inst::Op2 { op, dst, a, b } => {
                self.fallible(H::Op2, &[op as i64, r(dst), r(a), r(b), at]);
            }
            Inst::Op3 { op: Op3::Put, dst, a, b, c } => {
                let (va, vb, vc) = (self.reg(a), self.reg(b), self.reg(c));
                let w = self.call_vals(H::Op3Put, &[va, vb, vc]);
                self.set(dst, w);
            }
            Inst::Op3 { op: Op3::InMaps, dst, a, b, c } => {
                let (va, vb, vc) = (self.reg(a), self.reg(b), self.reg(c));
                let w = self.call_vals(H::Op3InMaps, &[va, vb, vc]);
                self.set(dst, w);
            }
            Inst::Op3 { op, dst, a, b, c } => {
                self.fallible(H::Op3, &[op as i64, r(dst), r(a), r(b), r(c), at]);
            }
            Inst::BitVec { .. } => {
                self.fallible(H::BitVec, &[at]);
            }
            Inst::Float { .. } => {
                self.fallible(H::Float, &[at]);
            }
            Inst::Rational { .. } => {
                self.fallible(H::Rational, &[at]);
            }
            Inst::Text { .. } => {
                self.fallible(H::Text, &[at]);
            }
            Inst::Field { dst, src, index } => {
                let t = self.reg(src);
                let w = self.entry_word(t, index + 1);
                self.set(dst, w);
            }
            Inst::SetField { dst, src, index, value } => {
                let (vt, vi, vv) = (self.reg(src), self.imm(index), self.reg(value));
                let w = self.call_vals(H::SetField, &[vt, vi, vv]);
                self.set(dst, w);
            }
            Inst::Payload { dst, src, index } => {
                // A constructor with a payload is either an unboxed `SmallCtor1` (index 0) or a
                // heap `Data` store entry: its `Ctor` word, then its fields.
                let w = self.reg(src);
                let (fast, non_data, slow, done) = (
                    self.b.create_block(),
                    self.b.create_block(),
                    self.b.create_block(),
                    self.join(),
                );
                let tag = self.b.ins().ushr_imm_u(w, 56);
                let data = self.b.ins().icmp_imm_s(IntCC::Equal, tag, Tag::Data as i64);
                self.b.ins().brif(data, fast, &[], non_data, &[]);

                self.b.switch_to_block(fast);
                let v = self.entry_word(w, index + 2);
                self.give(done, v);

                self.b.switch_to_block(non_data);
                if index == 0 {
                    let (small, dec_bool, chk_int, dec_int, dec_named) = (
                        self.b.create_block(),
                        self.b.create_block(),
                        self.b.create_block(),
                        self.b.create_block(),
                        self.b.create_block(),
                    );
                    let is_small =
                        self.b.ins().icmp_imm_s(IntCC::Equal, tag, Tag::SmallCtor1 as i64);
                    self.b.ins().brif(is_small, small, &[], slow, &[]);

                    self.b.switch_to_block(small);
                    let pkind = self.b.ins().ushr_imm_u(w, 34);
                    let pkind = self.b.ins().band_imm_u(pkind, 3);
                    let mask34 = self.b.ins().iconst(I64, (1i64 << 34) - 1);
                    let pay = self.b.ins().band(w, mask34);
                    let is_bool = self.b.ins().icmp_imm_u(IntCC::Equal, pkind, 0);
                    self.b.ins().brif(is_bool, dec_bool, &[], chk_int, &[]);

                    self.b.switch_to_block(dec_bool);
                    let bv = self.b.ins().band_imm_u(pay, 1);
                    self.give(done, bv);

                    self.b.switch_to_block(chk_int);
                    let is_int = self.b.ins().icmp_imm_u(IntCC::Equal, pkind, 1);
                    self.b.ins().brif(is_int, dec_int, &[], dec_named, &[]);

                    self.b.switch_to_block(dec_int);
                    let sh30 = self.b.ins().ishl_imm_u(pay, 30);
                    let n = self.b.ins().sshr_imm_u(sh30, 30);
                    let mask56 = self.b.ins().iconst(I64, (1i64 << 56) - 1);
                    let n56 = self.b.ins().band(n, mask56);
                    let int_hdr = self.b.ins().iconst(I64, (Tag::Int as i64) << 56);
                    let w_int = self.b.ins().bor(int_hdr, n56);
                    self.give(done, w_int);

                    self.b.switch_to_block(dec_named);
                    let is_atom = self.b.ins().icmp_imm_u(IntCC::Equal, pkind, 2);
                    let atom_hdr = self.b.ins().iconst(I64, (Tag::Atom as i64) << 56);
                    let ctor_hdr = self.b.ins().iconst(I64, (Tag::Ctor as i64) << 56);
                    let nhdr = self.b.ins().select(is_atom, atom_hdr, ctor_hdr);
                    let nty = self.b.ins().ushr_imm_u(pay, 20);
                    let nty_sh = self.b.ins().ishl_imm_u(nty, 32);
                    let nidx = self.b.ins().band_imm_u(pay, 0xF_FFFFi64);
                    let w_n1 = self.b.ins().bor(nhdr, nty_sh);
                    let w_named = self.b.ins().bor(w_n1, nidx);
                    self.give(done, w_named);
                } else {
                    self.b.ins().jump(slow, &[]);
                }

                self.b.switch_to_block(slow);
                self.call(H::Payload, &[r(dst), r(src), index.into()]);
                self.give_back(done, dst);
                self.joined(done, dst);
            }
            Inst::CallFn { func, args, dst } => {
                let ret = self.code_id(pc + 1);
                self.fallible(H::CallFn, &[func.into(), args.into(), r(dst), ret, at]);
                let block = self.block(self.code.pos(self.code.functions[func as usize].at) as u32);
                self.b.ins().jump(block, &[]);
                return false;
            }
            Inst::RetFn { src } => {
                let id = self.call(H::RetFn, &[r(src)]);
                self.b.ins().jump(self.dispatch, &[BlockArg::Value(id)]);
                return false;
            }
            Inst::StackMark { dst } => {
                self.call(H::StackMark, &[r(dst)]);
            }
            Inst::StackReset { src } => {
                self.call(H::StackReset, &[r(src)]);
            }
        }
        true
    }

    /// `a in b`. Equal values have equal words, so `a` is in the set `b` exactly when one of
    /// its elements' words is `a`'s. A constant set's elements are known: atoms or
    /// constructors of one type, or small integers, within 64 of each other, are a bit mask,
    /// and a few others are compared one by one. Any other set of a few elements is scanned,
    /// and a larger one is searched by the helper.
    fn member(&mut self, pc: usize, dst: Reg, a: Reg, b: Reg, at: i64) {
        let x = self.reg(a);
        if let Some(&set) = self.consts.get(&b) {
            let mut sbuf = [Word::FALSE; 56];
            let elements = crate::rt::set_words(self.store, set, &mut sbuf);
            let found = match bits(elements) {
                Some(Bits::Named { high, mask }) => {
                    let top = self.b.ins().ushr_imm_u(x, 32);
                    let named = self.b.ins().icmp_imm_u(IntCC::Equal, top, high as i64);
                    let index = self.b.ins().band_imm_u(x, 0xffff_ffff);
                    self.in_mask(named, index, mask)
                }
                Some(Bits::Small { lo, mask }) => {
                    let int = self.is_small(x);
                    let n = self.small(x);
                    let index = self.b.ins().iadd_imm_s(n, -lo);
                    self.in_mask(int, index, mask)
                }
                None if elements.len() <= 8 => {
                    let mut found = self.b.ins().iconst(I8, 0);
                    for e in elements {
                        let eq = self.b.ins().icmp_imm_s(IntCC::Equal, x, e.raw() as i64);
                        found = self.b.ins().bor(found, eq);
                    }
                    found
                }
                None => {
                    let r = |reg: Reg| i64::from(reg);
                    self.fallible(H::Op2, &[Op2::In as i64, r(dst), r(a), r(b), at]);
                    return;
                }
            };
            let w = self.bool_word(found);
            self.set(dst, w);
            return;
        }
        let set = self.reg(b);
        match self.code.set_dom(pc) {
            dom @ (SetDom::AlwaysAtom(_) | SetDom::AlwaysCtor(_)) => {
                // Branchless O(1) membership (proved in `TypedTLA.encodeNamedSmallSet_testBit`).
                let (base_c, _) = dom.named_words().unwrap();
                let base_v = self.b.ins().iconst(I64, base_c as i64);
                let d = self.b.ins().bxor(x, base_v);
                let shifted = self.b.ins().ushr(set, d);
                let bit = self.b.ins().band_imm_u(shifted, 1);
                let has_bit = self.b.ins().icmp_imm_u(IntCC::NotEqual, bit, 0);
                let w = self.bool_word(has_bit);
                self.set(dst, w);
            }
            SetDom::EmptyOnly => {
                let is_empty =
                    self.b.ins().icmp_imm_u(IntCC::Equal, set, Word::EMPTY_SET.raw() as i64);
                let (empty_blk, heap_blk, scan, slow, done) = (
                    self.b.create_block(),
                    self.b.create_block(),
                    self.b.create_block(),
                    self.b.create_block(),
                    self.join(),
                );
                self.b.ins().brif(is_empty, empty_blk, &[], heap_blk, &[]);
                self.b.switch_to_block(empty_blk);
                let f = self.b.ins().iconst(I64, Word::FALSE.raw() as i64);
                self.give(done, f);
                self.b.switch_to_block(heap_blk);
                let (entry, len) = self.entry(set);
                let few =
                    self.b.ins().icmp_imm_u(IntCC::UnsignedLessThanOrEqual, len, SCAN_SET as i64);
                self.b.ins().brif(few, scan, &[], slow, &[]);
                self.b.switch_to_block(scan);
                let found = self.contains(entry, len, x);
                let w = self.bool_word(found);
                self.give(done, w);
                self.b.switch_to_block(slow);
                let r = |reg: Reg| i64::from(reg);
                self.fallible(H::Op2, &[Op2::In as i64, r(dst), r(a), r(b), at]);
                self.give_back(done, dst);
                self.joined(done, dst);
            }
            SetDom::MaybeInt => {
                let tag = self.b.ins().ushr_imm_u(set, 56);
                let is_small = self.b.ins().icmp_imm_u(IntCC::Equal, tag, Tag::SmallIntSet as i64);
                let (small_blk, heap_blk, scan, slow, done) = (
                    self.b.create_block(),
                    self.b.create_block(),
                    self.b.create_block(),
                    self.b.create_block(),
                    self.join(),
                );
                self.b.ins().brif(is_small, small_blk, &[], heap_blk, &[]);
                self.b.switch_to_block(small_blk);
                let base_v = self.b.ins().iconst(I64, (Tag::Int as i64) << 56);
                let d = self.b.ins().bxor(x, base_v);
                let in_lim = self.b.ins().icmp_imm_u(IntCC::UnsignedLessThan, d, 56);
                let shifted = self.b.ins().ushr(set, d);
                let bit = self.b.ins().band_imm_u(shifted, 1);
                let has_bit = self.b.ins().icmp_imm_u(IntCC::NotEqual, bit, 0);
                let found = self.b.ins().band(in_lim, has_bit);
                let w = self.bool_word(found);
                self.give(done, w);
                self.b.switch_to_block(heap_blk);
                let (entry, len) = self.entry(set);
                let few =
                    self.b.ins().icmp_imm_u(IntCC::UnsignedLessThanOrEqual, len, SCAN_SET as i64);
                self.b.ins().brif(few, scan, &[], slow, &[]);
                self.b.switch_to_block(scan);
                let found = self.contains(entry, len, x);
                let w = self.bool_word(found);
                self.give(done, w);
                self.b.switch_to_block(slow);
                let r = |reg: Reg| i64::from(reg);
                self.fallible(H::Op2, &[Op2::In as i64, r(dst), r(a), r(b), at]);
                self.give_back(done, dst);
                self.joined(done, dst);
            }
            _ => {
                let tag = self.b.ins().ushr_imm_u(set, 56);
                let is_small = self.b.ins().icmp_imm_u(
                    IntCC::UnsignedGreaterThanOrEqual,
                    tag,
                    Tag::SmallIntSet as i64,
                );
                let (small_blk, heap_blk, scan, slow, done) = (
                    self.b.create_block(),
                    self.b.create_block(),
                    self.b.create_block(),
                    self.b.create_block(),
                    self.join(),
                );
                self.b.ins().brif(is_small, small_blk, &[], heap_blk, &[]);

                self.b.switch_to_block(small_blk);
                let (mask, base, limit) = self.small_set_parts(set, tag);
                let d = self.b.ins().bxor(x, base);
                let in_lim = self.b.ins().icmp(IntCC::UnsignedLessThan, d, limit);
                let shifted = self.b.ins().ushr(mask, d);
                let bit = self.b.ins().band_imm_u(shifted, 1);
                let has_bit = self.b.ins().icmp_imm_u(IntCC::NotEqual, bit, 0);
                let found = self.b.ins().band(in_lim, has_bit);
                let w = self.bool_word(found);
                self.give(done, w);

                self.b.switch_to_block(heap_blk);
                let (entry, len) = self.entry(set);
                let few =
                    self.b.ins().icmp_imm_u(IntCC::UnsignedLessThanOrEqual, len, SCAN_SET as i64);
                self.b.ins().brif(few, scan, &[], slow, &[]);
                self.b.switch_to_block(scan);
                let found = self.contains(entry, len, x);
                let w = self.bool_word(found);
                self.give(done, w);
                self.b.switch_to_block(slow);
                let r = |reg: Reg| i64::from(reg);
                self.fallible(H::Op2, &[Op2::In as i64, r(dst), r(a), r(b), at]);
                self.give_back(done, dst);
                self.joined(done, dst);
            }
        }
    }

    /// Unpacks an unboxed small bitset word (`tag >= Tag::SmallIntSet`) into
    /// `(mask, elem_base, limit)` in inline machine code.
    fn small_set_parts(&mut self, w: Value, tag: Value) -> (Value, Value, Value) {
        let is_int = self.b.ins().icmp_imm_u(IntCC::Equal, tag, Tag::SmallIntSet as i64);
        let is_atom = self.b.ins().icmp_imm_u(IntCC::Equal, tag, Tag::SmallAtomSet as i64);
        let mask_56 = self.b.ins().band_imm_u(w, ((1u64 << 56) - 1) as i64);
        let mask_32 = self.b.ins().band_imm_u(w, 0xFFFF_FFFFi64);
        let mask = self.b.ins().select(is_int, mask_56, mask_32);

        let ty_hi = self.b.ins().band_imm_u(w, 0x00FF_FFFF_0000_0000u64 as i64);
        let int_tag = self.b.ins().iconst(I64, (Tag::Int as i64) << 56);
        let atom_tag = self.b.ins().iconst(I64, (Tag::Atom as i64) << 56);
        let ctor_tag = self.b.ins().iconst(I64, (Tag::Ctor as i64) << 56);
        let named_tag = self.b.ins().select(is_atom, atom_tag, ctor_tag);
        let named_base = self.b.ins().bor(named_tag, ty_hi);
        let base = self.b.ins().select(is_int, int_tag, named_base);

        let c56 = self.b.ins().iconst(I64, 56);
        let c32 = self.b.ins().iconst(I64, 32);
        let limit = self.b.ins().select(is_int, c56, c32);
        (mask, base, limit)
    }

    /// Whether `index` is set in `mask`, given that `valid` says the word has an index.
    fn in_mask(&mut self, valid: Value, index: Value, mask: u64) -> Value {
        let within = self.b.ins().icmp_imm_u(IntCC::UnsignedLessThan, index, 64);
        let ok = self.b.ins().band(valid, within);
        // A shift by 64 or more is masked, so an index out of range reads some bit: `ok`
        // rules it out.
        let m = self.b.ins().iconst(I64, mask as i64);
        let bit = self.b.ins().ushr(m, index);
        let bit = self.b.ins().band_imm_u(bit, 1);
        let bit = self.b.ins().icmp_imm_u(IntCC::NotEqual, bit, 0);
        self.b.ins().band(ok, bit)
    }

    /// `a[b]` of a map, or whether `b` is one of its keys: a map of a few pairs is scanned
    /// for the key's word, and the helper does the rest, a missing key's error included.
    fn lookup(&mut self, op: Op2, dst: Reg, a: Reg, b: Reg, at: i64) {
        let (map, key) = (self.reg(a), self.reg(b));
        let (scan, slow, done) = (self.b.create_block(), self.b.create_block(), self.join());
        let (entry, len) = self.entry(map);
        let few = self.b.ins().icmp_imm_u(IntCC::UnsignedLessThanOrEqual, len, 2 * SCAN as i64);
        self.b.ins().brif(few, scan, &[], slow, &[]);
        self.b.switch_to_block(scan);
        let found = self.scan(entry, len, 2, key);
        let missing = self.b.ins().icmp_imm_s(IntCC::SignedLessThan, found, 0);
        if op == Op2::HasKey {
            let has = self.b.ins().bxor_imm_u(missing, 1);
            let w = self.bool_word(has);
            self.give(done, w);
        } else {
            let hit = self.b.create_block();
            self.b.ins().brif(missing, slow, &[], hit, &[]);
            self.b.switch_to_block(hit);
            // The value is the word after the key, the key's word index plus one.
            let at_value = self.b.ins().ishl_imm_u(found, 3);
            let at_value = self.b.ins().iadd(entry, at_value);
            let v = self.b.ins().load(I64, self.mem.store, at_value, 16);
            self.give(done, v);
        }
        self.b.switch_to_block(slow);
        let r = |reg: Reg| i64::from(reg);
        self.fallible(H::Op2, &[op as i64, r(dst), r(a), r(b), at]);
        self.give_back(done, dst);
        self.joined(done, dst);
    }

    /// Counts a start of loop `it`, which makes the values it cached stale.
    fn next_epoch(&mut self, it: u32) {
        let e = self.load(self.mem.epochs, self.epochs, it);
        let e = self.b.ins().iadd_imm_s(e, 1);
        self.b.ins().store(self.mem.epochs, e, self.epochs, (it * 8) as i32);
    }

    /// Sets loop `it`'s `Iter` to go over `n` words from `words`, or `n` small integers from
    /// `lo` when `words` is null.
    fn start_iter(&mut self, it: u32, n: Value, words: Value, lo: Value) {
        let flags = self.mem.iters;
        let iter = self.b.ins().iadd_imm_s(self.iters, i64::from(it) * ITER_SIZE);
        let zero = self.b.ins().iconst(I64, 0);
        self.b.ins().store(flags, zero, iter, ITER_POS);
        self.b.ins().store(flags, n, iter, ITER_N);
        self.b.ins().store(flags, words, iter, ITER_WORDS);
        self.b.ins().store(flags, lo, iter, ITER_LO);
    }

    /// The address of the store entry of the compound word `w`, its header, and its length
    /// in words.
    fn entry(&mut self, w: Value) -> (Value, Value) {
        use crate::store::{CHUNK_BITS, LEN_MASK, OFFSET_BITS, WRITER_SHIFT};
        let flags = self.mem.store;
        let id = self.b.ins().band_imm_u(w, ((1u64 << 56) - 1) as i64);
        let writer = self.b.ins().ushr_imm_u(id, i64::from(WRITER_SHIFT));
        let chunk = self.b.ins().ushr_imm_u(id, i64::from(OFFSET_BITS));
        let chunk = self.b.ins().band_imm_u(chunk, (1i64 << CHUNK_BITS) - 1);
        let offset = self.b.ins().band_imm_u(id, (1i64 << OFFSET_BITS) - 1);
        let table = self.b.ins().ishl_imm_u(writer, 3);
        let table = self.b.ins().iadd(self.tables, table);
        let table = self.b.ins().load(I64, flags, table, 0);
        let base = self.b.ins().ishl_imm_u(chunk, 3);
        let base = self.b.ins().iadd(table, base);
        let base = self.b.ins().load(I64, flags, base, 0);
        let at = self.b.ins().ishl_imm_u(offset, 3);
        let entry = self.b.ins().iadd(base, at);
        let header = self.b.ins().load(I64, flags, entry, 0);
        let len = self.b.ins().band_imm_u(header, LEN_MASK as i64);
        (entry, len)
    }

    /// Whether `x` is one of the entry's `len` words: four at a time, with one branch for
    /// the four, then one at a time.
    fn contains(&mut self, entry: Value, len: Value, x: Value) -> Value {
        let flags = self.mem.store;
        let [fours, four, ones, one, done] = std::array::from_fn(|_| self.b.create_block());
        self.b.append_block_param(fours, I64);
        self.b.append_block_param(ones, I64);
        self.b.append_block_param(done, I8);
        let zero = self.b.ins().iconst(I64, 0);
        self.b.ins().jump(fours, &[BlockArg::Value(zero)]);
        self.b.switch_to_block(fours);
        let i = self.b.block_params(fours)[0];
        let after = self.b.ins().iadd_imm_s(i, 4);
        let room = self.b.ins().icmp(IntCC::UnsignedLessThanOrEqual, after, len);
        self.b.ins().brif(room, four, &[], ones, &[BlockArg::Value(i)]);
        self.b.switch_to_block(four);
        let at = self.b.ins().ishl_imm_u(i, 3);
        let at = self.b.ins().iadd(entry, at);
        let mut hit = None;
        for k in 0..4 {
            let w = self.b.ins().load(I64, flags, at, 8 + 8 * k);
            let eq = self.b.ins().icmp(IntCC::Equal, w, x);
            hit = Some(match hit {
                Some(h) => self.b.ins().bor(h, eq),
                None => eq,
            });
        }
        let hit = hit.expect("four words");
        let yes = self.b.ins().iconst(I8, 1);
        self.b.ins().brif(hit, done, &[BlockArg::Value(yes)], fours, &[BlockArg::Value(after)]);
        self.b.switch_to_block(ones);
        let i = self.b.block_params(ones)[0];
        let end = self.b.ins().icmp(IntCC::UnsignedGreaterThanOrEqual, i, len);
        let no = self.b.ins().iconst(I8, 0);
        self.b.ins().brif(end, done, &[BlockArg::Value(no)], one, &[]);
        self.b.switch_to_block(one);
        let at = self.b.ins().ishl_imm_u(i, 3);
        let at = self.b.ins().iadd(entry, at);
        let w = self.b.ins().load(I64, flags, at, 8);
        let eq = self.b.ins().icmp(IntCC::Equal, w, x);
        let next = self.b.ins().iadd_imm_s(i, 1);
        let yes = self.b.ins().iconst(I8, 1);
        self.b.ins().brif(eq, done, &[BlockArg::Value(yes)], ones, &[BlockArg::Value(next)]);
        self.b.switch_to_block(done);
        self.b.block_params(done)[0]
    }

    /// The index of the first of the entry's `len` words, every `stride`th from the first,
    /// that is `x`, or -1.
    fn scan(&mut self, entry: Value, len: Value, stride: i64, x: Value) -> Value {
        let (head, body, done) =
            (self.b.create_block(), self.b.create_block(), self.b.create_block());
        self.b.append_block_param(head, I64);
        self.b.append_block_param(done, I64);
        let zero = self.b.ins().iconst(I64, 0);
        self.b.ins().jump(head, &[BlockArg::Value(zero)]);
        self.b.switch_to_block(head);
        let i = self.b.block_params(head)[0];
        let end = self.b.ins().icmp(IntCC::UnsignedGreaterThanOrEqual, i, len);
        let none = self.b.ins().iconst(I64, -1);
        self.b.ins().brif(end, done, &[BlockArg::Value(none)], body, &[]);
        self.b.switch_to_block(body);
        let at = self.b.ins().ishl_imm_u(i, 3);
        let at = self.b.ins().iadd(entry, at);
        let w = self.b.ins().load(I64, self.mem.store, at, 8);
        let hit = self.b.ins().icmp(IntCC::Equal, w, x);
        let next = self.b.ins().iadd_imm_s(i, stride);
        self.b.ins().brif(hit, done, &[BlockArg::Value(i)], head, &[BlockArg::Value(next)]);
        self.b.switch_to_block(done);
        self.b.block_params(done)[0]
    }

    /// The small integer word of `v`, an integer that fits a payload.
    fn small_word(&mut self, v: Value) -> Value {
        let payload = self.b.ins().band_imm_u(v, ((1u64 << 56) - 1) as i64);
        self.b.ins().bor_imm_u(payload, (Tag::Int as i64) << 56)
    }

    /// Word `k` of the store entry of the compound word `w`, counting the entry's header as
    /// word 0, as [`Store::chunk_tables`](crate::store::Store::chunk_tables) lays it out.
    fn entry_word(&mut self, w: Value, k: u32) -> Value {
        use crate::store::{CHUNK_BITS, OFFSET_BITS, WRITER_SHIFT};
        let flags = self.mem.store;
        let id = self.b.ins().band_imm_u(w, ((1u64 << 56) - 1) as i64);
        let writer = self.b.ins().ushr_imm_u(id, i64::from(WRITER_SHIFT));
        let chunk = self.b.ins().ushr_imm_u(id, i64::from(OFFSET_BITS));
        let chunk = self.b.ins().band_imm_u(chunk, (1i64 << CHUNK_BITS) - 1);
        let offset = self.b.ins().band_imm_u(id, (1i64 << OFFSET_BITS) - 1);
        let table = self.b.ins().ishl_imm_u(writer, 3);
        let table = self.b.ins().iadd(self.tables, table);
        let table = self.b.ins().load(I64, flags, table, 0);
        let base = self.b.ins().ishl_imm_u(chunk, 3);
        let base = self.b.ins().iadd(table, base);
        let base = self.b.ins().load(I64, flags, base, 0);
        let at = self.b.ins().ishl_imm_u(offset, 3);
        let at = self.b.ins().iadd(base, at);
        self.b.ins().load(I64, flags, at, (k * 8) as i32)
    }

    /// The address of the slot of key register `key` in the map field `field` of the state
    /// `src`, and the offset to load or store it at, when the field has a slot per key and a
    /// key's index follows from its word. The code it makes branches to `slow` when the
    /// state holds the field whole or the key isn't one of the field's keys, and returns
    /// `None`, making no code, when the field doesn't have such slots.
    fn slot(&mut self, src: Src, field: u32, key: Reg, slow: Block) -> Option<(Value, i32)> {
        let code = self.code;
        let layout = &code.layout;
        let f = layout.fields[field as usize];
        let domain = &layout.domains[f.keys? as usize];
        let immediate = domain.immediate()?;
        let len = domain.keys.len() as i64;
        let (state, any) = match src {
            Src::Cur => (self.cur, self.cur_any),
            Src::Next => (self.next, self.next_any),
        };
        let (keyed, found) = (self.b.create_block(), self.b.create_block());
        let whole = self.b.ins().uload8(I64, self.mem.any, any, 0);
        self.b.ins().brif(whole, slow, &[], keyed, &[]);
        self.b.switch_to_block(keyed);
        let k = self.reg(key);
        let (index, valid) = match immediate {
            Immediate::Range { lo } => {
                let int = self.is_small(k);
                let n = self.small(k);
                let index = self.b.ins().iadd_imm_s(n, -lo);
                let within = self.b.ins().icmp_imm_u(IntCC::UnsignedLessThan, index, len);
                (index, self.b.ins().band(int, within))
            }
            Immediate::Named { high } => {
                let top = self.b.ins().ushr_imm_u(k, 32);
                let named = self.b.ins().icmp_imm_u(IntCC::Equal, top, high as i64);
                let index = self.b.ins().band_imm_u(k, 0xffff_ffff);
                let within = self.b.ins().icmp_imm_u(IntCC::UnsignedLessThan, index, len);
                (index, self.b.ins().band(named, within))
            }
            Immediate::Bool => {
                let t = self.b.ins().icmp_imm_s(IntCC::Equal, k, Word::TRUE.raw() as i64);
                let index = self.b.ins().uextend(I64, t);
                let one = self.b.ins().iconst(cranelift_codegen::ir::types::I8, 1);
                (index, one)
            }
        };
        self.b.ins().brif(valid, found, &[], slow, &[]);
        self.b.switch_to_block(found);
        let at = self.b.ins().ishl_imm_u(index, 3);
        let addr = self.b.ins().iadd(state, at);
        Some((addr, (f.slot * 8) as i32))
    }

    /// The number a return to instruction `pc` dispatches by.
    fn code_id(&self, pc: usize) -> i64 {
        let id = self.ids[pc];
        debug_assert_ne!(id, u32::MAX, "a return site has a dispatch number");
        i64::from(id)
    }

    /// A comparison or a sum of two words: machine code when both are small integers and a
    /// sum stays small, the runtime otherwise.
    fn small_op(&mut self, op: Op2, dst: Reg, a: Reg, b: Reg, at: i64) {
        let (x, y) = (self.reg(a), self.reg(b));
        let (sx, sy) = (self.is_small(x), self.is_small(y));
        let both = self.b.ins().band(sx, sy);
        let (fast, slow, done) = (self.b.create_block(), self.b.create_block(), self.join());
        self.b.ins().brif(both, fast, &[], slow, &[]);
        self.b.switch_to_block(fast);
        let (nx, ny) = (self.small(x), self.small(y));
        let cmp = |cc| Some(cc);
        let cc = match op {
            Op2::Lt => cmp(IntCC::SignedLessThan),
            Op2::Le => cmp(IntCC::SignedLessThanOrEqual),
            Op2::Gt => cmp(IntCC::SignedGreaterThan),
            Op2::Ge => cmp(IntCC::SignedGreaterThanOrEqual),
            _ => None,
        };
        let rem_mask = if op == Op2::Rem {
            self.consts
                .get(&b)
                .and_then(|w| w.as_small())
                .map(i64::unsigned_abs)
                .filter(|d| d.is_power_of_two())
                .map(|d| (d - 1) as i64)
        } else {
            None
        };
        match (cc, rem_mask) {
            (_, Some(mask)) => {
                // Truncating remainder has the dividend's sign. For negative
                // x, ((x - 1) mod d) - (d - 1) gives a value in [1-d, 0].
                // Adding d-1 before masking has the same low bits as x-1.
                // Both inputs are small, so the bias cannot overflow i64.
                let sign = self.b.ins().sshr_imm_u(nx, 63);
                let bias = self.b.ins().band_imm_u(sign, mask);
                let biased = self.b.ins().iadd(nx, bias);
                let low = self.b.ins().band_imm_u(biased, mask);
                let rem = self.b.ins().isub(low, bias);
                let w = self.small_word(rem);
                self.give(done, w);
            }
            (Some(cc), _) => {
                let c = self.b.ins().icmp(cc, nx, ny);
                let w = self.bool_word(c);
                self.give(done, w);
            }
            _ if op == Op2::Mul => {
                let (n, overflow) = self.b.ins().smul_overflow(nx, ny);
                let back = self.small(n);
                let fits = self.b.ins().icmp(IntCC::Equal, back, n);
                let no_ov = self.b.ins().bxor_imm_u(overflow, 1);
                let ok = self.b.ins().band(fits, no_ov);
                let store = self.b.create_block();
                self.b.ins().brif(ok, store, &[], slow, &[]);
                self.b.switch_to_block(store);
                let w = self.small_word(n);
                self.give(done, w);
            }
            _ if op == Op2::Div || op == Op2::Rem => {
                let nz = self.b.ins().icmp_imm_s(IntCC::NotEqual, ny, 0);
                let do_div = self.b.create_block();
                self.b.ins().brif(nz, do_div, &[], slow, &[]);
                self.b.switch_to_block(do_div);
                let n = if op == Op2::Div {
                    self.b.ins().sdiv(nx, ny)
                } else {
                    self.b.ins().srem(nx, ny)
                };
                if op == Op2::Div {
                    // `-SMALL_MIN` (`-(-2^55) = 2^55`) overflows 56-bit signed payload when `ny == -1`.
                    let back = self.small(n);
                    let fits = self.b.ins().icmp(IntCC::Equal, back, n);
                    let store = self.b.create_block();
                    self.b.ins().brif(fits, store, &[], slow, &[]);
                    self.b.switch_to_block(store);
                    let w = self.small_word(n);
                    self.give(done, w);
                } else {
                    let w = self.small_word(n);
                    self.give(done, w);
                }
            }
            _ => {
                let n = if op == Op2::Add {
                    self.b.ins().iadd(nx, ny)
                } else {
                    self.b.ins().isub(nx, ny)
                };
                // It fits a payload if extending its low 56 bits gives it back.
                let back = self.small(n);
                let fits = self.b.ins().icmp(IntCC::Equal, back, n);
                let store = self.b.create_block();
                self.b.ins().brif(fits, store, &[], slow, &[]);
                self.b.switch_to_block(store);
                let payload = self.b.ins().band_imm_u(n, ((1u64 << 56) - 1) as i64);
                let w = self.b.ins().bor_imm_u(payload, (crate::word::Tag::Int as i64) << 56);
                self.give(done, w);
            }
        }
        self.b.switch_to_block(slow);
        self.fallible(H::Op2, &[op as i64, i64::from(dst), i64::from(a), i64::from(b), at]);
        self.give_back(done, dst);
        self.joined(done, dst);
    }
}

/// The helpers, in the order of [`H`]: each one's symbol, address, and the number of `i64`
/// parameters after the context.
#[derive(Clone, Copy)]
#[repr(usize)]
enum H {
    Fresh,
    GetSlot,
    HasSlot,
    PutSlot,
    LoadField,
    StoreField,
    StoreMapAt,
    Push,
    Ret,
    Emit,
    Split,
    Unsplit,
    Fail,
    IterRange,
    IterMaps,
    IterSubsets,
    BuildPush,
    BuildFinish,
    Op1,
    Op2,
    Op3,
    SetField,
    Payload,
    CallFn,
    RetFn,
    StackMark,
    StackReset,
    BitVec,
    Text,
    Float,
    Rational,
    BuildTuple,
    BuildData,
    BuildSeq,
    BuildSortedMap,
    BuildSet,
    Op1Keys,
    Op1Elements,
    Op1UnionAll,
    Op2With,
    Op2Without,
    Op2Union,
    Op2Intersect,
    Op2Diff,
    Op2Subset,
    Op2Disjoint,
    Op2Push,
    Op2Concat,
    Op2Remove,
    Op2Ctor1,
    Op3Put,
    Op3InMaps,
}

type Helper = (&'static str, *const u8, usize);

const HELPERS: &[Helper] = &[
    ("spock_fresh", h_fresh as *const u8, 0),
    ("spock_get_slot", h_get_slot as *const u8, 5),
    ("spock_has_slot", h_has_slot as *const u8, 4),
    ("spock_put_slot", h_put_slot as *const u8, 3),
    ("spock_load_field", h_load_field as *const u8, 3),
    ("spock_store_field", h_store_field as *const u8, 2),
    ("spock_store_map_at", h_store_map_at as *const u8, 4),
    ("spock_push", h_push as *const u8, 1),
    ("spock_ret", h_ret as *const u8, 0),
    ("spock_emit", h_emit as *const u8, 2),
    ("spock_split", h_split as *const u8, 2),
    ("spock_unsplit", h_unsplit as *const u8, 0),
    ("spock_fail", h_fail as *const u8, 2),
    ("spock_iter_range", h_iter_range as *const u8, 5),
    ("spock_iter_maps", h_iter_maps as *const u8, 4),
    ("spock_iter_subsets", h_iter_subsets as *const u8, 3),
    ("spock_build_push", h_build_push as *const u8, 3),
    ("spock_build_finish", h_build_finish as *const u8, 4),
    ("spock_op1", h_op1 as *const u8, 4),
    ("spock_op2", h_op2 as *const u8, 5),
    ("spock_op3", h_op3 as *const u8, 6),
    ("spock_set_field", h_set_field as *const u8, 3),
    ("spock_payload", h_payload as *const u8, 3),
    ("spock_call_fn", h_call_fn as *const u8, 5),
    ("spock_ret_fn", h_ret_fn as *const u8, 1),
    ("spock_stack_mark", h_stack_mark as *const u8, 1),
    ("spock_stack_reset", h_stack_reset as *const u8, 1),
    ("spock_bitvec", h_bitvec as *const u8, 1),
    ("spock_text", h_text as *const u8, 1),
    ("spock_float", h_float as *const u8, 1),
    ("spock_rational", h_rational as *const u8, 1),
    ("spock_build_tuple", h_build_tuple as *const u8, 1),
    ("spock_build_data", h_build_data as *const u8, 1),
    ("spock_build_seq", h_build_seq as *const u8, 1),
    ("spock_build_sorted_map", h_build_sorted_map as *const u8, 1),
    ("spock_build_set", h_build_set as *const u8, 1),
    ("spock_op1_keys", h_op1_keys as *const u8, 1),
    ("spock_op1_elements", h_op1_elements as *const u8, 1),
    ("spock_op1_union_all", h_op1_union_all as *const u8, 1),
    ("spock_op2_with", h_op2_with as *const u8, 2),
    ("spock_op2_without", h_op2_without as *const u8, 2),
    ("spock_op2_union", h_op2_union as *const u8, 2),
    ("spock_op2_intersect", h_op2_intersect as *const u8, 2),
    ("spock_op2_diff", h_op2_diff as *const u8, 2),
    ("spock_op2_subset", h_op2_subset as *const u8, 2),
    ("spock_op2_disjoint", h_op2_disjoint as *const u8, 2),
    ("spock_op2_push", h_op2_push as *const u8, 2),
    ("spock_op2_concat", h_op2_concat as *const u8, 2),
    ("spock_op2_remove", h_op2_remove as *const u8, 2),
    ("spock_op2_ctor1", h_op2_ctor1 as *const u8, 2),
    ("spock_op3_put", h_op3_put as *const u8, 3),
    ("spock_op3_in_maps", h_op3_in_maps as *const u8, 3),
];

/// A run's state, as a helper sees it.
struct Run<'a> {
    ctx: &'a mut Ctx,
    vm: &'a mut Vm<'static, 'static>,
    heap: &'a mut Heap<'static>,
}

impl Run<'_> {
    fn cur(&self) -> &'static [Word] {
        // SAFETY: the run's current state outlives it, and nothing writes it meanwhile.
        unsafe { std::slice::from_raw_parts(self.ctx.cur, self.ctx.cur_len) }
    }

    fn reg(&self, r: i64) -> Word {
        self.vm.regs[r as usize]
    }

    fn set(&mut self, r: i64, w: Word) {
        self.vm.regs[r as usize] = w;
    }

    /// Fails the run with `e`, at instruction `at`.
    fn fail(&mut self, e: Error, at: i64) -> i64 {
        self.ctx.error = Some(e.at(self.vm.code.spans[at as usize]));
        FAILED
    }

    fn tri(&mut self, r: Result<Word>, dst: i64, at: i64) -> i64 {
        match r {
            Ok(w) => {
                self.set(dst, w);
                0
            }
            Err(e) => self.fail(e, at),
        }
    }
}

/// Runs `f` on the run of `ctx`, catching a panic for the run to raise again. Used for
/// `h_emit` which invokes an external caller sink.
fn helper(ctx: *mut Ctx, f: impl FnOnce(&mut Run) -> i64) -> i64 {
    // SAFETY: machine code passes the context of the run it is in, which lives until the
    // run returns, and the VM, heap and sink it points to are the run's.
    let ctx = unsafe { &mut *ctx };
    let result = catch_unwind(AssertUnwindSafe(|| {
        // SAFETY: as above; the lifetimes are erased only while the run lasts.
        let vm = unsafe { &mut *ctx.vm.cast::<Vm<'static, 'static>>() };
        let heap = unsafe { &mut *ctx.heap.cast::<Heap<'static>>() };
        f(&mut Run { ctx: &mut *ctx, vm, heap })
    }));
    match result {
        Ok(r) => r,
        Err(panic) => {
            ctx.panic = Some(panic);
            PANICKED
        }
    }
}

/// Fast path for pure internal runtime helpers that never invoke user callbacks, avoiding
/// per-call `__rust_try` / `catch_unwind` frame setup on hot instructions.
#[inline(always)]
fn helper_fast(ctx: *mut Ctx, f: impl FnOnce(&mut Run) -> i64) -> i64 {
    // SAFETY: same lifetime invariant as [`helper`].
    let ctx = unsafe { &mut *ctx };
    let vm = unsafe { &mut *ctx.vm.cast::<Vm<'static, 'static>>() };
    let heap = unsafe { &mut *ctx.heap.cast::<Heap<'static>>() };
    f(&mut Run { ctx, vm, heap })
}

#[inline(always)]
fn heap_of<'a>(ctx: *mut Ctx) -> &'a mut Heap<'static> {
    // SAFETY: machine code passes the active run's Ctx whose heap outlives the call.
    unsafe { &mut *(*ctx).heap.cast::<Heap<'static>>() }
}

fn src_of(src: i64) -> Src {
    if src == Src::Cur as i64 { Src::Cur } else { Src::Next }
}

extern "C" fn h_fresh(ctx: *mut Ctx) -> i64 {
    helper_fast(ctx, |r| {
        r.vm.fresh();
        0
    })
}

extern "C" fn h_get_slot(ctx: *mut Ctx, dst: i64, src: i64, field: i64, key: i64, at: i64) -> i64 {
    helper_fast(ctx, |r| {
        let key = r.reg(key);
        let cur = r.cur();
        let w = r.vm.get_slot(r.heap, cur, src_of(src), field as u32, key);
        r.tri(w, dst, at)
    })
}

extern "C" fn h_has_slot(ctx: *mut Ctx, dst: i64, src: i64, field: i64, key: i64) -> i64 {
    helper_fast(ctx, |r| {
        let key = r.reg(key);
        let cur = r.cur();
        let has = r.vm.has_slot(r.heap, cur, src_of(src), field as u32, key);
        r.set(dst, Word::bool(has));
        0
    })
}

extern "C" fn h_put_slot(ctx: *mut Ctx, field: i64, key: i64, src: i64) -> i64 {
    helper_fast(ctx, |r| {
        let (key, v) = (r.reg(key), r.reg(src));
        r.vm.put_slot(r.heap, field as u32, key, v);
        0
    })
}

extern "C" fn h_load_field(ctx: *mut Ctx, dst: i64, src: i64, field: i64) -> i64 {
    helper_fast(ctx, |r| {
        let cur = r.cur();
        let w = r.vm.load_field(r.heap, cur, src_of(src), field as u32);
        r.set(dst, w);
        0
    })
}

extern "C" fn h_store_field(ctx: *mut Ctx, field: i64, src: i64) -> i64 {
    helper_fast(ctx, |r| {
        let map = r.reg(src);
        r.vm.store_field(r.heap, field as u32, map);
        0
    })
}

extern "C" fn h_store_map_at(ctx: *mut Ctx, field: i64, keys: i64, vals: i64, idx: i64) -> i64 {
    helper_fast(ctx, |r| {
        let (keys, vals, idx) = (r.reg(keys), r.reg(vals), r.reg(idx));
        r.vm.store_map_at(r.heap, field as u32, keys, vals, idx);
        0
    })
}

extern "C" fn h_push(ctx: *mut Ctx, ret: i64) -> i64 {
    helper_fast(ctx, |r| {
        r.vm.stack.push(ret as u32);
        0
    })
}

/// The number to return to, or -1 when the run returns.
extern "C" fn h_ret(ctx: *mut Ctx) -> i64 {
    helper_fast(ctx, |r| r.vm.ret(r.ctx.base).map_or(-1, i64::from))
}

/// 0 to go on, `STOPPED` if the sink or the split stopped the run. Machine code has copied
/// the slots of the instruction's mask.
extern "C" fn h_emit(ctx: *mut Ctx, site: i64, at: i64) -> i64 {
    helper(ctx, |r| {
        // SAFETY: the run's sink, which lives until it returns.
        let emit = unsafe { &mut *r.ctx.emit.cast::<Sink<'static, 'static>>() };
        match r.vm.emit(r.heap, site as u32, &mut **emit) {
            Ok(true) => 0,
            Ok(false) => STOPPED,
            Err(e) => r.fail(e, at),
        }
    })
}

/// 0 to run the iteration, 1 to skip it, 2 to stop.
extern "C" fn h_split(ctx: *mut Ctx, it: i64, nested: i64) -> i64 {
    helper_fast(ctx, |r| match r.vm.split(it as u32, nested != 0) {
        Enter::Run => 0,
        Enter::Skip => 1,
        Enter::Stop => 2,
    })
}

extern "C" fn h_unsplit(ctx: *mut Ctx) -> i64 {
    helper_fast(ctx, |r| {
        r.vm.unsplit();
        0
    })
}

extern "C" fn h_fail(ctx: *mut Ctx, message: i64, at: i64) -> i64 {
    helper_fast(ctx, |r| {
        let e = r.vm.fail(message as u32);
        r.fail(e, at)
    })
}

extern "C" fn h_iter_range(
    ctx: *mut Ctx,
    it: i64,
    lo: i64,
    hi: i64,
    inclusive: i64,
    at: i64,
) -> i64 {
    helper_fast(ctx, |r| {
        let (lo, hi) = (r.reg(lo), r.reg(hi));
        match r.vm.iter_range(r.heap, it as u32, lo, hi, inclusive != 0) {
            Ok(()) => 0,
            Err(e) => r.fail(e, at),
        }
    })
}

extern "C" fn h_iter_maps(ctx: *mut Ctx, it: i64, keys: i64, vals: i64, at: i64) -> i64 {
    helper_fast(ctx, |r| {
        let (keys, vals) = (r.reg(keys), r.reg(vals));
        match r.vm.iter_maps(r.heap, it as u32, keys, vals) {
            Ok(()) => 0,
            Err(e) => r.fail(e, at),
        }
    })
}

extern "C" fn h_iter_subsets(ctx: *mut Ctx, it: i64, src: i64, at: i64) -> i64 {
    helper_fast(ctx, |r| {
        let src = r.reg(src);
        match r.vm.iter_subsets(r.heap, it as u32, src) {
            Ok(()) => 0,
            Err(e) => r.fail(e, at),
        }
    })
}

/// Machine code calls this only for a builder that is full.
extern "C" fn h_build_push(ctx: *mut Ctx, b: i64, src: i64, at: i64) -> i64 {
    helper_fast(ctx, |r| {
        let w = r.reg(src);
        match r.vm.build_push(r.heap, b as u32, w) {
            Ok(()) => 0,
            Err(e) => r.fail(e, at),
        }
    })
}

const BUILDS: [Build; 6] =
    [Build::Set, Build::Seq, Build::Map, Build::SortedMap, Build::Tuple, Build::Data];

extern "C" fn h_build_finish(ctx: *mut Ctx, b: i64, dst: i64, kind: i64, at: i64) -> i64 {
    helper_fast(ctx, |r| {
        let w = r.vm.build_finish(r.heap, b as u32, BUILDS[kind as usize]);
        r.tri(w, dst, at)
    })
}

extern "C" fn h_build_tuple(ctx: *mut Ctx, b: i64) -> i64 {
    helper_fast(ctx, |r| r.heap.tuple(r.vm.builders[b as usize].words()).raw() as i64)
}

extern "C" fn h_build_data(ctx: *mut Ctx, b: i64) -> i64 {
    helper_fast(ctx, |r| r.heap.data_words(r.vm.builders[b as usize].words()).raw() as i64)
}

extern "C" fn h_build_seq(ctx: *mut Ctx, b: i64) -> i64 {
    helper_fast(ctx, |r| r.heap.seq(r.vm.builders[b as usize].words()).raw() as i64)
}

extern "C" fn h_build_sorted_map(ctx: *mut Ctx, b: i64) -> i64 {
    helper_fast(ctx, |r| r.heap.map_sorted(r.vm.builders[b as usize].words()).raw() as i64)
}

extern "C" fn h_build_set(ctx: *mut Ctx, b: i64) -> i64 {
    helper_fast(ctx, |r| {
        r.vm.builders[b as usize].with_words(|words| r.heap.set(words)).raw() as i64
    })
}

const OP1S: [Op1; 15] = [
    Op1::Not,
    Op1::Neg,
    Op1::Len,
    Op1::Keys,
    Op1::Head,
    Op1::Tail,
    Op1::Elements,
    Op1::UnionAll,
    Op1::Subsets,
    Op1::Min,
    Op1::Max,
    Op1::CtorOf,
    Op1::ToNat,
    Op1::SubsetsLen,
    Op1::RelClosure,
];

extern "C" fn h_op1(ctx: *mut Ctx, op: i64, dst: i64, a: i64, at: i64) -> i64 {
    helper_fast(ctx, |r| {
        let w = op1(r.heap, OP1S[op as usize], r.reg(a));
        r.tri(w, dst, at)
    })
}

extern "C" fn h_op1_keys(ctx: *mut Ctx, a: i64) -> i64 {
    heap_of(ctx).keys(Word::from_bits(a as u64)).raw() as i64
}

extern "C" fn h_op1_elements(ctx: *mut Ctx, a: i64) -> i64 {
    heap_of(ctx).elements(Word::from_bits(a as u64)).raw() as i64
}

extern "C" fn h_op1_union_all(ctx: *mut Ctx, a: i64) -> i64 {
    heap_of(ctx).union_all(Word::from_bits(a as u64)).raw() as i64
}

const OP2S: [Op2; 37] = [
    Op2::Eq,
    Op2::Ne,
    Op2::Lt,
    Op2::Le,
    Op2::Gt,
    Op2::Ge,
    Op2::Add,
    Op2::Sub,
    Op2::Mul,
    Op2::Div,
    Op2::Rem,
    Op2::Union,
    Op2::Intersect,
    Op2::Diff,
    Op2::In,
    Op2::Subset,
    Op2::Concat,
    Op2::Get,
    Op2::HasKey,
    Op2::Remove,
    Op2::Index,
    Op2::Push,
    Op2::Range,
    Op2::RangeExcl,
    Op2::Maps,
    Op2::With,
    Op2::Without,
    Op2::RangeLen,
    Op2::RangeLenExcl,
    Op2::SubsetAt,
    Op2::MapsLen,
    Op2::RelReachable,
    Op2::RelJoin,
    Op2::Ctor1,
    Op2::AddMag,
    Op2::MulMag,
    Op2::Disjoint,
];

extern "C" fn h_op2(ctx: *mut Ctx, op: i64, dst: i64, a: i64, b: i64, at: i64) -> i64 {
    helper_fast(ctx, |r| {
        let w = op2(r.heap, OP2S[op as usize], r.reg(a), r.reg(b));
        r.tri(w, dst, at)
    })
}

extern "C" fn h_op2_ctor1(ctx: *mut Ctx, c: i64, p: i64) -> i64 {
    heap_of(ctx).data(Word::from_bits(c as u64), &[Word::from_bits(p as u64)]).raw() as i64
}

extern "C" fn h_op2_with(ctx: *mut Ctx, s: i64, x: i64) -> i64 {
    heap_of(ctx).with_element(Word::from_bits(s as u64), Word::from_bits(x as u64)).raw() as i64
}

extern "C" fn h_op2_without(ctx: *mut Ctx, s: i64, x: i64) -> i64 {
    heap_of(ctx).without_element(Word::from_bits(s as u64), Word::from_bits(x as u64)).raw() as i64
}

extern "C" fn h_op2_union(ctx: *mut Ctx, a: i64, b: i64) -> i64 {
    heap_of(ctx)
        .set_op(crate::rt::SetOp::Union, Word::from_bits(a as u64), Word::from_bits(b as u64))
        .raw() as i64
}

extern "C" fn h_op2_intersect(ctx: *mut Ctx, a: i64, b: i64) -> i64 {
    heap_of(ctx)
        .set_op(crate::rt::SetOp::Intersect, Word::from_bits(a as u64), Word::from_bits(b as u64))
        .raw() as i64
}

extern "C" fn h_op2_diff(ctx: *mut Ctx, a: i64, b: i64) -> i64 {
    heap_of(ctx)
        .set_op(crate::rt::SetOp::Diff, Word::from_bits(a as u64), Word::from_bits(b as u64))
        .raw() as i64
}

extern "C" fn h_op2_subset(ctx: *mut Ctx, a: i64, b: i64) -> i64 {
    Word::bool(heap_of(ctx).subset(Word::from_bits(a as u64), Word::from_bits(b as u64))).raw()
        as i64
}

extern "C" fn h_op2_disjoint(ctx: *mut Ctx, a: i64, b: i64) -> i64 {
    Word::bool(heap_of(ctx).disjoint(Word::from_bits(a as u64), Word::from_bits(b as u64))).raw()
        as i64
}

extern "C" fn h_op2_push(ctx: *mut Ctx, a: i64, b: i64) -> i64 {
    heap_of(ctx).push(Word::from_bits(a as u64), Word::from_bits(b as u64)).raw() as i64
}

extern "C" fn h_op2_concat(ctx: *mut Ctx, a: i64, b: i64) -> i64 {
    heap_of(ctx).concat(Word::from_bits(a as u64), Word::from_bits(b as u64)).raw() as i64
}

extern "C" fn h_op2_remove(ctx: *mut Ctx, a: i64, b: i64) -> i64 {
    heap_of(ctx).remove(Word::from_bits(a as u64), Word::from_bits(b as u64)).raw() as i64
}

extern "C" fn h_bitvec(ctx: *mut Ctx, at: i64) -> i64 {
    helper_fast(ctx, |r| {
        // The PC identifies the instruction in the same Code used by the VM,
        // including any type embedded in a checked cast.
        let Inst::BitVec { op, dst, a, b } = r.vm.code.insts[at as usize] else {
            unreachable!("the bitvec helper is called only for a bitvec instruction");
        };
        let (a, b) = (r.reg(a.into()), b.map(|b| r.reg(b.into())));
        let value = crate::bitvec::eval(r.heap, op, a, b);
        r.tri(value, dst.into(), at)
    })
}

extern "C" fn h_text(ctx: *mut Ctx, at: i64) -> i64 {
    helper_fast(ctx, |r| {
        let Inst::Text { op, dst, a, b, c, option_ty } = r.vm.code.insts[at as usize] else {
            unreachable!("the text helper is called only for a text instruction");
        };
        let a = r.reg(a.into());
        let b = b.map(|b| r.reg(b.into()));
        let c = c.map(|c| r.reg(c.into()));
        let value = crate::text::eval(r.heap, op, a, b, c, option_ty);
        r.tri(value, dst.into(), at)
    })
}

extern "C" fn h_float(ctx: *mut Ctx, at: i64) -> i64 {
    helper_fast(ctx, |r| {
        let Inst::Float { op, dst, a, b } = r.vm.code.insts[at as usize] else {
            unreachable!("the float helper is called only for a float instruction");
        };
        let a = r.reg(a.into());
        let b = b.map(|b| r.reg(b.into()));
        let value = crate::float::eval(r.heap, op, a, b);
        r.tri(value, dst.into(), at)
    })
}

extern "C" fn h_rational(ctx: *mut Ctx, at: i64) -> i64 {
    helper_fast(ctx, |r| {
        let Inst::Rational { op, dst, a, b } = r.vm.code.insts[at as usize] else {
            unreachable!("the rational helper is called only for a rational instruction");
        };
        let a = r.reg(a.into());
        let b = b.map(|b| r.reg(b.into()));
        let value = crate::rational::eval(r.heap, op, a, b);
        r.tri(value, dst.into(), at)
    })
}

const OP3S: [Op3; 5] = [Op3::Put, Op3::SetIndex, Op3::Slice, Op3::MapAt, Op3::InMaps];

extern "C" fn h_op3(ctx: *mut Ctx, op: i64, dst: i64, a: i64, b: i64, c: i64, at: i64) -> i64 {
    helper_fast(ctx, |r| {
        let (a, b, c) = (r.reg(a), r.reg(b), r.reg(c));
        let w = op3(r.heap, OP3S[op as usize], a, b, c);
        r.tri(w, dst, at)
    })
}

extern "C" fn h_op3_put(ctx: *mut Ctx, m: i64, k: i64, v: i64) -> i64 {
    heap_of(ctx)
        .put(Word::from_bits(m as u64), Word::from_bits(k as u64), Word::from_bits(v as u64))
        .raw() as i64
}

extern "C" fn h_op3_in_maps(ctx: *mut Ctx, m: i64, k: i64, v: i64) -> i64 {
    Word::bool(heap_of(ctx).in_maps(
        Word::from_bits(m as u64),
        Word::from_bits(k as u64),
        Word::from_bits(v as u64),
    ))
    .raw() as i64
}

extern "C" fn h_set_field(ctx: *mut Ctx, t: i64, index: i64, value: i64) -> i64 {
    heap_of(ctx)
        .set_field(Word::from_bits(t as u64), index as u32, Word::from_bits(value as u64))
        .raw() as i64
}

extern "C" fn h_payload(ctx: *mut Ctx, dst: i64, src: i64, index: i64) -> i64 {
    helper_fast(ctx, |r| {
        let w = r.heap.payload(r.reg(src), index as u32);
        r.set(dst, w);
        0
    })
}

/// Enters the function, as [`Vm::enter`] says; machine code then jumps to the body. The
/// frame returns to the dispatch number `ret`.
extern "C" fn h_call_fn(ctx: *mut Ctx, func: i64, args: i64, dst: i64, ret: i64, at: i64) -> i64 {
    helper_fast(ctx, |r| match r.vm.call_fn(func as u32, args as u32, dst as Reg, ret as usize) {
        Ok(_) => 0,
        Err(e) => r.fail(e, at),
    })
}

/// Leaves the function, as [`Vm::leave`] says, and returns the dispatch number to go to.
extern "C" fn h_ret_fn(ctx: *mut Ctx, src: i64) -> i64 {
    helper_fast(ctx, |r| r.vm.leave(src as Reg) as i64)
}

extern "C" fn h_stack_mark(ctx: *mut Ctx, dst: i64) -> i64 {
    helper_fast(ctx, |r| {
        let w = r.vm.stack_mark();
        r.set(dst, w);
        0
    })
}

extern "C" fn h_stack_reset(ctx: *mut Ctx, src: i64) -> i64 {
    helper_fast(ctx, |r| {
        let depth = r.reg(src);
        r.vm.stack_reset(depth);
        0
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_op_tables_are_in_declaration_order() {
        assert!(OP1S.iter().enumerate().all(|(i, op)| *op as usize == i));
        assert!(OP2S.iter().enumerate().all(|(i, op)| *op as usize == i));
        assert!(OP3S.iter().enumerate().all(|(i, op)| *op as usize == i));
        assert!(BUILDS.iter().enumerate().all(|(i, b)| *b as usize == i));
        assert_eq!(HELPERS[H::BitVec as usize], ("spock_bitvec", h_bitvec as *const u8, 1));
        assert_eq!(HELPERS[H::Text as usize], ("spock_text", h_text as *const u8, 1));
        assert_eq!(HELPERS[H::Float as usize], ("spock_float", h_float as *const u8, 1));
        assert_eq!(HELPERS[H::Rational as usize], ("spock_rational", h_rational as *const u8, 1));
        assert_eq!(
            HELPERS[H::Op2Disjoint as usize],
            ("spock_op2_disjoint", h_op2_disjoint as *const u8, 2)
        );
        assert_eq!(
            HELPERS[H::Op3InMaps as usize],
            ("spock_op3_in_maps", h_op3_in_maps as *const u8, 3)
        );
        assert_eq!(HELPERS.len(), H::Op3InMaps as usize + 1);
    }
}
