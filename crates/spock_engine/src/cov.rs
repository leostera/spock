//! Optional AFL-style 64 KiB edge-coverage tracing for the bytecode VM (`Backend::Vm`).
//!
//! Used by `spock x fuzz` to get real runtime control-flow and opcode-pair edge coverage while
//! cross-checking `Backend::Vm` against `Backend::MachineCode`. Has zero overhead on
//! `Backend::MachineCode` and one check per VM invocation when disabled.

use std::cell::Cell;

/// Standard AFL 64 KiB edge-coverage bitmap size.
pub const MAP_SIZE: usize = 65_536;

thread_local! {
    static ACTIVE_MAP: Cell<*mut [u8; MAP_SIZE]> = const { Cell::new(std::ptr::null_mut()) };
    static PREV_LOC: Cell<u32> = const { Cell::new(0) };
}

/// A map is scoped to an entire check on this thread. A nested check
/// restores both the previous map and the previous edge on return.
#[inline]
pub(crate) fn enabled() -> bool {
    !ACTIVE_MAP.get().is_null()
}

/// Keep the opcode hash and thread-local bitmap access out of normal
/// dispatch. Fetch the instruction here so dispatch need not spill it.
#[cold]
#[inline(never)]
pub(crate) fn record_vm_step(pc: usize, code: &crate::code::Code) {
    let ptr = ACTIVE_MAP.get();
    if ptr.is_null() {
        return;
    }
    let op_tag = code.insts[pc].cov_tag();
    // Mix opcode tag and PC into a 16-bit location ID so both opcode bigrams and branch targets
    // produce distinct AFL edges across programs.
    let mut x = ((op_tag as u32) << 8) ^ (pc as u32);
    x ^= x >> 16;
    x = x.wrapping_mul(0x7FEB_352D);
    x ^= x >> 15;
    let cur = x & 0xFFFF;

    PREV_LOC.with(|prev_cell| {
        let prev = prev_cell.get();
        let idx = ((prev ^ cur) as usize) & (MAP_SIZE - 1);
        // SAFETY: `ptr` is installed by `with_coverage_map` on this thread and remains valid
        // for the entire dynamic extent of the closure (cleaned up by a `Drop` guard).
        unsafe {
            let slot = &mut (*ptr)[idx];
            *slot = slot.saturating_add(1);
        }
        prev_cell.set(cur >> 1);
    });
}

/// Runs `f` while recording every `Backend::Vm` instruction edge executed on the current thread
/// into `bitmap`. Always clears the thread-local pointer on normal return or unwind.
pub(crate) fn with_coverage_map<R>(bitmap: &mut [u8; MAP_SIZE], f: impl FnOnce() -> R) -> R {
    struct Guard {
        prev_ptr: *mut [u8; MAP_SIZE],
        prev_loc: u32,
    }
    impl Drop for Guard {
        fn drop(&mut self) {
            ACTIVE_MAP.with(|c| c.set(self.prev_ptr));
            PREV_LOC.with(|c| c.set(self.prev_loc));
        }
    }

    let prev_ptr = ACTIVE_MAP.with(|c| c.replace(bitmap as *mut [u8; MAP_SIZE]));
    let prev_loc = PREV_LOC.with(|c| c.replace(0));
    let _guard = Guard { prev_ptr, prev_loc };
    f()
}
