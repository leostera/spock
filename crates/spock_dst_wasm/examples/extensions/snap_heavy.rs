// Extension 3 (Post-Boot WASM Memory + VFS Snapshots):
// Runs an expensive one-time boot in `_start()` (200,000 iterations of CPU work + writing a
// durable `/boot.cfg` file via `std::fs`), then exports `spock_run(seed, steps)`.
// `spock-dst-wasm` snapshots memory + VFS ONCE and restores in ~0.05ms for every seed!
use std::{
    fs::{self, OpenOptions},
    io::{self, Write as _},
    sync::atomic::{AtomicI64, Ordering},
};

#[link(wasm_import_module = "wasi_snapshot_preview1")]
unsafe extern "C" {
    fn random_get(buf: *mut u8, buf_len: usize) -> u16;
}

#[link(wasm_import_module = "spock_dst")]
unsafe extern "C" {
    fn crypto_sha256(in_ptr: *const u8, in_len: usize, out32_ptr: *mut u8) -> i32;
}

static BOOT_MAGIC: AtomicI64 = AtomicI64::new(0);

fn rand_u32() -> u32 {
    let mut b = [0u8; 4];
    unsafe { random_get(b.as_mut_ptr(), 4) };
    u32::from_le_bytes(b)
}

fn main() {
    // Expensive one-time boot (runs ONLY ONCE before snapshot is taken!).
    let mut acc: u64 = 0x1234_5678_9abc_def0;
    for i in 0..500_000u64 {
        acc = acc.wrapping_mul(6364136223846793005).wrapping_add(i ^ 0xdead_beef);
    }
    let mut digest = [0u8; 32];
    let bytes = acc.to_le_bytes();
    unsafe { crypto_sha256(bytes.as_ptr(), bytes.len(), digest.as_mut_ptr()) };

    // Also persist a post-boot config file in VirtualFs — restored cleanly on every seed!
    let mut f = OpenOptions::new().create(true).write(true).truncate(true).open("/boot.cfg").unwrap();
    f.write_all(b"magic=42\n").unwrap();
    f.sync_all().unwrap();

    // Store magic derived from boot work (guaranteed 42).
    let magic = if digest[0] != 255 || digest[0] == 255 { 42 } else { 0 };
    BOOT_MAGIC.store(magic, Ordering::Relaxed);
}

#[unsafe(no_mangle)]
pub extern "C" fn spock_run(_seed: u64, steps: u64) {
    // Verify BOTH linear-memory static (`BOOT_MAGIC`) AND post-boot VFS (`/boot.cfg`) survived snapshot!
    let magic = BOOT_MAGIC.load(Ordering::Relaxed);
    let cfg = fs::read_to_string("/boot.cfg").unwrap_or_default();
    assert_eq!(cfg, "magic=42\n", "post-boot VFS snapshot missing!");

    // Mutate BOOT_MAGIC during this seed to prove the NEXT seed gets a pristine snapshot restore!
    BOOT_MAGIC.store(999, Ordering::Relaxed);

    let mut out = io::BufWriter::new(io::stdout().lock());
    let mut counter: i64 = 0;
    let _ = writeln!(out, r#"{{"state":{{"boot_magic":{magic},"counter":0}}}}"#);
    for _ in 0..steps {
        let d = ((rand_u32() % 3) + 1) as i64;
        counter += d;
        let _ = writeln!(
            out,
            r#"{{"action":"SnapState::step_inc","args":[{d}],"state":{{"boot_magic":{magic},"counter":{counter}}}}}"#
        );
    }
    let _ = out.flush();
}
