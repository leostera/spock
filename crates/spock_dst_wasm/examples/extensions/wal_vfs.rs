// Extension 1 (Virtual Fault-Injecting POSIX VFS) + Extension 4 (Host HMAC-SHA256 & Deflate):
// Uses 100% standard Rust `std::fs` (`OpenOptions`, `write_all`, `sync_all`, `read`) over
// `spock-dst-wasm`'s virtual `/` filesystem, authenticating & compressing WAL records via host!
use std::{
    env,
    fs::{self, OpenOptions},
    io::{self, Write as _},
};

#[link(wasm_import_module = "wasi_snapshot_preview1")]
unsafe extern "C" {
    fn random_get(buf: *mut u8, buf_len: usize) -> u16;
}

#[link(wasm_import_module = "spock_dst")]
unsafe extern "C" {
    fn vfs_power_loss();
    fn vfs_inject_write_err(countdown: i32);
    fn crypto_hmac_sha256(
        key_ptr: *const u8,
        key_len: usize,
        msg_ptr: *const u8,
        msg_len: usize,
        out32_ptr: *mut u8,
    ) -> i32;
    fn compress_deflate(
        in_ptr: *const u8,
        in_len: usize,
        out_ptr: *mut u8,
        out_cap: usize,
    ) -> i32;
    fn decompress_inflate(
        in_ptr: *const u8,
        in_len: usize,
        out_ptr: *mut u8,
        out_cap: usize,
    ) -> i32;
}

fn rand_u32() -> u32 {
    let mut b = [0u8; 4];
    unsafe { random_get(b.as_mut_ptr(), 4) };
    u32::from_le_bytes(b)
}

const KEY: &[u8] = b"spock-dst-wal-secret-key";

fn encode_frame(seq: u32) -> Vec<u8> {
    let payload = format!("wal-entry-seq={seq}-payload-data-for-compression-test");
    let mut comp = [0u8; 256];
    let clen = unsafe {
        compress_deflate(payload.as_ptr(), payload.len(), comp.as_mut_ptr(), comp.len())
    };
    assert!(clen > 0, "deflate failed");
    let clen = clen as usize;
    let mut mac = [0u8; 32];
    unsafe {
        crypto_hmac_sha256(KEY.as_ptr(), KEY.len(), comp.as_ptr(), clen, mac.as_mut_ptr());
    }
    // Frame format: [u32 clen][32-byte HMAC][compressed bytes]
    let mut frame = Vec::with_capacity(4 + 32 + clen);
    frame.extend_from_slice(&(clen as u32).to_le_bytes());
    frame.extend_from_slice(&mac);
    frame.extend_from_slice(&comp[..clen]);
    frame
}

fn verify_and_count_wal(path: &str) -> (usize, usize) {
    let Ok(bytes) = fs::read(path) else { return (0, 0) };
    let mut off = 0usize;
    let mut count = 0usize;
    let mut verified = 0usize;
    while off + 36 <= bytes.len() {
        let clen = u32::from_le_bytes(bytes[off..off + 4].try_into().unwrap()) as usize;
        if off + 36 + clen > bytes.len() {
            break; // partial trailing record ignored safely
        }
        let stored_mac = &bytes[off + 4..off + 36];
        let comp = &bytes[off + 36..off + 36 + clen];
        let mut expected_mac = [0u8; 32];
        unsafe {
            crypto_hmac_sha256(KEY.as_ptr(), KEY.len(), comp.as_ptr(), clen, expected_mac.as_mut_ptr());
        }
        assert_eq!(stored_mac, &expected_mac, "WAL HMAC corruption detected!");
        let mut raw = [0u8; 256];
        let rlen = unsafe { decompress_inflate(comp.as_ptr(), clen, raw.as_mut_ptr(), raw.len()) };
        assert!(rlen > 0, "WAL inflate failed!");
        count += 1;
        verified += 1;
        off += 36 + clen;
    }
    (count, verified)
}

fn main() {
    let steps: usize = env::var("SPOCK_STEPS").ok().and_then(|s| s.parse().ok()).unwrap_or(25);
    let bug_no_fsync = env::args().any(|a| a == "--bug-no-fsync");
    let wal_path = "/wal.bin";

    // Create empty durable WAL file via standard std::fs!
    {
        let f = OpenOptions::new().create(true).write(true).truncate(true).open(wal_path).unwrap();
        f.sync_all().unwrap();
    }

    let mut out = io::BufWriter::new(io::stdout().lock());
    let mut committed = 0usize;
    let mut crashes = 0usize;
    let mut verified_macs = 0usize;

    let _ = writeln!(out, r#"{{"state":{{"committed":0,"crashes":0,"verified_macs":0}}}}"#);

    for step in 0..steps {
        let op = rand_u32() % 5;
        match op {
            0..=2 => {
                // Append an authenticated, compressed WAL frame via std::fs!
                let frame = encode_frame(step as u32);
                let mut f = OpenOptions::new().append(true).open(wal_path).unwrap();
                f.write_all(&frame).unwrap();
                if !bug_no_fsync {
                    f.sync_all().unwrap();
                }
                committed += 1;
                verified_macs += 1;
                let _ = writeln!(
                    out,
                    r#"{{"action":"WalState::append_ok","args":[],"state":{{"committed":{committed},"crashes":{crashes},"verified_macs":{verified_macs}}}}}"#
                );
            }
            3 => {
                // Inject a real POSIX EIO on the next std::fs write!
                let frame = encode_frame(step as u32);
                let mut f = OpenOptions::new().append(true).open(wal_path).unwrap();
                unsafe { vfs_inject_write_err(0) };
                let res = f.write_all(&frame);
                assert!(res.is_err(), "expected host-injected EIO!");
                let _ = writeln!(
                    out,
                    r#"{{"action":"WalState::append_ioerr","args":[],"state":{{"committed":{committed},"crashes":{crashes},"verified_macs":{verified_macs}}}}}"#
                );
            }
            _ => {
                // Write an uncommitted dirty byte, then pull the power plug!
                {
                    let mut f = OpenOptions::new().append(true).open(wal_path).unwrap();
                    let _ = f.write_all(b"UNSYNCED_GARBAGE");
                }
                unsafe { vfs_power_loss() };
                crashes += 1;
                let (recovered, _) = verify_and_count_wal(wal_path);
                // Report actual durable record count recovered from disk!
                committed = recovered;
                let _ = writeln!(
                    out,
                    r#"{{"action":"WalState::power_loss_recover","args":[],"state":{{"committed":{committed},"crashes":{crashes},"verified_macs":{verified_macs}}}}}"#
                );
            }
        }
    }
}
