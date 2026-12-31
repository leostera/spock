// Extension 2 (Virtual Deterministic Fault-Injecting Network):
// Client (node 1) sends monotonic counts to Server (node 2) over `spock_dst::net_send` /
// `net_recv` / `net_partition` under host-injected drop (20%), reorder (35%), duplicate (25%).
use std::{
    env,
    io::{self, Write as _},
};

#[link(wasm_import_module = "wasi_snapshot_preview1")]
unsafe extern "C" {
    fn random_get(buf: *mut u8, buf_len: usize) -> u16;
}

#[link(wasm_import_module = "spock_dst")]
unsafe extern "C" {
    fn net_send(from: u32, to: u32, ptr: *const u8, len: usize) -> i32;
    fn net_recv(node: u32, from_out: *mut u32, buf: *mut u8, cap: usize) -> i32;
    fn net_partition(node: u32, isolated: i32);
    fn net_pending(node: u32) -> u32;
}

fn rand_u32() -> u32 {
    let mut b = [0u8; 4];
    unsafe { random_get(b.as_mut_ptr(), 4) };
    u32::from_le_bytes(b)
}

fn main() {
    let steps: usize = env::var("SPOCK_STEPS").ok().and_then(|s| s.parse().ok()).unwrap_or(30);
    let bug_overwrite = env::args().any(|a| a == "--bug-overwrite");

    let mut out = io::BufWriter::new(io::stdout().lock());
    let mut local: i64 = 0;
    let mut server: i64 = 0;
    let mut partitioned = false;

    let _ = writeln!(out, r#"{{"state":{{"local":0,"server":0,"partitioned":false}}}}"#);

    for _ in 0..steps {
        let op = rand_u32() % 5;
        let pending = unsafe { net_pending(2) };
        if op == 0 {
            partitioned = !partitioned;
            unsafe { net_partition(1, i32::from(partitioned)) };
            let _ = writeln!(
                out,
                r#"{{"action":"NetState::toggle_partition","args":[{partitioned}],"state":{{"local":{local},"server":{server},"partitioned":{partitioned}}}}}"#
            );
        } else if (op == 1 || op == 2) && pending > 0 {
            let mut from = 0u32;
            let mut buf = [0u8; 8];
            let n = unsafe { net_recv(2, &mut from, buf.as_mut_ptr(), buf.len()) };
            if n == 8 {
                let incoming = i64::from_le_bytes(buf);
                if bug_overwrite {
                    // BUG: overwrites server count instead of max-merge -> reordered packet drops count!
                    server = incoming;
                } else if incoming > server {
                    server = incoming;
                }
                let _ = writeln!(
                    out,
                    r#"{{"action":"NetState::deliver","args":[{server}],"state":{{"local":{local},"server":{server},"partitioned":{partitioned}}}}}"#
                );
            }
        } else {
            local += 1;
            let bytes = local.to_le_bytes();
            unsafe { net_send(1, 2, bytes.as_ptr(), bytes.len()) };
            let _ = writeln!(
                out,
                r#"{{"action":"NetState::inc_and_send","args":[],"state":{{"local":{local},"server":{server},"partitioned":{partitioned}}}}}"#
            );
        }
    }
}
