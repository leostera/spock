// Rust WASI guest: uses ONLY stdlib `Instant::now()`, `thread::sleep()`, and WASI `random_get`!
use std::{
    env,
    io::{self, Write as _},
    thread,
    time::{Duration, Instant},
};

#[link(wasm_import_module = "wasi_snapshot_preview1")]
unsafe extern "C" {
    fn random_get(buf: *mut u8, buf_len: usize) -> u16;
}

fn rand_u32() -> u32 {
    let mut b = [0u8; 4];
    unsafe {
        random_get(b.as_mut_ptr(), 4);
    }
    u32::from_le_bytes(b)
}

fn main() {
    let steps: usize = env::var("SPOCK_STEPS").ok().and_then(|s| s.parse().ok()).unwrap_or(30);
    let buggy = env::args().any(|a| a == "--buggy");
    let start = Instant::now();
    let mut out = io::BufWriter::new(io::stdout().lock());

    let mut holder: i64 = 0;
    let mut expires_at: i64 = 0;

    let _ = writeln!(out, r#"{{"state":{{"holder":0,"now":0,"expires_at":0}}}}"#);

    for _ in 0..steps {
        let now = start.elapsed().as_secs() as i64;
        let choice = rand_u32() % 4;
        let node = ((rand_u32() % 2) + 1) as i64;

        match choice {
            0 => {
                // acquire
                let can_acquire =
                    if buggy { holder == 0 || now + 5 >= expires_at } else { holder == 0 || now >= expires_at };
                if can_acquire {
                    holder = node;
                    expires_at = now + 10;
                    let _ = writeln!(
                        out,
                        r#"{{"action":"State::acquire","args":[{node}],"state":{{"holder":{holder},"now":{now},"expires_at":{expires_at}}}}}"#
                    );
                    continue;
                }
            }
            1 => {
                // renew
                if holder == node && now < expires_at {
                    expires_at = now + 10;
                    let _ = writeln!(
                        out,
                        r#"{{"action":"State::renew","args":[{node}],"state":{{"holder":{holder},"now":{now},"expires_at":{expires_at}}}}}"#
                    );
                    continue;
                }
            }
            2 => {
                // release
                if holder == node {
                    holder = 0;
                    expires_at = 0;
                    let _ = writeln!(
                        out,
                        r#"{{"action":"State::release","args":[{node}],"state":{{"holder":{holder},"now":{now},"expires_at":{expires_at}}}}}"#
                    );
                    continue;
                }
            }
            _ => {}
        }

        // Real std::thread::sleep — warped instantly by spock-dst-wasm!
        let dt = ((rand_u32() % 12) + 1) as u64;
        thread::sleep(Duration::from_secs(dt));
        let after = start.elapsed().as_secs() as i64;
        let _ = writeln!(
            out,
            r#"{{"action":"State::tick","args":[{dt}],"state":{{"holder":{holder},"now":{after},"expires_at":{expires_at}}}}}"#
        );
    }
}
