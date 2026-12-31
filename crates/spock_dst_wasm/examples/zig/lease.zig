// Zig 0.17 WASI guest (`zig build-exe -target wasm32-wasi -OReleaseSmall`):
// uses WASI `random_get`, `clock_time_get`, and `poll_oneoff` directly!
const std = @import("std");
const wasi = std.os.wasi;

fn randU32() u32 {
    var bytes: [4]u8 = undefined;
    _ = wasi.random_get(&bytes, bytes.len);
    return std.mem.readInt(u32, &bytes, .little);
}

fn monoNs() u64 {
    var ts: wasi.timestamp_t = 0;
    _ = wasi.clock_time_get(.MONOTONIC, 1, &ts);
    return ts;
}

fn sleepSecs(secs: u64) void {
    var sub = wasi.subscription_t{
        .userdata = 1,
        .u = .{
            .tag = .CLOCK,
            .u = .{
                .clock = .{
                    .id = .MONOTONIC,
                    .timeout = secs * std.time.ns_per_s,
                    .precision = 1,
                    .flags = 0,
                },
            },
        },
    };
    var ev: wasi.event_t = undefined;
    var nevents: usize = 0;
    _ = wasi.poll_oneoff(&sub, &ev, 1, &nevents);
}

fn writeStdout(bytes: []const u8) void {
    const iov = wasi.ciovec_t{ .base = bytes.ptr, .len = bytes.len };
    var nwritten: usize = 0;
    _ = wasi.fd_write(1, &.{iov}, 1, &nwritten);
}

pub fn main() void {
    var steps: usize = 30;
    var buggy = false;

    // Parse argv via WASI args_get.
    var argc: usize = 0;
    var argv_buf_size: usize = 0;
    if (wasi.args_sizes_get(&argc, &argv_buf_size) == .SUCCESS and argc <= 16 and argv_buf_size <= 512) {
        var argv_ptrs: [16][*:0]u8 = undefined;
        var argv_buf: [512]u8 = undefined;
        if (wasi.args_get(&argv_ptrs, &argv_buf) == .SUCCESS) {
            for (1..argc) |i| {
                const arg = std.mem.span(argv_ptrs[i]);
                if (std.mem.eql(u8, arg, "--buggy")) buggy = true;
            }
        }
    }

    // Parse SPOCK_STEPS via WASI environ_get.
    var envc: usize = 0;
    var env_buf_size: usize = 0;
    if (wasi.environ_sizes_get(&envc, &env_buf_size) == .SUCCESS and envc <= 32 and env_buf_size <= 1024) {
        var env_ptrs: [32][*:0]u8 = undefined;
        var env_buf: [1024]u8 = undefined;
        if (wasi.environ_get(&env_ptrs, &env_buf) == .SUCCESS) {
            for (0..envc) |i| {
                const entry = std.mem.span(env_ptrs[i]);
                if (std.mem.startsWith(u8, entry, "SPOCK_STEPS=")) {
                    steps = std.fmt.parseInt(usize, entry["SPOCK_STEPS=".len..], 10) catch 30;
                }
            }
        }
    }

    const start_ns = monoNs();
    var holder: i64 = 0;
    var expires_at: i64 = 0;
    var buf: [256]u8 = undefined;

    writeStdout("{\"state\":{\"holder\":0,\"now\":0,\"expires_at\":0}}\n");

    for (0..steps) |_| {
        const now: i64 = @intCast((monoNs() - start_ns) / std.time.ns_per_s);
        const choice = randU32() % 4;
        const node: i64 = @intCast((randU32() % 2) + 1);

        if (choice == 0) {
            const can_acquire = if (buggy) (holder == 0 or now + 5 >= expires_at) else (holder == 0 or now >= expires_at);
            if (can_acquire) {
                holder = node;
                expires_at = now + 10;
                const line = std.fmt.bufPrint(&buf, "{{\"action\":\"State::acquire\",\"args\":[{d}],\"state\":{{\"holder\":{d},\"now\":{d},\"expires_at\":{d}}}}}\n", .{ node, holder, now, expires_at }) catch unreachable;
                writeStdout(line);
                continue;
            }
        } else if (choice == 1) {
            if (holder == node and now < expires_at) {
                expires_at = now + 10;
                const line = std.fmt.bufPrint(&buf, "{{\"action\":\"State::renew\",\"args\":[{d}],\"state\":{{\"holder\":{d},\"now\":{d},\"expires_at\":{d}}}}}\n", .{ node, holder, now, expires_at }) catch unreachable;
                writeStdout(line);
                continue;
            }
        } else if (choice == 2) {
            if (holder == node) {
                holder = 0;
                expires_at = 0;
                const line = std.fmt.bufPrint(&buf, "{{\"action\":\"State::release\",\"args\":[{d}],\"state\":{{\"holder\":{d},\"now\":{d},\"expires_at\":{d}}}}}\n", .{ node, holder, now, expires_at }) catch unreachable;
                writeStdout(line);
                continue;
            }
        }

        const dt: u64 = (randU32() % 12) + 1;
        sleepSecs(dt);
        const after: i64 = @intCast((monoNs() - start_ns) / std.time.ns_per_s);
        const line = std.fmt.bufPrint(&buf, "{{\"action\":\"State::tick\",\"args\":[{d}],\"state\":{{\"holder\":{d},\"now\":{d},\"expires_at\":{d}}}}}\n", .{ dt, holder, after, expires_at }) catch unreachable;
        writeStdout(line);
    }
}
