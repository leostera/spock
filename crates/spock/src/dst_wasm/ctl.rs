//! Unified deterministic DST Control Plane device (`/dev/spock_ctl`).
//!
//! Any WASI guest language (Rust via `spock_trace::dst`, Ruby, Python, Go, C, Zig, Elixir)
//! opens `/dev/spock_ctl`, writes one JSON-line command, and reads one JSON-line reply.
//!
//! Supported operations:
//! - `ping`
//! - `vfs.power_loss`
//! - `vfs.inject_write_err` (`{count?: u32}`)
//! - `vfs.inject_torn_write` (`{max_bytes: usize}`)
//! - `vfs.set_max_bytes` (`{bytes: u64 | null}`)
//! - `vfs.corrupt_file` (`{path: string, offset: usize, xor_mask?: u8}`)
//! - `vfs.stats`
//! - `time.now`
//! - `time.advance_ms` (`{ms: u64}`)
//! - `time.jump_wall_ms` (`{delta_ms: i64}`)
//! - `net.partition` (`{node?: u32, isolated?: bool, from?: u32, to?: u32, asymmetric?: bool}`)
//! - `net.heal`
//! - `net.set_faults` (`{drop_pct?: u8, reorder_pct?: u8, duplicate_pct?: u8}`)
//! - `net.stats`
//! - `faults.chaos` (`{intensity?: "low"|"medium"|"high", domains?: ["vfs"|"net"]}`)
//! - `faults.clear`
//! - `trace.enable` (`{channels: ["vfs"|"net"|"clock"|"faults"|"snapshot"]}`)
//! - `trace.disable`
//! - `trace.read` (`{channel?: string}`)
//! - `snapshot.save` (`{name: string}`)
//! - `snapshot.restore` (`{name: string}`)

use std::collections::{BTreeMap, BTreeSet};

use serde_json::{Value, json};

use super::{
    SandboxState,
    vfs::{DEFAULT_MAX_BYTES, VirtualFs},
};

pub const CTL_DEV_FD: i32 = 1_000_002;
pub const CTL_DEV_PATH: &str = "/dev/spock_ctl";

pub const MAX_CTL_IN_BUF: usize = 1024 * 1024;
pub const MAX_CTL_OUT_BUF: usize = 4 * 1024 * 1024;
pub const MAX_CTL_TRACE_EVENTS: usize = 10_000;
pub const MAX_CTL_SNAPSHOTS: usize = 16;

#[derive(Debug, Clone)]
pub struct HostSnapshot {
    pub vfs: VirtualFs,
    pub virtual_ns: u64,
    pub wall_offset_ns: i64,
    pub warped_ns: u64,
}

#[derive(Debug, Clone, Default)]
pub struct CtlState {
    in_buf: Vec<u8>,
    out_buf: Vec<u8>,
    out_pos: usize,
    pub trace_channels: BTreeSet<String>,
    pub trace_events: Vec<Value>,
    pub snapshots: BTreeMap<String, HostSnapshot>,
}

impl CtlState {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn record(&mut self, channel: &str, at_ms: u64, event: Value) {
        if (self.trace_channels.contains(channel) || self.trace_channels.contains("*"))
            && self.trace_events.len() < MAX_CTL_TRACE_EVENTS
        {
            self.trace_events.push(json!({
                "channel": channel,
                "at_ms": at_ms,
                "event": event,
            }));
        }
    }

    pub fn push_out(&mut self, bytes: &[u8]) {
        if self.out_pos >= self.out_buf.len() {
            self.out_buf.clear();
            self.out_pos = 0;
        }
        let unread = self.out_buf.len().saturating_sub(self.out_pos);
        if unread.saturating_add(bytes.len()) <= MAX_CTL_OUT_BUF {
            self.out_buf.extend_from_slice(bytes);
        }
    }

    pub fn read(&mut self, out: &mut [u8]) -> usize {
        if self.out_pos >= self.out_buf.len() {
            return 0;
        }
        let avail = self.out_buf.len() - self.out_pos;
        let take = avail.min(out.len());
        out[..take].copy_from_slice(&self.out_buf[self.out_pos..self.out_pos + take]);
        self.out_pos += take;
        if self.out_pos >= self.out_buf.len() {
            self.out_buf.clear();
            self.out_pos = 0;
        }
        take
    }
}

pub(crate) fn ctl_write(state: &mut SandboxState, bytes: &[u8]) -> usize {
    if state.ctl.in_buf.len().saturating_add(bytes.len()) > MAX_CTL_IN_BUF {
        state.ctl.in_buf.clear();
        state.ctl.push_out(b"{\"ok\":false,\"error\":\"ctl request exceeds buffer limit\"}\n");
        return bytes.len();
    }
    state.ctl.in_buf.extend_from_slice(bytes);
    while let Some(nl) = state.ctl.in_buf.iter().position(|&b| b == b'\n') {
        let line: Vec<u8> = state.ctl.in_buf.drain(..=nl).collect();
        let trimmed = std::str::from_utf8(&line).unwrap_or("").trim();
        if trimmed.is_empty() {
            continue;
        }
        let resp = handle_ctl_request(state, trimmed);
        let mut s = serde_json::to_string(&resp).unwrap_or_else(|_| "{\"ok\":false}".to_owned());
        s.push('\n');
        state.ctl.push_out(s.as_bytes());
    }
    bytes.len()
}

pub(crate) fn ctl_read(state: &mut SandboxState, out: &mut [u8]) -> usize {
    state.ctl.read(out)
}

fn handle_ctl_request(state: &mut SandboxState, line: &str) -> Value {
    let req: Value = match serde_json::from_str(line) {
        Ok(v) => v,
        Err(e) => return json!({ "ok": false, "error": format!("invalid json: {e}") }),
    };
    let op = req.get("op").and_then(Value::as_str).unwrap_or("");
    let now_ms = state.wall_now_ns() / 1_000_000;

    match op {
        "ping" => {
            json!({ "ok": true, "host": "spock-dst-wasm", "version": env!("CARGO_PKG_VERSION") })
        }

        "vfs.power_loss" => {
            state.vfs.power_loss();
            state.ctl.record("vfs", now_ms, json!({ "op": "power_loss" }));
            state.ctl.record("faults", now_ms, json!({ "op": "vfs.power_loss" }));
            json!({ "ok": true, "power_losses": state.vfs.power_loss_count })
        }

        "vfs.inject_write_err" => {
            let count = req.get("count").and_then(Value::as_u64).unwrap_or(0) as u32;
            state.vfs.write_err_countdown = Some(count);
            state.ctl.record(
                "faults",
                now_ms,
                json!({ "op": "vfs.inject_write_err", "count": count }),
            );
            json!({ "ok": true })
        }

        "vfs.inject_torn_write" => {
            let max_bytes = req.get("max_bytes").and_then(Value::as_u64).unwrap_or(0) as usize;
            state.vfs.torn_write_max_bytes = Some(max_bytes);
            state.ctl.record(
                "faults",
                now_ms,
                json!({ "op": "vfs.inject_torn_write", "max_bytes": max_bytes }),
            );
            json!({ "ok": true })
        }

        "vfs.set_max_bytes" => {
            let bytes = match req.get("bytes").and_then(Value::as_u64) {
                Some(b) => Some(b.min(DEFAULT_MAX_BYTES)),
                None => Some(DEFAULT_MAX_BYTES),
            };
            state.vfs.max_bytes = bytes;
            state.ctl.record(
                "faults",
                now_ms,
                json!({ "op": "vfs.set_max_bytes", "bytes": bytes }),
            );
            json!({ "ok": true, "max_bytes": bytes })
        }

        "vfs.corrupt_file" => {
            let path = req.get("path").and_then(Value::as_str).unwrap_or("");
            let offset = req.get("offset").and_then(Value::as_u64).unwrap_or(0) as usize;
            let xor_mask = req.get("xor_mask").and_then(Value::as_u64).unwrap_or(0xFF) as u8;
            let changed = state.vfs.corrupt_file(path, offset, xor_mask);
            state.ctl.record(
                "faults",
                now_ms,
                json!({ "op": "vfs.corrupt_file", "path": path, "offset": offset, "changed": changed }),
            );
            json!({ "ok": true, "changed": changed })
        }

        "vfs.stats" => json!({
            "ok": true,
            "writes": state.vfs.write_count,
            "reads": state.vfs.read_count,
            "syncs": state.vfs.sync_count,
            "ioerrs": state.vfs.ioerr_count,
            "enospc": state.vfs.enospc_count,
            "torn_writes": state.vfs.torn_write_count,
            "power_losses": state.vfs.power_loss_count,
            "corrupts": state.vfs.corrupt_count,
            "total_bytes": state.vfs.total_bytes(),
            "dirty_files": state.vfs.dirty_file_count(),
        }),

        "time.now" => {
            let wall_ns = state.wall_now_ns();
            let mono_ns = state.virtual_ns;
            json!({
                "ok": true,
                "wall_ns": wall_ns,
                "wall_ms": wall_ns / 1_000_000,
                "mono_ns": mono_ns,
                "mono_ms": mono_ns / 1_000_000,
                "warped_ms": state.warped_ns / 1_000_000,
            })
        }

        "time.advance_ms" => {
            let ms = req.get("ms").and_then(Value::as_u64).unwrap_or(0);
            let ns = ms.saturating_mul(1_000_000);
            state.virtual_ns = state.virtual_ns.saturating_add(ns);
            state.warped_ns = state.warped_ns.saturating_add(ns);
            state.ctl.record(
                "clock",
                state.wall_now_ns() / 1_000_000,
                json!({ "op": "advance_ms", "ms": ms }),
            );
            json!({
                "ok": true,
                "wall_ms": state.wall_now_ns() / 1_000_000,
                "mono_ms": state.virtual_ns / 1_000_000,
            })
        }

        "time.jump_wall_ms" => {
            let delta_ms = req.get("delta_ms").and_then(Value::as_i64).unwrap_or(0);
            let delta_ns = delta_ms.saturating_mul(1_000_000);
            state.wall_offset_ns = state.wall_offset_ns.saturating_add(delta_ns);
            state.ctl.record(
                "clock",
                state.wall_now_ns() / 1_000_000,
                json!({ "op": "jump_wall_ms", "delta_ms": delta_ms }),
            );
            json!({
                "ok": true,
                "wall_ms": state.wall_now_ns() / 1_000_000,
                "mono_ms": state.virtual_ns / 1_000_000,
            })
        }

        "net.partition" => {
            if let (Some(from), Some(to)) = (
                req.get("from").and_then(Value::as_u64).map(|v| v as u32),
                req.get("to").and_then(Value::as_u64).map(|v| v as u32),
            ) {
                let blocked = req.get("blocked").and_then(Value::as_bool).unwrap_or(true);
                let asymmetric = req.get("asymmetric").and_then(Value::as_bool).unwrap_or(false);
                state.net.set_link_blocked(from, to, blocked);
                if !asymmetric {
                    state.net.set_link_blocked(to, from, blocked);
                }
                state.ctl.record(
                    "net",
                    now_ms,
                    json!({ "op": "partition_link", "from": from, "to": to, "blocked": blocked, "asymmetric": asymmetric }),
                );
            } else if let Some(node) = req.get("node").and_then(Value::as_u64).map(|v| v as u32) {
                let isolated = req.get("isolated").and_then(Value::as_bool).unwrap_or(true);
                state.net.set_partition(node, isolated);
                state.ctl.record(
                    "net",
                    now_ms,
                    json!({ "op": "partition_node", "node": node, "isolated": isolated }),
                );
            }
            json!({ "ok": true })
        }

        "net.heal" => {
            state.net.partitioned.clear();
            state.net.blocked_links.clear();
            state.ctl.record("net", now_ms, json!({ "op": "heal" }));
            json!({ "ok": true })
        }

        "net.set_faults" => {
            if let Some(v) = req.get("drop_pct").and_then(Value::as_u64) {
                state.net.drop_pct = v.min(100) as u8;
            }
            if let Some(v) = req.get("reorder_pct").and_then(Value::as_u64) {
                state.net.reorder_pct = v.min(100) as u8;
            }
            if let Some(v) = req.get("duplicate_pct").and_then(Value::as_u64) {
                state.net.duplicate_pct = v.min(100) as u8;
            }
            json!({ "ok": true })
        }

        "net.stats" => json!({
            "ok": true,
            "sent": state.net.sent_count,
            "dropped": state.net.dropped_count,
            "duplicated": state.net.duplicated_count,
            "delivered": state.net.delivered_count,
        }),

        "faults.chaos" => {
            let intensity = req.get("intensity").and_then(Value::as_str).unwrap_or("medium");
            let (vfs_pct, net_drop, net_reorder, net_dup) = match intensity {
                "low" => (5u8, 5u8, 10u8, 5u8),
                "high" => (25u8, 25u8, 40u8, 20u8),
                _ => (12u8, 12u8, 25u8, 10u8),
            };
            let domains: Vec<&str> = req
                .get("domains")
                .and_then(Value::as_array)
                .map(|a| a.iter().filter_map(Value::as_str).collect())
                .unwrap_or_else(|| vec!["vfs", "net"]);
            if domains.contains(&"vfs") {
                state.vfs.chaos_write_err_pct = vfs_pct;
            }
            if domains.contains(&"net") {
                state.net.drop_pct = net_drop;
                state.net.reorder_pct = net_reorder;
                state.net.duplicate_pct = net_dup;
            }
            state.ctl.record(
                "faults",
                now_ms,
                json!({ "op": "chaos", "intensity": intensity, "domains": domains }),
            );
            json!({
                "ok": true,
                "intensity": intensity,
                "vfs_write_err_pct": state.vfs.chaos_write_err_pct,
                "net_drop_pct": state.net.drop_pct,
            })
        }

        "faults.clear" => {
            state.vfs.clear_faults();
            state.net.clear_faults();
            state.ctl.record("faults", now_ms, json!({ "op": "clear" }));
            json!({ "ok": true })
        }

        "trace.enable" => {
            if let Some(arr) = req.get("channels").and_then(Value::as_array) {
                for ch in arr.iter().filter_map(Value::as_str) {
                    state.ctl.trace_channels.insert(ch.to_owned());
                }
            } else {
                state.ctl.trace_channels.insert("*".to_owned());
            }
            json!({ "ok": true })
        }

        "trace.disable" => {
            state.ctl.trace_channels.clear();
            json!({ "ok": true })
        }

        "trace.read" => {
            let filter = req.get("channel").and_then(Value::as_str);
            let events: Vec<Value> = state
                .ctl
                .trace_events
                .iter()
                .filter(|e| {
                    filter.is_none_or(|ch| e.get("channel").and_then(Value::as_str) == Some(ch))
                })
                .cloned()
                .collect();
            json!({ "ok": true, "events": events })
        }

        "snapshot.save" => {
            let name = req.get("name").and_then(Value::as_str).unwrap_or("default").to_owned();
            if !state.ctl.snapshots.contains_key(&name)
                && state.ctl.snapshots.len() >= MAX_CTL_SNAPSHOTS
            {
                return json!({
                    "ok": false,
                    "error": format!("snapshot limit exceeded (max {MAX_CTL_SNAPSHOTS})"),
                });
            }
            let snap = HostSnapshot {
                vfs: state.vfs.clone(),
                virtual_ns: state.virtual_ns,
                wall_offset_ns: state.wall_offset_ns,
                warped_ns: state.warped_ns,
            };
            state.ctl.snapshots.insert(name.clone(), snap);
            state.ctl.record("snapshot", now_ms, json!({ "op": "save", "name": name }));
            json!({ "ok": true, "name": name })
        }

        "snapshot.restore" => {
            let name = req.get("name").and_then(Value::as_str).unwrap_or("default");
            if let Some(snap) = state.ctl.snapshots.get(name).cloned() {
                state.vfs = snap.vfs;
                state.virtual_ns = snap.virtual_ns;
                state.wall_offset_ns = snap.wall_offset_ns;
                state.warped_ns = snap.warped_ns;
                state.ctl.record(
                    "snapshot",
                    state.wall_now_ns() / 1_000_000,
                    json!({ "op": "restore", "name": name }),
                );
                json!({ "ok": true, "name": name })
            } else {
                json!({ "ok": false, "error": format!("unknown snapshot: {name}") })
            }
        }

        _ => json!({ "ok": false, "error": format!("unknown ctl op: {op}") }),
    }
}
