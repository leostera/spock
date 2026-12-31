//! Extension 2: Deterministic Fault-Injecting Virtual Network for `spock-dst-wasm`.
//!
//! Routes messages between virtual nodes inside the sandbox host with automatic seeded:
//!   - Network partitions (`net_partition(node, isolated)`)
//!   - Packet drops (`faults.drop` %)
//!   - Packet duplication (`faults.duplicate` %)
//!   - Out-of-order delivery (`faults.reorder` %)

use std::collections::{BTreeMap, BTreeSet};

use serde_json::Value;

pub const MAX_NET_PACKET_BYTES: usize = 1024 * 1024;
pub const MAX_NET_PACKETS_PER_NODE: usize = 4096;
pub const MAX_NET_TOTAL_BYTES: usize = 16 * 1024 * 1024;

#[derive(Debug, Clone)]
pub struct Packet {
    pub from: u32,
    pub payload: Vec<u8>,
    pub deliver_at_ns: u64,
}

#[derive(Debug, Clone, Default)]
pub struct VirtualNet {
    pub queues: BTreeMap<u32, Vec<Packet>>,
    pub queued_bytes: usize,
    pub partitioned: BTreeSet<u32>,
    /// Directed `(from, to)` links blocked by asymmetric partitions.
    pub blocked_links: BTreeSet<(u32, u32)>,
    pub drop_pct: u8,
    pub reorder_pct: u8,
    pub duplicate_pct: u8,
    pub sent_count: u64,
    pub dropped_count: u64,
    pub duplicated_count: u64,
    pub delivered_count: u64,
}

impl VirtualNet {
    pub fn from_faults(faults: &BTreeMap<String, Value>) -> Self {
        let pct =
            |k: &str| -> u8 { faults.get(k).and_then(Value::as_u64).unwrap_or(0).min(100) as u8 };
        Self {
            queues: BTreeMap::new(),
            queued_bytes: 0,
            partitioned: BTreeSet::new(),
            blocked_links: BTreeSet::new(),
            drop_pct: pct("drop"),
            reorder_pct: pct("reorder"),
            duplicate_pct: pct("duplicate"),
            sent_count: 0,
            dropped_count: 0,
            duplicated_count: 0,
            delivered_count: 0,
        }
    }

    pub fn set_partition(&mut self, node: u32, isolated: bool) {
        if isolated {
            self.partitioned.insert(node);
        } else {
            self.partitioned.remove(&node);
        }
    }

    pub fn set_link_blocked(&mut self, from: u32, to: u32, blocked: bool) {
        if blocked {
            self.blocked_links.insert((from, to));
        } else {
            self.blocked_links.remove(&(from, to));
        }
    }

    pub fn clear_faults(&mut self) {
        self.partitioned.clear();
        self.blocked_links.clear();
        self.drop_pct = 0;
        self.reorder_pct = 0;
        self.duplicate_pct = 0;
    }

    /// Enqueue a packet from `from` to `to`, injecting partition/drop/duplicate/reorder faults
    /// strictly from the host's deterministic PRNG.
    ///
    /// Returns `1` if enqueued (at least one copy), `0` if dropped by partition or `drop` fault.
    pub fn send(
        &mut self,
        from: u32,
        to: u32,
        payload: Vec<u8>,
        now_ns: u64,
        mut rng_u64: impl FnMut() -> u64,
    ) -> i32 {
        self.sent_count += 1;
        if self.partitioned.contains(&from)
            || self.partitioned.contains(&to)
            || self.blocked_links.contains(&(from, to))
        {
            self.dropped_count += 1;
            return 0;
        }
        if self.drop_pct > 0 && (rng_u64() % 100) < u64::from(self.drop_pct) {
            self.dropped_count += 1;
            return 0;
        }
        let payload_len = payload.len();
        let node_len = self.queues.get(&to).map_or(0, Vec::len);
        if payload_len > MAX_NET_PACKET_BYTES
            || node_len >= MAX_NET_PACKETS_PER_NODE
            || self.queued_bytes.saturating_add(payload_len) > MAX_NET_TOTAL_BYTES
        {
            self.dropped_count += 1;
            return 0;
        }

        let base_delay = if self.reorder_pct > 0 && (rng_u64() % 100) < u64::from(self.reorder_pct)
        {
            // Random virtual delay 1..=20ms to induce deterministic reordering!
            ((rng_u64() % 20) + 1) * 1_000_000
        } else {
            1_000_000 // 1ms baseline LAN latency
        };

        let want_dup = self.duplicate_pct > 0 && (rng_u64() % 100) < u64::from(self.duplicate_pct);
        let dup_delay = if want_dup { ((rng_u64() % 25) + 1) * 1_000_000 } else { 0 };

        let q = self.queues.entry(to).or_default();
        q.push(Packet {
            from,
            payload: payload.clone(),
            deliver_at_ns: now_ns.saturating_add(base_delay),
        });
        self.queued_bytes = self.queued_bytes.saturating_add(payload_len);

        if want_dup
            && q.len() < MAX_NET_PACKETS_PER_NODE
            && self.queued_bytes.saturating_add(payload_len) <= MAX_NET_TOTAL_BYTES
        {
            self.duplicated_count += 1;
            q.push(Packet { from, payload, deliver_at_ns: now_ns.saturating_add(dup_delay) });
            self.queued_bytes = self.queued_bytes.saturating_add(payload_len);
        }
        1
    }

    /// Receive the next packet for `node` (ordered by virtual `deliver_at_ns`, or seeded pick
    /// when `reorder_pct > 0` and multiple packets are queued).
    pub fn recv(&mut self, node: u32, mut rng_u64: impl FnMut() -> u64) -> Option<Packet> {
        let q = self.queues.get_mut(&node)?;
        if q.is_empty() {
            return None;
        }
        let pick = if self.reorder_pct > 0
            && q.len() > 1
            && (rng_u64() % 100) < u64::from(self.reorder_pct)
        {
            (rng_u64() as usize) % q.len()
        } else {
            // Earliest virtual delivery timestamp (stable tie-break by FIFO index).
            q.iter()
                .enumerate()
                .min_by_key(|(idx, p)| (p.deliver_at_ns, *idx))
                .map(|(idx, _)| idx)
                .unwrap_or(0)
        };
        let pkt = q.remove(pick);
        self.queued_bytes = self.queued_bytes.saturating_sub(pkt.payload.len());
        self.delivered_count += 1;
        Some(pkt)
    }

    pub fn pending(&self, node: u32) -> u32 {
        self.queues.get(&node).map(|q| q.len() as u32).unwrap_or(0)
    }
}
