from __future__ import annotations

import io
import json
import os
from dataclasses import dataclass
from typing import Any

import pytest

import spock_trace
from spock_trace import dst
from spock_trace.dst import (
    Barrier,
    BarrierDeadlockError,
    Ctl,
    CtlError,
    Emitter,
    Intensity,
    NetStats,
    Rng,
    SeedRun,
    Spy,
    VfsStats,
    VirtualTime,
    WarmLoop,
    env_faults,
    env_seed,
    env_steps,
)


class _FakeCtlServer:
    """In-memory mock of `/dev/spock_ctl` mirroring `crates/spock_dst_wasm/src/ctl.rs`."""

    def __init__(self) -> None:
        self.requests: list[dict[str, Any]] = []
        self._resp_buf = bytearray()
        self._power_losses = 0
        self._wall_ms = 1_735_689_601_000
        self._mono_ms = 1_000
        self._warped_ms = 0
        self._events: list[dict[str, Any]] = []
        self._snapshots: set[str] = set()

    def write(self, data: bytes | memoryview) -> int:
        raw = bytes(data)
        for line in raw.splitlines():
            if not line.strip():
                continue
            req = json.loads(line.decode("utf-8"))
            self.requests.append(req)
            resp = self._handle(req)
            self._resp_buf.extend((json.dumps(resp) + "\n").encode("utf-8"))
        return len(raw)

    def flush(self) -> None:
        pass

    def readline(self) -> bytes:
        nl = self._resp_buf.find(b"\n")
        if nl < 0:
            return b""
        out = bytes(self._resp_buf[: nl + 1])
        del self._resp_buf[: nl + 1]
        return out

    def _handle(self, req: dict[str, Any]) -> dict[str, Any]:
        op = req.get("op")
        if op == "ping":
            return {"ok": True, "host": "spock-dst-wasm", "version": "0.17.0"}
        if op == "vfs.power_loss":
            self._power_losses += 1
            return {"ok": True, "power_losses": self._power_losses}
        if op in ("vfs.inject_write_err", "vfs.inject_torn_write", "vfs.set_max_bytes"):
            return {"ok": True}
        if op == "vfs.corrupt_file":
            return {"ok": True, "changed": req.get("path") == "/tmp/wal.log"}
        if op == "vfs.stats":
            return {
                "ok": True,
                "writes": 12,
                "reads": 30,
                "syncs": 4,
                "ioerrs": 1,
                "enospc": 2,
                "torn_writes": 1,
                "power_losses": self._power_losses,
                "corrupts": 1,
                "total_bytes": 4096,
                "dirty_files": 1,
            }
        if op == "time.now":
            return {
                "ok": True,
                "wall_ns": self._wall_ms * 1_000_000,
                "wall_ms": self._wall_ms,
                "mono_ns": self._mono_ms * 1_000_000,
                "mono_ms": self._mono_ms,
                "warped_ms": self._warped_ms,
            }
        if op == "time.advance_ms":
            ms = int(req["ms"])
            self._wall_ms += ms
            self._mono_ms += ms
            self._warped_ms += ms
            return {"ok": True, "wall_ms": self._wall_ms, "mono_ms": self._mono_ms}
        if op == "time.jump_wall_ms":
            self._wall_ms += int(req["delta_ms"])
            return {"ok": True, "wall_ms": self._wall_ms, "mono_ms": self._mono_ms}
        if op in ("net.partition", "net.heal", "net.set_faults", "faults.clear"):
            return {"ok": True}
        if op == "net.stats":
            return {"ok": True, "sent": 10, "dropped": 2, "duplicated": 1, "delivered": 8}
        if op == "faults.chaos":
            return {
                "ok": True,
                "intensity": req.get("intensity", "medium"),
                "vfs_write_err_pct": 12,
                "net_drop_pct": 12,
            }
        if op == "trace.enable":
            self._events.append({"channel": "vfs", "at_ms": self._wall_ms, "event": {"op": "w"}})
            self._events.append({"channel": "clock", "at_ms": self._wall_ms, "event": {"op": "t"}})
            return {"ok": True}
        if op == "trace.disable":
            return {"ok": True}
        if op == "trace.read":
            ch = req.get("channel")
            evs = [e for e in self._events if ch is None or e["channel"] == ch]
            return {"ok": True, "events": evs}
        if op == "snapshot.save":
            self._snapshots.add(req["name"])
            return {"ok": True, "name": req["name"]}
        if op == "snapshot.restore":
            if req["name"] not in self._snapshots:
                return {"ok": False, "error": f"unknown snapshot: {req['name']}"}
            return {"ok": True, "name": req["name"]}
        return {"ok": False, "error": f"unknown op: {op}"}


def test_env_helpers(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.delenv("SPOCK_SEED", raising=False)
    monkeypatch.delenv("SPOCK_STEPS", raising=False)
    monkeypatch.delenv("SPOCK_FAULTS", raising=False)
    assert env_seed(7) == 7
    assert env_steps(42) == 42
    assert env_faults() == {}

    monkeypatch.setenv("SPOCK_SEED", " 12345 ")
    monkeypatch.setenv("SPOCK_STEPS", "99")
    monkeypatch.setenv("SPOCK_FAULTS", '{"drop": 20, "crash": 15}')
    assert env_seed() == 12345
    assert env_steps() == 99
    assert env_faults() == {"drop": 20, "crash": 15}

    monkeypatch.setenv("SPOCK_SEED", "not-an-int")
    monkeypatch.setenv("SPOCK_FAULTS", "[1, 2, 3]")
    assert env_seed(5) == 5
    assert env_faults() == {}


def test_ctl_all_operations_and_context_manager() -> None:
    server = _FakeCtlServer()
    with Ctl.from_streams(server, server) as ctl:  # type: ignore[arg-type]
        assert ctl.ping()["host"] == "spock-dst-wasm"
        assert ctl.vfs_power_loss() == 1
        ctl.vfs_inject_write_err(3)
        ctl.vfs_inject_torn_write(16)
        ctl.vfs_set_max_bytes(8192)
        ctl.vfs_set_max_bytes(None)
        assert ctl.vfs_corrupt_file("/tmp/wal.log", 4, 0x55) is True
        assert ctl.vfs_corrupt_file("/tmp/other.log", 0) is False

        stats = ctl.vfs_stats()
        assert isinstance(stats, VfsStats)
        assert stats.power_losses == 1
        assert stats.writes == 12
        assert stats.total_bytes == 4096

        t0 = ctl.time_now()
        assert isinstance(t0, VirtualTime)
        assert t0.mono_ms == 1_000
        assert ctl.time_advance_ms(5_000) == t0.wall_ms + 5_000
        assert ctl.time_jump_wall_ms(-2_000) == t0.wall_ms + 3_000

        ctl.net_partition(1, isolated=True)
        ctl.net_partition(src=1, dst=2, blocked=True, asymmetric=True)
        ctl.net_partition_node(2, isolated=False)
        ctl.net_partition_link(2, 3, blocked=True)
        ctl.net_set_faults(drop_pct=15, reorder_pct=20, duplicate_pct=5)
        ctl.net_heal()
        nstats = ctl.net_stats()
        assert isinstance(nstats, NetStats)
        assert nstats.delivered == 8

        chaos = ctl.faults_chaos(Intensity.HIGH, ("vfs",))
        assert chaos["intensity"] == "high"
        ctl.faults_clear()

        ctl.trace_enable(["vfs", "clock"])
        assert len(ctl.trace_read()) == 2
        assert len(ctl.trace_read("vfs")) == 1
        ctl.trace_disable()

        ctl.snapshot_save("cp1")
        ctl.snapshot_restore("cp1")
        with pytest.raises(CtlError, match="unknown snapshot"):
            ctl.snapshot_restore("missing")

        with pytest.raises(ValueError, match="net_partition"):
            ctl.net_partition()

    # Closed after exiting `with`
    with pytest.raises(CtlError, match="closed"):
        ctl.ping()

    ops = [r["op"] for r in server.requests]
    assert "vfs.power_loss" in ops
    assert "vfs.corrupt_file" in ops
    assert "time.jump_wall_ms" in ops
    assert "snapshot.save" in ops
    assert "snapshot.restore" in ops
    # Verify link partition payload uses wire keys `from` and `to`
    link_req = next(r for r in server.requests if r["op"] == "net.partition" and "from" in r)
    assert link_req == {
        "op": "net.partition",
        "from": 1,
        "to": 2,
        "blocked": True,
        "asymmetric": True,
    }


def test_ctl_try_connect_missing_and_eof() -> None:
    assert Ctl.try_connect("/nonexistent/path/spock_ctl") is None
    empty = io.BytesIO(b"")
    sink = io.BytesIO()
    ctl = Ctl.from_streams(sink, empty)
    with pytest.raises(CtlError, match="closed unexpectedly"):
        ctl.ping()


def test_warm_loop_multi_seed_protocol(monkeypatch: pytest.MonkeyPatch) -> None:
    reader = io.BytesIO(
        b'{"seed":10,"steps":20,"faults":{"crash":15}}\n'
        b'{"seed":11,"steps":25,"faults":{"drop":30}}\n'
    )
    writer = io.BytesIO()
    seen: list[SeedRun] = []

    loop = WarmLoop.from_streams(reader, writer, update_env=True)
    for seed, steps, faults in loop:
        seen.append(SeedRun(seed, steps, faults))
        assert os.environ["SPOCK_SEED"] == str(seed)
        assert os.environ["SPOCK_STEPS"] == str(steps)
        assert json.loads(os.environ["SPOCK_FAULTS"]) == faults

    assert loop.is_warm is True
    assert loop.seeds_completed == 2
    assert seen == [
        SeedRun(10, 20, {"crash": 15}),
        SeedRun(11, 25, {"drop": 30}),
    ]
    done_lines = writer.getvalue().decode("utf-8").splitlines()
    assert done_lines == ['{"done":true}', '{"done":true}']


def test_warm_loop_exception_does_not_ack_done() -> None:
    reader = io.BytesIO(b'{"seed":1,"steps":5,"faults":{}}\n{"seed":2,"steps":5,"faults":{}}\n')
    writer = io.BytesIO()
    loop = WarmLoop.from_streams(reader, writer)

    with pytest.raises(RuntimeError, match="boom"):
        for seed, _steps, _faults in loop:
            if seed == 2:
                raise RuntimeError("boom")

    # Seed 1 acknowledged, seed 2 did NOT acknowledge done
    assert writer.getvalue().decode("utf-8").splitlines() == ['{"done":true}']


def test_warm_loop_cold_and_missing_fallback(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setenv("SPOCK_SEED", "77")
    monkeypatch.setenv("SPOCK_STEPS", "33")
    monkeypatch.setenv("SPOCK_FAULTS", '{"enospc": 10}')

    # Missing device path falls back to env
    runs = list(WarmLoop(path="/nonexistent/spock_seed"))
    assert runs == [SeedRun(77, 33, {"enospc": 10})]

    # Empty stream (cold WASI) falls back when fallback_to_env=True
    runs2 = list(WarmLoop.from_streams(io.BytesIO(b""), io.BytesIO(), fallback_to_env=True))
    assert runs2 == [SeedRun(77, 33, {"enospc": 10})]

    # Strict warm-only mode yields nothing on empty stream
    runs3 = list(WarmLoop.from_streams(io.BytesIO(b""), io.BytesIO(), fallback_to_env=False))
    assert runs3 == []


def test_rng_splitmix64_determinism_and_rust_parity(monkeypatch: pytest.MonkeyPatch) -> None:
    # Exact SplitMix64 outputs matching crates/spock_trace/src/dst.rs (state = seed ^ 0x9e3779b97f4a7c15)
    r0 = Rng(0)
    # First step for seed=0: state = (0 ^ gamma) + gamma = 2*gamma
    first = r0.next_u64()
    assert first == Rng.from_seed(0).next_u64()
    assert 0 <= first < (1 << 64)
    # Verify exact known SplitMix64 value for state = (0 ^ gamma) + gamma
    # z = 0x3c6ef372fe94f82a
    z = (2 * 0x9E3779B97F4A7C15) & 0xFFFFFFFFFFFFFFFF
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & 0xFFFFFFFFFFFFFFFF
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & 0xFFFFFFFFFFFFFFFF
    expected = (z ^ (z >> 31)) & 0xFFFFFFFFFFFFFFFF
    assert first == expected

    # Determinism across methods
    a = Rng(42)
    b = Rng(42)
    assert [a.next_u32() for _ in range(10)] == [b.next_u32() for _ in range(10)]
    assert [a.randint(1, 100) for _ in range(10)] == [b.randint(1, 100) for _ in range(10)]
    assert [a.chance_pct(35) for _ in range(20)] == [b.chance_pct(35) for _ in range(20)]
    assert a.bytes(19) == b.bytes(19)

    items_a = list(range(12))
    items_b = list(range(12))
    a.shuffle(items_a)
    b.shuffle(items_b)
    assert items_a == items_b
    assert items_a != list(range(12))

    # Env seeding & urandom fallback
    monkeypatch.setenv("SPOCK_SEED", "999")
    assert Rng().seed == 999
    assert Rng.from_env().next_u64() == Rng(999).next_u64()

    monkeypatch.delenv("SPOCK_SEED", raising=False)
    r_rand = Rng()
    assert 0 <= r_rand.seed < (1 << 64)

    # Edge cases
    assert a.below(0) == 0
    assert a.bytes(0) == b""
    assert 0.0 <= a.next_float() < 1.0
    assert a.choice(["x", "y", "z"]) in ("x", "y", "z")
    with pytest.raises(IndexError):
        a.choice([])
    with pytest.raises(ValueError):
        a.randint(5, 2)


def test_emitter_buffering_and_jsonl_encoding() -> None:
    @dataclass
    class S:
        count: int

    buf = io.StringIO()
    with Emitter(buf, flush_every=3) as out:
        out.init(S(0))
        out.step("S::inc", [1], S(1))
        # Buffered until 3rd line
        assert buf.getvalue() == ""
        out.step0("S::reset", {"count": 0})
        # Auto-flushed at 3 lines
        assert len(buf.getvalue().splitlines()) == 3
        out.observe({"count": 0})
        assert len(buf.getvalue().splitlines()) == 3

    # Flushed on context exit
    lines = [json.loads(line) for line in buf.getvalue().splitlines()]
    assert lines == [
        {"state": {"count": 0}},
        {"action": "S::inc", "args": [1], "state": {"count": 1}},
        {"action": "S::reset", "args": [], "state": {"count": 0}},
        {"state": {"count": 0}},
    ]


def test_spy_monkeypatch_instance_class_and_standalone() -> None:
    class Store:
        def __init__(self, base: int) -> None:
            self.base = base

        def add(self, x: int) -> int:
            return self.base + x

        @classmethod
        def tag(cls, name: str) -> str:
            return f"{cls.__name__}:{name}"

        @staticmethod
        def double(x: int) -> int:
            return x * 2

    store = Store(10)

    # Instance method: sequence + fallback + clean restoration (not in __dict__)
    assert "add" not in store.__dict__
    with Spy(store, "add") as spy:
        spy.sequence(
            Spy.CallThrough,
            Spy.Return(999),
            Spy.Raise(OSError("disk hiccup")),
            Spy.Call(lambda x: x * 100),
        )
        assert store.add(5) == 15
        assert store.add(5) == 999
        with pytest.raises(OSError, match="disk hiccup"):
            store.add(5)
        assert store.add(3) == 300
        # Exhausted sequence falls back to CallThrough
        assert store.add(2) == 12

    assert "add" not in store.__dict__
    assert store.add(4) == 14
    assert spy.call_count == 5
    assert spy.calls[0].result == 15
    assert spy.calls[1].result == 999
    assert isinstance(spy.calls[2].error, OSError)
    assert spy.calls[3].result == 300
    assert spy.calls[4].result == 12

    # Sticky return_value / raise_error / call_through
    with Spy(store, "add").return_value(0) as spy2:
        assert store.add(1) == 0
        assert store.add(2) == 0
        spy2.raise_error(ValueError)
        with pytest.raises(ValueError):
            store.add(3)
        spy2.call_through()
        assert store.add(7) == 17

    # Classmethod & staticmethod patching and restoration
    with Spy(Store, "tag") as cm_spy, Spy(Store, "double") as sm_spy:
        assert Store.tag("a") == "Store:a"
        cm_spy.return_value("override")
        assert Store.tag("b") == "override"
        sm_spy.return_value(42)
        assert Store.double(3) == 42
    assert Store.tag("c") == "Store:c"
    assert Store.double(3) == 6

    # Standalone callable spy
    fn_spy = Spy(lambda a, b=1: a + b)
    assert fn_spy(3, b=4) == 7
    fn_spy.return_value(10)
    assert fn_spy(3, b=4) == 10
    assert len(fn_spy.calls) == 2

    # Restores even if exception escapes `with`
    with pytest.raises(RuntimeError, match="inner"):
        with Spy(store, "add").return_value(-1):
            assert store.add(1) == -1
            raise RuntimeError("inner")
    assert store.add(1) == 11


def test_barrier_generators_and_coroutines_deterministic() -> None:
    def run_race(seed: int) -> tuple[int, list[str]]:
        shared = {"balance": 10}
        order: list[str] = []
        rng = Rng(seed)
        barrier = Barrier(parties=2, rng=rng)

        def worker(name: str):
            seen = shared["balance"]
            order.append(f"{name}:read")
            gen = yield barrier.arrive(f"{name}:before_write")
            assert gen == 1
            shared["balance"] = seen + 5
            order.append(f"{name}:write")
            gen2 = yield barrier.arrive(f"{name}:done")
            assert gen2 == 2
            return shared["balance"]

        res = barrier.run({"a": worker("a"), "b": worker("b")})
        assert barrier.generation == 2
        assert len(barrier.history) == 4
        assert set(res.keys()) == {"a", "b"}
        return shared["balance"], order

    # Same seed -> identical interleaving every time
    bal1, ord1 = run_race(42)
    bal2, ord2 = run_race(42)
    assert bal1 == bal2 == 15  # Check-then-act lost update deterministically exposed!
    assert ord1 == ord2

    # Across seeds, both wakeup orders appear
    first_writers = {run_race(s)[1][2] for s in range(30)}
    assert first_writers == {"a:write", "b:write"}

    # Async coroutines work identically with `await barrier.arrive()` (no event loop!)
    async def coro_worker(idx: int, barrier: Barrier, log: list[int]) -> int:
        log.append(idx)
        gen = await barrier.arrive(f"c{idx}")
        return idx * 10 + gen

    b_async = Barrier(parties=3, rng=Rng(7))
    log: list[int] = []
    out = b_async.run([coro_worker(i, b_async, log) for i in range(3)])
    assert out == [1, 11, 21]
    assert sorted(log) == [0, 1, 2]


def test_barrier_deadlock_detection() -> None:
    barrier = Barrier(parties=2, rng=Rng(1))

    def waits():
        yield barrier.arrive("stuck")
        return "never"

    def exits_early():
        yield
        return "bye"

    with pytest.raises(BarrierDeadlockError, match="deadlocked"):
        barrier.run([waits(), exits_early()])
    assert barrier.waiting == 0


def test_top_level_dst_module_export() -> None:
    assert spock_trace.dst is dst
    assert "dst" in spock_trace.__all__
