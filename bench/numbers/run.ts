#!/usr/bin/env bun
/**
 * Head-to-head numerical benchmark suite (`bench/numbers/run.ts`):
 *
 * Track 1 — Explicit-state `Rational` BFS:
 *   Spock (`check`, 1w & multi-w) vs TLC (hand-encoded `[num, den]` + Euclidean GCD, 1w & multi-w)
 *   on identical state graphs, asserting exact distinct state-count parity.
 *
 * Track 2 — Unbounded inductive `Rational` (`LIRA`) proofs:
 *   Spock (`prove --solver z3`, `prove --solver cvc5`) vs Dafny (`real`) vs raw Z3 / cvc5 SMT-LIB2.
 *
 * Track 3 — IEEE-754 `f32` verification (safe & real bugs):
 *   Spock (`check`, `prove --solver z3`, `prove --solver cvc5`) vs CBMC (`float`).
 */

import { spawnSync } from "node:child_process";
import { existsSync, mkdtempSync, mkdirSync, rmSync, writeFileSync } from "node:fs";
import { cpus, tmpdir } from "node:os";
import { join, resolve } from "node:path";

const ROOT = resolve(import.meta.dir, "../..");
const SPOCK = process.env.SPOCK_BIN ?? join(ROOT, "target/release/spock");
const JAVA =
  process.env.JAVA_BIN ??
  (existsSync("/opt/homebrew/opt/openjdk/bin/java")
    ? "/opt/homebrew/opt/openjdk/bin/java"
    : "java");
const TLC_JAR =
  process.env.TLC_JAR ??
  join(process.env.HOME ?? "", ".cache/spock/tlc-deps/tools/tla2tools.jar");
const REPEATS = Number(process.env.REPEATS ?? "5");
const WORKERS = Math.min(cpus().length, 12);

interface RunResult {
  ms: number;
  stdout: string;
  stderr: string;
  status: number;
}

function runCmd(bin: string, args: string[], cwd: string): RunResult {
  const t0 = performance.now();
  const r = spawnSync(bin, args, {
    cwd,
    encoding: "utf8",
    maxBuffer: 32 * 1024 * 1024,
    timeout: 60_000,
  });
  const ms = performance.now() - t0;
  return {
    ms,
    stdout: r.stdout ?? "",
    stderr: r.stderr ?? "",
    status: r.status ?? -1,
  };
}

function median(xs: number[]): number {
  const s = [...xs].sort((a, b) => a - b);
  const mid = Math.floor(s.length / 2);
  return s.length % 2 === 1 ? s[mid]! : (s[mid - 1]! + s[mid]!) / 2;
}

function bench(
  label: string,
  bin: string,
  args: string[],
  cwd: string,
  verify: (r: RunResult) => string,
  repeats = REPEATS,
): { medianMs: number; minMs: number; info: string } {
  // Warmup
  const warm = runCmd(bin, args, cwd);
  const info = verify(warm);
  const times: number[] = [];
  for (let i = 0; i < repeats; i++) {
    const r = runCmd(bin, args, cwd);
    verify(r);
    times.push(r.ms);
  }
  return { medianMs: median(times), minMs: Math.min(...times), info };
}

function fmtMs(ms: number): string {
  return ms >= 1000 ? `${(ms / 1000).toFixed(2)} s` : `${ms.toFixed(1)} ms`;
}

function parseSpockDistinct(out: string): number {
  const m = out.match(/([\d,]+)\s+distinct states/);
  if (!m) throw new Error(`could not parse Spock distinct states from:\n${out}`);
  return Number(m[1]!.replaceAll(",", ""));
}

function parseTlcDistinct(out: string): number {
  const m = out.match(/([\d,]+)\s+distinct states found/);
  if (!m) throw new Error(`could not parse TLC distinct states from:\n${out}`);
  return Number(m[1]!.replaceAll(",", ""));
}

// ============================================================================
// TRACK 1: Explicit-State Rational BFS (Spock vs TLC hand-encoded rationals)
// ============================================================================

const TLA_RAT_MODULE = `
---- MODULE Rat ----
EXTENDS Integers

RECURSIVE Gcd(_, _)
Gcd(a, b) == IF b = 0 THEN a ELSE Gcd(b, a % b)

Abs(x) == IF x < 0 THEN -x ELSE x

Rat(n, d) ==
  IF n = 0 THEN <<0, 1>>
  ELSE LET sn == IF d < 0 THEN -n ELSE n
           sd == Abs(d)
           g == Gcd(Abs(sn), sd)
       IN <<sn \\div g, sd \\div g>>

RAdd(a, b) == Rat(a[1] * b[2] + b[1] * a[2], a[2] * b[2])
RSub(a, b) == Rat(a[1] * b[2] - b[1] * a[2], a[2] * b[2])
RMul(a, b) == Rat(a[1] * b[1], a[2] * b[2])
RLe(a, b)  == a[1] * b[2] <= b[1] * a[2]
RGe(a, b)  == a[1] * b[2] >= b[1] * a[2]
RGt(a, b)  == a[1] * b[2] >  b[1] * a[2]
RLt(a, b)  == a[1] * b[2] <  b[1] * a[2]
====
`;

const TRACK1_CASES = [
  {
    id: "token_bucket_bfs",
    name: "Dual Token Bucket (Rational 5/3 & 7/4)",
    spock: `
const CAP: Rational = Rational::from_int(10);
const REFILL_A: Rational = Rational::new(5, 3);
const REFILL_B: Rational = Rational::new(7, 4);
const COST_A: Rational = Rational::new(2, 3);
const COST_B: Rational = Rational::new(3, 4);

struct State { a: Rational, b: Rational, ticks: Int }

impl State {
    action init() -> State { State { a: 0.0, b: 0.0, ticks: 0 } }
    action next(self) -> State {
        any {
            {
                require self.ticks < 16;
                let na = self.a + REFILL_A;
                let nb = self.b + REFILL_B;
                State {
                    a: if na > CAP { CAP } else { na },
                    b: if nb > CAP { CAP } else { nb },
                    ticks: self.ticks + 1,
                }
            },
            {
                require self.a >= COST_A;
                State { ..self, a: self.a - COST_A }
            },
            {
                require self.b >= COST_B;
                State { ..self, b: self.b - COST_B }
            },
        }
    }
    fn ok(self) -> Bool {
        self.a >= 0.0 && self.a <= CAP && self.b >= 0.0 && self.b <= CAP
    }
}

model m { init = State::init; next = State::next; deadlock = false; invariants = [State::ok]; }
`,
    tlaName: "TokenBucket",
    tla: `
---- MODULE TokenBucket ----
EXTENDS Integers, Rat

CAP == Rat(10, 1)
REFILL_A == Rat(5, 3)
REFILL_B == Rat(7, 4)
COST_A == Rat(2, 3)
COST_B == Rat(3, 4)
ZERO == Rat(0, 1)

VARIABLES a, b, ticks

Init == a = ZERO /\\ b = ZERO /\\ ticks = 0

Tick ==
  /\\ ticks < 16
  /\\ LET na == RAdd(a, REFILL_A)
         nb == RAdd(b, REFILL_B)
     IN /\\ a' = IF RGt(na, CAP) THEN CAP ELSE na
        /\\ b' = IF RGt(nb, CAP) THEN CAP ELSE nb
        /\\ ticks' = ticks + 1

SpendA == /\\ RGe(a, COST_A) /\\ a' = RSub(a, COST_A) /\\ UNCHANGED <<b, ticks>>
SpendB == /\\ RGe(b, COST_B) /\\ b' = RSub(b, COST_B) /\\ UNCHANGED <<a, ticks>>

Next == Tick \\/ SpendA \\/ SpendB

Ok == RGe(a, ZERO) /\\ RLe(a, CAP) /\\ RGe(b, ZERO) /\\ RLe(b, CAP)
====
`,
    cfg: `INIT Init\nNEXT Next\nINVARIANT Ok\n`,
  },
  {
    id: "fee_split_bfs",
    name: "Fee-Split Ledger (Rational 3/1000)",
    spock: `
const RATE: Rational = Rational::new(3, 1000);

struct State { gross: Rational, fee: Rational, net: Rational, ops: Int }

impl State {
    action init() -> State { State { gross: 0.0, fee: 0.0, net: 0.0, ops: 0 } }
    action next(self) -> State {
        require self.ops < 18;
        any amt in {7, 13, 25, 41, 100} {
            let d = amt.to_rational();
            let f = d * RATE;
            let n = d - f;
            State {
                gross: self.gross + d,
                fee: self.fee + f,
                net: self.net + n,
                ops: self.ops + 1,
            }
        }
    }
    fn conserved(self) -> Bool {
        self.gross >= 0.0 && self.fee + self.net == self.gross
    }
}

model m { init = State::init; next = State::next; deadlock = false; invariants = [State::conserved]; }
`,
    tlaName: "FeeSplit",
    tla: `
---- MODULE FeeSplit ----
EXTENDS Integers, Rat

RATE == Rat(3, 1000)
ZERO == Rat(0, 1)

VARIABLES gross, fee, net, ops

Init == gross = ZERO /\\ fee = ZERO /\\ net = ZERO /\\ ops = 0

Next ==
  /\\ ops < 18
  /\\ \\E amt \\in {7, 13, 25, 41, 100} :
       LET d == Rat(amt, 1)
           f == RMul(d, RATE)
           n == RSub(d, f)
       IN /\\ gross' = RAdd(gross, d)
          /\\ fee' = RAdd(fee, f)
          /\\ net' = RAdd(net, n)
          /\\ ops' = ops + 1

Conserved == RGe(gross, ZERO) /\\ RAdd(fee, net) = gross
====
`,
    cfg: `INIT Init\nNEXT Next\nINVARIANT Conserved\n`,
  },
  {
    id: "quorum_bft_bfs",
    name: "BFT Quorum Intersection (N=8, > 2/3)",
    spock: `
type Node;

struct State { qa: Set<Node>, qb: Set<Node>, byz: Set<Node> }

impl State {
    action init() -> State {
        let all_nodes: Set<Node> = {n for n: Node};
        let n = all_nodes.len().to_rational();
        any byz in all_nodes.subsets() {
            require byz.len().to_rational() < Rational::new(1, 3) * n;
            State { qa: {}, qb: {}, byz: byz }
        }
    }
    action next(self) -> State {
        require self.qa.len() == 0;
        let all_nodes: Set<Node> = {n for n: Node};
        let n = all_nodes.len().to_rational();
        let thr = Rational::new(2, 3) * n;
        any qa in all_nodes.subsets() {
            require qa.len().to_rational() > thr;
            any qb in all_nodes.subsets() {
                require qb.len().to_rational() > thr;
                State { ..self, qa: qa, qb: qb }
            }
        }
    }
    fn ok(self) -> Bool {
        self.qa.len() == 0 || ((self.qa & self.qb) - self.byz).len() >= 1
    }
}

model m {
    type Node = {n1, n2, n3, n4, n5, n6, n7, n8};
    init = State::init;
    next = State::next;
    deadlock = false;
    invariants = [State::ok];
}
`,
    tlaName: "QuorumBft",
    tla: `
---- MODULE QuorumBft ----
EXTENDS Integers, FiniteSets, Rat

Nodes == {"n1", "n2", "n3", "n4", "n5", "n6", "n7", "n8"}
N == Rat(Cardinality(Nodes), 1)
OneThird == RMul(Rat(1, 3), N)
TwoThirds == RMul(Rat(2, 3), N)

VARIABLES qa, qb, byz

Init ==
  /\\ byz \\in SUBSET Nodes
  /\\ RLt(Rat(Cardinality(byz), 1), OneThird)
  /\\ qa = {}
  /\\ qb = {}

Next ==
  /\\ qa = {}
  /\\ qa' \\in SUBSET Nodes
  /\\ RGt(Rat(Cardinality(qa'), 1), TwoThirds)
  /\\ qb' \\in SUBSET Nodes
  /\\ RGt(Rat(Cardinality(qb'), 1), TwoThirds)
  /\\ UNCHANGED byz

Ok == qa = {} \\/ Cardinality((qa \\cap qb) \\ byz) >= 1
====
`,
    cfg: `INIT Init\nNEXT Next\nINVARIANT Ok\n`,
  },
];

// ============================================================================
// TRACK 2: Unbounded Inductive Rational Proofs (Spock prove vs Dafny vs Z3/cvc5)
// ============================================================================

const TRACK2_CASES = [
  {
    id: "fee_split_prove",
    name: "Fee-Split Conservation (3/1000, unbounded)",
    spock: `
const FEE_RATE: Rational = Rational::new(3, 1000);
struct State { gross: Rational, fee: Rational, net: Rational }
impl State {
    action init() -> State { State { gross: 0.0, fee: 0.0, net: 0.0 } }
    action next(self) -> State {
        any amt in 1..=100 {
            let d = amt.to_rational();
            let f = d * FEE_RATE;
            let n = d - f;
            State { gross: self.gross + d, fee: self.fee + f, net: self.net + n }
        }
    }
    fn conserved(self) -> Bool {
        self.gross >= 0.0 && self.fee >= 0.0 && self.net >= 0.0 && self.fee + self.net == self.gross
    }
}
model m { init = State::init; next = State::next; deadlock = false; inductive = [State::conserved]; }
`,
    dafny: `
datatype State = State(gross: real, fee: real, net: real)

predicate Init(s: State) {
  s.gross == 0.0 && s.fee == 0.0 && s.net == 0.0
}

predicate Next(s: State, s': State) {
  exists amt: int :: 1 <= amt && amt <= 100 &&
    var d := amt as real;
    var f := d * (3.0 / 1000.0);
    var n := d - f;
    s' == State(s.gross + d, s.fee + f, s.net + n)
}

predicate Conserved(s: State) {
  s.gross >= 0.0 && s.fee >= 0.0 && s.net >= 0.0 && s.fee + s.net == s.gross
}

lemma InitEstablishes(s: State)
  requires Init(s)
  ensures Conserved(s)
{}

lemma NextPreserves(s: State, s': State)
  requires Conserved(s) && Next(s, s')
  ensures Conserved(s')
{}
`,
    smt2: `
(set-logic AUFLIRA)
(declare-const gross Real) (declare-const fee Real) (declare-const net Real)
(declare-const gross2 Real) (declare-const fee2 Real) (declare-const net2 Real)
(declare-const amt Int)
(define-fun inv ((g Real) (f Real) (n Real)) Bool
  (and (>= g 0.0) (>= f 0.0) (>= n 0.0) (= (+ f n) g)))
(push)
(assert (and (= gross 0.0) (= fee 0.0) (= net 0.0) (not (inv gross fee net))))
(check-sat)
(pop)
(push)
(assert (inv gross fee net))
(assert (and (<= 1 amt) (<= amt 100)))
(assert (= gross2 (+ gross (to_real amt))))
(assert (= fee2 (+ fee (* (to_real amt) (/ 3.0 1000.0)))))
(assert (= net2 (+ net (- (to_real amt) (* (to_real amt) (/ 3.0 1000.0))))))
(assert (not (inv gross2 fee2 net2)))
(check-sat)
(pop)
`,
  },
  {
    id: "token_bucket_prove",
    name: "Token Bucket Capacity (5/3 refill, unbounded)",
    spock: `
const CAP: Rational = Rational::from_int(10);
const REFILL: Rational = Rational::new(5, 3);
const SMALL: Rational = Rational::new(2, 3);
const LARGE: Rational = Rational::new(7, 3);

struct State { tokens: Rational }
impl State {
    action init() -> State { State { tokens: 0.0 } }
    action next(self) -> State {
        any {
            {
                let nt = self.tokens + REFILL;
                State { tokens: if nt > CAP { CAP } else { nt } }
            },
            {
                require self.tokens >= SMALL;
                State { tokens: self.tokens - SMALL }
            },
            {
                require self.tokens >= LARGE;
                State { tokens: self.tokens - LARGE }
            },
        }
    }
    fn bounded(self) -> Bool { self.tokens >= 0.0 && self.tokens <= CAP }
}
model m { init = State::init; next = State::next; deadlock = false; inductive = [State::bounded]; }
`,
    dafny: `
datatype State = State(tokens: real)

const CAP: real := 10.0
const REFILL: real := 5.0 / 3.0
const SMALL: real := 2.0 / 3.0
const LARGE: real := 7.0 / 3.0

predicate Init(s: State) { s.tokens == 0.0 }

predicate Next(s: State, s': State) {
  (var nt := s.tokens + REFILL;
   s' == State(if nt > CAP then CAP else nt))
  || (s.tokens >= SMALL && s' == State(s.tokens - SMALL))
  || (s.tokens >= LARGE && s' == State(s.tokens - LARGE))
}

predicate Bounded(s: State) { 0.0 <= s.tokens && s.tokens <= CAP }

lemma InitEstablishes(s: State) requires Init(s) ensures Bounded(s) {}
lemma NextPreserves(s: State, s': State) requires Bounded(s) && Next(s, s') ensures Bounded(s') {}
`,
    smt2: `
(set-logic QF_LRA)
(declare-const t Real) (declare-const t2 Real)
(define-fun inv ((x Real)) Bool (and (<= 0.0 x) (<= x 10.0)))
(push)
(assert (and (= t 0.0) (not (inv t))))
(check-sat)
(pop)
(push)
(assert (inv t))
(assert (or
  (= t2 (ite (> (+ t (/ 5.0 3.0)) 10.0) 10.0 (+ t (/ 5.0 3.0))))
  (and (>= t (/ 2.0 3.0)) (= t2 (- t (/ 2.0 3.0))))
  (and (>= t (/ 7.0 3.0)) (= t2 (- t (/ 7.0 3.0))))))
(assert (not (inv t2)))
(check-sat)
(pop)
`,
  },
  {
    id: "revenue_split_prove",
    name: "3-Way Revenue Split (1/6 + 1/3 + 1/2 = 1)",
    spock: `
const S1: Rational = Rational::new(1, 6);
const S2: Rational = Rational::new(1, 3);
const S3: Rational = Rational::new(1, 2);

struct State { total: Rational, a: Rational, b: Rational, c: Rational }
impl State {
    action init() -> State { State { total: 0.0, a: 0.0, b: 0.0, c: 0.0 } }
    action next(self) -> State {
        any rev in 1..=50 {
            let r = rev.to_rational();
            State {
                total: self.total + r,
                a: self.a + r * S1,
                b: self.b + r * S2,
                c: self.c + r * S3,
            }
        }
    }
    fn balanced(self) -> Bool {
        self.a >= 0.0 && self.b >= 0.0 && self.c >= 0.0 && self.a + self.b + self.c == self.total
    }
}
model m { init = State::init; next = State::next; deadlock = false; inductive = [State::balanced]; }
`,
    dafny: `
datatype State = State(total: real, a: real, b: real, c: real)

predicate Init(s: State) { s.total == 0.0 && s.a == 0.0 && s.b == 0.0 && s.c == 0.0 }

predicate Next(s: State, s': State) {
  exists rev: int :: 1 <= rev && rev <= 50 &&
    var r := rev as real;
    s' == State(s.total + r, s.a + r * (1.0 / 6.0), s.b + r * (1.0 / 3.0), s.c + r * (1.0 / 2.0))
}

predicate Balanced(s: State) {
  s.a >= 0.0 && s.b >= 0.0 && s.c >= 0.0 && s.a + s.b + s.c == s.total
}

lemma InitEstablishes(s: State) requires Init(s) ensures Balanced(s) {}
lemma NextPreserves(s: State, s': State) requires Balanced(s) && Next(s, s') ensures Balanced(s') {}
`,
    smt2: `
(set-logic AUFLIRA)
(declare-const tot Real) (declare-const a Real) (declare-const b Real) (declare-const c Real)
(declare-const tot2 Real) (declare-const a2 Real) (declare-const b2 Real) (declare-const c2 Real)
(declare-const rev Int)
(define-fun inv ((t Real) (x Real) (y Real) (z Real)) Bool
  (and (>= x 0.0) (>= y 0.0) (>= z 0.0) (= (+ x y z) t)))
(push)
(assert (and (= tot 0.0) (= a 0.0) (= b 0.0) (= c 0.0) (not (inv tot a b c))))
(check-sat)
(pop)
(push)
(assert (inv tot a b c))
(assert (and (<= 1 rev) (<= rev 50)))
(assert (= tot2 (+ tot (to_real rev))))
(assert (= a2 (+ a (* (to_real rev) (/ 1.0 6.0)))))
(assert (= b2 (+ b (* (to_real rev) (/ 1.0 3.0)))))
(assert (= c2 (+ c (* (to_real rev) (/ 1.0 2.0)))))
(assert (not (inv tot2 a2 b2 c2)))
(check-sat)
(pop)
`,
  },
];

// ============================================================================
// TRACK 3: IEEE-754 f32 Verification (Spock check & prove vs CBMC)
// ============================================================================

const TRACK3_CASES = [
  {
    id: "fp_thermostat_safe",
    name: "Guarded f32 Thermostat (safe, 12 steps / inductive)",
    expectSafe: true,
    spock: `
struct State { temp: f32, ticks: Int }
impl State {
    action init() -> State { State { temp: 22.0f32, ticks: 0 } }
    action next(self) -> State {
        require self.ticks < 12;
        any {
            {
                require self.temp <= 25.5f32;
                State { temp: self.temp + 0.5f32, ticks: self.ticks + 1 }
            },
            {
                require self.temp >= 18.5f32;
                State { temp: self.temp - 0.5f32, ticks: self.ticks + 1 }
            },
        }
    }
    fn safe(self) -> Bool {
        !self.temp.is_nan() && self.temp >= 18.0f32 && self.temp <= 26.0f32
    }
}
model m { init = State::init; next = State::next; deadlock = false; inductive = [State::safe]; }
`,
    c: `
#include <assert.h>
#include <math.h>
extern int nondet_int(void);
int main(void) {
  float temp = 22.0f;
  for (int t = 0; t < 12; t++) {
    if (nondet_int()) {
      if (temp <= 25.5f) temp = temp + 0.5f;
    } else {
      if (temp >= 18.5f) temp = temp - 0.5f;
    }
    assert(!isnan(temp) && temp >= 18.0f && temp <= 26.0f);
  }
  return 0;
}
`,
  },
  {
    id: "fp_drift_bug",
    name: "IEEE f32 0.1×10 Drift (bug-finding)",
    expectSafe: false,
    spock: `
struct State { sum: f32, steps: Int }
impl State {
    action init() -> State { State { sum: 0.0f32, steps: 0 } }
    action next(self) -> State {
        require self.steps < 10;
        State { sum: self.sum + 0.1f32, steps: self.steps + 1 }
    }
    fn exact_one(self) -> Bool {
        self.steps != 10 || self.sum == 1.0f32
    }
}
model m { init = State::init; next = State::next; deadlock = false; invariants = [State::exact_one]; }
`,
    c: `
#include <assert.h>
int main(void) {
  float sum = 0.0f;
  for (int i = 0; i < 10; i++) {
    sum = sum + 0.1f;
  }
  assert(sum == 1.0f);
  return 0;
}
`,
  },
  {
    id: "fp_overflow_nan_bug",
    name: "IEEE f32 Overflow → NaN (bug-finding)",
    expectSafe: false,
    spock: `
struct State { x: f32, step: Int }
impl State {
    action init() -> State { State { x: 1.0e20f32, step: 0 } }
    action next(self) -> State {
        require self.step < 3;
        let next_x = if self.step < 2 { self.x * 1.0e20f32 } else { self.x - self.x };
        State { x: next_x, step: self.step + 1 }
    }
    fn finite(self) -> Bool { !self.x.is_nan() && !self.x.is_infinite() }
}
model m { init = State::init; next = State::next; deadlock = false; invariants = [State::finite]; }
`,
    c: `
#include <assert.h>
#include <math.h>
int main(void) {
  float x = 1.0e20f;
  for (int s = 0; s < 3; s++) {
    x = (s < 2) ? (x * 1.0e20f) : (x - x);
    assert(!isnan(x) && !isinf(x));
  }
  return 0;
}
`,
  },
];

// ============================================================================
// RUN ALL 3 TRACKS
// ============================================================================

const work = mkdtempSync(join(tmpdir(), "spock-numbers-bench-"));
const results: Record<string, unknown> = {
  repeats: REPEATS,
  workers: WORKERS,
  track1: [],
  track2: [],
  track3: [],
};

try {
  console.log(`\n=== Track 1: Explicit-State Rational BFS (Spock vs TLC hand-encoded GCD, repeats=${REPEATS}) ===`);
  console.log("| Model | Distinct States | Spock (1w) | Spock (" + WORKERS + "w) | TLC (1w) | TLC (" + WORKERS + "w) | Speedup (1w) |");
  console.log("| --- | ---: | ---: | ---: | ---: | ---: | ---: |");

  for (const c of TRACK1_CASES) {
    const dir = join(work, c.id);
    mkdirSync(dir);
    writeFileSync(join(dir, "model.spock"), c.spock);
    writeFileSync(join(dir, "Rat.tla"), TLA_RAT_MODULE);
    writeFileSync(join(dir, `${c.tlaName}.tla`), c.tla);
    writeFileSync(join(dir, `${c.tlaName}.cfg`), c.cfg);

    let spockStates = -1;
    let tlcStates = -1;

    const sp1 = bench(`${c.id}:spock-1w`, SPOCK, ["check", "--no-cache", "--workers", "1", "model.spock"], dir, (r) => {
      if (r.status !== 0) throw new Error(`Spock failed (${r.status}):\n${r.stdout}\n${r.stderr}`);
      spockStates = parseSpockDistinct(r.stdout);
      return `${spockStates}`;
    });
    const spW = bench(`${c.id}:spock-${WORKERS}w`, SPOCK, ["check", "--no-cache", "--workers", String(WORKERS), "model.spock"], dir, (r) => {
      if (r.status !== 0) throw new Error(`Spock ${WORKERS}w failed (${r.status}):\n${r.stdout}\n${r.stderr}`);
      const n = parseSpockDistinct(r.stdout);
      if (n !== spockStates) throw new Error(`state mismatch 1w=${spockStates} vs ${WORKERS}w=${n}`);
      return `${n}`;
    });
    const tlc1 = bench(
      `${c.id}:tlc-1w`,
      JAVA,
      ["-XX:+UseParallelGC", "-cp", TLC_JAR, "tlc2.TLC", "-deadlock", "-cleanup", "-workers", "1", "-config", `${c.tlaName}.cfg`, `${c.tlaName}.tla`],
      dir,
      (r) => {
        if (r.status !== 0) throw new Error(`TLC 1w failed (${r.status}):\n${r.stdout}\n${r.stderr}`);
        tlcStates = parseTlcDistinct(r.stdout);
        return `${tlcStates}`;
      },
      3,
    );
    const tlcW = bench(
      `${c.id}:tlc-${WORKERS}w`,
      JAVA,
      ["-XX:+UseParallelGC", "-cp", TLC_JAR, "tlc2.TLC", "-deadlock", "-cleanup", "-workers", String(WORKERS), "-config", `${c.tlaName}.cfg`, `${c.tlaName}.tla`],
      dir,
      (r) => {
        if (r.status !== 0) throw new Error(`TLC ${WORKERS}w failed (${r.status}):\n${r.stdout}\n${r.stderr}`);
        const n = parseTlcDistinct(r.stdout);
        if (n !== tlcStates) throw new Error(`TLC state mismatch 1w=${tlcStates} vs ${WORKERS}w=${n}`);
        return `${n}`;
      },
      3,
    );

    if (spockStates !== tlcStates) {
      throw new Error(`STATE MISMATCH on ${c.id}: Spock=${spockStates} vs TLC=${tlcStates}`);
    }
    const speedup = tlc1.medianMs / sp1.medianMs;
    console.log(
      `| ${c.name} | ${spockStates.toLocaleString()} | ${fmtMs(sp1.medianMs)} | ${fmtMs(spW.medianMs)} | ${fmtMs(tlc1.medianMs)} | ${fmtMs(tlcW.medianMs)} | **${speedup.toFixed(1)}×** |`,
    );
    (results.track1 as unknown[]).push({
      id: c.id,
      name: c.name,
      distinctStates: spockStates,
      spock1wMs: sp1.medianMs,
      spockMultiMs: spW.medianMs,
      tlc1wMs: tlc1.medianMs,
      tlcMultiMs: tlcW.medianMs,
      speedup1w: speedup,
    });
  }

  console.log(`\n=== Track 2: Unbounded Inductive Rational (LIRA) Proofs (Spock vs Dafny vs raw Z3/cvc5) ===`);
  console.log("| Model | Spock prove (Z3) | Spock prove (cvc5) | Dafny (`real`) | Raw Z3 | Raw cvc5 | Spock vs Dafny |");
  console.log("| --- | ---: | ---: | ---: | ---: | ---: | ---: |");

  for (const c of TRACK2_CASES) {
    const dir = join(work, c.id);
    mkdirSync(dir);
    writeFileSync(join(dir, "model.spock"), c.spock);
    writeFileSync(join(dir, "model.dfy"), c.dafny);
    writeFileSync(join(dir, "model.smt2"), c.smt2);

    const spZ3 = bench(`${c.id}:spock-z3`, SPOCK, ["prove", "--solver", "z3", "model.spock"], dir, (r) => {
      if (r.status !== 0 || !r.stdout.includes("proved")) throw new Error(`Spock Z3 failed:\n${r.stdout}\n${r.stderr}`);
      return "proved";
    });
    const spCvc5 = bench(`${c.id}:spock-cvc5`, SPOCK, ["prove", "--solver", "cvc5", "model.spock"], dir, (r) => {
      if (r.status !== 0 || !r.stdout.includes("proved")) throw new Error(`Spock cvc5 failed:\n${r.stdout}\n${r.stderr}`);
      return "proved";
    });
    const dfy = bench(`${c.id}:dafny`, "dafny", ["verify", "--allow-warnings", "model.dfy"], dir, (r) => {
      if (r.status !== 0 || !r.stdout.includes("0 errors")) throw new Error(`Dafny failed:\n${r.stdout}\n${r.stderr}`);
      return "verified";
    }, 3);
    const rawZ3 = bench(`${c.id}:raw-z3`, "z3", ["model.smt2"], dir, (r) => {
      const lines = r.stdout.trim().split(/\s+/);
      if (r.status !== 0 || lines.some((l) => l !== "unsat")) throw new Error(`raw Z3 failed:\n${r.stdout}\n${r.stderr}`);
      return "unsat";
    });
    const rawCvc5 = bench(`${c.id}:raw-cvc5`, "cvc5", ["--incremental", "model.smt2"], dir, (r) => {
      const lines = r.stdout.trim().split(/\s+/);
      if (r.status !== 0 || lines.some((l) => l !== "unsat")) throw new Error(`raw cvc5 failed:\n${r.stdout}\n${r.stderr}`);
      return "unsat";
    });

    const vsDafny = dfy.medianMs / spZ3.medianMs;
    console.log(
      `| ${c.name} | ${fmtMs(spZ3.medianMs)} | ${fmtMs(spCvc5.medianMs)} | ${fmtMs(dfy.medianMs)} | ${fmtMs(rawZ3.medianMs)} | ${fmtMs(rawCvc5.medianMs)} | **${vsDafny.toFixed(1)}×** |`,
    );
    (results.track2 as unknown[]).push({
      id: c.id,
      name: c.name,
      spockZ3Ms: spZ3.medianMs,
      spockCvc5Ms: spCvc5.medianMs,
      dafnyMs: dfy.medianMs,
      rawZ3Ms: rawZ3.medianMs,
      rawCvc5Ms: rawCvc5.medianMs,
      speedupVsDafny: vsDafny,
    });
  }

  console.log(`\n=== Track 3: IEEE-754 f32 Verification (Spock check & prove vs CBMC) ===`);
  console.log("| Model | Verdict | Spock `check` (1w) | Spock `prove` (Z3) | CBMC (`float`) | Spock check vs CBMC |");
  console.log("| --- | --- | ---: | ---: | ---: | ---: |");

  for (const c of TRACK3_CASES) {
    const dir = join(work, c.id);
    mkdirSync(dir);
    writeFileSync(join(dir, "model.spock"), c.spock);
    writeFileSync(join(dir, "model.c"), c.c);

    const spCheck = bench(`${c.id}:spock-check`, SPOCK, ["check", "--no-cache", "--workers", "1", "--ignore-expect", "model.spock"], dir, (r) => {
      if (c.expectSafe && r.status !== 0) throw new Error(`Spock check expected ok:\n${r.stdout}\n${r.stderr}`);
      if (!c.expectSafe && r.status !== 12) throw new Error(`Spock check expected violation (12), got ${r.status}:\n${r.stdout}\n${r.stderr}`);
      return c.expectSafe ? "safe" : "bug found";
    });
    const spProve = c.expectSafe
      ? bench(`${c.id}:spock-prove`, SPOCK, ["prove", "--solver", "z3", "model.spock"], dir, (r) => {
          if (r.status !== 0 || !r.stdout.includes("proved")) throw new Error(`Spock prove failed:\n${r.stdout}\n${r.stderr}`);
          return "proved";
        })
      : { medianMs: NaN, minMs: NaN, info: "n/a (BFS)" };

    const cbmc = bench(`${c.id}:cbmc`, "cbmc", ["model.c"], dir, (r) => {
      if (c.expectSafe && r.status !== 0) throw new Error(`CBMC expected safe:\n${r.stdout}\n${r.stderr}`);
      if (!c.expectSafe && r.status !== 10) throw new Error(`CBMC expected bug (10), got ${r.status}:\n${r.stdout}\n${r.stderr}`);
      return c.expectSafe ? "safe" : "bug found";
    }, 3);

    const ratio = cbmc.medianMs / spCheck.medianMs;
    console.log(
      `| ${c.name} | ${c.expectSafe ? "safe" : "bug found"} | ${fmtMs(spCheck.medianMs)} | ${Number.isNaN(spProve.medianMs) ? "—" : fmtMs(spProve.medianMs)} | ${fmtMs(cbmc.medianMs)} | **${ratio.toFixed(1)}×** |`,
    );
    (results.track3 as unknown[]).push({
      id: c.id,
      name: c.name,
      expectSafe: c.expectSafe,
      spockCheckMs: spCheck.medianMs,
      spockProveZ3Ms: Number.isNaN(spProve.medianMs) ? null : spProve.medianMs,
      cbmcMs: cbmc.medianMs,
      speedupCheckVsCbmc: ratio,
    });
  }

  const outPath = join(ROOT, "bench/results/numbers.json");
  writeFileSync(outPath, JSON.stringify(results, null, 2) + "\n");
  console.log(`\nSaved results to ${outPath}`);
} finally {
  rmSync(work, { recursive: true, force: true });
}
