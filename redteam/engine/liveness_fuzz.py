#!/usr/bin/env python3
"""Liveness fuzzer (metamorphic): equivalent formulations of a temporal property must get the
same verdict from spock check. The same fairness F is given three ways:
  f<j>  `fairness = [F]`, property L;
  g<j>  property `F ==> L` (spock moves top-level fairness conjuncts of the negated property
        onto the SCC check, the same code as f<j>);
  h<j>  property `eventually(F) ==> L`, equivalent because fairness is prefix-independent,
        and not a top-level conjunct, so it stays in the tableau: an independent oracle.
--baseline BIN also runs every model with another spock (say the last release, or the
commit before a liveness change) and reports any verdict that differs.

usage: liveness_fuzz.py FROM TO [--spock BIN] [--baseline BIN] [--out DIR]"""
import random, sys, subprocess, json, os
import argparse, concurrent.futures as cf
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import add_common_args, isolate_cache, out_dir, raw_command

S = None
OUT = None


def setlit(xs):
    return "{" + ", ".join(str(x) for x in sorted(xs)) + "}" if xs else "(0..0)"


def gen(seed):
    r = random.Random(seed)
    n = r.randint(2, 6)
    k = r.randint(1, 3)
    actions = []
    src = [f"struct State {{ x: Int }}", "impl State {", "    action init() -> State { any x in " + setlit(r.sample(range(n), r.randint(1, 2))) + " { State { x } } }"]
    for i in range(k):
        en = r.sample(range(n), r.randint(1, n))
        # with an argument p in 0..2
        targ = {(x, p): r.randrange(n) for x in range(n) for p in range(2)}
        mp = "{" + ", ".join(f"({x}, {p}) -> {t}" for (x, p), t in targ.items()) + "}"
        src.append(f"    action a{i}(self, p: Int) -> State {{ require self.x in {setlit(en)}; Self {{ x: {mp}[(self.x, p)] }} }}")
        src.append(f"    action b{i}(self) -> State {{ any p in 0..2 {{ self.a{i}(p) }} }}")
    src.append("    action next(self) -> State { any { " + ", ".join(f"self.b{i}()" for i in range(k)) + " } }")
    A = r.sample(range(n), r.randint(0, n))
    B = r.sample(range(n), r.randint(0, n))
    src.append(f"    fn pa(self) -> Bool {{ self.x in {setlit(A)} }}")
    src.append(f"    fn pb(self) -> Bool {{ self.x in {setlit(B)} }}")
    fair = []
    for i in range(k):
        c = r.random()
        if c < 0.3:
            fair.append(f"weakly_fair(State::b{i})")
        elif c < 0.5:
            fair.append(f"strongly_fair(State::b{i})")
        elif c < 0.6:
            fair.append(f"all p in 0..2 {{ weakly_fair(fn(s: State) {{ s.a{i}(p) }}) }}")
        elif c < 0.7:
            fair.append(f"all p in 0..2 {{ strongly_fair(fn(s: State) {{ s.a{i}(p) }}) }}")
    if r.random() < 0.3:
        fair.append("weakly_fair(State::next)")
    kind = r.choice(["leads", "ev", "aev", "eva"])
    if kind == "leads":
        forms = ["leads_to(State::pa, State::pb)",
                 "always(State::pa ==> eventually(State::pb))",
                 "!eventually(State::pa && always(!State::pb))"]
    elif kind == "ev":
        forms = ["eventually(State::pb)", "!always(!State::pb)", "eventually(State::pb && State::pb)"]
    elif kind == "aev":
        forms = ["always(eventually(State::pb))", "!eventually(always(!State::pb))", "leads_to(fn(s: State) { true }, State::pb) && always(eventually(State::pb))"]
    else:
        forms = ["eventually(always(State::pb))", "!always(eventually(!State::pb))"]
    for j, f in enumerate(forms):
        src.append(f"    fn f{j}() -> Temporal {{ {f} }}")
        conj = " && ".join(f"({x})" for x in fair) if fair else "true"
        src.append(f"    fn g{j}() -> Temporal {{ ({conj}) ==> ({f}) }}" if fair else f"    fn g{j}() -> Temporal {{ {f} }}")
        if fair:
            src.append(f"    fn h{j}() -> Temporal {{ eventually({conj}) ==> ({f}) }}")
    src.append("}")
    fl = ", ".join(fair)
    models = []
    for j in range(len(forms)):
        src.append(f"model f{j} {{ init = State::init; next = State::next; deadlock = false; fairness = [{fl}]; properties = [State::f{j}]; }}")
        src.append(f"model g{j} {{ init = State::init; next = State::next; deadlock = false; properties = [State::g{j}]; }}")
        models += [f"f{j}", f"g{j}"]
        if fair:
            src.append(f"model h{j} {{ init = State::init; next = State::next; deadlock = false; properties = [State::h{j}]; }}")
            models.append(f"h{j}")
    return "\n".join(src) + "\n", models


def verdict(binary, path, m):
    try:
        p = subprocess.run(raw_command([binary, "check", path, "--model", m, "--no-cache", "--json", "--workers", "2"]), capture_output=True, text=True, timeout=20)
    except subprocess.TimeoutExpired:
        return "TIMEOUT"
    try:
        d = json.loads(p.stdout)
        v = d["outcome"]["kind"]
        if v == "error":
            v += ":" + d["outcome"].get("message", "")[:120]
        return v
    except Exception:
        return "CRASH " + p.stderr[:200]


def main(lo, hi, baseline):
    tally = {"seeds": 0, "timeouts": 0, "finds": 0}
    for seed in range(lo, hi):
        spec, models = gen(seed)
        path = f"{OUT}/l_{seed}.spock"
        open(path, "w").write(spec)
        res = {m: verdict(S, path, m) for m in models}
        vals = set(v for v in res.values() if v != "TIMEOUT")
        bad = len(vals) > 1 or any(v.startswith("CRASH") or v.startswith("error") for v in vals)
        if baseline:
            base = {m: verdict(baseline, path, m) for m in models}
            diff = {m: (res[m], base[m]) for m in models
                    if "TIMEOUT" not in (res[m], base[m]) and res[m] != base[m]}
            if diff:
                bad = True
                res = {"new": res, "baseline": base, "differ": diff}
        tally["seeds"] += 1
        tally["timeouts"] += sum(v == "TIMEOUT" for v in (res.get("new", res)).values())
        if bad:
            tally["finds"] += 1
            print(seed, json.dumps(res), flush=True)
        else:
            os.remove(path)
    print("tally", json.dumps(tally), flush=True)
    if tally["finds"] or tally["timeouts"]:
        sys.exit(1)


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("lo", type=int); ap.add_argument("hi", type=int)
    ap.add_argument("--baseline", help="another spock binary to compare every verdict with")
    add_common_args(ap, "liveness_fuzz")
    a = ap.parse_args()
    isolate_cache()
    S, OUT = a.spock, out_dir("liveness_fuzz", a.out)
    main(a.lo, a.hi, a.baseline)
