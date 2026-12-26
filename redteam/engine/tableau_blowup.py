#!/usr/bin/env python3
"""Liveness scaling: a property `(wf(a0) && .. && wf(a{k-1})) ==> eventually(always(p))` for
k = 1..K, timed. The same fairness in `fairness = [..]` is checked for comparison. Pass 1
found k=6 taking 38 s and k=7 over 10 minutes inside the property, against 0.03 s as fairness.

usage: tableau_blowup.py [--max-k 7] [--limit 60] [--spock BIN] [--out DIR]"""
import argparse, json, os, sys, time
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
from common import add_common_args, isolate_cache, out_dir, run

def spec(k, inside):
    wf = " && ".join(f"weakly_fair(State::a{i})" for i in range(k))
    acts = "\n".join(f"    action a{i}(self) -> State {{ require self.x == {i % 3}; Self {{ x: ({i} + 1) % 3 }} }}" for i in range(k))
    goal = "eventually(always(fn(s: State) { s.x == 0 }))"
    prop = f"({wf}) ==> {goal}" if inside else goal
    fair = "" if inside else "fairness = [" + ", ".join(f"weakly_fair(State::a{i})" for i in range(k)) + "]; "
    return f"""struct State {{ x: Int }}
impl State {{
    action init() -> State {{ State {{ x: 0 }} }}
{acts}
    action next(self) -> State {{ any {{ {", ".join(f"self.a{i}()" for i in range(k))} }} }}
    fn p() -> Temporal {{ {prop} }}
}}
model m {{ init = State::init; next = State::next; deadlock = false; {fair}properties = [State::p]; }}
"""

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max-k", type=int, default=7)
    ap.add_argument("--limit", type=int, default=60, help="seconds per run")
    add_common_args(ap, "tableau_blowup")
    a = ap.parse_args()
    isolate_cache()
    out = out_dir("tableau_blowup", a.out)
    print("k  inside-property  as-fairness")
    for k in range(1, a.max_k + 1):
        row = []
        for inside in (True, False):
            path = f"{out}/wf{k}_{'prop' if inside else 'fair'}.spock"
            open(path, "w").write(spec(k, inside))
            t = time.time()
            code, stdout, stderr = run([a.spock, "check", path, "--no-cache", "--json"], a.limit)
            if code != "timeout":
                # Every size admits a fair run that eventually leaves zero.
                # A failed parse must not count as a fast counterexample.
                if code != 1 or json.loads(stdout).get("outcome", {}).get("kind") != "property":
                    sys.exit(f"{path}: expected a temporal violation, got {stdout} {stderr}")
            row.append("TIMEOUT" if code == "timeout" else f"{time.time() - t:.2f}s (exit {code})")
        print(f"{k}  {row[0]:>15}  {row[1]}", flush=True)
        if row[0] == "TIMEOUT":
            break

if __name__ == "__main__":
    main()
