#!/usr/bin/env bash
# End-to-end test for `spock diff` git mode (no positional args).
#
# Creates a temporary git repository with two valid `.spock` specs (`alpha.spock`
# and `beta.spock`), edits only `alpha.spock` with a divergent behavioural change,
# runs `<bin> diff --json` (working tree) and `<bin> diff --base HEAD~1 --json`
# (committed), and asserts only `alpha.spock` (`model alpha`) is reported with
# verdict `differs` (exit code 1) and a trace witness.
#
# Usage:
#   scripts/diff-corpus/git_mode_test.sh [--binary <path-to-spock-or-stub>]

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
BIN="${SPOCK_BIN:-$SCRIPT_DIR/stub_diff.py}"

while [[ $# -gt 0 ]]; do
  case "$1" in
    --binary)
      BIN="$2"
      shift 2
      ;;
    -h|--help)
      echo "Usage: $0 [--binary <path-to-spock-or-stub>]"
      exit 0
      ;;
    *)
      BIN="$1"
      shift
      ;;
  esac
done

# Resolve binary to absolute path before changing into the temp git repo.
if [[ "$BIN" == */* ]]; then
  BIN="$(cd "$(dirname "$BIN")" && pwd)/$(basename "$BIN")"
else
  BIN="$(command -v "$BIN")"
fi

if [[ ! -x "$BIN" ]]; then
  echo "FAIL: binary is not executable: $BIN" >&2
  exit 1
fi

TMPDIR="$(mktemp -d -t spock-diff-git-mode.XXXXXX)"
trap 'rm -rf "$TMPDIR"' EXIT

cd "$TMPDIR"
git init -q
git config user.name "Spock Diff Test"
git config user.email "spock-diff-test@example.invalid"

cat > alpha.spock <<'EOF'
// 3-state cycle: 0 -> 1 -> 2 -> 0
struct State {
    count: 0..=3,
}

impl State {
    action init() -> State {
        State { count: 0 }
    }

    action step_0(self) -> State {
        require self.count == 0;
        State { count: 1 }
    }

    action step_1(self) -> State {
        require self.count == 1;
        State { count: 2 }
    }

    action reset(self) -> State {
        require self.count == 2;
        State { count: 0 }
    }

    action next(self) -> State {
        any {
            self.step_0(),
            self.step_1(),
            self.reset(),
        }
    }
}

model alpha {
    init = State::init;
    next = State::next;
}
EOF

cat > beta.spock <<'EOF'
// 2-state toggle: false <-> true (remains untouched)
struct State {
    flag: Bool,
}

impl State {
    action init() -> State {
        State { flag: false }
    }

    action next(self) -> State {
        State { flag: !self.flag }
    }
}

model beta {
    init = State::init;
    next = State::next;
}
EOF

git add alpha.spock beta.spock
git commit -q -m "initial specs"

# Edit ONLY alpha.spock with a divergent behavioural change (0 -> 1 -> 3 -> 0)
cat > alpha.spock <<'EOF'
// 3-state divergent cycle: 0 -> 1 -> 3 -> 0
struct State {
    count: 0..=3,
}

impl State {
    action init() -> State {
        State { count: 0 }
    }

    action step_0(self) -> State {
        require self.count == 0;
        State { count: 1 }
    }

    action step_1(self) -> State {
        require self.count == 1;
        State { count: 3 }
    }

    action reset(self) -> State {
        require self.count == 3;
        State { count: 0 }
    }

    action next(self) -> State {
        any {
            self.step_0(),
            self.step_1(),
            self.reset(),
        }
    }
}

model alpha {
    init = State::init;
    next = State::next;
}
EOF

assert_only_alpha_differs() {
  local label="$1"
  local rc="$2"
  local stdout_file="$3"

  python3 - "$label" "$rc" "$stdout_file" <<'PY'
import json
import sys

label, rc_s, path = sys.argv[1], sys.argv[2], sys.argv[3]
rc = int(rc_s)
raw = open(path, encoding="utf-8").read()
lines = [ln for ln in raw.splitlines() if ln.strip()]

errors = []
if rc != 1:
    errors.append(f"expected exit code 1 (differs), got {rc}")
if len(lines) != 1:
    errors.append(f"expected exactly 1 JSON line (only edited spec), got {len(lines)}: {lines!r}")
else:
    obj = json.loads(lines[0])
    b_path = str(obj.get("b", {}).get("path", ""))
    a_path = str(obj.get("a", {}).get("path", ""))
    model = obj.get("b", {}).get("model") or obj.get("a", {}).get("model")
    if "beta.spock" in b_path or "beta.spock" in a_path or model == "beta":
        errors.append(f"untouched beta.spock was reported: {obj!r}")
    if "alpha.spock" not in b_path:
        errors.append(f"expected b.path to mention alpha.spock, got {b_path!r}")
    if model != "alpha":
        errors.append(f"expected model `alpha`, got {model!r}")
    if obj.get("verdict") != "differs":
        errors.append(f"expected verdict `differs`, got {obj.get('verdict')!r}")
    w = obj.get("witness")
    if not isinstance(w, dict) or w.get("kind") != "trace" or not w.get("trace"):
        errors.append(f"expected non-empty trace witness, got {w!r}")

if errors:
    print(f"FAIL [{label}]:", file=sys.stderr)
    for e in errors:
        print(f"  - {e}", file=sys.stderr)
    print("stdout:", raw, file=sys.stderr)
    sys.exit(1)

print(f"PASS [{label}]: rc={rc}, 1 model reported (alpha.spock / alpha), verdict=differs, trace witness present")
PY
}

# 1) Working-tree edit (no positional args)
OUT1="$TMPDIR/out1.jsonl"
set +e
"$BIN" diff --json >"$OUT1"
RC1=$?
set -e
assert_only_alpha_differs "working-tree git mode" "$RC1" "$OUT1"

# 2) Committed edit with `--base HEAD~1`
git add alpha.spock
git commit -q -m "change alpha transition 2 -> 3"

OUT2="$TMPDIR/out2.jsonl"
set +e
"$BIN" diff --base HEAD~1 --json >"$OUT2"
RC2=$?
set -e
assert_only_alpha_differs "committed --base HEAD~1" "$RC2" "$OUT2"

# 3) Clean working tree vs HEAD -> 0 models, exit 0
OUT3="$TMPDIR/out3.jsonl"
set +e
"$BIN" diff --json >"$OUT3"
RC3=$?
set -e

if [[ "$RC3" -ne 0 ]]; then
  echo "FAIL [clean tree]: expected exit code 0, got $RC3" >&2
  exit 1
fi
if [[ -s "$OUT3" ]]; then
  echo "FAIL [clean tree]: expected empty stdout, got:" >&2
  cat "$OUT3" >&2
  exit 1
fi
echo "PASS [clean tree]: rc=0, 0 models reported"
echo "All git-mode checks passed against: $BIN"
