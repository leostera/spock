import type { ReleasePost } from '../types.ts';

export const V0_20: ReleasePost = {
  slug: 'v0.20',
  version: '0.20.0',
  tag: 'v0.20.0',
  prevTag: 'v0.19.0',
  date: '2026-12-23',
  dateLabel: 'Dec. 23, 2026',
  title: 'What if both sides break their promises?',
  summary:
    'Catch the moment your client and server both break their promises — and check that your implementation follows its design.',
  ogImage: 'https://spocklang.dev/og/v0.20.png',
  intro: [
    'A client promises to send valid requests, as long as the server replies correctly. The server promises to reply correctly, as long as the client sends valid requests. That sounds reasonable — until both break their promises at once, and each gets to blame the other.',
    'Spock 0.20.0 helps you check these relationships directly. You can catch contracts that fail together, check that a detailed implementation follows a simpler design, and keep the extra variables needed for that proof out of your implementation’s state. Let’s start with the smallest example of the blame game.',
    'Already on 0.19.0? Run `spock upgrade`. For a fresh install:',
  ],
  installCmd: 'curl -fsSL https://spocklang.dev/install.sh | sh',
  sections: [
    {
      id: 'guarantees',
      heading: 'Catch the moment both sides break their promises',
      blocks: [
        {
          kind: 'p',
          text: 'Give the client (our environment) and the server (our system) a green light each. Green means it is keeping its promise. Both start green; a bug turns both red in the same step. Is “if the client behaves, the server behaves” enough to catch it?',
        },
        {
          kind: 'p',
          text: 'Not with ordinary implication (`==>`). Once the client’s promise is false, the implication no longer asks anything of the server. **`guarantees(environment, system)`** closes that escape hatch: the server must keep its promise through the step on which the client first breaks its own.',
        },
        {
          kind: 'code',
          lang: 'spock',
          caption: 'Save as promises.spock: both lights can turn red together',
          code: `struct State { env_ok: Bool, sys_ok: Bool }

impl State {
    action init() -> State { State { env_ok: true, sys_ok: true } }
    action next(self) -> State {
        any { self, State { env_ok: false, sys_ok: false } }
    }
}

fn environment() -> Temporal { always(fn(s: State) { s.env_ok }) }
fn system() -> Temporal { always(fn(s: State) { s.sys_ok }) }

fn ordinary_promise() -> Temporal { environment() ==> system() }
fn stronger_promise() -> Temporal { guarantees(environment(), system()) }

model implication {
    init = State::init;
    next = State::next;
    properties = [ordinary_promise];
}

model contract {
    ..implication;
    properties = [stronger_promise];
}`,
        },
        {
          kind: 'code',
          lang: 'terminal',
          caption: 'Check the same behavior with each kind of promise',
          code: `$ spock check promises.spock --model implication
$ spock check promises.spock --model contract`,
        },
        {
          kind: 'p',
          text: 'The first check passes. The second finds the transition from `(true, true)` to `(false, false)` and reports a counterexample. If the client failed first and the server failed on a later step, this safety contract would allow it. The important difference is who broke the promise first.',
        },
        {
          kind: 'p',
          text: 'This is the Abadi–Lamport “while-plus” operator (`-+->` in TLA+). It lets you reason about components that depend on each other without letting simultaneous failures excuse one another. It is a **safety** contract: it catches a bad prefix of a run, but does not by itself promise that a reply eventually arrives. Keep progress requirements such as `eventually(...)` alongside it.',
        },
      ],
    },
    {
      id: 'exists-var-hiding',
      heading: 'Keep proof-only details out of your state',
      blocks: [
        {
          kind: 'p',
          text: 'Now suppose your design chooses an answer up front, but your implementation chooses it later. They can produce exactly the same answers, yet matching their states is awkward: before the implementation decides, which answer should you map it to?',
        },
        {
          kind: 'p',
          text: 'A **prophecy variable** supplies the missing piece. It is a proof-only guess about a future choice, not a prediction your program has to make. Spock checks that every visible behavior has a consistent guess. Here is a small design that chooses an answer at initialization:',
        },
        {
          kind: 'code',
          lang: 'spock',
          caption: 'Start choice.spock with the design: pick now, reveal later',
          code: `type Val;

struct AbsState { out: Option<Val>, prophecy: Val }
impl AbsState {
    action init() -> AbsState {
        any v: Val { AbsState { out: None, prophecy: v } }
    }
    action next(self) -> AbsState {
        AbsState { ..self, out: Some(self.prophecy) }
    }
}
spec early_choice {
    init = AbsState::init;
    next = AbsState::next;
}`,
        },
        {
          kind: 'p',
          text: 'The implementation below stores only the answer. Its mapping to the design takes an extra `guess`, and **`hiding`** asks Spock to find that guess without adding it to `State`:',
        },
        {
          kind: 'code',
          lang: 'spock',
          caption: 'Append the implementation and its refinement check to choice.spock',
          code: `struct State { out: Option<Val> }
impl State {
    action init() -> State { State { out: None } }
    action next(self) -> State {
        if self.out == None {
            any v: Val { State { out: Some(v) } }
        } else { self }
    }
    fn as_abs(self, guess: Val) -> AbsState {
        AbsState { out: self.out, prophecy: guess }
    }
}

model refinement {
    type Val = {red, blue};
    init = State::init;
    next = State::next;
    refines = [early_choice via State::as_abs hiding guess: Val];
}`,
        },
        {
          kind: 'code',
          lang: 'terminal',
          code: `$ spock check choice.spock --model refinement`,
        },
        {
          kind: 'p',
          text: 'This check passes. A run that reveals `red` can be matched with the design’s initial choice of `red`; a run that reveals `blue` can be matched with `blue`. The guess must stay consistent with the design for the whole run — it cannot change its mind to cover up a later mismatch.',
        },
        {
          kind: 'p',
          text: 'Underneath `hiding` is **`exists_var`**: “there is some evolution of this hidden variable that makes the property hold.” You can also write it directly. Append this property and model to the same file:',
        },
        {
          kind: 'code',
          lang: 'spock',
          caption: 'Express the same consistent-guess idea as a temporal property',
          code: `fn consistent_guess() -> Temporal {
    exists_var guess: Val {
        always(fn(s: State, next: State) {
            after(guess) == guess
                && (next.out == None || next.out == Some(guess))
        })
    }
}

model hidden_guess {
    ..refinement;
    properties = [consistent_guess];
}`,
        },
        {
          kind: 'p',
          text: '`guess` is its current value; **`after(guess)`** is its value after a step. Requiring them to be equal keeps this guess fixed. Run `spock check choice.spock --model hidden_guess` to check it. The same machinery can track history or allow hidden steps while the visible state stays unchanged — often called **stuttering**. Explicit checking also supports liveness inside `exists_var`, including refinements whose abstract design has `weakly_fair` or `strongly_fair` progress assumptions.',
        },
      ],
    },
    {
      id: 'forall-var',
      heading: 'Ask what happens for every hidden choice',
      blocks: [
        {
          kind: 'p',
          text: '`exists_var` asks for one consistent hidden history per visible behavior. **`forall_var`** asks the harder question: does the property hold for every hidden history? Unlike an ordinary `all` that chooses a value once, a temporal variable can change over time.',
        },
        {
          kind: 'code',
          lang: 'spock',
          caption: 'Append to choice.spock: can every hidden Boolean stay unchanged?',
          code: `fn every_history_is_constant() -> Temporal {
    forall_var h: Bool {
        always(fn(s: State, next: State) { after(h) == h })
    }
}

model hidden_changes {
    ..refinement;
    properties = [every_history_is_constant];
}`,
        },
        {
          kind: 'p',
          text: 'Run `spock check choice.spock --model hidden_changes`. This one fails, as it should: a hidden Boolean is allowed to flip, even while the visible state stays still. Writing `exists_var` instead would pass, because a constant hidden history does exist. That “some history” versus “every history” distinction is useful when modeling an unseen scheduler or checking that a claim does not rely on a convenient hidden choice.',
        },
      ],
    },
    {
      id: 'smt-migrate-editors',
      heading: 'Choose the right check for the question',
      blocks: [
        {
          kind: 'p',
          text: 'These operators work in the CPU explicit-state checker, on both the native compiled backend and the VM. That includes safety checks and general linear-time temporal properties: claims about what can happen along a run, including eventual progress. Hidden variables need **finite, enumerable domains**, such as `Bool`, a bounded integer range, or `Val = {red, blue}`.',
        },
        {
          kind: 'p',
          text: 'Symbolic checking has a narrower scope. **`spock check --symbolic`** supports safety properties written with these operators, but currently leaves a model’s **`refines ... hiding`** clauses unchecked. Use the explicit checker for that refinement. **`spock prove`** supports safety `guarantees` and `forall_var`, but not `exists_var` or `refines ... hiding`. The built-in solver works without an external install; Z3 remains available for an independent check.',
        },
        {
          kind: 'code',
          lang: 'terminal',
          caption: 'Check the finite refinement, then try proving the contract with the deliberate bug',
          code: `$ spock check choice.spock --model refinement
$ spock prove promises.spock --model contract`,
        },
        {
          kind: 'p',
          text: 'The first command exhaustively checks the finite refinement. The second finds the deliberate simultaneous-failure bug from our first example. If you use bounded symbolic checking for other properties, remember that it is not an unbounded proof, and inspect any unchecked obligations too. SMT support requires these operators at the top level, under conjunction, or under `all`; it does not cover arbitrary nesting or liveness bodies. For explicit checks, symmetry reductions and state views are not supported with these operators, nor are branching-time, probability, or past-time formulas inside them.',
        },
        {
          kind: 'p',
          text: 'Bringing an existing spec along? **`spock migrate`** imports and exports TLA+ `-+->`, `\\EE`, and `\\AA`, including next-state references to hidden variables. Tree-sitter, Neovim, and VS Code understand the new syntax too.',
        },
        {
          kind: 'code',
          lang: 'terminal',
          caption: 'Export our contract to TLA+, then bring it back into Spock',
          code: `$ spock migrate promises.spock --model contract --to tla -o Promises.tla
$ spock migrate Promises.tla Promises.cfg -o promises_roundtrip.spock`,
        },
      ],
    },
    {
      id: 'lean-proofs',
      heading: 'A stronger foundation for the new checks',
      blocks: [
        {
          kind: 'p',
          text: 'A checker should earn your trust, especially when a hidden choice might accidentally hide a bug. The semantics and core checking constructions behind this release are backed by **74 Lean 4 theorems**, with no unfinished proofs (`0 sorry`) or custom axioms, in [TypedTLA/TemporalOps.lean](https://github.com/leostera/spock/blob/v0.20.0/formal/TypedTLA/TypedTLA/TemporalOps.lean).',
        },
        {
          kind: 'p',
          text: 'They establish why the contract catches simultaneous failures, why tracking the remaining possible hidden values is exact for safety, and why the liveness constructions preserve the meaning of the property. These are proofs of the mathematical constructions, not a claim that every line of the Rust implementation is verified. The design and implementation details live in [RFD0027](https://github.com/leostera/spock/blob/v0.20.0/docs/rfds/RFD0027-temporal-exists-and-guarantees.md).',
        },
      ],
    },
    {
      id: 'soundness-wave',
      heading: 'Make a passing check more dependable',
      blocks: [
        {
          kind: 'p',
          text: 'A big thank-you to **Josh Vera** ([@joshvera](https://github.com/joshvera)) for carefully reporting nine soundness issues, **#81–#89**. All nine are fixed in 0.20.0. They address cases where an optimization, a variable’s scope, or an imported assumption could change what Spock checks:',
        },
        {
          kind: 'bullets',
          items: [
            '**Optimizations must not erase bugs (#81–#84).** Cone-of-influence and partial-order reductions skip irrelevant state and redundant work. These fixes keep arithmetic errors and whole-state observations visible, stop treating unchecked range annotations as guarantees, and avoid an `i64::MIN` analysis panic.',
            '**A local name must mean the right thing (#85–#86).** Parameters inside fairness and temporal predicates now correctly shadow outer variables, and quantifier bindings no longer leak into neighboring clauses.',
            '**Imports must preserve the original checks (#87–#89).** TLA+ migration keeps extra values in range unions, retains predicates used as both initialization and invariants, and preserves `TypeOK` when Spock’s inferred field types alone would admit more values than the original spec.',
          ],
        },
        {
          kind: 'p',
          text: 'Regression tests compare unreduced checking with each reduction enabled, on both compiled and VM backends. If you use these reductions or import TLA+ models, upgrade and rerun your checks; re-import affected models so the migration fixes reach your `.spock` files too.',
        },
      ],
    },
    {
      id: 'upgrading',
      heading: 'Upgrading to 0.20.0',
      blocks: [
        {
          kind: 'p',
          text: 'From 0.19.0 or newer, upgrade in place with `spock upgrade`. You can also use the installer, Cargo, or npm:',
        },
        {
          kind: 'code',
          lang: 'terminal',
          code: `# Upgrade in place (from 0.19.0+)
$ spock upgrade

# Shell installer
$ curl -fsSL https://spocklang.dev/install.sh | sh

# Cargo
$ cargo install --locked spock-cli --version 0.20.0

# npm
$ npm install -D spock-cli@0.20.0`,
        },
        {
          kind: 'links',
          items: [
            { label: 'Install & workflow guide', href: '/install.md' },
            { label: 'More language features', href: '/features' },
            { label: 'Papers & proofs', href: '/research' },
            { label: 'Full v0.20.0 release', href: 'https://github.com/leostera/spock/releases/tag/v0.20.0' },
          ],
        },
      ],
    },
  ],
};
