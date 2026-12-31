import type { Chapter } from '../types.ts';

const EVENS_SPEC = `// A counter that climbs by two. It never lands on 7, but why?

struct State {
    x: Int,
}

impl State {
    action init() -> State {
        State { x: 0 }
    }

    action next(self) -> State {
        Self { ..self, x: self.x + 2 }
    }

    fn never_seven(self) -> Bool {
        self.x != 7
    }

    fn even(self) -> Bool {
        self.x % 2 == 0
    }

    fn small(self) -> Bool {
        self.x <= 20
    }
}

model ten_steps {
    init = State::init;
    next = State::next;
    invariants = [State::never_seven];
    constraints = [State::small];
    deadlock = false;
}

model forever {
    init = State::init;
    next = State::next;
    invariants = [State::never_seven];
    deadlock = false;
}

model forever_even {
    ..forever;
    inductive = [State::even];
}`;

const RUNGS_SPEC = `// The ladder with a type that rules out negative rungs, and a step that climbs down.

struct State {
    x: Nat,
}

impl State {
    action init() -> State {
        State { x: 0 }
    }

    action down(self) -> State {
        Self { ..self, x: self.x - 1 }
    }
}

model step_down {
    init = State::init;
    next = State::down;
}`;

export const ch6: Chapter = {
  number: 6,
  slug: '6-climbing-past-infinity',
  title: 'Climbing Past Infinity',
  subtitle: 'infinite worlds, mathematical induction, inductive invariants, CTIs, and triage',
  summary:
    'A counter that climbs by two shows why a finite check, an inductive proof, and a bounded search for a proof witness answer different questions.',
  blocks: [
    // --- The ladder ---
    {
      kind: 'qa',
      id: 'f1',
      q: ['A ladder starts at rung `0`. Each move adds `2`. Which rungs come first?'],
      a: ['`0 → 2 → 4 → 6 → 8`.'],
    },
    {
      kind: 'qa',
      id: 'f2',
      q: ['Can the ladder land on `7`?'],
      a: ['No, it goes from `6` straight to `8` and never comes back.'],
    },
    {
      kind: 'qa',
      id: 'f3',
      q: ['Does the mathematical ladder eventually revisit a rung?'],
      a: ['No. Every move increases the rung number.'],
    },
    {
      kind: 'qa',
      id: 'f4',
      q: ['What state does `evens.spock` store for the ladder?'],
      a: ['Just the rung number, `x`. In the mathematical argument we treat `x` as an integer with no fixed upper bound.'],
    },
    {
      kind: 'qa',
      id: 'f5',
      q: ['How does the next action climb?'],
      a: ['It returns a new state with `x` increased by `2`.'],
      aCode: {
        look: 'editor',
        text: `action next(self) -> State {
    Self { ..self, x: self.x + 2 }
}`,
      },
    },
    {
      kind: 'qa',
      id: 'f6',
      q: ['What target does `never_seven` ask us to establish?'],
      a: ['That the current rung is not `7`.'],
      aCode: {
        look: 'editor',
        text: `fn never_seven(self) -> Bool {
    self.x != 7
}`,
      },
    },
    {
      kind: 'qa',
      id: 'f7',
      q: ['Could breadth-first search finish visiting the whole mathematical ladder?'],
      a: ['No. Even after visiting the first million rungs, there is another one.'],
    },
    {
      kind: 'qa',
      id: 'f8',
      q: ['How can we give `spock check` a finite piece of this model?'],
      a: ['Put a state predicate in `constraints` to limit which states the checker explores onward from. In `ten_steps`, `State::small` admits `x <= 20`.'],
    },
    {
      kind: 'qa',
      id: 'f9',
      q: ['Does that constraint change what the next action computes at `20`?'],
      a: ['No. The action still computes `22`. The checker can check the excluded successor for violations, but it does not explore onward from `22`. This is not a guard in the action.'],
    },
    {
      kind: 'qa',
      id: 'f10',
      q: ['How many rungs does `ten_steps` admit from `init`?'],
      a: ['Eleven: the initial rung `0` and a new rung after each of ten moves.'],
    },
    {
      kind: 'qa',
      id: 'f11',
      q: ['How do we check just that model in the file?'],
      a: ['Use `spock check` with `--model` followed by its name. From `0` through `20` there are eleven distinct states. The report counts twelve generated: it also had to try `22` to find the boundary.'],
      aCode: {
        look: 'terminal',
        text: `$ spock check evens.spock --model ten_steps`,
      },
    },
    {
      kind: 'qa',
      id: 'f12',
      q: ['Does that check settle whether the ladder visits `7` at some later depth in the unconstrained model?'],
      a: ['Not by itself. It checks the finite exploration and its boundary, not arbitrary later rungs. The arithmetic argument is what lets us drop the bound.'],
    },
    {
      kind: 'qa',
      id: 'f13',
      q: ['Is `Int` unbounded in ordinary `spock check`?'],
      a: ['No. Explicit checking uses signed 64-bit integers and reports overflow. `spock prove` reasons about `Int` in state expressions and actions as mathematical integers.'],
    },
    {
      kind: 'qa',
      id: 'f13a',
      q: ['The ladder never goes below rung `0`. Can the type of `x` say so?'],
      a: [
        'With Spock main, write `x: Nat`. A `Nat` is `0, 1, 2, …`, so zero is included.',
        '`spock check` still keeps it in a signed 64-bit integer and reports overflow; `spock prove` and `--symbolic` reason about it with no upper bound. Published 0.13.0 has no `Nat`.',
      ],
    },
    {
      kind: 'qa',
      id: 'f13b',
      q: ['What if a step at rung `0` stores `self.x - 1` in that field?'],
      a: [
        'Subtracting gives an `Int`, and `-1` cannot go back into a `Nat`. That is an error, never a clamp to `0` or a wrap. `spock check` stops with “-1 is not a Nat”, and `spock prove` reports a well-definedness failure.',
      ],
      aCode: {
        look: 'editor',
        text: `action down(self) -> State {
    Self { ..self, x: self.x - 1 }
}`,
      },
    },

    // --- Find the counterexample to the argument ---
    {
      kind: 'qa',
      id: 'f14',
      q: ['Suppose that on some rung we know only `x != 7`. Can we rule out `x = 5`?'],
      a: ['No. Five is not seven.'],
    },
    {
      kind: 'qa',
      id: 'f15',
      q: ['Where does the next action take `5`?'],
      a: ['To `7`. So one legal move can break the claim if that is all we know about its starting state.'],
    },
    {
      kind: 'qa',
      id: 'f16',
      q: ['Did we just show a run from the bottom to `7`?'],
      a: ['No. We started the argument at `5`, not at `0`.'],
    },
    {
      kind: 'qa',
      id: 'f17',
      q: ['What part of the ladder did the claim `x != 7` forget?'],
      a: ['It allowed odd starting rungs such as `5`, although this ladder starts even and never changes parity.'],
    },
    {
      kind: 'qa',
      id: 'f18',
      q: ['What fact would let us predict the parity of the next rung from the current one?'],
      a: ['The rung is even: dividing by `2` leaves remainder zero. Spock writes the remainder as `%`.'],
      aCode: {
        look: 'editor',
        text: `fn even(self) -> Bool {
    self.x % 2 == 0
}`,
      },
    },
    {
      kind: 'qa',
      id: 'f19',
      q: ['Does knowing that `x` is nonnegative fix the argument instead?'],
      a: ['No. The troublesome pair `5 → 7` contains only nonnegative numbers.'],
    },
    {
      kind: 'qa',
      id: 'f20',
      q: ['If `x` is even, how can we write it without the remainder operator?'],
      a: ['As `2k` for some integer `k`.'],
    },
    {
      kind: 'qa',
      id: 'f21',
      q: ['What does adding `2` to `2k` give us?'],
      a: ['`2(k + 1)`, another even number. That argument covers every even integer, not just ones we tried.'],
    },
    {
      kind: 'qa',
      id: 'f22',
      q: ['Why is it harmless that `even` also allows `-2`?'],
      a: ['The fact is not meant to describe exactly the reachable rungs. It can include extra states, provided every step preserves it and it implies the target.'],
    },

    // --- Turn the argument into obligations ---
    {
      kind: 'qa',
      id: 'f23',
      q: ['What do we call the fact we hope to carry from rung to rung?'],
      a: ['An **inductive invariant** once we establish both that it starts true and that each allowed step preserves it. Call the candidate `Ind`.'],
    },
    {
      kind: 'qa',
      id: 'f24',
      q: ['Where must `Ind` first hold?'],
      a: ['In every initial state. That obligation is called **initiation**. Here `0 % 2 == 0`.'],
    },
    {
      kind: 'qa',
      id: 'f25',
      q: ['What single move must preserve `Ind`?'],
      a: ['Every allowed `next` move from a state satisfying it. That obligation is called **consecution**. Here adding `2` preserves `even`.'],
    },
    {
      kind: 'qa',
      id: 'f26',
      q: ['In consecution, may we assume the current state came from `init`?'],
      a: ['No. We assume the candidate fact, not reachability. That is why `5` was a legitimate challenge to `never_seven`.'],
    },
    {
      kind: 'law',
      title: 'The Law of Induction',
      body: ['If a fact holds in every initial state and every allowed step preserves it, the fact holds after any finite number of steps.'],
    },
    {
      kind: 'qa',
      id: 'f27',
      q: ['Why does this help with infinitely many rungs?'],
      a: ['Pick any rung on any run: it appears after some finite number of moves. The same start-and-step argument applies no matter how large that number is.'],
    },
    {
      kind: 'qa',
      id: 'f28',
      q: ['Does proving `even` prove `never_seven` yet?'],
      a: ['We still need the **safety implication**: `even` implies `never_seven` because `7 % 2` is `1`.'],
    },
    {
      kind: 'qa',
      id: 'f29',
      q: ['Could a fact pass initiation and consecution but tell us nothing about `7`?'],
      a: ['Yes. The fact `true` is always preserved, but it does not rule out `7`.'],
    },
    {
      kind: 'qa',
      id: 'f30',
      q: ['What if the candidate used `self.x % self.x` at rung `0`?'],
      a: ['It would not have a value there. Remainder by zero is an error, not evidence that the predicate is true or false.'],
    },
    {
      kind: 'qa',
      id: 'f31',
      q: ['What is the name for the obligation to avoid errors like that?'],
      a: ['**Well-definedness**. Relevant predicates and action expressions must be safe to evaluate in the contexts where the proof uses them.'],
    },
    {
      kind: 'qa',
      id: 'f32',
      q: ['Why does the actual `even` predicate avoid that problem?'],
      a: ['Its divisor is the literal `2`, never zero.'],
    },
    {
      kind: 'qa',
      id: 'f33',
      q: ['Does proving “never seven” also prove “eventually twenty”?'],
      a: ['No. The safety implication excludes a bad state. It does not prove that a particular good state eventually occurs.'],
    },

    // --- Ask Spock ---
    {
      kind: 'qa',
      id: 'f34',
      q: ['Which model keeps `never_seven` as the target but removes the search constraint?'],
      a: ['`forever` in `evens.spock`.'],
    },
    {
      kind: 'qa',
      id: 'f35',
      q: ['How do we ask for an inductive proof of `forever`?'],
      a: ['Use `spock prove` instead of `spock check`.'],
      aCode: {
        look: 'terminal',
        text: `$ spock prove evens.spock --model forever`,
      },
    },
    {
      kind: 'qa',
      id: 'f35a',
      q: ['What does Spock main show while that proof runs?'],
      a: [
        'A progress line on standard error names the model and its phase, such as `preparing`, with the time elapsed. Once the obligations are planned, it counts how many have finished.',
        'It counts proof obligations, never states. `--quiet` and `--json` leave it out.',
      ],
    },
    {
      kind: 'qa',
      id: 'f36',
      q: ['Which candidate will the prover use if we omit `inductive` in this model?'],
      a: ['The listed invariant itself, `State::never_seven`.'],
    },
    {
      kind: 'qa',
      id: 'f37',
      q: ['What does the failing `next` obligation show, in outline?'],
      a: ['The pre-state satisfies the candidate but the post-state does not. The report calls this a **counterexample to induction**, or **CTI**.'],
      aCode: {
        look: 'terminal',
        text: `counterexample to induction:
  pre-state: x = 5
  step: State::next
  post-state: x = 7`,
      },
    },
    {
      kind: 'qa',
      id: 'f37a',
      q: ['Which exit status does that `spock prove` command give a CI job?'],
      a: [
        '`1` with Spock main. `forever` declares no `expect`, so it expects `ok`. The CTI is an unexpected answer, and the last lines say `FAIL  evens.spock forever: expected ok, got State::never_seven is not inductive`.',
        'Add `--ignore-expect` to get the raw outcome code, `12`. Published 0.13.0 returns `12` without the flag.',
      ],
    },
    {
      kind: 'qa',
      id: 'f38',
      q: ['What does the triage line “pre-state is unreachable within 6 steps” limit?'],
      a: ['The search for a run from `init` to the CTI’s pre-state. It found no such run within the bound.'],
    },
    {
      kind: 'qa',
      id: 'f39',
      q: ['If the report finds no prefix within six steps, can we conclude there is none at seven?'],
      a: ['No. The bounded result says nothing about longer prefixes. Here we can exclude `5` independently, by the parity argument.'],
    },
    {
      kind: 'qa',
      id: 'f40',
      q: ['What would count as positive evidence that the CTI pre-state is reachable?'],
      a: ['A concrete sequence of allowed steps from `init` to that state. Triage prints a prefix when it finds one.'],
    },
    {
      kind: 'qa',
      id: 'f41',
      q: ['If a CTI starts in a reachable state, does it always refute the target invariant?'],
      a: ['No. With a separate candidate in `inductive`, it may refute only an auxiliary fact. Look at the failed obligation and ask what is false in the witness.'],
    },
    {
      kind: 'qa',
      id: 'f42',
      q: ['What do we learn from a triage timeout?'],
      a: ['That this triage attempt did not settle reachability. It is not a failed bounded search with a proved absence of witnesses.'],
    },
    {
      kind: 'qa',
      id: 'f43',
      q: ['Where can we supply the stronger fact without replacing the original target?'],
      a: ['In the model’s `inductive` list. `invariants` still specifies what we want guaranteed.'],
    },
    {
      kind: 'qa',
      id: 'f44',
      q: ['Do we need to repeat `forever` to add the candidate?'],
      a: ['No. Inside a model, `..forever;` inherits its settings, including its invariant. Then the new model supplies `inductive`.'],
      aCode: {
        look: 'editor',
        text: `model forever_even {
    ..forever;
    inductive = [State::even];
}`,
      },
    },
    {
      kind: 'qa',
      id: 'f45',
      q: ['If we supply two predicates in that list, what may a preservation check assume about the current state?'],
      a: ['That both are true. The candidate is their conjunction; preservation must establish both again in the next state.'],
    },
    {
      kind: 'qa',
      id: 'f46',
      q: ['What does `spock prove evens.spock --model forever_even` report for this file?'],
      a: ['`forever_even: proved 5/5 obligations`. That count is proof obligations, not visited rungs.'],
    },
    {
      kind: 'qa',
      id: 'f47',
      q: ['Could a timed-out proof count as passing because it found no CTI?'],
      a: ['No. A proof that reports `unknown` has not discharged all its obligations.'],
    },
    {
      kind: 'qa',
      id: 'f48',
      q: ['What did `ten_steps` and `forever_even` each establish?'],
      a: ['The first checked a finite constrained graph. The second established the target by induction for the unconstrained mathematical-integer model. Neither is an execution test of a machine counter.'],
    },
    {
      kind: 'qa',
      id: 'f49',
      q: ['If the solver shows a failed initiation, what should you inspect first?'],
      a: ['The initial state in the witness. Either change what starts the system or change the candidate; strengthening a step guard cannot fix a bad start.'],
    },
    {
      kind: 'qa',
      id: 'f50',
      q: ['If the safety implication fails, must the witness include a step?'],
      a: ['No. One state that satisfies the candidate but violates the target is enough to refute the implication. That state need not be reachable.'],
    },
    {
      kind: 'interlude',
      heading: 'Take a deep breath.',
      note: 'The next chapter uses the same start-and-step argument when the unknown is the number of participants, not the height of a ladder.',
      reserve: 'This space reserved for Plomeek soup stains.',
    },
  ],
  files: [
    { filename: 'evens.spock', content: EVENS_SPEC },
    { filename: 'rungs.spock', content: RUNGS_SPEC },
  ],
  checks: [
    {
      command: 'check',
      specFile: 'evens.spock',
      model: 'ten_steps',
      expectExit: 0,
      expectContains: ['ten_steps: ok, 11 distinct states, depth 11 (12 generated'],
    },
    {
      command: 'prove',
      specFile: 'evens.spock',
      model: 'forever',
      expectExit: 12,
      expectContains: [
        "State::next doesn't preserve State::never_seven",
        'x = 5',
        'x = 7',
        'triage: pre-state is unreachable within 6 steps',
      ],
    },
    {
      command: 'prove',
      specFile: 'evens.spock',
      model: 'forever',
      graded: true,
      expectExit: 1,
      expectContains: [
        'FAIL  evens.spock forever: expected ok, got State::never_seven is not inductive',
      ],
    },
    {
      command: 'check',
      specFile: 'rungs.spock',
      model: 'step_down',
      expectExit: 150,
      expectContains: ['-1 is not a Nat: a Nat is never negative'],
    },
    {
      command: 'prove',
      specFile: 'rungs.spock',
      model: 'step_down',
      expectExit: 12,
      expectContains: ['State::down evaluation well-defined: negative Nat'],
    },
    {
      command: 'prove',
      specFile: 'evens.spock',
      model: 'forever_even',
      expectExit: 0,
      expectContains: ['forever_even: proved 5/5 obligations'],
    },
  ],
};
