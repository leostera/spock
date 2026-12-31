import type { Chapter } from '../types.ts';

const TCOMMIT_SPEC = `// Two-Phase Transaction Commit: every resource manager commits or every one aborts.

type RM;

type RMState = | Working | Prepared | Committed | Aborted

struct State {
    rm_state: Map<RM, RMState>,
}

impl State {
    action init() -> State {
        State { rm_state: { rm -> Working for rm: RM } }
    }

    fn can_commit(self) -> Bool {
        all rm: RM { self.rm_state[rm] == Prepared || self.rm_state[rm] == Committed }
    }

    fn not_committed(self) -> Bool {
        all rm: RM { self.rm_state[rm] != Committed }
    }

    action prepare(self, rm: RM) -> State {
        require self.rm_state[rm] == Working;
        Self { ..self, rm_state: self.rm_state.update(rm, Prepared) }
    }

    action decide(self, rm: RM) -> State {
        any {
            {
                require self.rm_state[rm] == Prepared && self.can_commit();
                Self { ..self, rm_state: self.rm_state.update(rm, Committed) }
            },
            {
                require self.rm_state[rm] in {Working, Prepared} && self.not_committed();
                Self { ..self, rm_state: self.rm_state.update(rm, Aborted) }
            },
        }
    }

    action next(self) -> State {
        any rm: RM { self.prepare(rm), self.decide(rm) }
    }

    fn consistent(self) -> Bool {
        all rm1: RM, rm2: RM {
            !(self.rm_state[rm1] == Aborted && self.rm_state[rm2] == Committed)
        }
    }
}

model three_rms {
    type RM = {r1, r2, r3};
    init = State::init;
    next = State::next;
    invariants = [State::consistent];
    deadlock = false;
}

model unbounded {
    init = State::init;
    next = State::next;
    invariants = [State::consistent];
    deadlock = false;
}`;

const TCOMMIT_BUG = `// What happens if we forget \`&& self.not_committed()\` on the abort branch?

type RM;

type RMState = | Working | Prepared | Committed | Aborted

struct State {
    rm_state: Map<RM, RMState>,
}

impl State {
    action init() -> State {
        State { rm_state: { rm -> Working for rm: RM } }
    }

    fn can_commit(self) -> Bool {
        all rm: RM { self.rm_state[rm] == Prepared || self.rm_state[rm] == Committed }
    }

    action prepare(self, rm: RM) -> State {
        require self.rm_state[rm] == Working;
        Self { ..self, rm_state: self.rm_state.update(rm, Prepared) }
    }

    action decide(self, rm: RM) -> State {
        any {
            {
                require self.rm_state[rm] == Prepared && self.can_commit();
                Self { ..self, rm_state: self.rm_state.update(rm, Committed) }
            },
            {
                // Bug: forgot \`&& self.not_committed()\`!
                require self.rm_state[rm] in {Working, Prepared};
                Self { ..self, rm_state: self.rm_state.update(rm, Aborted) }
            },
        }
    }

    action next(self) -> State {
        any rm: RM { self.prepare(rm), self.decide(rm) }
    }

    fn no_working_after_commit(self) -> Bool {
        all rm1: RM, rm2: RM {
            self.rm_state[rm1] == Committed ==> self.rm_state[rm2] != Working
        }
    }

    fn consistent(self) -> Bool {
        all rm1: RM, rm2: RM {
            !(self.rm_state[rm1] == Aborted && self.rm_state[rm2] == Committed)
        }
    }
}

model three_rms {
    type RM = {r1, r2, r3};
    init = State::init;
    next = State::next;
    invariants = [State::consistent];
    deadlock = false;
}

model unbounded {
    init = State::init;
    next = State::next;
    invariants = [State::consistent];
    deadlock = false;
}

model strengthened {
    ..unbounded;
    inductive = [State::consistent, State::no_working_after_commit];
}

model known_bug {
    ..three_rms;
    expect = invariant(State::consistent);
}

model cti_expected {
    ..unbounded;
    expect = invariant(State::consistent);
}`;

export const ch7: Chapter = {
  number: 7,
  slug: '7-all-together-or-not-at-all',
  title: 'All Together, or Not at All',
  subtitle: 'meeting Spock: models, Two-Phase Commit, EPR proofs, and CTI triage',
  summary:
    'Follow one transaction across several shards. Check agreement for three shards, prove it without fixing the population size, then remove a guard to see how a proof witness differs from a reachable bug.',
  blocks: [
    // --- One transaction, three shards ---
    {
      kind: 'qa',
      id: 'f1',
      q: ['Ada buys the last ticket. The ticket shard reserves it, but the payment shard cannot charge her. Should the ticket sale commit on its own?'],
      a: ['No. The reservation and the charge belong to one transaction; the shards must not make opposite final decisions.'],
    },
    {
      kind: 'qa',
      id: 'f2',
      q: ['If the payment shard finishes committing before the ticket shard, has agreement already failed?'],
      a: ['Not if the ticket shard is still waiting to decide. Agreement forbids one abort and one commit, not different finishing times.'],
    },
    {
      kind: 'qa',
      id: 'f3',
      q: ['What does each shard manage in this story?'],
      a: ['Its own part of the transaction. We call it a **resource manager**, or `RM`.'],
    },
    {
      kind: 'qa',
      id: 'f4',
      q: ['How does `tcommit.spock` name the kind of atom used for shard identities?'],
      a: ['`type RM;` declares the type. A concrete model can supply its members later.'],
    },
    {
      kind: 'qa',
      id: 'f5',
      q: ['What are a shard’s four possible local states?'],
      a: ['`Working` (not ready yet), `Prepared` (ready, but not decided), `Committed`, and `Aborted`. The last two are final in this model.'],
      aCode: {
        look: 'editor',
        text: `type RMState = | Working | Prepared | Committed | Aborted`,
      },
    },
    {
      kind: 'qa',
      id: 'f6',
      q: ['Does `Prepared` mean the sale is final?'],
      a: ['No. It means the shard is ready to commit if commit becomes the decision. It may still abort if no shard has committed.'],
    },
    {
      kind: 'qa',
      id: 'f7',
      q: ['How do we store one local state per shard?'],
      a: ['Use `rm_state: Map<RM, RMState>`. Indexing it with `rm_state[rm]` reads the local state for `rm`.'],
    },
    {
      kind: 'qa',
      id: 'f8',
      q: ['How does an initial snapshot give every shard the same state?'],
      a: ['The map comprehension `{ rm -> Working for rm: RM }` loops over the `RM` atoms and gives each key the value `Working`.'],
    },
    {
      kind: 'qa',
      id: 'f9',
      q: ['How many snapshots assign one of the four states to each of three shards, before we ask which are reachable?'],
      a: ['`4 × 4 × 4 = 64`. Each shard can separately occupy one of four local states.'],
    },

    // --- A step at a time ---
    {
      kind: 'qa',
      id: 'f10',
      q: ['Which step moves the ticket shard from `Working` to `Prepared`?'],
      a: ['`prepare(rm)`. Its guard requires that the chosen shard is still `Working`.'],
    },
    {
      kind: 'qa',
      id: 'f11',
      q: ['Does preparing the ticket shard also prepare the payment shard?'],
      a: ['No. `rm_state.update(rm, Prepared)` returns a map with just the chosen key updated.'],
    },
    {
      kind: 'qa',
      id: 'f12',
      q: ['Which shard can take a step next?'],
      a: ['`any rm: RM { ... }` lets the model choose any shard. Its two arms, `prepare(rm)` and `decide(rm)`, are the steps that shard can offer; `decide` can commit or abort. Guards determine which branches can actually take a step.'],
    },
    {
      kind: 'qa',
      id: 'f13',
      q: ['If the ticket shard is prepared but payment is still working, may the ticket shard commit?'],
      a: ['No. Being prepared locally is necessary but not enough. Every shard must have reached `Prepared` or already be `Committed`.'],
    },
    {
      kind: 'qa',
      id: 'f14',
      q: ['How do we spell that “every shard” check?'],
      a: ['`all rm: RM { ... }` asks whether the expression holds for each shard. In the body, `||` means either local state is enough.'],
      aCode: {
        look: 'editor',
        text: `fn can_commit(self) -> Bool {
    all rm: RM {
        self.rm_state[rm] == Prepared || self.rm_state[rm] == Committed
    }
}`,
      },
    },
    {
      kind: 'qa',
      id: 'f15',
      q: ['If three shards are prepared and `r1` commits, does `can_commit` stay true?'],
      a: ['Yes. `r1` is now `Committed`, and the other two are still `Prepared`.'],
    },
    {
      kind: 'qa',
      id: 'f16',
      q: ['What would go wrong if `can_commit` required every shard to be exactly `Prepared`?'],
      a: ['The first commit would disable every subsequent commit. The other shards could no longer follow the decision.'],
    },
    {
      kind: 'qa',
      id: 'f17',
      q: ['Can a working shard abort before anybody commits?'],
      a: ['Yes. The abort branch accepts a local state in `{Working, Prepared}`, provided nobody has committed. In a guard, `in` tests membership in that set.'],
    },
    {
      kind: 'qa',
      id: 'f18',
      q: ['How does the abort branch find out whether somebody committed?'],
      a: ['The helper `not_committed` is true only if no shard is `Committed`. The branch requires it along with local eligibility.'],
      aCode: {
        look: 'editor',
        text: `fn not_committed(self) -> Bool {
    all rm: RM { self.rm_state[rm] != Committed }
}`,
      },
    },
    {
      kind: 'qa',
      id: 'f19',
      q: ['After one shard aborts, can a different shard commit later?'],
      a: ['No. The aborted shard never leaves `Aborted`, so `can_commit` remains false.'],
    },
    {
      kind: 'qa',
      id: 'f20',
      q: ['After one shard commits, can a different shard abort later?'],
      a: ['No. The committed shard never leaves `Committed`, so `not_committed` remains false.'],
    },
    {
      kind: 'qa',
      id: 'f21',
      q: ['Does this spec describe how one shard learns every other shard’s state?'],
      a: ['No. Its guards read the whole state directly. This is an abstract transaction-commit model, not the message protocol of a coordinator and participants.'],
    },

    // --- Write and check the claim ---
    {
      kind: 'qa',
      id: 'f22',
      q: ['With `{r1 -> Prepared, r2 -> Committed, r3 -> Prepared}`, is there a split decision?'],
      a: ['No. A commit exists, but no abort does.'],
    },
    {
      kind: 'qa',
      id: 'f23',
      q: ['What changes if `r1` is `Aborted` instead?'],
      a: ['Now `r1` and `r2` disagree. This snapshot must never be reached.'],
    },
    {
      kind: 'qa',
      id: 'f24',
      q: ['How can one predicate forbid that snapshot no matter which two shards disagree?'],
      a: ['Name all ordered pairs with `all rm1: RM, rm2: RM`. For each pair, use `!` to forbid the first being `Aborted` and the second `Committed` at the same time.'],
      aCode: {
        look: 'editor',
        text: `fn consistent(self) -> Bool {
    all rm1: RM, rm2: RM {
        !(self.rm_state[rm1] == Aborted && self.rm_state[rm2] == Committed)
    }
}`,
      },
    },
    {
      kind: 'qa',
      id: 'f25',
      q: ['Does the quantifier need a separate restriction that `rm1` and `rm2` are distinct?'],
      a: ['No. A single shard cannot be both `Aborted` and `Committed`, so the same-shard pairs cannot trigger a violation.'],
    },
    {
      kind: 'qa',
      id: 'f26',
      q: ['Where do we tell the checker to use exactly three shards?'],
      a: ['In `model three_rms`, bind `RM` to `{r1, r2, r3}`. The model also points to the initial action, next action, and agreement invariant.'],
    },
    {
      kind: 'qa',
      id: 'f27',
      q: ['Why does that model set `deadlock = false`?'],
      a: ['It disables deadlock reporting. Once all shards decide they have no further moves; this check is about agreement, not whether the run stops at the right time.'],
      aCode: {
        look: 'editor',
        text: `model three_rms {
    type RM = {r1, r2, r3};
    init = State::init;
    next = State::next;
    invariants = [State::consistent];
    deadlock = false;
}`,
      },
    },
    {
      kind: 'qa',
      id: 'f28',
      q: ['What does `spock check` find for this model?'],
      a: ['It checks the invariant on 34 reachable states. The report also shows depth 7 and 94 generated states; “generated” need not mean distinct.'],
      aCode: {
        look: 'terminal',
        text: `$ spock check tcommit.spock --model three_rms
three_rms: ok, 34 distinct states, depth 7 (94 generated …)`,
      },
    },
    {
      kind: 'qa',
      id: 'f29',
      q: ['Why is that only 34 of the 64 possible snapshots?'],
      a: ['Before anyone commits, each of the three shards can be working, prepared, or aborted: `3 × 3 × 3 = 27`. Once someone commits, each shard is prepared or committed. That adds `2 × 2 × 2 − 1 = 7` snapshots; all-prepared was already counted. Together that makes `34`.'],
    },
    {
      kind: 'qa',
      id: 'f30',
      q: ['Does this prove that four shards agree?'],
      a: ['Not from the three-shard check alone. Four shards are a different model binding.'],
    },
    {
      kind: 'qa',
      id: 'f31',
      q: ['Does the agreement check prove that a prepared shard eventually decides?'],
      a: ['No. That asks about progress across a run. We checked only the safety predicate about mixed outcomes.'],
    },

    // --- Leave the population open ---
    {
      kind: 'qa',
      id: 'f32',
      q: ['How does the `unbounded` model avoid choosing a specific shard count?'],
      a: ['It leaves `RM` unbound. The shard identities can come from any population rather than the three named atoms.'],
    },
    {
      kind: 'qa',
      id: 'f33',
      q: ['How do we check agreement without enumerating every population?'],
      a: ['Use `spock prove` on the unbound model. It asks whether the proof obligations hold without committing to a particular number of shards.'],
      aCode: {
        look: 'terminal',
        text: `$ spock prove tcommit.spock --model unbounded`,
      },
    },
    {
      kind: 'qa',
      id: 'f34',
      q: ['Does `consistent` hold in the initial snapshot for any shard population?'],
      a: ['Yes. Every shard is working, so no shard has made either final decision.'],
    },
    {
      kind: 'qa',
      id: 'f35',
      q: ['Could `prepare` spoil agreement starting from a consistent snapshot?'],
      a: ['No. It adds neither a commit nor an abort.'],
    },
    {
      kind: 'qa',
      id: 'f36',
      q: ['Could a commit branch add the first mixed decision?'],
      a: ['No. It requires `can_commit`, which rules out any pre-existing abort.'],
    },
    {
      kind: 'qa',
      id: 'f37',
      q: ['Could an abort branch add the first mixed decision?'],
      a: ['No. It requires `not_committed`, which rules out any pre-existing commit.'],
    },
    {
      kind: 'qa',
      id: 'f38',
      q: ['Why did we not need an extra fact in `inductive`?'],
      a: ['The target itself survives each branch from any consistent state. Spock can use `consistent` as its induction candidate.'],
    },
    {
      kind: 'qa',
      id: 'f39',
      q: ['What does a successful run report for this file?'],
      a: ['`unbounded: proved 5/5 obligations`. These obligations establish agreement for every positive number of shards in this abstract model, not just five tested populations.'],
    },
    {
      kind: 'qa',
      id: 'f40',
      q: ['What makes an unbounded-size proof tractable here?'],
      a: ['The proof obligations fit the prover’s built-in **effectively propositional (EPR)** fragment. For obligations in this fragment it can reduce the search for a logical counterexample to a finite problem, without fixing the model to three shards.'],
    },
    {
      kind: 'qa',
      id: 'f41',
      q: ['Will leaving a sort unbound put every model in that fragment?'],
      a: ['No. It depends on the formulas and operations. An unbound type is not a promise of an automatic proof, much less a proof of the behavior of a deployed system.'],
    },

    // --- Remove a guard ---
    {
      kind: 'qa',
      id: 'f42',
      q: ['In `tcommit_bug.spock`, which guard did we deliberately remove?'],
      a: ['The abort branch no longer requires `self.not_committed()`. It still requires the local shard to be `Working` or `Prepared`.'],
    },
    {
      kind: 'qa',
      id: 'f43',
      q: ['With three shards, how soon can the broken model disagree?'],
      a: ['After five moves: prepare all three, commit one, then abort a different prepared shard. The initial snapshot makes six states in the witness.'],
    },
    {
      kind: 'qa',
      id: 'f44',
      q: ['Why cannot the witness have fewer moves?'],
      a: ['Before any commit, each of the three shards must have prepared. Then a commit and a separate abort are needed.'],
    },
    {
      kind: 'qa',
      id: 'f45',
      q: ['What does Spock report when it checks the broken three-shard model?'],
      a: ['A shortest behavior violating `State::consistent`. This is a run from the initial state, not just an arbitrarily chosen pre-state.'],
      aCode: {
        look: 'terminal',
        text: `$ spock check tcommit_bug.spock --model three_rms
error: invariant State::consistent is violated
a shortest behavior to a state that violates it, 6 states:`,
      },
    },
    {
      kind: 'qa',
      id: 'f45a',
      q: ['Which exit status does that command give a CI job?'],
      a: [
        '`1` with Spock main. `three_rms` declares no `expect`, so it expects `ok`, and the report ends with `FAIL  tcommit_bug.spock three_rms: expected ok, got invariant(State::consistent)`.',
        'Add `--ignore-expect` for the raw invariant code, `12`. Published 0.13.0 returns `12` without the flag.',
      ],
    },
    {
      kind: 'qa',
      id: 'f45b',
      q: ['How can we keep the broken model in the suite as a bug we know about?'],
      a: [
        'Give it an expectation. `spock check` still prints the whole counterexample, but it counts the model as passing, and `--quiet` prints a dot for it.',
      ],
      aCode: {
        look: 'editor',
        text: `model known_bug {
    ..three_rms;
    expect = invariant(State::consistent);
}`,
      },
    },
    {
      kind: 'qa',
      id: 'f46',
      q: ['What witness does the unbound proof show for failed preservation?'],
      a: ['In this run, `r0` is committed and `r1` is working. Let `r1` abort and agreement fails. That pair of states is a counterexample to induction (CTI); swapping the shard names gives another.'],
    },
    {
      kind: 'qa',
      id: 'f47',
      q: ['Can that particular pre-state actually occur in the broken model?'],
      a: ['No. The commit guard still requires every other shard to have prepared or committed before the first commit, and no step returns a shard to `Working`.'],
    },
    {
      kind: 'qa',
      id: 'f48',
      q: ['Why does that run print no triage witness or unreachability line?'],
      a: ['Triage probes only finite shard counts for an unbound sort. Because it found no witness there, it refuses to claim unreachability across all populations; our separate reasoning is what explains why the pre-state is impossible.'],
    },
    {
      kind: 'qa',
      id: 'f49',
      q: ['Does an impossible CTI explain away the reachable six-state counterexample?'],
      a: ['No. The solver picked a state that broke its proof obligation, not necessarily the first or only way the protocol can go wrong.'],
    },
    {
      kind: 'qa',
      id: 'f49a',
      q: ['Could `expect = invariant(State::consistent)` on the unbound model, as in `cti_expected`, count its CTI as the expected bug?'],
      a: [
        'Not under the current grading policy. A CTI alone is not reachability evidence; separate triage can still exhibit a reachable witness. The grader does not promote a consecution CTI to a matched violation expectation, even when triage reaches its pre-state. Spock says `not graded as an expected reachable violation` and exits `15`. Keep the witness and the incomplete regression grade distinct.',
        'Record the known bug on a finite model, where `spock check` shows the run.',
      ],
    },
    {
      kind: 'qa',
      id: 'f50',
      q: ['Which auxiliary fact excludes the solver’s first pre-state?'],
      a: ['If any shard has committed, none is still working. In the predicate below, `==>` means “if the left side holds, the right side must hold.”'],
      aCode: {
        look: 'editor',
        text: `fn no_working_after_commit(self) -> Bool {
    all rm1: RM, rm2: RM {
        self.rm_state[rm1] == Committed ==> self.rm_state[rm2] != Working
    }
}`,
      },
    },
    {
      kind: 'qa',
      id: 'f51',
      q: ['Why can we add that fact without changing the allowed steps?'],
      a: ['Put it in `inductive` in a model that inherits `unbounded`. It changes the proposed proof, not the transaction actions. Keep `consistent` in the candidate too.'],
      aCode: {
        look: 'editor',
        text: `model strengthened {
    ..unbounded;
    inductive = [State::consistent, State::no_working_after_commit];
}`,
      },
    },
    {
      kind: 'qa',
      id: 'f52',
      q: ['Will this extra fact rule out one shard committed and one prepared?'],
      a: ['No, a prepared shard is not working. One committed and one prepared is exactly the pre-state in this run’s CTI.'],
    },
    {
      kind: 'qa',
      id: 'f53',
      q: ['How does triage reach it in the reported two-shard witness?'],
      a: ['Starting with both working, this witness prepares `r1`, prepares `r0`, then commits `r0`. The order of the first two preparations need not be unique.'],
    },
    {
      kind: 'qa',
      id: 'f54',
      q: ['Which step finishes that reachable violation?'],
      a: ['The CTI’s own step, `decide(r1)` taking the broken abort branch. The triage prefix ends before that last step.'],
    },
    {
      kind: 'qa',
      id: 'f55',
      q: ['What actually repairs the model?'],
      a: ['Restore `self.not_committed()` on the abort branch. Strengthening a proof candidate changes what the prover can assume and must establish; it does not remove a single allowed transition.'],
    },
    {
      kind: 'law',
      title: 'The Law of Breaking Things',
      body: ['Keep the property and change one rule. If the rule was keeping the system safe, the checker should show a run that the old rule forbade.'],
    },
  ],
  files: [
    { filename: 'tcommit.spock', content: TCOMMIT_SPEC },
    { filename: 'tcommit_bug.spock', content: TCOMMIT_BUG },
  ],
  checks: [
    {
      command: 'check',
      specFile: 'tcommit.spock',
      model: 'three_rms',
      expectExit: 0,
      expectContains: ['three_rms: ok, 34 distinct states, depth 7 (94 generated'],
    },
    {
      command: 'prove',
      specFile: 'tcommit.spock',
      model: 'unbounded',
      expectExit: 0,
      expectContains: ['unbounded: proved 5/5 obligations'],
    },
    {
      command: 'check',
      specFile: 'tcommit_bug.spock',
      model: 'three_rms',
      expectExit: 12,
      expectContains: [
        'invariant State::consistent is violated',
        '6 states:',
        '32 distinct states, depth 6 (87 generated',
      ],
    },
    {
      command: 'prove',
      specFile: 'tcommit_bug.spock',
      model: 'unbounded',
      expectExit: 12,
      expectContains: [
        "State::decide doesn't preserve State::consistent",
        'rm_state = {r0 -> Committed, r1 -> Working}',
      ],
    },
    {
      command: 'prove',
      specFile: 'tcommit_bug.spock',
      model: 'strengthened',
      expectExit: 12,
      expectContains: [
        "State::decide doesn't preserve State::consistent",
        'triage: pre-state is reachable in 3 steps (real bug):',
      ],
    },
    {
      command: 'check',
      specFile: 'tcommit_bug.spock',
      model: 'three_rms',
      graded: true,
      expectExit: 1,
      expectContains: [
        'FAIL  tcommit_bug.spock three_rms: expected ok, got invariant(State::consistent)',
      ],
    },
    {
      command: 'check',
      specFile: 'tcommit_bug.spock',
      model: 'known_bug',
      graded: true,
      expectExit: 0,
      expectContains: [
        'invariant State::consistent is violated',
        'ok    tcommit_bug.spock known_bug (invariant(State::consistent))',
      ],
    },
    {
      command: 'check',
      specFile: 'tcommit_bug.spock',
      model: 'known_bug',
      graded: true,
      extraArgs: ['--quiet'],
      expectExit: 0,
      expectContains: ['.\n', '1 model: 1 passed, 0 failed'],
    },
    {
      command: 'prove',
      specFile: 'tcommit_bug.spock',
      model: 'cti_expected',
      graded: true,
      expectExit: 15,
      expectContains: [
        'counterexample to induction for State::consistent; not graded as an expected reachable violation',
      ],
    },
  ],
};
