import type { Chapter } from '../types.ts';

const LOCK_FAIR = `// Processes share one pancake griddle (lock): wait, enter, cook, leave.

type Proc;

type Pc = | Idle | Waiting | Critical

struct State {
    pc: Map<Proc, Pc>,
    locked: Bool,
}

impl State {
    action init() -> State {
        State { pc: { p -> Idle for p: Proc }, locked: false }
    }

    action want(self, p: Proc) -> State {
        require self.pc[p] == Idle;
        Self { ..self, pc: self.pc.update(p, Waiting) }
    }

    action enter(self, p: Proc) -> State {
        require self.pc[p] == Waiting && !self.locked;
        Self { ..self, pc: self.pc.update(p, Critical), locked: true }
    }

    action leave(self, p: Proc) -> State {
        require self.pc[p] == Critical;
        Self { ..self, pc: self.pc.update(p, Idle), locked: false }
    }

    action step(self, p: Proc) -> State {
        any { self.want(p), self.enter(p), self.leave(p) }
    }

    action next(self) -> State {
        any p: Proc { self.step(p) }
    }

    fn mutual_exclusion(self) -> Bool {
        all p: Proc, q: Proc {
            self.pc[p] == Critical && self.pc[q] == Critical ==> p == q
        }
    }

    fn served() -> Temporal {
        all p: Proc {
            leads_to(fn(s: State) { s.pc[p] == Waiting }, fn(s: State) { s.pc[p] == Critical })
        }
    }
}

model two {
    type Proc = {p1, p2};
    init = State::init;
    next = State::next;
    invariants = [State::mutual_exclusion];
}

model unfair {
    ..two;
    properties = [State::served];
}

model weak {
    ..unfair;
    fairness = [all p: Proc { weakly_fair(fn(s: State) { s.step(p) }) }];
}

model strong {
    ..unfair;
    fairness = [all p: Proc { strongly_fair(fn(s: State) { s.step(p) }) }];
}`;

export const ch5: Chapter = {
  number: 5,
  slug: '5-waiting-for-pancakes',
  title: 'Waiting for Pancakes',
  subtitle: 'safety vs liveness, closures, Temporal, stuttering, weak fairness, and strong fairness',
  summary:
    'Move from safety to liveness: state closures, always, eventually, leads_to, stuttering steps, weak fairness (WF), the pancake starvation loop, and strong fairness (SF).',
  blocks: [
    // A free griddle is not a pancake
    {
      kind: 'qa',
      id: 'f1',
      q: ['Two diners share one griddle. What is the first promise the lock should keep?'],
      a: ['At most one diner cooks at a time. In the model, a diner in `Critical` has the griddle.'],
    },
    {
      kind: 'qa',
      id: 'f2',
      q: ['If we bar both diners from entering, does that promise still hold?'],
      a: ['Yes, no pair can cook together if nobody enters. The promise does not say that anyone gets fed.'],
    },
    {
      kind: 'qa',
      id: 'f3',
      q: ['If `p1` and `p2` are both cooking right now, do we need to see tomorrow to know the rule was broken?'],
      a: ['No, the snapshot is enough. The checker can show a finite route from the start to that snapshot. This is a **safety** check.'],
    },
    {
      kind: 'qa',
      id: 'f4',
      q: ['What promise does a hungry diner want in addition?'],
      a: ['When a diner waits, they eventually get to cook. That is a **liveness** promise: it asks whether something good happens along the behavior.'],
    },
    {
      kind: 'qa',
      id: 'f4a',
      q: ['If `p1` is waiting in the last snapshot we have seen, have we already disproved that promise?'],
      a: ['No, `p1` might still get the griddle on the next move. Waiting so far does not establish waiting forever.'],
    },
    {
      kind: 'law',
      title: 'The Law of Safety and Liveness',
      body: ['A bad finite prefix can refute safety. To refute the promise of eventual service, show a wait whose continuation never serves it.'],
    },

    // Reading the recipe for the lock
    {
      kind: 'qa',
      id: 'f4b',
      q: ['What does the lock remember at the start of `lock_fair.spock`?'],
      a: ['A map `pc` gives each diner a phase. Both are `Idle`, and `locked` is false.'],
    },
    {
      kind: 'qa',
      id: 'f4c',
      q: ['When `p1` asks to cook, does the request take the lock?'],
      a: ['No, `want(p1)` changes that diner from `Idle` to `Waiting`. The lock stays as it was.'],
    },
    {
      kind: 'qa',
      id: 'f4d',
      q: ['What does a waiting diner check before entering?'],
      a: ['The griddle must be unlocked. `enter(p1)` changes `p1` to `Critical` and sets `locked` to true in one action.'],
    },
    {
      kind: 'qa',
      id: 'f4e',
      q: ['What makes the griddle free again?'],
      a: ['`leave(p1)` returns the cook to `Idle` and clears `locked` in the same action.'],
    },
    {
      kind: 'qa',
      id: 'f4f',
      q: ['What does `step(p1)` offer when `p1` is already waiting and `p2` holds the griddle?'],
      a: ['No move: `want` needs `Idle`, `leave` needs `Critical`, and `enter` needs an unlocked griddle.'],
    },
    {
      kind: 'qa',
      id: 'f4g',
      q: ['Can `p2` still move from that state?'],
      a: ['Yes, `p2` can leave. The model’s `next` offers each diner’s moves, so one diner having no move does not make a deadlock.'],
    },
    {
      kind: 'qa',
      id: 'f4h',
      q: ['What does the `two` model verify about these moves?'],
      a: ['It checks `mutual_exclusion`: if two diner names are both in `Critical`, they must be the same name. It asks for no service guarantee.'],
    },

    // From a snapshot to a behavior
    {
      kind: 'qa',
      id: 'f5',
      q: ['If `p` names a diner, how can we test whether that diner is waiting without naming another function?'],
      a: ['Write a **closure**. Between the bars, `s: State` names its input. After the bars, look up the diner’s place in that state.'],
      aCode: {
        look: 'editor',
        text: `fn(s: State) { s.pc[p] == Waiting }`,
      },
    },
    {
      kind: 'qa',
      id: 'f5a',
      q: ['Suppose `p` names `p1`, who is idle in the state we pass in. What does the closure return?'],
      a: ['False. It tests the state it was given; it does not inspect an earlier or later snapshot.'],
    },
    {
      kind: 'qa',
      id: 'f5b',
      q: ['How would we ask that a state test hold at every snapshot of a behavior?'],
      a: ['Pass it to `always`. For example, given a predicate named `free`, `always(free)` says the griddle is free at every index, including the first.'],
    },
    {
      kind: 'qa',
      id: 'f6',
      q: ['Would `always(free)` hold on a behavior where `p1` enters and immediately leaves on the next move?'],
      a: ['No, the snapshot between entering and leaving shows the griddle occupied. Being free again does not repair that failure.'],
    },
    {
      kind: 'qa',
      id: 'f7',
      q: ['How do we ask that the griddle be free at some point, instead of always?'],
      a: ['Use `eventually(free)`. It asks for at least one snapshot where `free` holds.'],
    },
    {
      kind: 'qa',
      id: 'f7a',
      q: ['If the griddle is already free at the beginning, does `eventually(free)` insist on taking a step first?'],
      a: ['No, the first snapshot counts.'],
    },
    {
      kind: 'qa',
      id: 'f8',
      q: ['If our behavior starts with the griddle occupied and the cook never leaves, does `eventually(free)` hold?'],
      a: ['No, every snapshot still shows the griddle occupied.'],
    },
    {
      kind: 'qa',
      id: 'f9',
      q: ['If the first two snapshots both show it occupied, can we tell whether `eventually(free)` fails?'],
      a: ['No, the cook might leave after those two snapshots. Only the whole continuation can settle a failure of eventual freedom.'],
    },
    {
      kind: 'qa',
      id: 'f9a',
      q: ['If `p1` cooks once, then later waits again and never gets another turn, has `eventually` cooking expressed what the diner wants?'],
      a: ['No, one turn makes that single eventual promise true. We need a promise that applies again at each wait.'],
    },
    {
      kind: 'qa',
      id: 'f10',
      q: ['How do we require a turn at the griddle after each wait?'],
      a: ['Write `leads_to(P, Q)` with the waiting predicate for `P` and the cooking predicate for `Q`. At each snapshot that satisfies `P`, some snapshot at or after it must satisfy `Q`.'],
    },
    {
      kind: 'qa',
      id: 'f10a',
      q: ['How do we ask for the same promise for both diners?'],
      a: ['Use `all p: Proc` and write both predicates in terms of `p`. Each closure uses that diner’s name and reads whichever state it is given.'],
      aCode: {
        look: 'editor',
        text: `fn served() -> Temporal {
    all p: Proc {
        leads_to(
            fn(s: State) { s.pc[p] == Waiting },
            fn(s: State) { s.pc[p] == Critical },
        )
    }
}`,
      },
    },
    {
      kind: 'qa',
      id: 'f10b',
      q: ['What type does `served` return, and where do we ask Spock to check it?'],
      a: ['It returns `Temporal`. Here the formula describes a behavior rather than testing one snapshot. Put `State::served` in the model’s `properties` list.'],
    },
    {
      kind: 'qa',
      id: 'f10c',
      q: ['If one diner stays idle all evening, does their part of `served` require a turn anyway?'],
      a: ['No, they never trigger the promise. `served` answers requests; it does not require anyone to make one.'],
    },
    {
      kind: 'rule',
      title: 'The Rule of Requests',
      body: ['Use a response promise when a single success would not cover the next request.'],
    },

    // Waiting without moving
    {
      kind: 'qa',
      id: 'f11',
      q: ['After `want(p1)`, the griddle is free. Could the model stay at that exact snapshot for one beat?'],
      a: ['Yes, a step that leaves the state unchanged is called a **stutter**. A behavior can stutter even if `next` does not name an explicit no-op action.'],
    },
    {
      kind: 'qa',
      id: 'f12',
      q: ['Why make room for a beat in which nothing changes?'],
      a: ['The kitchen model might be one part of a larger restaurant. A waiter can clear a table without changing any of the facts our kitchen model records.'],
    },
    {
      kind: 'qa',
      id: 'f12a',
      q: ['Is the waiting snapshot a deadlock just because we have decided to pause there?'],
      a: ['No, `enter(p1)` is enabled. A pause in a behavior does not mean that `next` has run out of successors.'],
    },
    {
      kind: 'qa',
      id: 'f13',
      q: ['Without a scheduling assumption, can a behavior repeat that pause forever?'],
      a: ['Yes, and `p1` then waits forever. The `unfair` check shows the initial snapshot, the request, and the instruction that the last state stutters forever.'],
    },
    {
      kind: 'qa',
      id: 'f13a',
      q: ['Why is the report more than just two snapshots?'],
      a: ['The ending specifies the rest of the behavior. Without it, the second snapshot might still be followed by `enter(p1)`.'],
    },
    {
      kind: 'law',
      title: 'The Law of Stuttering',
      body: ['A model may leave its state unchanged. Saying an action is ready does not by itself say when or whether it will run.'],
    },

    // A chance that never closes
    {
      kind: 'qa',
      id: 'f14',
      q: ['Imagine the griddle stays free and `p1` keeps waiting. What assumption would rule out ignoring that ready move forever?'],
      a: ['**Weak fairness**: if the action stays continuously enabled, it cannot be ignored forever. In this model we apply it to each diner’s `step(p)`.'],
    },
    {
      kind: 'qa',
      id: 'f14a',
      q: ['How do we write that assumption on diner `p`?'],
      a: ['Write `weakly_fair(fn(s: State) { s.step(p) })` in a fairness declaration. The closure names an action on a state, unlike the Boolean closures in `served`.'],
    },
    {
      kind: 'qa',
      id: 'f14b',
      q: ['Where does the `weak` model put this declaration, and how many diners does it cover?'],
      a: ['In `fairness`, with `all p: Proc` so that each diner gets a separate assumption.'],
      aCode: {
        look: 'editor',
        text: `fairness = [all p: Proc { weakly_fair(fn(s: State) { s.step(p) }) }];`,
      },
    },
    {
      kind: 'qa',
      id: 'f15',
      q: ['In the frozen wait after `want(p1)`, which of `p1`’s moves keeps `step(p1)` enabled?'],
      a: ['`enter(p1)`. Every snapshot shows `p1` waiting and the griddle free, so `weak` excludes that frozen continuation.'],
    },
    {
      kind: 'qa',
      id: 'f16',
      q: ['Does this assumption say that `p1` must enter before any other diner can request the griddle?'],
      a: ['No, it does not fix the next move or set a time limit. Try letting `p2` use the griddle first.'],
    },
    {
      kind: 'qa',
      id: 'f17',
      q: ['From `p1` waiting and `p2` idle, suppose `p2` requests the griddle. What happens to `p1`’s chance to enter?'],
      a: ['It stays open. Both are waiting, and making a request does not lock the griddle.'],
    },
    {
      kind: 'qa',
      id: 'f17a',
      q: ['Now let `p2` enter. Which facts change?'],
      a: ['`p2` is cooking and the griddle is locked. `p1` is still waiting.'],
    },
    {
      kind: 'qa',
      id: 'f18',
      q: ['Can `p1`’s `step` run now?'],
      a: ['No, its only candidate was `enter(p1)`, and the locked griddle disables it.'],
    },
    {
      kind: 'qa',
      id: 'f19',
      q: ['When `p2` leaves, which earlier snapshot returns?'],
      a: ['The one where `p1` is waiting, `p2` is idle, and the griddle is free. The same three moves by `p2` are possible again.'],
    },
    {
      kind: 'qa',
      id: 'f20',
      q: ['If `p2` repeats those three moves forever, does `p1` have a continuously enabled move from some point on?'],
      a: ['No, every visit by `p2` to `Critical` closes the chance. Weak fairness does not exclude this behavior.'],
    },
    {
      kind: 'qa',
      id: 'f20a',
      q: ['Does that loop also ignore `p2`’s weak-fairness assumption?'],
      a: ['No, `p2` takes steps throughout the loop. `p1` is the only diner who never gets a turn.'],
    },
    {
      kind: 'qa',
      id: 'f20b',
      q: ['How does the `weak` report show that `p1` never gets fed without printing infinitely many snapshots?'],
      a: ['It prints a prefix and a cycle. In the check, `leave(p2)` goes back to state two; following the cycle forever keeps `p1` waiting.'],
    },
    {
      kind: 'rule',
      title: 'The Rule of Weak Fairness',
      body: ['Weak fairness covers a move that stays enabled, not a move whose opportunity keeps closing.'],
    },

    // A chance that keeps returning
    {
      kind: 'qa',
      id: 'f21',
      q: ['In that loop, how often does `p1` get another chance to enter?'],
      a: ['Infinitely often. Each time `p2` leaves, `p1` can enter again, even though the chance will disappear when `p2` next enters.'],
    },
    {
      kind: 'qa',
      id: 'f22',
      q: ['What assumption forbids ignoring a move whose opportunity comes back infinitely often?'],
      a: ['**Strong fairness**. Use `strongly_fair(fn(s: State) { s.step(p) })` for each diner. A move cannot be passed over forever if it is enabled infinitely often.'],
    },
    {
      kind: 'qa',
      id: 'f22a',
      q: ['Once `p1` is waiting, could some other move by `p1` satisfy this assumption without letting `p1` cook?'],
      a: ['No, `enter(p1)` is the only part of `step(p1)` that can run while `p1` is waiting.'],
    },
    {
      kind: 'qa',
      id: 'f22b',
      q: ['What if `p2` keeps the griddle locked forever so that `p1` never gets another chance?'],
      a: ['That would leave `leave(p2)` continuously enabled but never taken. The fairness assumption on `p2` excludes that continuation too.'],
    },
    {
      kind: 'qa',
      id: 'f22c',
      q: ['So what happens when we run `strong` with the same lock actions?'],
      a: ['`served` now passes. The change is which infinite behaviors are admitted, not which snapshots or individual moves are reachable.'],
    },
    {
      kind: 'qa',
      id: 'f22d',
      q: ['Does the passing `strong` check give a maximum number of turns a diner can wait?'],
      a: ['No, strong fairness rules out an infinite wait in this model, not a long finite wait. A finite string of missed turns can still be followed by service.'],
    },
    {
      kind: 'qa',
      id: 'f23',
      q: ['Does passing `strong` prove the actual lock implementation gives every waiting diner a turn?'],
      a: ['No, it proves the claim for the model under strong fairness. The actual lock must follow those rules, and the real scheduler must meet the assumption. Running a thread often need not give it a turn while the lock is free.'],
    },
    {
      kind: 'qa',
      id: 'f24',
      q: ['If we cannot justify strong fairness, what might we change in the kitchen instead?'],
      a: ['We could give diners tickets and admit them in order. That changes the model’s actions, not just its assumptions; we would still need to check liveness under the assumptions the new design can justify.'],
    },
    {
      kind: 'rule',
      title: 'The Rule of Strong Fairness',
      body: ['An opportunity that recurs without end cannot be ignored forever under strong fairness. Check whether the real scheduler can make that promise.'],
    },
  ],
  files: [{ filename: 'lock_fair.spock', content: LOCK_FAIR }],
  checks: [
    {
      command: 'check',
      specFile: 'lock_fair.spock',
      model: 'two',
      expectExit: 0,
      expectContains: ['two: ok, 8 distinct states, depth 4 (15 generated'],
    },
    {
      command: 'check',
      specFile: 'lock_fair.spock',
      model: 'unfair',
      expectExit: 13,
      expectContains: [
        'temporal property State::served is violated',
        'then stutters forever:',
      ],
    },
    {
      command: 'check',
      specFile: 'lock_fair.spock',
      model: 'weak',
      expectExit: 13,
      expectContains: [
        'temporal property State::served is violated',
        'back to 2: State::leave(p2)',
      ],
    },
    {
      command: 'check',
      specFile: 'lock_fair.spock',
      model: 'strong',
      expectExit: 0,
      expectContains: ['strong: ok, 8 distinct states, depth 4 (15 generated'],
    },
  ],
};
