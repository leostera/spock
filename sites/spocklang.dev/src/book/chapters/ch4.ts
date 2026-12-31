import type { Chapter } from '../types.ts';

const POOL_SPEC = `// Workers take jobs from a pool: any job, or always the least one.

type Worker;

const JOBS: Nat;
type Job = 0..JOBS;

struct State {
    todo: Set<Job>,
    doing: Map<Worker, Option<Job>>,
    done: Set<Job>,
}

impl State {
    action init() -> State {
        State { todo: 0..JOBS, doing: { w -> None for w: Worker }, done: {} }
    }

    action take_any(self, w: Worker) -> State {
        require self.doing[w] == None;
        let j = one_of(self.todo);
        Self { ..self, todo: self.todo - {j}, doing: self.doing.update(w, Some(j)) }
    }

    action take_least(self, w: Worker) -> State {
        require self.doing[w] == None && self.todo.len() > 0;
        let j = choose j in self.todo { true };
        Self { ..self, todo: self.todo - {j}, doing: self.doing.update(w, Some(j)) }
    }

    action finish(self, w: Worker) -> State {
        require let Some(j) = self.doing[w];
        Self { ..self, doing: self.doing.update(w, None), done: self.done | {j} }
    }

    action any_job(self) -> State {
        any w: Worker { self.take_any(w), self.finish(w) }
    }

    action least_job(self) -> State {
        any w: Worker { self.take_least(w), self.finish(w) }
    }

    fn no_job_lost(self) -> Bool {
        all j: Job {
            j in self.todo || j in self.done || exists w: Worker { self.doing[w] == Some(j) }
        }
    }
}

model any_order {
    type Worker = {w1, w2};
    const JOBS = 3;
    init = State::init;
    next = State::any_job;
    invariants = [State::no_job_lost];
    deadlock = false;
}

model in_order {
    ..any_order;
    next = State::least_job;
}`;

const OOPS_SPEC = `// Two ways to ask a question that has no answer.

struct State {
    n: 0..=2,
    owner: Map<Int, Bool>,
}

impl State {
    action init() -> State {
        State { n: 0, owner: { 1 -> true } }
    }

    action next(self) -> State {
        require self.n < 2;
        Self { ..self, n: self.n + 1 }
    }

    fn average_is_small(self) -> Bool {
        10 / self.n < 20
    }

    fn two_is_owned(self) -> Bool {
        self.owner[2]
    }
}

model divide {
    init = State::init;
    next = State::next;
    invariants = [State::average_is_small];
    deadlock = false;
}

model lookup {
    ..divide;
    invariants = [State::two_is_owned];
}`;

const ASK_SPEC = `// A Boolean question written with the step chooser, \`any\`.

struct State {
    todo: Set<Int>,
}

impl State {
    action init() -> State {
        State { todo: {0, 1, 2} }
    }

    action next(self) -> State {
        Self { ..self }
    }

    fn has_late_card(self) -> Bool {
        any j in self.todo { j > 1 }
    }
}

model ask {
    init = State::init;
    next = State::next;
    invariants = [State::has_late_card];
}`;

const GUARDED_SPEC = `// Guard every partial operation on the left before running it.

struct State {
    n: 0..=2,
    owner: Map<Int, Bool>,
}

impl State {
    action init() -> State {
        State { n: 0, owner: { 1 -> true } }
    }

    action next(self) -> State {
        require self.n < 2;
        Self { ..self, n: self.n + 1 }
    }

    fn safe_average(self) -> Bool {
        self.n == 0 || 10 / self.n < 20
    }

    fn safe_owner(self) -> Bool {
        2 in self.owner.keys() ==> self.owner[2]
    }
}

model guarded {
    init = State::init;
    next = State::next;
    invariants = [State::safe_average, State::safe_owner];
    deadlock = false;
}`;

export const ch4: Chapter = {
  number: 4,
  slug: '4-pockets-and-pitfalls',
  title: 'Questions With No Answer',
  subtitle: 'Set, all, exists, Option, Map, one_of, choose, and well-definedness (wd)',
  summary:
    'Meet finite sets, quantifiers, Option, maps, map sizes, one_of vs choose, and why Typed TLA treats division by zero, missing map keys, and empty choose as loud well-definedness errors.',
  blocks: [
    // Cards in a pile
    {
      kind: 'qa',
      id: 'f1',
      q: ['Three job cards say `0`, `1`, and `2`. How can we write the collection without saying which card is on top?'],
      a: ['Write `{0, 1, 2}`. A `Set<Int>` records which integers are present, not their positions.'],
    },
    {
      kind: 'qa',
      id: 'f2',
      q: ['If we shuffle the cards, or put another card marked `1` in the pile, has the set changed?'],
      a: ['No, `{1, 2, 1}` and `{2, 1}` describe the same set. To count two jobs separately, give them distinct identifiers.'],
    },
    {
      kind: 'qa',
      id: 'f3',
      q: ['How can we ask whether card `2` is still in the pile?'],
      a: ['Write `2 in {0, 1, 2}`. The membership test is true.'],
    },
    {
      kind: 'qa',
      id: 'f4',
      q: ['Can we put a lamp marked `Off` in this set of job numbers?'],
      a: ['No, its elements all have one type. The set of job numbers does not mix integers with lamp states.'],
    },
    {
      kind: 'qa',
      id: 'f5',
      q: ['If a worker takes card `1`, which set is left?'],
      a: ['`{0, 2}`. Write `{0, 1, 2} - {1}`. Set difference removes the elements of the right set, so write the singleton `{1}` rather than the integer `1`.'],
    },
    {
      kind: 'qa',
      id: 'f6',
      q: ['Two desk trays hold `{0, 1}` and `{1, 2}`. Which jobs appear in at least one tray?'],
      a: ['`{0, 1, 2}`. The union operator, `|`, combines the contents without counting `1` twice.'],
    },
    {
      kind: 'qa',
      id: 'f7',
      q: ['Which jobs appear in both trays?'],
      a: ['Just `{1}`. Write `{0, 1} & {1, 2}` for their intersection.'],
    },
    {
      kind: 'qa',
      id: 'f8',
      q: ['Are all the cards from the first tray in the combined pile?'],
      a: ['Yes, write `{0, 1} <= {0, 1, 2}`. For sets, `<=` means subset, not a comparison of counts.'],
    },
    {
      kind: 'qa',
      id: 'f9',
      q: ['How many cards are in the combined set?'],
      a: ['Three. The expression `{0, 1, 2}.len()` counts its distinct elements.'],
    },
    {
      kind: 'qa',
      id: 'f10',
      q: ['If we write `{1 + 1}` in an expression, how many elements are in it?'],
      a: ['One, the integer `2`. These braces build a singleton. Use parentheses if you only want to group the sum.'],
    },
    {
      kind: 'qa',
      id: 'f10a',
      q: ['When we write `done: {}` in a state whose `done` field has type `Set<Job>`, how does Spock know what sort of set it is?'],
      a: ['The field supplies the type. The empty set itself has no element from which to learn the type.'],
    },
    {
      kind: 'rule',
      title: 'The Rule of Sets',
      body: ['Use a set when being present matters but position and repetition do not.'],
    },

    // Checking a whole pile
    {
      kind: 'qa',
      id: 'f11',
      q: ['Each job card must have a number smaller than three. How can we make the same test for each card without listing the tests one by one?'],
      a: ['Use `all`. Read the example as: for each `j` in this set, test `j < 3`.'],
      aCode: {
        look: 'editor',
        text: `all j in {0, 1, 2} { j < 3 }`,
      },
    },
    {
      kind: 'qa',
      id: 'f12',
      q: ['What does `j` stand for when the test reaches card `2`?'],
      a: ['Just `2` for that test. The name after `all` binds the current element inside the braces that contain the test.'],
    },
    {
      kind: 'qa',
      id: 'f13',
      q: ['What happens if we use `{0, 3, 4}` instead?'],
      a: ['The answer is false. Card `3` alone breaks the promise; one counterexample is enough.'],
    },
    {
      kind: 'qa',
      id: 'f14',
      q: ['If the typed set `todo` is empty, does `all j in todo { j < 3 }` fail?'],
      a: ['No, there is no card that breaks the promise. The result is true even though the body is never evaluated.'],
    },
    {
      kind: 'qa',
      id: 'f15',
      q: ['How would we ask whether there is a card numbered greater than one?'],
      a: ['Use `exists`. It asks whether at least one element makes the test true.'],
      aCode: {
        look: 'editor',
        text: `exists j in {0, 1, 2} { j > 1 }`,
      },
    },
    {
      kind: 'qa',
      id: 'f16',
      q: ['Does `exists` hand the worker a card?'],
      a: ['No, it returns a `Bool` and leaves the pile alone. `any` in an action describes possible steps instead.'],
    },
    {
      kind: 'qa',
      id: 'f16a',
      q: ['Could we write `any j in self.todo { j > 1 }` inside a `fn` and get the same `Bool`?'],
      a: [
        'Not with Spock main. It rejects that spelling: “`any` chooses steps, in an action; for a Boolean quantifier write `exists x: T { .. }`”.',
        'Published 0.13.0 has no `exists`; there, the Boolean question is spelled with `any`.',
      ],
    },
    {
      kind: 'qa',
      id: 'f17',
      q: ['If only card `0` remains, does that test succeed?'],
      a: ['No, the pile is not empty, but none of its elements qualifies.'],
    },
    {
      kind: 'qa',
      id: 'f18',
      q: ['What happens to the same `exists` test when there are no cards?'],
      a: ['It returns false. There is no element that could make the test true.'],
    },
    {
      kind: 'qa',
      id: 'f18a',
      q: ['Could we ask about every job number rather than every card in `todo`?'],
      a: ['Yes, `all j: Job { ... }` ranges over the finite type `Job`. It includes jobs absent from `todo`, such as those already taken.'],
    },
    {
      kind: 'rule',
      title: 'The Rule of Empty Quantifiers',
      body: ['An empty collection has no counterexample to an `all` test and no witness for an `exists` test.'],
    },

    // A slot for each worker
    {
      kind: 'qa',
      id: 'f19',
      q: ['Worker `w1` is idle and `w2` holds job `0`. Why not use zero to mean the slot is empty?'],
      a: ['Zero is already a job number. Use `Option<Job>`: `None` means idle, and `Some(0)` means job zero is in the slot.'],
    },
    {
      kind: 'qa',
      id: 'f20',
      q: ['If `Job` has three values, how many values fit in one worker’s slot?'],
      a: ['Four. There is one `None`, and one `Some(j)` for each of the three jobs.'],
    },
    {
      kind: 'qa',
      id: 'f24',
      q: ['How can we write down which slot belongs to which worker?'],
      a: ['Use a `Map<Worker, Option<Job>>`. Each entry pairs a worker key with a slot value; `w1 -> None` records that `w1` is idle.'],
    },
    {
      kind: 'qa',
      id: 'f25',
      q: ['How do we give every worker an idle slot at the start?'],
      a: ['Write a map comprehension. For each `w` in the type `Worker` it puts the entry `w -> None` into the map.'],
      aCode: {
        look: 'editor',
        text: `{ w -> None for w: Worker }`,
      },
    },
    {
      kind: 'qa',
      id: 'f26',
      q: ['If `m` is `{w1 -> None, w2 -> Some(0)}`, what does `m[w2]` read?'],
      a: ['`Some(0)`. Square brackets look up the value at a key in a map.'],
    },
    {
      kind: 'qa',
      id: 'f27',
      q: ['Is `w1` a key in `m` even though its slot is idle?'],
      a: ['Yes, `m.keys()` is `{w1, w2}`. A key whose value is `None` is not an absent key.'],
    },
    {
      kind: 'qa',
      id: 'f28',
      q: ['How does the worker who takes job `2` get a new map with that slot filled?'],
      a: ['`m.update(w1, Some(2))` returns the map with that entry replaced. The original map and `w2`’s entry are unchanged.'],
    },
    {
      kind: 'qa',
      id: 'f29',
      q: ['If both workers must have a slot, how many maps can they make with four possible slot values each?'],
      a: ['Sixteen. Pair any of the four values at `w1` with any of the four at `w2`; we are counting maps, not just reachable assignments.'],
    },
    {
      kind: 'qa',
      id: 'f30',
      q: ['Does the map type by itself insist that both workers are keys?'],
      a: ['No, a map may omit a worker. The pool initializes every key and only replaces values, so this model keeps both keys throughout.'],
    },
    {
      kind: 'qa',
      id: 'f31',
      q: ['How many maps could we write if we let either worker’s key be absent as well?'],
      a: ['Twenty-five. Each key can be absent or have one of the four slot values. For this count, absence and an entry mapped to `None` are different.'],
    },
    {
      kind: 'rule',
      title: 'The Third Rule of Type Sizes',
      body: ['For a total map, multiply the number of value choices once per key. For a partial map, count absence as one more choice per key.'],
    },
    {
      kind: 'qa',
      id: 'f21',
      q: ['Can a worker finish a job only when the slot contains one, and also learn which job to finish?'],
      a: ['Yes, `require let` tests a pattern and binds the contents if it matches.'],
      aCode: {
        look: 'editor',
        text: `require let Some(j) = self.doing[w];`,
      },
    },
    {
      kind: 'qa',
      id: 'f22',
      q: ['What happens to that action if `self.doing[w]` is `None`?'],
      a: ['It yields no successor. The lookup succeeded, but the value did not match `Some(j)`.'],
    },
    {
      kind: 'qa',
      id: 'f23',
      q: ['What if the lookup returns `Some(2)`?'],
      a: ['The action continues with `j` bound to `2`. It can clear the slot and add `2` to `done`.'],
    },

    // Two ways of taking a card
    {
      kind: 'qa',
      id: 'f32',
      q: ['When an idle worker faces three job cards, how can we allow them to take whichever one they like?'],
      a: ['In the action, use `let j = one_of(self.todo);`. The rest of the action runs as a separate branch for each job.'],
    },
    {
      kind: 'qa',
      id: 'f32a',
      q: ['If the branch takes card `1`, how does the model record it leaving the pile?'],
      a: ['The action removes `{1}` from `todo` and writes `Some(1)` into the worker’s slot in the same step.'],
    },
    {
      kind: 'qa',
      id: 'f33',
      q: ['What happens to that action when `todo` has no cards?'],
      a: ['`one_of` yields no branches. There is no move in which a worker takes a job from an empty pile.'],
    },
    {
      kind: 'qa',
      id: 'f34',
      q: ['What if the rule is to take the smallest numbered card that meets a condition?'],
      a: ['Use `choose`. It is an expression that returns one value: the first match in Spock’s value order, which is numerical order here.'],
      aCode: {
        look: 'editor',
        text: `choose j in {3, 1, 2} { j > 1 }`,
      },
    },
    {
      kind: 'qa',
      id: 'f35',
      q: ['Which value does the example return?'],
      a: ['`2`. Both `2` and `3` qualify, but `2` is smaller. The order in which the set was written does not matter.'],
    },
    {
      kind: 'qa',
      id: 'f36',
      q: ['If every card qualifies, what does changing the test to `true` do?'],
      a: ['It picks the least card in the whole pile. That is the rule in `take_least`.'],
    },
    {
      kind: 'qa',
      id: 'f36a',
      q: ['Does choosing the least card also decide which worker gets it?'],
      a: ['No, the outer action still lets either enabled worker act. Only the choice of job inside that worker’s action has narrowed.'],
    },
    {
      kind: 'qa',
      id: 'f36aa',
      q: ['How does one `any` offer every worker both taking and finishing?'],
      a: [
        'List both steps as arms of one binder. For each worker, every enabled arm is a possible step from the same state.',
        'Spock main also accepts the nested spelling, `any w: Worker { any { .. } }`, and `spock fmt` rewrites it to this flat one.',
      ],
      aCode: {
        look: 'editor',
        text: `action least_job(self) -> State {
    any w: Worker { self.take_least(w), self.finish(w) }
}`,
      },
    },
    {
      kind: 'qa',
      id: 'f36b',
      q: ['What difference does that narrowing make in the two-worker, three-job pool?'],
      a: ['`any_order` visits 44 distinct states; `in_order` visits 22. Those are measured counts for this model, not a general rule that `choose` halves a search.'],
    },
    {
      kind: 'qa',
      id: 'f36c',
      q: ['What promise do both versions check about a card that is no longer in `todo`?'],
      a: ['`no_job_lost` asks whether every job is waiting in the pile, finished, or in some worker’s slot. It checks that none disappear, not that a particular one finishes first.'],
    },
    {
      kind: 'law',
      title: 'The Law of Choice',
      body: ['Use `one_of` to describe every allowed pick. Use `choose` when the policy makes one pick according to Spock’s order.'],
    },

    // When asking is the mistake
    {
      kind: 'qa',
      id: 'f37',
      q: ['If the pile is empty, can `choose` hand us a card just as `one_of` can leave the action disabled?'],
      a: ['No, `choose` needs a value. With no match it reports an evaluation error; it does not return `None` or disable the action.'],
    },
    {
      kind: 'qa',
      id: 'f37a',
      q: ['If the pile is `{0}` and the test is `j > 2`, does checking that the pile is nonempty protect `choose`?'],
      a: ['No, that test still has no match. For a filtered choice, first establish that at least one element meets the same condition.'],
    },
    {
      kind: 'qa',
      id: 'f37b',
      q: ['Why is `self.todo.len() > 0` a sufficient guard in `take_least`?'],
      a: ['Its `choose` test is `true`. A nonempty pile therefore contains a match, and the guard stops the action before evaluation when the pile is empty.'],
    },
    {
      kind: 'qa',
      id: 'f38',
      q: ['If ten biscuits are split equally between two plates, how many go on each plate?'],
      a: ['Five. Here both the question and the answer make sense.'],
    },
    {
      kind: 'qa',
      id: 'f39',
      q: ['What if there are zero plates and we ask for `10 / 0`?'],
      a: ['There is no result. Spock reports division by zero instead of inventing one.'],
    },
    {
      kind: 'qa',
      id: 'f40',
      q: ['If `owner` is `{1 -> true}`, what does `owner[1]` say?'],
      a: ['`true`. The key is present, and its stored value is true.'],
    },
    {
      kind: 'qa',
      id: 'f41',
      q: ['Does `owner[2]` say false because only card `1` is listed?'],
      a: ['No, lookup has no value at key `2`. To ask whether the key exists, use `2 in owner.keys()`.'],
    },
    {
      kind: 'qa',
      id: 'f41a',
      q: ['Is a question with no answer the same as an invariant that evaluates to false?'],
      a: ['No, a false invariant refutes the promise at that state. An ill-defined expression prevents the checker from even getting a Boolean verdict there.'],
    },
    {
      kind: 'qa',
      id: 'f42',
      q: ['How can we test that the average is small only when there are plates?'],
      a: ['Put `self.n == 0` first in `self.n == 0 || 10 / self.n < 20`. Read `||` as “or”: when the left side is true, the answer is already true and no division takes place.'],
    },
    {
      kind: 'qa',
      id: 'f43',
      q: ['Would `10 / self.n < 20 || self.n == 0` protect the division too?'],
      a: ['No, it tries the division before looking at the right side. The guard needs to come first.'],
    },
    {
      kind: 'qa',
      id: 'f43a',
      q: ['How can we say that if card `2` is listed, its stored flag must be true?'],
      a: ['Write `2 in self.owner.keys() ==> self.owner[2]`. If membership is false, the implication is true without doing the lookup.'],
    },
    {
      kind: 'qa',
      id: 'f43b',
      q: ['If we instead want the card to be present and have a true flag, what changes?'],
      a: ['Use `2 in self.owner.keys() && self.owner[2]`. Read `&&` as “and”: a missing card makes the statement false, and still skips the lookup.'],
    },
    {
      kind: 'qa',
      id: 'f43c',
      q: ['What should we learn from the `divide`, `lookup`, and `guarded` checks?'],
      a: ['The first two stop with errors. The guarded model checks different promises: the arithmetic is asked only for a nonzero count and the flag is required only for a present key.'],
    },
    {
      kind: 'law',
      title: 'The Law of Well-Definedness',
      body: ['Before asking for a value, establish that the operation has an answer. Put the test where it runs before the operation.'],
    },
  ],
  files: [
    { filename: 'pool.spock', content: POOL_SPEC },
    { filename: 'oops.spock', content: OOPS_SPEC },
    { filename: 'ask.spock', content: ASK_SPEC },
    { filename: 'guarded.spock', content: GUARDED_SPEC },
  ],
  checks: [
    {
      command: 'check',
      specFile: 'pool.spock',
      model: 'any_order',
      expectExit: 0,
      expectContains: ['any_order: ok, 44 distinct states, depth 7 (97 generated'],
    },
    {
      command: 'check',
      specFile: 'pool.spock',
      model: 'in_order',
      expectExit: 0,
      expectContains: ['in_order: ok, 22 distinct states, depth 7 (37 generated'],
    },
    {
      command: 'check',
      specFile: 'oops.spock',
      model: 'divide',
      expectExit: 150,
      expectContains: ['division by zero'],
    },
    {
      command: 'check',
      specFile: 'oops.spock',
      model: 'lookup',
      expectExit: 150,
      expectContains: ["the key isn't in the map"],
    },
    {
      command: 'check',
      specFile: 'ask.spock',
      model: 'ask',
      expectExit: 150,
      expectContains: [
        '`any` chooses steps, in an action; for a Boolean quantifier write `exists x: T { .. }`',
      ],
    },
    {
      command: 'check',
      specFile: 'guarded.spock',
      expectExit: 0,
      expectContains: ['guarded: ok, 3 distinct states, depth 3 (3 generated'],
    },
  ],
};
