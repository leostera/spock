import type { Chapter } from '../types.ts';

const LOCK_TRACE_SPEC = `// The atomic lock we will check real execution logs against.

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

    action next(self) -> State {
        any p: Proc { self.want(p), self.enter(p), self.leave(p) }
    }

    fn mutual_exclusion(self) -> Bool {
        all p: Proc, q: Proc {
            self.pc[p] == Critical && self.pc[q] == Critical ==> p == q
        }
    }
}

model two {
    type Proc = {p1, p2};
    init = State::init;
    next = State::next;
    invariants = [State::mutual_exclusion];
}`;

const GOOD_TRACE = `{"state":{"locked":false}}
{"action":"want","args":["p1"],"state":{"pc[p1]":"Waiting"}}
{"action":"enter","args":["p1"],"state":{"locked":true}}`;

const FULL_TRACE = `{"state":{"locked":false}}
{"action":"want","args":["p1"],"state":{"pc[p1]":"Waiting"}}
{"action":"enter","args":["p1"],"state":{"locked":true}}
{"action":"leave","args":["p1"],"state":{"locked":false}}`;

const BAD_TRACE = `{"state":{"locked":false}}
{"action":"want","args":["p1"],"state":{"pc[p1]":"Waiting"}}
{"action":"want","args":["p2"],"state":{"pc[p2]":"Waiting"}}
{"action":"enter","args":["p1"],"state":{"locked":true}}
{"action":"enter","args":["p2"],"state":{"locked":true}}`;

export const ch8: Chapter = {
  number: 8,
  slug: '8-when-the-rubber-meets-the-spec',
  title: 'When the Rubber Meets the Spec',
  subtitle: 'trace conformance, partial observations, coverage, and test hooks',
  summary:
    'Replay a lock’s recorded steps against its model, find the first line it cannot explain, and learn what a passing trace does and does not tell you.',
  blocks: [
    // --- Read a lock trace ---
    {
      kind: 'qa',
      id: 'f1',
      q: ['Ada asks for the lock, then enters. What would we want her implementation to record?'],
      a: [
        'That the lock started free, that Ada asked for it, and that it was held when she entered. Call Ada `p1` and Bob `p2`.',
      ],
    },
    {
      kind: 'qa',
      id: 'f12',
      q: ['What does the starting observation look like on disk?'],
      a: [
        'Save a JSON object on its own line. The `state` object holds the fields we saw at the start.',
      ],
      aCode: {
        look: 'editor',
        text: `{"state":{"locked":false}}`,
      },
    },
    {
      kind: 'qa',
      id: 'f13',
      q: ['How do we say that `p1` asked for the lock?'],
      a: [
        'Name the step with `action`, and put its arguments, excluding `self`, in the `args` array. Here `"p1"` is JSON for the model atom `p1`.',
      ],
    },
    {
      kind: 'qa',
      id: 'f14',
      q: ['When is the `state` on a step line observed?'],
      a: [
        'After the step. On the `want` line, we want to see Ada waiting, not the `Idle` state she just left.',
      ],
    },
    {
      kind: 'qa',
      id: 'f4',
      q: ['How do we record only Ada’s entry in the `pc` map?'],
      a: [
        'Use `"pc[p1]"` as a key inside `state`. `pc` holds each process’s place in the protocol; `"Waiting"` names the model case we observed.',
      ],
      aCode: {
        look: 'editor',
        text: `{"action":"want","args":["p1"],"state":{"pc[p1]":"Waiting"}}`,
      },
    },
    {
      kind: 'qa',
      id: 'f2',
      q: ['What do all three observations look like together?'],
      a: [
        'This is `good.jsonl`. JSON Lines means one JSON object per line, not one array around the file.',
      ],
      aCode: {
        look: 'editor',
        text: GOOD_TRACE,
      },
    },
    {
      kind: 'qa',
      id: 'f3',
      q: ['The first line never mentions `pc`. Does it say the map is empty?'],
      a: [
        'No. It makes no claim about `pc`. The model still initializes both processes to `Idle`.',
      ],
    },
    {
      kind: 'qa',
      id: 'f15',
      q: ['Does observing `pc[p1]` also tell us Bob’s place in the protocol?'],
      a: [
        'No. It constrains Ada’s entry, not the rest of the map.',
      ],
    },
    {
      kind: 'qa',
      id: 'f16',
      q: ['Why doesn’t the `enter` line have to repeat that Ada was waiting?'],
      a: [
        'The model carries its state forward across the lines. The previous `want` step put Ada in `Waiting`; `enter` can now move her to `Critical`.',
      ],
    },
    {
      kind: 'qa',
      id: 'f17',
      q: ['How do we check these lines against the lock spec?'],
      a: [
        'Run `spock trace` with the spec file first and the trace file second. `--model two` selects the model with Ada and Bob.',
      ],
      aCode: {
        look: 'terminal',
        text: `$ spock trace lock_trace.spock good.jsonl --model two`,
      },
    },
    {
      kind: 'qa',
      id: 'f18',
      q: ['What does the native checker say about this file?'],
      a: [
        'It finds a behavior matching all three observations.',
      ],
      aCode: {
        look: 'terminal',
        title: 'Native output, excerpt',
        text: `two: ok, a behavior matches all 3 states of good.jsonl`,
      },
    },

    // --- Find the first line the model cannot explain ---
    {
      kind: 'qa',
      id: 'f6',
      q: ['Now both Ada and Bob ask for the lock. Ada enters first. What must be true before Bob can enter?'],
      a: [
        'Bob must be waiting, and the lock must be free. In `bad.jsonl`, Ada has not left by the time Bob enters.',
      ],
      aCode: {
        look: 'editor',
        text: BAD_TRACE,
      },
    },
    {
      kind: 'qa',
      id: 'f19',
      q: ['Why isn’t Bob’s `want` on line 3 the problem?'],
      a: [
        'Asking puts Bob in `Waiting`; it does not acquire the lock. Both processes may wait at once.',
      ],
    },
    {
      kind: 'qa',
      id: 'f20',
      q: ['Where does the native checker stop matching?'],
      a: [
        'At line 5. Bob is waiting, but Ada’s `enter` left `locked` true. Matching the Boolean alone does not make Bob’s action legal.',
      ],
      aCode: {
        look: 'terminal',
        title: 'Native output, excerpt',
        text: `error: no behavior of two matches line 5 of bad.jsonl
the spec's State::enter(p2) isn't enabled`,
      },
    },
    {
      kind: 'qa',
      id: 'f21',
      q: ['What does the checker show for lines 1–4?'],
      a: [
        'A behavior that matches them. It is a witness for the prefix, not a claim that every unlogged field was measured.',
      ],
    },
    {
      kind: 'qa',
      id: 'f22',
      q: ['What does exit status `14` tell a CI job?'],
      a: [
        'The trace diverged: no permitted model behavior matches through the reported line. It does not identify whether the application, the model, or the recording is wrong.',
      ],
    },
    {
      kind: 'qa',
      id: 'f23',
      q: ['What would you check before fixing the implementation?'],
      a: [
        'Look for Ada’s missing `leave`, a mislabelled action, or events recorded out of order. If the log and model are right, investigate how Bob entered while the lock was held.',
      ],
    },
    {
      kind: 'qa',
      id: 'f24',
      q: ['Would logging Ada’s step after releasing the lock preserve the order?'],
      a: [
        'Not necessarily. Another thread can take its step and log first. Capture the observation at the boundary that orders the steps, under the same lock in this example.',
      ],
    },

    // --- Ask what the observations leave open ---
    {
      kind: 'qa',
      id: 'f25',
      q: ['If an unnamed line after the initial state only says `locked: false`, must nobody have moved?'],
      a: [
        'No. Ada or Bob could have asked for the lock without acquiring it. If nothing moved, the unchanged state fits too.',
      ],
    },
    {
      kind: 'qa',
      id: 'f26',
      q: ['What do we call an unchanged step?'],
      a: [
        'A **stutter**. An observation with no action name can match a permitted step or a stutter.',
      ],
    },
    {
      kind: 'qa',
      id: 'f27',
      q: ['Could that line be a stutter if it explicitly named `want`?'],
      a: [
        'No. Once the line names an action, it must match a step with that name.',
      ],
    },
    {
      kind: 'qa',
      id: 'f28',
      q: ['What if that `want` line has no `args`?'],
      a: [
        'Then the line does not tell us which process asked. If both can ask, either step can match. This differs from an explicit empty array, which supplies the wrong number of arguments for `want`.',
      ],
    },
    {
      kind: 'qa',
      id: 'f5',
      q: ['What must the checker carry forward after an ambiguous line?'],
      a: [
        'Every possible current model state consistent with the prefix. That set is called the **frontier**. Picking just one could throw away the state that explains the next line.',
      ],
    },
    {
      kind: 'qa',
      id: 'f29',
      q: ['Suppose the unnamed line could have been Ada’s `want`, Bob’s `want`, or a stutter. The next line names `enter(p1)`. Which possibility remains?'],
      a: [
        'Only Ada’s `want` put `p1` in `Waiting`. The next line rules out the other explanations.',
      ],
    },
    {
      kind: 'qa',
      id: 'f30',
      q: ['Does a successful match tell us which explanation occurred when two still fit?'],
      a: [
        'No. A matching behavior shows one explanation is possible. It cannot recover a fact the trace did not distinguish.',
      ],
    },
    {
      kind: 'qa',
      id: 'f31',
      q: ['A sensor records its initial state and a publication, but not the internal `sample` that fills its buffer. How can its model allow this?'],
      a: [
        'List the internal action in the model’s `hidden` setting. Between observations, the checker can take zero or more steps from that list.',
      ],
      aCode: {
        look: 'editor',
        text: `hidden = [State::sample];`,
      },
    },
    {
      kind: 'qa',
      id: 'f32',
      q: ['Should you put `leave` in `hidden` to make the bad lock trace pass?'],
      a: [
        'Not just to make the test pass. That changes the question: the model could now explain Bob’s entry by inserting a departure the log did not show.',
      ],
    },
    {
      kind: 'qa',
      id: 'f33',
      q: ['Does `hidden` automatically account for dropped or sampled log lines?'],
      a: [
        'No. It names model steps that may go unobserved by design. A lost required observation leaves missing evidence; do not use `hidden` to disguise it.',
      ],
    },
    {
      kind: 'law',
      title: 'The Law of the Witness',
      body: [
        'A match says that some finite model behavior fits the observations in order. It does not say which behavior occurred, what happened beyond the log, or what every run will do.',
      ],
    },
    {
      kind: 'qa',
      id: 'f34',
      q: ['If `good.jsonl` ends while Ada is still inside, should trace checking require her to leave?'],
      a: [
        'No. End of file ends our observations. It is not a claim that the application terminated, released the lock, or will ever release it.',
      ],
    },
    {
      kind: 'qa',
      id: 'f35',
      q: ['Does checking these three lines replace `spock check` on the lock model?'],
      a: [
        'No. Model checking asks about the model’s reachable behaviors; trace checking asks about this recorded history. Neither checks the unobserved runs of the implementation.',
      ],
    },
    {
      kind: 'qa',
      id: 'f36',
      q: ['What if the trace checker finds an invariant violation on a candidate consistent with partial observations?'],
      a: [
        'Read the witness as a compatible unsafe prefix. The omitted fields may keep you from knowing whether the application itself took that prefix.',
      ],
    },
    {
      kind: 'qa',
      id: 'f37',
      q: ['Can a search limit count as a divergence?'],
      a: [
        'No. For example, `--max-states` can stop a check whose frontier is too large. An unfinished check does not show that every candidate failed.',
      ],
    },

    // --- Choose what a test must exercise ---
    {
      kind: 'qa',
      id: 'f7',
      q: ['Could a test that records only the initial state pass trace conformance?'],
      a: [
        'Yes, if the initial observation matches. It need not exercise a single step.',
      ],
    },
    {
      kind: 'qa',
      id: 'f8',
      q: ['How do we make this lock test require all three step actions?'],
      a: [
        'Add `--require-all-actions`. A conforming trace can now fail the separate coverage gate.',
      ],
      aCode: {
        look: 'terminal',
        text: `$ spock trace lock_trace.spock good.jsonl --model two --require-all-actions`,
      },
    },
    {
      kind: 'qa',
      id: 'f38',
      q: ['Which action does `good.jsonl` miss?'],
      a: [
        '`State::leave`. The checker can match every line and still exit `16` for coverage.',
      ],
      aCode: {
        look: 'terminal',
        title: 'Native output, excerpt',
        text: `error: trace coverage failed:
  actions covered 2/3: missing State::leave`,
      },
    },
    {
      kind: 'qa',
      id: 'f39',
      q: ['What observation makes `full.jsonl` satisfy that gate?'],
      a: [
        'It adds `leave(p1)` with `locked: false`. Ada’s entry enabled her departure; now the witness includes all three actions.',
      ],
      aCode: {
        look: 'editor',
        text: FULL_TRACE,
      },
    },
    {
      kind: 'qa',
      id: 'f40',
      q: ['What does checking the longer file look like?'],
      a: [
        'Use the same gate on `full.jsonl`; trace conformance and coverage both pass.',
      ],
      aCode: {
        look: 'terminal',
        text: `$ spock trace lock_trace.spock full.jsonl --model two --require-all-actions`,
      },
    },
    {
      kind: 'qa',
      id: 'f41',
      q: ['Why isn’t `State::next` a fourth action we need to cover?'],
      a: [
        'It chooses among steps. This model’s step names are the leaf actions `want`, `enter`, and `leave`.',
      ],
    },
    {
      kind: 'qa',
      id: 'f42',
      q: ['Must a covered action have been named in the input?'],
      a: [
        'No. The native action gate counts steps in the matching behavior the checker returns. To know what the implementation reported taking, record the action and its arguments.',
      ],
    },
    {
      kind: 'qa',
      id: 'f43',
      q: ['Does `want(p1)` plus the action gate require that Bob also ask?'],
      a: [
        'No. Coverage counts action names, not all argument values or schedules. Add a separate test where Bob asks or contends.',
      ],
    },
    {
      kind: 'qa',
      id: 'f44',
      q: ['How do we require that observations mention the model’s fields?'],
      a: [
        'Use `--require-all-fields`. It checks that each reported field path was observed at least once across the input, not that it appeared on every line.',
      ],
    },
    {
      kind: 'qa',
      id: 'f45',
      q: ['If the field gate counts `pc` as observed, did we see the whole map?'],
      a: [
        'Not necessarily. `pc[p1]` is an observation of `pc` and leaves `pc[p2]` open. Look at the recorded values before inferring what the test measured.',
      ],
    },
    {
      kind: 'qa',
      id: 'f46',
      q: ['What does `--max-stutters 0` require?'],
      a: [
        'After the initial state, each step in the matching behavior must have an action. An unnamed observation can still match a named action. A named action that leaves the state unchanged counts as that action, not as a stutter for this gate.',
      ],
    },

    // --- Keep missing and broken values apart ---
    {
      kind: 'qa',
      id: 'f9',
      q: ['What JSON does `JSON.stringify({ count: NaN, locked: undefined })` produce?'],
      a: [
        '`{"count":null}`. `NaN` becomes `null`, and the `locked` key disappears.',
      ],
    },
    {
      kind: 'qa',
      id: 'f10',
      q: ['Can we fix a broken Boolean by writing `{"state":{"locked":null}}`?'],
      a: [
        'No. The native reader rejects `null` for a field of type `Bool`. Omit `locked` only if the test really did not observe it.',
      ],
    },
    {
      kind: 'qa',
      id: 'f47',
      q: ['When can a state field legitimately be `null`?'],
      a: [
        'When its type is `Option<T>`, which allows either a value of type `T` or `None`. In that field, JSON `null` means `None`, not an unknown value.',
      ],
    },
    {
      kind: 'qa',
      id: 'f48',
      q: ['Can Spock spot an `undefined` key after `JSON.stringify` has removed it?'],
      a: [
        'No. It receives the same bytes as an intentionally omitted key. Validate runtime values before turning them into JSON.',
      ],
    },
    {
      kind: 'qa',
      id: 'f49',
      q: ['What does the `vitest-spock` recorder reject before serializing observed values?'],
      a: [
        'It rejects values such as `undefined`, `NaN`, and infinities in supplied state fields. Deliberately omit a field to leave it unobserved.',
      ],
    },

    // --- Bring one application run into the test ---
    {
      kind: 'qa',
      id: 'f11',
      q: ['Do Rust services that already emit suitable `tracing` events need to link Spock into production?'],
      a: [
        'No. Add the collector to the test crate’s dev dependencies. The application can continue emitting ordinary `tracing` events.',
      ],
      aCode: {
        look: 'editor',
        text: `[dev-dependencies]
spock_trace = { version = "0.17", features = ["tracing"] }`,
      },
    },
    {
      kind: 'qa',
      id: 'f50',
      q: ['What makes an existing application log suitable for this test?'],
      a: [
        'It must supply an initial observation and correctly ordered semantic steps. Configure the collector or a mapping for your event fields; it cannot infer step boundaries from arbitrary log messages.',
      ],
    },
    {
      kind: 'qa',
      id: 'f51',
      q: ['How do you capture matching `tracing` events on the Rust test thread?'],
      a: [
        '`capture()` installs a scoped collector. Run your application scenario between capture and `check`; `Some("two")` selects the same model as `--model two`.',
      ],
      aCode: {
        look: 'editor',
        text: `let run = spock_trace::tracing::capture();
exercise_lock_scenario(); // Your application test driver.
run.check("lock_trace.spock", Some("two")).unwrap();`,
      },
    },
    {
      kind: 'qa',
      id: 'f52',
      q: ['Will a thread-local capture include events emitted on a spawned worker thread?'],
      a: [
        'Not by default. Use `capture_global()` for a scenario that emits across threads and isolate or filter test traffic so it cannot be mistaken for steps of this run.',
      ],
    },
    {
      kind: 'qa',
      id: 'f53',
      q: ['Where can you see a native Rust test that actually records a race?'],
      a: [
        'In `crates/spock_trace/tests/counter.rs`, two workers read `0` before either writes. Both then record `x = 1`; the spec’s second increment would have produced `2`.',
      ],
    },
    {
      kind: 'qa',
      id: 'f54',
      q: ['How do you record states directly in a TypeScript test?'],
      a: [
        'Import `createTrace` from `vitest-spock` and pass it the observed initial state. Its `step` method takes an action name, an argument array, and the observed post-state.',
      ],
      aCode: {
        look: 'editor',
        text: `import { createTrace } from "vitest-spock";

const trace = createTrace({ locked: false });
trace.step("want", ["p1"], { "pc[p1]": "Waiting" });`,
      },
    },
    {
      kind: 'qa',
      id: 'f55',
      q: ['How do you ask Vitest to check those observations?'],
      a: [
        'In the Vitest config, import `spock` from `vitest-spock/node` and put `spock()` in `plugins`. In the test, import `expect` from `vitest` and await `toConformTo`. It checks the recorded prefix.',
      ],
      aCode: {
        look: 'editor',
        text: `await expect(trace).toConformTo("lock_trace.spock", { model: "two" });`,
      },
    },
    {
      kind: 'qa',
      id: 'f56',
      q: ['Do those literal TypeScript observations exercise a real lock?'],
      a: [
        'No. They illustrate the recorder API. In an application test, obtain these values from operations on the lock and its captured state; do not copy expected post-states into the observation log.',
      ],
    },
    {
      kind: 'qa',
      id: 'f57',
      q: ['What belongs in CI after the first matching trace?'],
      a: [
        'Keep the matching case and the rejected case. Add schedules that exercise the behavior you care about, and use coverage gates for the steps or observations you require.',
      ],
    },
    {
      kind: 'interlude',
      heading: 'One trace is one history.',
      note: 'Now turn the page and ask what the other paths through a model can do.',
    },
  ],
  files: [
    { filename: 'lock_trace.spock', content: LOCK_TRACE_SPEC },
    { filename: 'good.jsonl', content: GOOD_TRACE },
    { filename: 'full.jsonl', content: FULL_TRACE },
    { filename: 'bad.jsonl', content: BAD_TRACE },
  ],
  checks: [
    {
      command: 'trace',
      specFile: 'lock_trace.spock',
      traceFile: 'good.jsonl',
      model: 'two',
      expectExit: 0,
      expectContains: ['two: ok, a behavior matches all 3 states of good.jsonl'],
    },
    {
      command: 'trace',
      specFile: 'lock_trace.spock',
      traceFile: 'good.jsonl',
      model: 'two',
      extraArgs: ['--require-all-actions'],
      expectExit: 16,
      expectContains: ['trace coverage failed:', 'missing State::leave'],
    },
    {
      command: 'trace',
      specFile: 'lock_trace.spock',
      traceFile: 'full.jsonl',
      model: 'two',
      extraArgs: ['--require-all-actions'],
      expectExit: 0,
      expectContains: ['two: ok, a behavior matches all 4 states of full.jsonl'],
    },
    {
      command: 'trace',
      specFile: 'lock_trace.spock',
      traceFile: 'bad.jsonl',
      model: 'two',
      expectExit: 14,
      expectContains: [
        'no behavior of two matches line 5 of bad.jsonl',
        "State::enter(p2) isn't enabled",
      ],
    },
  ],
};
