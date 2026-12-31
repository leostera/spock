import type { Chapter } from '../types.ts';

const PANTRY_RACY = `// Two people, one pantry door: checking the lock and grabbing it in two separate actions.

type PersonState = | Idle | Saw | Inside

struct Pantry {
    ada: PersonState,
    bob: PersonState,
    locked: Bool,
}

impl Pantry {
    action init() -> Pantry {
        Pantry { ada: Idle, bob: Idle, locked: false }
    }

    action ada_look(self) -> Pantry {
        require self.ada == Idle && !self.locked;
        Self { ..self, ada: Saw }
    }

    action ada_enter(self) -> Pantry {
        require self.ada == Saw;
        Self { ..self, ada: Inside, locked: true }
    }

    action ada_leave(self) -> Pantry {
        require self.ada == Inside;
        Self { ..self, ada: Idle, locked: false }
    }

    action bob_look(self) -> Pantry {
        require self.bob == Idle && !self.locked;
        Self { ..self, bob: Saw }
    }

    action bob_enter(self) -> Pantry {
        require self.bob == Saw;
        Self { ..self, bob: Inside, locked: true }
    }

    action bob_leave(self) -> Pantry {
        require self.bob == Inside;
        Self { ..self, bob: Idle, locked: false }
    }

    action next(self) -> Pantry {
        any {
            self.ada_look(),
            self.ada_enter(),
            self.ada_leave(),
            self.bob_look(),
            self.bob_enter(),
            self.bob_leave(),
        }
    }

    fn one_at_a_time(self) -> Bool {
        !(self.ada == Inside && self.bob == Inside)
    }
}

model pantry_racy {
    init = Pantry::init;
    next = Pantry::next;
    invariants = [Pantry::one_at_a_time];
}`;

const PANTRY_ATOMIC = `// One fused action checks \`!self.locked\` and sets \`locked: true\` atomically.

type PersonState = | Idle | Waiting | Inside

struct Pantry {
    ada: PersonState,
    bob: PersonState,
    locked: Bool,
}

impl Pantry {
    action init() -> Pantry {
        Pantry { ada: Idle, bob: Idle, locked: false }
    }

    action ada_wait(self) -> Pantry {
        require self.ada == Idle;
        Self { ..self, ada: Waiting }
    }

    action ada_enter(self) -> Pantry {
        require self.ada == Waiting && !self.locked;
        Self { ..self, ada: Inside, locked: true }
    }

    action ada_leave(self) -> Pantry {
        require self.ada == Inside;
        Self { ..self, ada: Idle, locked: false }
    }

    action bob_wait(self) -> Pantry {
        require self.bob == Idle;
        Self { ..self, bob: Waiting }
    }

    action bob_enter(self) -> Pantry {
        require self.bob == Waiting && !self.locked;
        Self { ..self, bob: Inside, locked: true }
    }

    action bob_leave(self) -> Pantry {
        require self.bob == Inside;
        Self { ..self, bob: Idle, locked: false }
    }

    action next(self) -> Pantry {
        any {
            self.ada_wait(),
            self.ada_enter(),
            self.ada_leave(),
            self.bob_wait(),
            self.bob_enter(),
            self.bob_leave(),
        }
    }

    fn one_at_a_time(self) -> Bool {
        !(self.ada == Inside && self.bob == Inside)
    }
}

model pantry_atomic {
    init = Pantry::init;
    next = Pantry::next;
    invariants = [Pantry::one_at_a_time];
}`;

export const ch2: Chapter = {
  number: 2,
  slug: '2-forks-in-the-road',
  title: 'Forks in the Road',
  subtitle: 'impl, action, self, ..self, match, let, require, any, behaviors, and atomicity',
  summary:
    'Bring states to life one tiny step at a time: initial states, immutable actions, struct updates, pattern matching, require guards, nondeterministic forks, behaviors, and atomic concurrency.',
  blocks: [
    // --- Part 1: Moving from one state to another ---
    {
      kind: 'qa',
      id: 'f1',
      q: ['In Chapter 1, we built `DeskLamp { light: Off, presses: 0 }`. Did that lamp ever turn on?'],
      a: ['No,', 'in Chapter 1 we only built still snapshots. Nothing moved yet.'],
    },
    {
      kind: 'qa',
      id: 'f2',
      q: ['To make a system move, what are the first two things we need to say?'],
      a: ['Where it **starts**, and how it takes a **step** from one state to the next.'],
    },
    {
      kind: 'qa',
      id: 'f3',
      q: ['Where do we write the starting state and steps that belong to `DeskLamp`?'],
      a: ['Inside an `impl DeskLamp { ... }` block.'],
      aCode: {
        look: 'editor',
        text: `impl DeskLamp {
    // starting state and steps go here
}`,
      },
    },
    {
      kind: 'qa',
      id: 'f4',
      q: ['If we define something named `init` inside `impl DeskLamp`, how do we name it from outside?'],
      a: ['`DeskLamp::init`.'],
    },
    {
      kind: 'qa',
      id: 'f5',
      q: ['How do we write the starting state of `DeskLamp`?'],
      a: ['With an `action` named `init` that returns a `DeskLamp`:'],
      aCode: {
        look: 'editor',
        text: `action init() -> DeskLamp {
    DeskLamp { light: Off, presses: 0 }
}`,
      },
    },
    {
      kind: 'qa',
      id: 'f6',
      q: ['Notice `init()` takes nothing inside its parentheses. Why does it take no current state?'],
      a: ['Because before the beginning, there is no previous state yet.'],
    },
    {
      kind: 'qa',
      id: 'f7',
      q: ['Now how do we write an action that turns `DeskLamp` on and adds `1` to `presses`?'],
      a: ['Give the action a parameter named `self` — the **current state** before the step:'],
      aCode: {
        look: 'editor',
        text: `action turn_on(self) -> DeskLamp {
    DeskLamp {
        light: On,
        presses: self.presses + 1,
    }
}`,
      },
    },
    {
      kind: 'qa',
      id: 'f8',
      q: ['Starting from `DeskLamp { light: Off, presses: 0 }`, what does `turn_on` produce?'],
      a: ['`DeskLamp { light: On, presses: 1 }`.'],
    },
    {
      kind: 'qa',
      id: 'f9',
      q: ['Starting from `DeskLamp { light: Off, presses: 2 }`, what does `turn_on` produce?'],
      a: ['`DeskLamp { light: On, presses: 3 }`.'],
    },
    {
      kind: 'qa',
      id: 'f10',
      q: ['Starting from `DeskLamp { light: On, presses: 1 }`, what does `turn_on` produce?'],
      a: [
        '`DeskLamp { light: On, presses: 2 }`.',
        'Nothing stopped `turn_on` from running even when `light` was already `On`.',
      ],
    },
    {
      kind: 'rule',
      title: 'The Rule of Actions',
      body: ['An action describes how a current state `self` can move to a next state.'],
    },
    {
      kind: 'qa',
      id: 'f11',
      q: ['When `turn_on` runs on `DeskLamp { light: Off, presses: 2 }`, does it overwrite `self` in place?'],
      a: [
        'No,',
        'there is no mutation here — no `let mut` anywhere. The old state is still `DeskLamp { light: Off, presses: 2 }`; `turn_on` built and returned a brand-new state.',
      ],
    },
    {
      kind: 'qa',
      id: 'f12',
      q: ['If we run `turn_on` twice on that exact same `DeskLamp { light: Off, presses: 2 }`, what do both runs return?'],
      a: ['Both see the unchanged `self` and both return `DeskLamp { light: On, presses: 3 }`.'],
    },
    {
      kind: 'law',
      title: 'The Law of Immutability',
      body: ['An action never changes `self`; it returns a new next state.'],
    },
    {
      kind: 'qa',
      id: 'f13',
      q: ['Remember `TeaTray { biscuit: Biscuit, tea: 0..=3 }` from Chapter 1. Can an action swap `biscuit` to `Shortbread` without retyping `tea: self.tea`?'],
      a: [
        'Yes,',
        'write `..self` first inside `Self { ... }`:',
        '`Self` means `TeaTray` (the struct of the `impl`), and `..self` copies every field you do not name.',
      ],
      aCode: {
        look: 'editor',
        text: `action swap_biscuit(self) -> TeaTray {
    Self { ..self, biscuit: Shortbread }
}`,
      },
    },
    {
      kind: 'qa',
      id: 'f14',
      q: ['Starting from `TeaTray { biscuit: Digestive, tea: 2 }`, what does `swap_biscuit` produce?'],
      a: ['`TeaTray { biscuit: Shortbread, tea: 2 }`.', '`tea` stayed `2` automatically.'],
    },
    {
      kind: 'qa',
      id: 'f15',
      q: ['Starting from `TeaTray { biscuit: Hobnob, tea: 3 }`, what does `swap_biscuit` produce?'],
      a: ['`TeaTray { biscuit: Shortbread, tea: 3 }`.'],
    },
    {
      kind: 'qa',
      id: 'f16',
      q: ['Can `Self { ..self, ... }` replace more than one field at a time?'],
      a: ['Yes,', 'for example `Self { ..self, biscuit: Hobnob, tea: self.tea - 1 }`.'],
    },
    {
      kind: 'qa',
      id: 'f17',
      q: ['Does `..self` always go first inside `Self { ... }`?'],
      a: ['Yes,', 'always write `..self` first, followed by the fields you want to change.'],
    },
    {
      kind: 'rule',
      title: 'The Rule of Updates',
      body: ['Write `Self { ..self, ... }` so every field you do not mention stays identical.'],
    },

    // --- Part 2: match, let, and require ---
    {
      kind: 'qa',
      id: 'f18',
      q: ['Now suppose our desk lamp has one click button: if `light` is `Off`, clicking turns it `On`; if `light` is `On`, clicking turns it `Off`. How can we inspect which case of `Light` we have?'],
      a: [
        'With `match`:',
        'Each arm writes a case, `=>`, and the result for that case.',
      ],
      aCode: {
        look: 'editor',
        text: `match self.light {
    Off => On,
    On => Off,
}`,
      },
    },
    {
      kind: 'qa',
      id: 'f19',
      q: ['When `self.light` is `Off`, what does that `match` evaluate to?'],
      a: ['`On`.'],
    },
    {
      kind: 'qa',
      id: 'f20',
      q: ['When `self.light` is `On`, what does it evaluate to?'],
      a: ['`Off`.'],
    },
    {
      kind: 'qa',
      id: 'f21',
      q: ['What happens if we write a `match` on `self.light` and forget the `On` arm?'],
      a: ['The type checker refuses it. Every case of an enum must be covered in a `match`.'],
    },
    {
      kind: 'qa',
      id: 'f22',
      q: ['Can `match` also unpack a value carried inside a case — like `On(level)` in `Lamp`?'],
      a: ['Yes,', 'write a name inside the parentheses to bind the carried value:'],
      aCode: {
        look: 'editor',
        text: `match lamp {
    Off => 0,
    On(level) => level,
}`,
      },
    },
    {
      kind: 'qa',
      id: 'f23',
      q: ['When `lamp` is `On(1)`, what does that `match` evaluate to?'],
      a: ['`1`.'],
    },
    {
      kind: 'qa',
      id: 'f24',
      q: ['When `lamp` is `On(3)`, what does it evaluate to?'],
      a: ['`3`.'],
    },
    {
      kind: 'qa',
      id: 'f25',
      q: ['When `lamp` is `Off`, what does it evaluate to?'],
      a: ['`0`.'],
    },
    {
      kind: 'qa',
      id: 'f26',
      q: ['Inside an action, can we give an intermediate result a local name before building the next state?'],
      a: [
        'Yes,',
        'with `let`:',
        'Notice that `light` inside `Self { ..self, light, ... }` is shorthand for `light: light` whenever the local name matches the field name.',
      ],
      aCode: {
        look: 'editor',
        text: `let light = match self.light {
    Off => On,
    On => Off,
};
Self { ..self, light, presses: self.presses + 1 }`,
      },
    },
    {
      kind: 'qa',
      id: 'f27',
      q: ['Remember `presses` in `DeskLamp` has type `0..=3`. What happens if `press` runs when `self.presses` is already `3`?'],
      a: ['It tries to build `presses: 4`, which breaks the Rule of Ranges for `0..=3`.'],
    },
    {
      kind: 'qa',
      id: 'f28',
      q: ['Can we place a gate at the top of `press` so it is only allowed while `self.presses < 3`?'],
      a: ['Yes,', 'with `require`:'],
      aCode: {
        look: 'editor',
        text: `action press(self) -> DeskLamp {
    require self.presses < 3;
    let light = match self.light {
        Off => On,
        On => Off,
    };
    Self { ..self, light, presses: self.presses + 1 }
}`,
      },
    },
    {
      kind: 'qa',
      id: 'f29',
      q: ['When `self` is `DeskLamp { light: Off, presses: 0 }`, what does `press` produce?'],
      a: ['`DeskLamp { light: On, presses: 1 }`,', 'because `0 < 3` is `true`, so `press` is **enabled**.'],
    },
    {
      kind: 'qa',
      id: 'f30',
      q: ['When `self` is `DeskLamp { light: On, presses: 1 }`, what does `press` produce?'],
      a: ['`DeskLamp { light: Off, presses: 2 }`,', 'because `1 < 3` is `true`.'],
    },
    {
      kind: 'qa',
      id: 'f31',
      q: ['When `self` is `DeskLamp { light: Off, presses: 2 }`, what does `press` produce?'],
      a: ['`DeskLamp { light: On, presses: 3 }`,', 'because `2 < 3` is `true`.'],
    },
    {
      kind: 'qa',
      id: 'f32',
      q: ['When `self` is `DeskLamp { light: On, presses: 3 }`, what does `press` produce?'],
      a: [
        'Nothing — **zero** next states.',
        'Because `3 < 3` is `false`, `press` is **disabled** here. A false `require` is not a crash; it simply closes the gate on that step.',
      ],
    },
    {
      kind: 'qa',
      id: 'f33',
      q: ['Can one action have more than one `require` line?'],
      a: ['Yes,', 'every `require` must be `true`, or the action is disabled.'],
    },
    {
      kind: 'rule',
      title: 'The Rule of Guards',
      body: [
        'A `require` is a gate, not an error.',
        'When its condition is `false`, the action is disabled and produces zero next states.',
      ],
    },

    // --- Part 3: Steps, Behaviors, and Nondeterminism (any) ---
    {
      kind: 'qa',
      id: 'f34',
      q: ['Look at the journey we just traced: `(Off, 0) → (On, 1) → (Off, 2) → (On, 3)`. What is one single arrow called?'],
      a: ['A **step** — a pair `(s, s\')` where an action moves from `s` to `s\'`.'],
    },
    {
      kind: 'qa',
      id: 'f35',
      q: ['We wrote down four states starting from `init`. Have we described the lamp for all time?'],
      a: ['No, those four states form a **behavior prefix**. A whole behavior goes on forever. After the last press, the lamp can stay in that same state.'],
    },
    {
      kind: 'qa',
      id: 'f36',
      q: ['In `(Off, 0) → (On, 1) → (Off, 2) → (On, 3)`, there was only one possible road forward. What if `TeaTray` has *two* actions — `sip` (when `tea > 0`, lowers `tea` by `1`) and `refill` (when `tea < 3`, raises `tea` by `1`)? How do we let a step take *either* one?'],
      a: ['Put both actions inside `any { ... }`:'],
      aCode: {
        look: 'editor',
        text: `action next(self) -> TeaTray {
    any {
        self.sip(),
        self.refill(),
    }
}`,
      },
    },
    {
      kind: 'qa',
      id: 'f37',
      q: ['Does `any { self.sip(), self.refill() }` flip a coin and pick one at random?'],
      a: [
        'No,',
        '`any` means **nondeterminism**: every enabled branch produces a valid next state.',
      ],
    },
    {
      kind: 'qa',
      id: 'f38',
      q: ['Starting from `TeaTray { biscuit: Digestive, tea: 1 }`, how many next states does `next` produce?'],
      a: [
        '`2` next states:',
        '`TeaTray { biscuit: Digestive, tea: 0 }` (via `sip`) and',
        '`TeaTray { biscuit: Digestive, tea: 2 }` (via `refill`).',
      ],
    },
    {
      kind: 'qa',
      id: 'f39',
      q: ['Starting from `TeaTray { biscuit: Digestive, tea: 0 }`, how many next states does `next` produce?'],
      a: [
        '`1`: `TeaTray { biscuit: Digestive, tea: 1 }`.',
        '`sip` is disabled because `0 > 0` is `false`, so only `refill` is open.',
      ],
    },
    {
      kind: 'qa',
      id: 'f40',
      q: ['Starting from `TeaTray { biscuit: Digestive, tea: 3 }`, how many next states does `next` produce?'],
      a: [
        '`1`: `TeaTray { biscuit: Digestive, tea: 2 }`.',
        '`refill` is disabled because `3 < 3` is `false`, so only `sip` is open.',
      ],
    },
    {
      kind: 'qa',
      id: 'f40b',
      q: [
        'Remember `Desk` from Chapter 1 (`lamp: Lamp` where `Lamp = | Off | On(Level)` with `Level = 1..=3`, and `flips: 0..=4`). How do we write actions to switch `Desk` on at a given `level: Level`, and to switch it off again?',
      ],
      a: ['With `switch_on` (taking `level: Level` and guarding both `self.lamp == Off` and `self.flips < 4`) and `switch_off` (requiring `self.lamp != Off`):'],
      aCode: {
        look: 'editor',
        text: `action switch_on(self, level: Level) -> Desk {
    require self.lamp == Off && self.flips < 4;
    Self { ..self, lamp: On(level), flips: self.flips + 1 }
}

action switch_off(self) -> Desk {
    require self.lamp != Off;
    Self { ..self, lamp: Off }
}`,
      },
    },
    {
      kind: 'qa',
      id: 'f41',
      q: ['What if we want to fork across every value of a finite type — like switching `Desk` on at *any* `Level` (`1`, `2`, or `3`)?'],
      a: ['Write `any name: Type { ... }`:'],
      aCode: {
        look: 'editor',
        text: `any level: Level {
    self.switch_on(level)
}`,
      },
    },
    {
      kind: 'qa',
      id: 'f42',
      q: ['Starting from `Desk { lamp: Off, flips: 0 }`, how many next states does `any level: Level { self.switch_on(level) }` produce?'],
      a: [
        '`3` next states:',
        '`Desk { lamp: On(1), flips: 1 }`,',
        '`Desk { lamp: On(2), flips: 1 }`, and',
        '`Desk { lamp: On(3), flips: 1 }`.',
      ],
    },
    {
      kind: 'qa',
      id: 'f43',
      q: ['Can we combine both forms of `any` so `Desk` can either switch on at any `Level`, or switch off?'],
      a: ['Yes,'],
      aCode: {
        look: 'editor',
        text: `action next(self) -> Desk {
    any {
        any level: Level { self.switch_on(level) },
        self.switch_off(),
    }
}`,
      },
    },
    {
      kind: 'qa',
      id: 'f44',
      q: ['From `Desk { lamp: On(2), flips: 1 }`, how many next states does that `next` produce?'],
      a: [
        '`1`: `Desk { lamp: Off, flips: 1 }`.',
        '`switch_on` requires `self.lamp == Off`, so all three `switch_on` branches are disabled, leaving only `switch_off`.',
      ],
    },
    {
      kind: 'qa',
      id: 'f45',
      q: ['And from `Desk { lamp: Off, flips: 4 }` (when `switch_on` requires `self.flips < 4`), how many next states does `next` produce?'],
      a: ['`0` next states.', 'Every branch is disabled.'],
    },
    {
      kind: 'rule',
      title: 'The Rule of Nondeterminism',
      body: [
        '`any` never chooses at random.',
        'When the road forks across actions or values, every enabled branch is a valid next state.',
      ],
    },

    // --- Part 4: Two People, One Pantry — Concurrency & Atomicity ---
    {
      kind: 'qa',
      id: 'f46',
      q: ['Now suppose Ada and Bob share one small biscuit pantry with a lock (`locked: Bool`). Only one person should ever be `Inside` at a time. Can we describe their state with a struct?'],
      a: ['Yes,'],
      aCode: {
        look: 'editor',
        text: `type PersonState = | Idle | Saw | Inside

struct Pantry {
    ada: PersonState,
    bob: PersonState,
    locked: Bool,
}`,
      },
    },
    {
      kind: 'qa',
      id: 'f47',
      q: ['Suppose Ada enters the pantry in **two** separate steps: first `ada_look` checks that the door is unlocked and remembers `Saw`, and later `ada_enter` steps `Inside` and locks the door. What do those two actions look like?'],
      a: ['Like this (with matching `bob_look` and `bob_enter` for Bob):'],
      aCode: {
        look: 'editor',
        text: `action ada_look(self) -> Pantry {
    require self.ada == Idle && !self.locked;
    Self { ..self, ada: Saw }
}

action ada_enter(self) -> Pantry {
    require self.ada == Saw;
    Self { ..self, ada: Inside, locked: true }
}`,
      },
    },
    {
      kind: 'qa',
      id: 'f48',
      q: ['How do we model Ada and Bob acting concurrently — without threads or clocks?'],
      a: [
        'Put all of Ada’s actions and Bob’s actions inside one `any { ... }`.',
        'Concurrency is simply `any` letting Ada and Bob interleave their steps in every possible order.',
      ],
    },
    {
      kind: 'qa',
      id: 'f49',
      q: ['Start at `Pantry { ada: Idle, bob: Idle, locked: false }`. Which actions are enabled?'],
      a: [
        'Two: `ada_look` and `bob_look`.',
        'Neither `ada_enter` nor `bob_enter` is enabled because nobody is `Saw` yet.',
      ],
    },
    {
      kind: 'qa',
      id: 'f50',
      q: ['Suppose `ada_look` runs first. What is the new state?'],
      a: ['`Pantry { ada: Saw, bob: Idle, locked: false }`.'],
    },
    {
      kind: 'qa',
      id: 'f51',
      q: ['Look at `locked` in that state. Is the pantry locked yet?'],
      a: ['No,', '`ada_look` only peeked at the door; `locked` is still `false`.'],
    },
    {
      kind: 'qa',
      id: 'f52',
      q: ['From `Pantry { ada: Saw, bob: Idle, locked: false }`, is `ada_enter` enabled?'],
      a: ['Yes,', 'because `ada` is `Saw`.'],
    },
    {
      kind: 'qa',
      id: 'f53',
      q: ['From that exact same state, is `bob_look` *also* enabled?'],
      a: ['Yes,', 'because `bob` is `Idle` and `!self.locked` is still `true`.'],
    },
    {
      kind: 'qa',
      id: 'f54',
      q: ['Suppose `bob_look` slips in before `ada_enter`. What is the new state?'],
      a: [
        '`Pantry { ada: Saw, bob: Saw, locked: false }`.',
        'Now both Ada and Bob have checked the door and believe it is free.',
      ],
    },
    {
      kind: 'qa',
      id: 'f55',
      q: ['Next, `ada_enter` runs. What is the state now?'],
      a: ['`Pantry { ada: Inside, bob: Saw, locked: true }`.'],
    },
    {
      kind: 'qa',
      id: 'f56',
      q: ['Now `locked` is `true`! Even so, is `bob_enter` still enabled?'],
      a: [
        'Yes,',
        'because `bob_enter` only checks `self.bob == Saw`! Running `bob_enter` lands in `Pantry { ada: Inside, bob: Inside, locked: true }` — both Ada and Bob inside the pantry at once.',
      ],
    },
    {
      kind: 'qa',
      id: 'f57',
      q: ['Why was `bob_look` able to slip between `ada_look` and `ada_enter`?'],
      a: [
        'Because `ada_look` and `ada_enter` were **two separate actions**.',
        'Nothing can interleave inside one action, and any enabled step can interleave between two actions.',
      ],
    },
    {
      kind: 'qa',
      id: 'f58',
      q: ['How do we fix the pantry so nobody can slip in between checking the lock and locking the door?'],
      a: [
        'Replace `Saw` with `Waiting` (so `ada_wait` only marks Ada as ready, without peeking at the lock), and fuse checking `!self.locked` with setting `locked: true` into **one** `ada_enter` action:',
      ],
      aCode: {
        look: 'editor',
        text: `type PersonState = | Idle | Waiting | Inside

action ada_wait(self) -> Pantry {
    require self.ada == Idle;
    Self { ..self, ada: Waiting }
}

action ada_enter(self) -> Pantry {
    require self.ada == Waiting && !self.locked;
    Self { ..self, ada: Inside, locked: true }
}`,
      },
    },
    {
      kind: 'qa',
      id: 'f59',
      q: ['Now start at `Pantry { ada: Waiting, bob: Waiting, locked: false }` and run the fused `ada_enter`. What is the new state?'],
      a: ['`Pantry { ada: Inside, bob: Waiting, locked: true }`.'],
    },
    {
      kind: 'qa',
      id: 'f60',
      q: ['From `Pantry { ada: Inside, bob: Waiting, locked: true }`, is `bob_enter` enabled?'],
      a: [
        'No,',
        'because `locked` became `true` in the very same step Ada entered. Bob must wait until `ada_leave` unlocks the door.',
      ],
    },
    {
      kind: 'law',
      title: 'The Law of Atomicity',
      body: [
        'Every action is one indivisible step: nothing can interleave inside an action, and anything enabled can interleave between two actions.',
      ],
    },
  ],
  files: [
    { filename: 'pantry_racy.spock', content: PANTRY_RACY },
    { filename: 'pantry_atomic.spock', content: PANTRY_ATOMIC },
  ],
  checks: [
    {
      command: 'check',
      specFile: 'pantry_racy.spock',
      expectExit: 12,
      expectContains: [
        'invariant Pantry::one_at_a_time is violated',
        'Pantry::ada_look',
        'Pantry::bob_look',
        'Pantry::ada_enter',
        'Pantry::bob_enter',
        '9 distinct states, depth 5 (13 generated',
      ],
    },
    {
      command: 'check',
      specFile: 'pantry_atomic.spock',
      expectExit: 0,
      expectContains: ['pantry_atomic: ok, 8 distinct states, depth 4 (15 generated'],
    },
  ],
};
