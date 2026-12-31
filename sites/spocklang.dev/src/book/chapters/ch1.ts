import type { Chapter } from '../types.ts';

const SWITCH_BUG = `// A desk lamp that remembers how often its switch was pressed.

type Light = | Off | On

struct DeskLamp {
    light: Light,
    presses: 0..=3,
}

impl DeskLamp {
    action init() -> DeskLamp {
        DeskLamp { light: Off, presses: 0 }
    }

    action press(self) -> DeskLamp {
        let light = match self.light { Off => On, On => Off };
        Self { ..self, light, presses: self.presses + 1 }
    }

    action next(self) -> DeskLamp {
        self.press()
    }
}

model switch {
    init = DeskLamp::init;
    next = DeskLamp::next;
}`;

const SWITCH_OK = `// The same desk lamp, stopping neatly after its third press.

type Light = | Off | On

struct DeskLamp {
    light: Light,
    presses: 0..=3,
}

impl DeskLamp {
    action init() -> DeskLamp {
        DeskLamp { light: Off, presses: 0 }
    }

    action press(self) -> DeskLamp {
        require self.presses < 3;
        let light = match self.light { Off => On, On => Off };
        Self { ..self, light, presses: self.presses + 1 }
    }

    fn worn_out(self) -> Bool {
        self.presses == 3
    }

    action next(self) -> DeskLamp {
        self.press()
    }
}

model switch {
    init = DeskLamp::init;
    next = DeskLamp::next;
    terminal = DeskLamp::worn_out;
}`;

const LAMP_SPEC = `// A desk lamp with a three-level dimmer.

type Level = 1..=3;

type Lamp = | Off | On(Level)

struct Desk {
    lamp: Lamp,
    flips: 0..=4,
}

impl Desk {
    action init() -> Desk {
        Desk { lamp: Off, flips: 0 }
    }

    action switch_on(self, level: Level) -> Desk {
        require self.lamp == Off && self.flips < 4;
        Self { ..self, lamp: On(level), flips: self.flips + 1 }
    }

    action switch_off(self) -> Desk {
        require self.lamp != Off;
        Self { ..self, lamp: Off }
    }

    action next(self) -> Desk {
        any {
            any level: Level { self.switch_on(level) },
            self.switch_off(),
        }
    }

    fn not_too_bright(self) -> Bool {
        self.lamp != On(3)
    }
}

model lamp {
    init = Desk::init;
    next = Desk::next;
    deadlock = false;
}

model glare {
    ..lamp;
    invariants = [Desk::not_too_bright];
}`;

export const ch1: Chapter = {
  number: 1,
  slug: '1-lamps-and-boxes',
  title: 'Lamps, Boxes, and Biscuits',
  subtitle: 'atoms, or-types, ranges, structs, type sizes, and states',
  summary:
    'Start from zero: atomic values and atom sorts, bounded or-types (enums), bounded integer ranges, structs (and-types), how to count the size of any type, and states.',
  blocks: [
    // --- Part 1: Values & Atoms ---
    {
      kind: 'qa',
      id: 'f1',
      q: ['Is it true that this is a `Bool`?', '`true`'],
      a: ['Yes,', 'because `true` is one of the two truth values.'],
    },
    {
      kind: 'qa',
      id: 'f2',
      q: ['Is it true that this is a `Bool`?', '`false`'],
      a: ['Yes,', 'it is the other one.'],
    },
    {
      kind: 'qa',
      id: 'f3',
      q: ['Are there any other values of type `Bool`?'],
      a: ['No,', '`Bool` has size `2`: only `true` and `false`.'],
    },
    {
      kind: 'qa',
      id: 'f4',
      q: ['Is it true that this is a `Bool`?', '`3`'],
      a: ['No,', 'because `3` is an `Int` — a whole number, not a truth value.'],
    },
    {
      kind: 'qa',
      id: 'f5',
      q: ['Is `-7` an `Int`?'],
      a: ['Yes,', 'whole numbers can be negative, zero, or positive.'],
    },
    {
      kind: 'qa',
      id: 'f6',
      q: ['Can we ask `3 == 3`?'],
      a: ['Yes,', 'and the answer is `true`, because both sides are `Int` and have the same value.'],
    },
    {
      kind: 'qa',
      id: 'f7',
      q: ['Can we ask `true == 1`?'],
      a: [
        'No,',
        'because `true` is a `Bool` and `1` is an `Int`. You can only compare two values when they have the same type.',
      ],
    },
    {
      kind: 'law',
      title: 'The Law of Values',
      body: [
        'Every value has a type.',
        'Two values can only be compared when they share the same type.',
      ],
    },
    {
      kind: 'qa',
      id: 'f8',
      q: ['What is the type of `bread`?'],
      a: ['`bread` does not have a type yet.'],
    },
    {
      kind: 'qa',
      id: 'f8b',
      q: ['Why not?'],
      a: [
        'We have not introduced the name `bread`. Spock does not guess what a name stands for.',
      ],
    },
    {
      kind: 'qa',
      id: 'f8c',
      q: ['How does one create new types for new things?'],
      a: ['We use the keyword `type` to name a new one, ending with a semicolon:'],
      aCode: {
        look: 'editor',
        text: `type Food;`,
      },
    },
    {
      kind: 'qa',
      id: 'f8d',
      q: ['Does `type Food;` by itself make `bread` a food?'],
      a: ['No, it gives us the type name, but no foods yet.'],
    },
    {
      kind: 'qa',
      id: 'f8e',
      q: ['How could a model give `bread` that type?'],
      a: [
        'Inside the model, write `type Food = {bread, butter, jam};`. Each name between the braces is now a distinct value of `Food`, called an **atom**.',
      ],
    },
    {
      kind: 'qa',
      id: 'f8f',
      q: ['Does that make `butter` another name for `jam`?'],
      a: ['No, they have the same type, but they name different foods.'],
    },
    {
      kind: 'qa',
      id: 'f9',
      q: ['If `bread` and `butter` are two distinct values of `Food`, can we ask `bread == butter`?'],
      a: ['Yes,', 'and the answer is `false`.'],
    },
    {
      kind: 'qa',
      id: 'f10',
      q: ['Can we ask `bread == bread`?'],
      a: ['Yes,', 'and the answer is `true`.'],
    },
    {
      kind: 'qa',
      id: 'f11',
      q: ['Can we ask `bread != butter`?'],
      a: ['Yes,', 'and the answer is `true`.'],
    },
    {
      kind: 'qa',
      id: 'f12',
      q: ['Can we ask `bread + butter`?'],
      a: [
        'No,',
        'delicious as they are together, atoms are not numbers — you cannot add `bread` and `butter`.',
      ],
    },
    {
      kind: 'qa',
      id: 'f13',
      q: ['Can we ask `bread < butter`?'],
      a: ['No,', 'because atoms have no order. `bread` is not smaller than `butter`.'],
    },
    {
      kind: 'qa',
      id: 'f14',
      q: ['Can we ask `bread == 1`?'],
      a: [
        'No,',
        'by the Law of Values: `bread` is a `Food` and `1` is an `Int`, so they cannot be compared.',
      ],
    },
    {
      kind: 'rule',
      title: 'The Rule of Atoms',
      body: [
        'An atom is a pure identity with no inner structure and no order.',
        'Two atoms of the same sort can only be tested for equality (`==`) or difference (`!=`).',
      ],
    },

    // --- Part 2: Bounded Or-Values (Enums) & First Rule of Type Sizes ---
    {
      kind: 'qa',
      id: 'f15a',
      q: ['With `type Food;`, did we say exactly which foods exist?'],
      a: ['No,', 'we left `Food` open so we can decide later whether there are two foods or twenty.'],
    },
    {
      kind: 'qa',
      id: 'f15',
      q: ['What if we *do* know every single value a type can have — like a lamp that can only be off or on? Could we use strings like `"off"` and `"on"`?'],
      a: [
        'No,',
        'there is no string type here. Strings let typos like `"of"` or `"ON"` slip right past.',
      ],
    },
    {
      kind: 'qa',
      id: 'f16',
      q: ['Then how do we make a bounded type whose values are just `Off` or `On`?'],
      a: ['With `|` to list the named cases — an **enum**:'],
      aCode: {
        look: 'editor',
        text: `type Light = | Off | On`,
      },
    },
    {
      kind: 'qa',
      id: 'f17',
      q: ['Is `Off` a `Light`?'],
      a: ['Yes,', 'and `On` is the only other `Light`.'],
    },
    {
      kind: 'qa',
      id: 'f18',
      q: ['Can a `Light` be `Off` and `On` at the same time?'],
      a: ['No,', 'it is `Off` **or** `On` — never both. That is why we call an enum an **or-type**.'],
    },
    {
      kind: 'qa',
      id: 'f19',
      q: ['Can an enum list three cases — like the biscuits in a tin?'],
      a: ['Yes:'],
      aCode: {
        look: 'editor',
        text: `type Biscuit =
    | Digestive
    | Hobnob
    | Shortbread`,
      },
    },
    {
      kind: 'qa',
      id: 'f20',
      q: ['Can one case of an enum carry another value inside it — like a plate that is either empty or holds a `Biscuit`?'],
      a: [
        'Yes,',
        'put the type in parentheses right after the case name:',
        '`Empty` carries nothing, while `Serving(Hobnob)` carries a `Biscuit`.',
      ],
      aCode: {
        look: 'editor',
        text: `type Plate =
    | Empty
    | Serving(Biscuit)`,
      },
    },
    {
      kind: 'qa',
      id: 'f21',
      q: ['Is `Serving(Hobnob)` a `Plate`?'],
      a: ['Yes,', 'because `Hobnob` is a `Biscuit`.'],
    },
    {
      kind: 'qa',
      id: 'f22',
      q: ['Is `Serving(Off)` a `Plate`?'],
      a: ['No,', 'because `Off` is a `Light`, not a `Biscuit`.'],
    },
    {
      kind: 'rule',
      title: 'The Rule of Or-Types',
      body: [
        'An enum holds one case **or** another — never more than one at the same time.',
      ],
    },
    {
      kind: 'qa',
      id: 'f23',
      q: ['What is the size of `Light`?'],
      a: ['`2`: `1` for `Off`, plus `1` for `On`.'],
    },
    {
      kind: 'qa',
      id: 'f24',
      q: ['What is the size of `Biscuit`?'],
      a: ['`3`: `Digestive`, `Hobnob`, or `Shortbread`.'],
    },
    {
      kind: 'qa',
      id: 'f25',
      q: ['How many `Plate` values are `Empty`?'],
      a: ['`1`: just `Empty`.'],
    },
    {
      kind: 'qa',
      id: 'f26',
      q: ['How many `Plate` values have the shape `Serving(Biscuit)`?'],
      a: ['`3`: `Serving(Digestive)`, `Serving(Hobnob)`, and `Serving(Shortbread)`.'],
    },
    {
      kind: 'qa',
      id: 'f27',
      q: ['So what is the size of `Plate`?'],
      a: ['`1 + 3 = 4`.', 'Because a `Plate` is `Empty` **or** `Serving(Biscuit)`, we **add** the sizes of its cases.'],
    },
    {
      kind: 'qa',
      id: 'f28',
      q: ['What is the size of `Parcel`?'],
      qCode: {
        look: 'editor',
        text: `type Parcel =
    | Nothing
    | Crumb(Biscuit)
    | Bulb(Light)`,
      },
      a: [
        '`1 + 3 + 2 = 6`.',
        '`1` for `Nothing`, plus `3` for `Crumb(Biscuit)`, plus `2` for `Bulb(Light)`.',
      ],
    },
    {
      kind: 'rule',
      title: 'The First Rule of Type Sizes',
      body: [
        'The size of an or-type (an enum) is the **sum** of the sizes of its cases.',
      ],
    },

    // --- Part 3: Bounded Range Values ---
    {
      kind: 'qa',
      id: 'f29',
      q: ['What if we want a bounded slice of integers — say, from `0` up to `3`?'],
      a: ['Write `0..=3`.', 'That is a **bounded range** type holding `0`, `1`, `2`, and `3`.'],
    },
    {
      kind: 'qa',
      id: 'f30',
      q: ['Is `0` in `0..=3`?'],
      a: ['Yes,', 'because `0..=3` begins at `0`.'],
    },
    {
      kind: 'qa',
      id: 'f31',
      q: ['Is `3` in `0..=3`?'],
      a: ['Yes,', 'the `=` in `..=` includes the upper bound `3`.'],
    },
    {
      kind: 'qa',
      id: 'f32',
      q: ['Is `4` in `0..=3`?'],
      a: ['No,', 'because `4` is larger than `3`. It does not fit in `0..=3`.'],
    },
    {
      kind: 'qa',
      id: 'f33',
      q: ['What is the size of `0..=3`?'],
      a: ['`4`: `0`, `1`, `2`, and `3`.'],
    },
    {
      kind: 'qa',
      id: 'f34',
      q: ['Is `3` in `0..3`?'],
      a: ['No,', 'without `=`, `0..3` stops just before `3`.'],
    },
    {
      kind: 'qa',
      id: 'f35',
      q: ['What is the size of `0..3`?'],
      a: ['`3`: only `0`, `1`, and `2`.'],
    },
    {
      kind: 'qa',
      id: 'f36',
      q: ['Can we give a range a name?'],
      a: ['Yes,', 'using the keyword `type`:'],
      aCode: {
        look: 'editor',
        text: `type Level = 1..=3;`,
      },
    },
    {
      kind: 'qa',
      id: 'f37',
      q: ['Is `2` a `Level`?'],
      a: ['Yes,', 'because `2` is in `1..=3`.'],
    },
    {
      kind: 'qa',
      id: 'f38',
      q: ['Is `0` a `Level`?'],
      a: ['No,', 'because `Level` starts at `1`.'],
    },
    {
      kind: 'qa',
      id: 'f39',
      q: ['What is the size of `Level`?'],
      a: ['`3`: `1`, `2`, and `3`.'],
    },
    {
      kind: 'qa',
      id: 'f40',
      q: ['Can a case of an enum carry a range like `Level` — for a dimmer lamp that has a brightness only when it is on?'],
      a: ['Yes:'],
      aCode: {
        look: 'editor',
        text: `type Lamp = | Off | On(Level)`,
      },
    },
    {
      kind: 'qa',
      id: 'f41',
      q: ['Is `On(0)` a `Lamp`?'],
      a: ['No,', 'because `0` is not in `1..=3`.'],
    },
    {
      kind: 'qa',
      id: 'f42',
      q: ['By the First Rule of Type Sizes, what is the size of `Lamp`?'],
      a: ['`1 + 3 = 4`: `Off`, `On(1)`, `On(2)`, and `On(3)`.'],
    },
    {
      kind: 'rule',
      title: 'The Rule of Ranges',
      body: [
        'A bounded range `a..=b` or `a..b` is a finite slice of integers — every value outside its bounds is forbidden.',
      ],
    },

    // --- Part 4: Structs (And-Types) & Second Rule of Type Sizes ---
    {
      kind: 'qa',
      id: 'f43',
      q: ['Can a single `Light` remember both whether a lamp is on and how many times (`0..=3`) it was pressed?'],
      a: ['No,', 'a `Light` only remembers `Off` or `On`.'],
    },
    {
      kind: 'qa',
      id: 'f44',
      q: ['Can a single `0..=3` remember both?'],
      a: ['No,', 'a `0..=3` only remembers a number from `0` to `3`.'],
    },
    {
      kind: 'qa',
      id: 'f45',
      q: ['Can an enum hold both a `Light` and a `0..=3` at the same time?'],
      a: [
        'No,',
        'by the Rule of Or-Types, an enum holds one case **or** the other, never both together.',
      ],
    },
    {
      kind: 'qa',
      id: 'f46',
      q: ['Can we make a box that holds a `Light` **and** a `0..=3` at the same time, each with its own label?'],
      a: [
        'Yes,',
        'with a `struct`:',
        'Think of `DeskLamp` as a box with two labeled compartments.',
      ],
      aCode: {
        look: 'editor',
        text: `struct DeskLamp {
    light: Light,
    presses: 0..=3,
}`,
      },
    },
    {
      kind: 'qa',
      id: 'f47',
      q: ['What are `light` and `presses` inside `struct DeskLamp`?'],
      a: [
        'They are the **fields** of `DeskLamp`.',
        'Each field writes its name on the left of `:`, and the type of value allowed in that compartment on the right.',
      ],
    },
    {
      kind: 'qa',
      id: 'f48',
      q: ['How do we make one `DeskLamp` value — off, with zero presses?'],
      a: [
        'Write the struct’s name and give a value to every field inside `{ ... }`:',
        '`DeskLamp { light: Off, presses: 0 }`',
      ],
    },
    {
      kind: 'qa',
      id: 'f49',
      q: ['Is `DeskLamp { light: On, presses: 2 }` a valid `DeskLamp`?'],
      a: ['Yes,', 'because `On` is a `Light` and `2` is in `0..=3`.'],
    },
    {
      kind: 'qa',
      id: 'f50',
      q: ['Is `DeskLamp { light: Off }` a valid `DeskLamp`?'],
      a: ['No,', 'because it left out `presses`. Every field of a `struct` must be filled.'],
    },
    {
      kind: 'qa',
      id: 'f51',
      q: ['Is `DeskLamp { light: Off, presses: 4 }` a valid `DeskLamp`?'],
      a: [
        'No,',
        'because `presses` has type `0..=3`, and `4` falls outside `0..=3`.',
      ],
    },
    {
      kind: 'qa',
      id: 'f52',
      q: ['If `d` is `DeskLamp { light: On, presses: 2 }`, how do we read its `light` field?'],
      a: ['Write `d.light`, which is `On`.', 'In the same way, `d.presses` is `2`. A dot reads one field out of a `struct`.'],
    },
    {
      kind: 'rule',
      title: 'The Rule of And-Types',
      body: [
        'A struct holds one field **and** another — every field must be filled.',
      ],
    },
    {
      kind: 'qa',
      id: 'f53',
      q: ['How many `DeskLamp` values have `light: Off`?'],
      a: [
        '`4`:',
        '`DeskLamp { light: Off, presses: 0 }`',
        '`DeskLamp { light: Off, presses: 1 }`',
        '`DeskLamp { light: Off, presses: 2 }`',
        '`DeskLamp { light: Off, presses: 3 }`',
      ],
    },
    {
      kind: 'qa',
      id: 'f54',
      q: ['How many `DeskLamp` values have `light: On`?'],
      a: [
        '`4` more:',
        '`DeskLamp { light: On, presses: 0 }` through `DeskLamp { light: On, presses: 3 }`.',
      ],
    },
    {
      kind: 'qa',
      id: 'f55',
      q: ['So what is the size of `DeskLamp`?'],
      a: [
        '`4 + 4 = 2 × 4 = 8`.',
        'Each of the `2` choices of `light` pairs with all `4` choices of `presses`. Because a `struct` holds one field **and** another, its size **multiplies**.',
      ],
    },
    {
      kind: 'qa',
      id: 'f56',
      q: ['How many `TeaTray` values have `biscuit: Digestive`?'],
      qCode: {
        look: 'editor',
        text: `struct TeaTray {
    biscuit: Biscuit,
    tea: Level,
}`,
      },
      a: ['`3`: one for `tea: 1`, one for `tea: 2`, and one for `tea: 3`.'],
    },
    {
      kind: 'qa',
      id: 'f57',
      q: ['What is the size of `TeaTray`?'],
      a: ['`3 × 3 = 9`.', 'Three biscuits, times three tea levels.'],
    },
    {
      kind: 'qa',
      id: 'f58',
      q: ['What is the size of `Desk`?'],
      qCode: {
        look: 'editor',
        text: `struct Desk {
    lamp: Lamp,
    flips: 0..=4,
}`,
      },
      a: [
        '`20`.',
        '`Lamp` is an or-type of size `1 + 3 = 4`. `0..=4` has size `5`. Because `Desk` is an and-type, its size is `4 × 5 = 20`.',
      ],
    },
    {
      kind: 'qa',
      id: 'f59',
      q: ['If we add `dusty: Bool` to `Desk`, what is the new size of `Desk`?'],
      a: [
        '`20 × 2 = 40`.',
        'Every extra field multiplies the size of the whole box. Keeping each field small keeps the whole world small.',
      ],
    },
    {
      kind: 'rule',
      title: 'The Second Rule of Type Sizes',
      body: [
        'The size of an and-type (a struct) is the **product** of the sizes of its fields.',
      ],
    },

    // --- Part 5: States ---
    {
      kind: 'qa',
      id: 'f60',
      q: [
        'When a `struct` value like `DeskLamp { light: Off, presses: 0 }` holds everything a system remembers at one instant, what do we call it?',
      ],
      a: [
        'A **state**.',
        'Any `struct` can be the state of a system — whether you call it `DeskLamp`, `TeaTray`, `Desk`, or `State`.',
      ],
    },
    {
      kind: 'law',
      title: 'The Law of State',
      body: [
        'A state is a typed snapshot of everything a system remembers right now.',
      ],
    },
  ],
  files: [
    { filename: 'switch_bug.spock', content: SWITCH_BUG },
    { filename: 'switch_ok.spock', content: SWITCH_OK },
    { filename: 'lamp.spock', content: LAMP_SPEC },
  ],
  checks: [
    {
      command: 'check',
      specFile: 'switch_bug.spock',
      expectExit: 12,
      expectContains: [
        'invariant DeskLamp.presses: 0..=3 is violated',
        '5 distinct states, depth 5 (5 generated',
      ],
    },
    {
      command: 'check',
      specFile: 'switch_ok.spock',
      expectExit: 0,
      expectContains: ['switch: ok, 4 distinct states, depth 4 (4 generated'],
    },
    {
      command: 'check',
      specFile: 'lamp.spock',
      model: 'lamp',
      expectExit: 0,
      expectContains: ['lamp: ok, 17 distinct states, depth 9 (25 generated'],
    },
    {
      command: 'check',
      specFile: 'lamp.spock',
      model: 'glare',
      expectExit: 12,
      expectContains: [
        'invariant Desk::not_too_bright is violated',
        'Desk::switch_on(3)',
        '4 distinct states, depth 2 (4 generated',
      ],
    },
  ],
};
