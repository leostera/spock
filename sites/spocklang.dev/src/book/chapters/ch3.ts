import type { Chapter } from '../types.ts';

const JUGS_SPEC = `// Die Hard 3: with a 3-gallon jug and a 5-gallon jug, measure out 4 gallons.

struct State {
    big: 0..=5,
    small: 0..=3,
}

fn min(a: Int, b: Int) -> Int {
    if a < b { a } else { b }
}

impl State {
    action init() -> State {
        State { big: 0, small: 0 }
    }

    action fill_small(self) -> State {
        Self { ..self, small: 3 }
    }

    action fill_big(self) -> State {
        Self { ..self, big: 5 }
    }

    action empty_small(self) -> State {
        Self { ..self, small: 0 }
    }

    action empty_big(self) -> State {
        Self { ..self, big: 0 }
    }

    action small_into_big(self) -> State {
        let big = min(self.big + self.small, 5);
        State { big, small: self.small - (big - self.big) }
    }

    action big_into_small(self) -> State {
        let small = min(self.big + self.small, 3);
        State { big: self.big - (small - self.small), small }
    }

    action next(self) -> State {
        any {
            self.fill_small(),
            self.fill_big(),
            self.empty_small(),
            self.empty_big(),
            self.small_into_big(),
            self.big_into_small(),
        }
    }

    fn not_solved(self) -> Bool {
        self.big != 4
    }
}

model die_hard {
    init = State::init;
    next = State::next;
    invariants = [State::not_solved];
}`;

const SWITCH_DEADLOCK = `// A desk lamp that stops after 3 presses, without declaring valid terminal states.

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

    action next(self) -> DeskLamp {
        self.press()
    }
}

model switch {
    init = DeskLamp::init;
    next = DeskLamp::next;
}`;

export const ch3: Chapter = {
  number: 3,
  slug: '3-jugs-and-dead-ends',
  title: 'Jugs, Breadcrumbs, and Dead Ends',
  subtitle: 'reachability, fn, if, ==>, invariants, BFS, counterexamples, and deadlocks',
  summary:
    'Separate type-valid states from reachable states, learn pure functions and implication, solve the water-jug puzzle by breaking an invariant with BFS, and distinguish valid completion from deadlocks.',
  blocks: [
    // 1. What can the lamp actually do?
    {
      kind: 'qa',
      id: 'f1',
      q: [
        'On a label for our desk lamp, we can write `Off` or `On` beside any press count from `0` to `3`. How many different labels fit?',
      ],
      a: ['Eight. Two choices for the light, four for the count.'],
    },
    {
      kind: 'qa',
      id: 'f1a',
      q: ['Do those eight labels tell us how to get from one to another?'],
      a: [
        'No, a label is only a snapshot. Put down `(Off, 0)` for the starting state, and use the rules for `press` to work out the arrows.',
      ],
    },
    {
      kind: 'qa',
      id: 'f2',
      q: ['What can go on the label after the first press?'],
      a: ['`(On, 1)`. The press flips the light and adds one to the count in the same step.'],
    },
    {
      kind: 'qa',
      id: 'f3',
      q: ['What goes on the label after the second press, and then the third?'],
      a: ['`(Off, 2)`, then `(On, 3)`. After that the guard `self.presses < 3` is false.'],
    },
    {
      kind: 'qa',
      id: 'f3a',
      q: ['Did we need to press the button to reach `(Off, 0)`?'],
      a: ['No, the initial state is already reached. It is zero steps from the start.'],
    },
    {
      kind: 'qa',
      id: 'f4',
      q: ['Could we ever get to `(On, 0)`, a label with the light on and no presses recorded?'],
      a: [
        'No, the starting light is off and every press increases the count. There is no other action in this model.',
      ],
    },
    {
      kind: 'qa',
      id: 'f5',
      q: [
        'If we draw the whole chain and circle its four snapshots, what name do we give the circled states?',
      ],
      a: [
        'The **reachable states**. Each has a route from `init` using the actions allowed by `next`. The other four labels still fit the type; they just have no route in this model.',
      ],
    },
    {
      kind: 'qa',
      id: 'f5a',
      q: [
        'If we start the same lamp at `(On, 0)` instead, which states of the old chain are reached?',
      ],
      a: [
        'None. The new chain is `(On, 0) → (Off, 1) → (On, 2) → (Off, 3)`. We changed the starting point, not the type or the button.',
      ],
    },
    {
      kind: 'law',
      title: 'The Law of Reachability',
      body: [
        'The type tells you what a snapshot can hold. To know which snapshots a system can reach, start at `init` and follow `next`.',
      ],
    },

    // 2. A calculation is not a move
    {
      kind: 'qa',
      id: 'f6a',
      q: ['You have eight biscuits and a tin with room for five. How many biscuits can go in?'],
      a: [
        'Five. Count the biscuits you have and the places you can put them, and take the smaller number.',
      ],
    },
    {
      kind: 'qa',
      id: 'f6',
      q: ['Can we name that calculation once and use it again for water instead of biscuits?'],
      a: [
        'Yes, write a function, `fn`. Here `min` takes two integers and uses an `if` to decide which value to return.',
      ],
      aCode: {
        look: 'editor',
        text: `fn min(a: Int, b: Int) -> Int {
    if a < b { a } else { b }
}`,
      },
    },
    {
      kind: 'qa',
      id: 'f7',
      q: ['In `min(3, 5)`, what does `if` test and which value does it take?'],
      a: ['It tests `3 < 5`. That is true, so it takes the value `3` from the first branch.'],
    },
    {
      kind: 'qa',
      id: 'f8',
      q: ['When `min(8, 5)` takes the `else` branch, does it return `8` as another possibility?'],
      a: [
        'No, it returns only `5`. An `if` follows the result of its test, unlike an `any` that offers a choice of moves.',
      ],
    },
    {
      kind: 'qa',
      id: 'f9',
      q: ['What does `min(4, 4)` do when neither number is smaller?'],
      a: [
        'It takes the `else` branch since `4 < 4` is false. Either argument has the same value, `4`.',
      ],
    },
    {
      kind: 'qa',
      id: 'f10',
      q: [
        'If an action uses `min` to decide how much water moves, does calling `min` add a step to the behavior?',
      ],
      a: [
        'No, the function only computes a value. The action that returns the next state is the step.',
      ],
    },
    {
      kind: 'rule',
      title: 'The Rule of Functions',
      body: [
        'Name a calculation with `fn`. Use an `action` when you are saying which state can come next.',
      ],
    },

    // 3. What would break the promise?
    {
      kind: 'qa',
      id: 'f11a',
      q: [
        'A sign on the lamp says: if nobody has pressed the button, the light is off. Does finding the light off tell us nobody pressed it?',
      ],
      a: [
        'No, two presses also leave it off. The promise has a direction: it tells us what to expect at zero presses.',
      ],
    },
    {
      kind: 'qa',
      id: 'f11',
      q: ['How do we write the promise as a test of one snapshot?'],
      a: [
        'Use `==>` to say *if the left side holds, the right side must hold*: `self.presses == 0 ==> self.light == Off`. Both sides are Boolean tests.',
      ],
    },
    {
      kind: 'qa',
      id: 'f16',
      q: ['Does `(Off, 0)` keep the promise?'],
      a: ['Yes, the count is zero and the light is off. Both sides are true.'],
    },
    {
      kind: 'qa',
      id: 'f17',
      q: ['Does `(On, 1)` break the promise?'],
      a: [
        'No, the left side is false. The promise says nothing about the light after one press, so the implication is true.',
      ],
    },
    {
      kind: 'qa',
      id: 'f18',
      q: ['Which test would `(On, 0)` fail?'],
      a: [
        'It fails the whole implication. Its zero count makes the promise apply, and its light is not off.',
      ],
    },
    {
      kind: 'qa',
      id: 'f18a',
      q: ['Would `(Off, 2)` keep the promise for the same reason as `(Off, 0)`?'],
      a: [
        'No, at two presses the left side already settles the question. The fact that the light is off there is beside the point.',
      ],
    },
    {
      kind: 'qa',
      id: 'f19',
      q: [
        'If the sign must be right at the start and after every possible sequence of steps, what sort of promise is it?',
      ],
      a: [
        'An **invariant**. We can write it as a function of one state that returns a `Bool`, and ask the checker to test it on all reachable states.',
      ],
    },
    {
      kind: 'qa',
      id: 'f20',
      q: ['Does the lamp invariant fail just because we can write down `(On, 0)`?'],
      a: [
        'No, that snapshot is outside the reachable chain. Start the lamp there instead, and the same invariant fails before the first press.',
      ],
    },
    {
      kind: 'qa',
      id: 'f21',
      q: [
        'What does the checker show us so we can tell the difference between a bad drawing and a reachable violation?',
      ],
      a: [
        'A **counterexample**: a behavior starting at an initial state and ending where the promise fails. Each arrow must be a move the model actually allows.',
      ],
    },
    {
      kind: 'law',
      title: 'The Law of Invariants',
      body: [
        'One reachable state that breaks the promise is enough. A snapshot with no route from `init` cannot refute it.',
      ],
    },

    // 4. Two jugs at a fountain
    {
      kind: 'qa',
      id: 'f22',
      q: [
        'You have an unmarked five-gallon jug and an unmarked three-gallon jug. In the model we count whole gallons. How many labels could we write for the pair?',
      ],
      a: [
        'Twenty-four. The big jug can hold `0` through `5`, and the small jug `0` through `3`. We write the big amount first, so `(5, 0)` means big full, small empty.',
      ],
    },
    {
      kind: 'qa',
      id: 'f22a',
      q: ['Could we get four gallons by filling the big jug only partway?'],
      a: [
        'That would be guessing. Our rules let us fill a jug to the brim, empty it, or pour until the source is empty or the other jug is full. Both start empty.',
      ],
    },
    {
      kind: 'qa',
      id: 'f22b',
      q: ['When we pour from a full big jug into an empty small one, which limit stops us?'],
      a: ['The small jug runs out of room first. Three gallons move, leaving two in the big jug.'],
    },
    {
      kind: 'qa',
      id: 'f22c',
      q: ['What if the big jug has two gallons and the small jug is empty?'],
      a: [
        'The source empties first. All two gallons move; the small jug is still a gallon short of full.',
      ],
    },
    {
      kind: 'qa',
      id: 'f25',
      q: ['How does the action express those two stopping points with one calculation?'],
      a: [
        'It takes the smaller of the total water and the small jug’s capacity. That is the small jug’s new amount. Subtract its gain from the old big amount so the pour does not create or lose any water.',
      ],
      aCode: {
        look: 'editor',
        text: `action big_into_small(self) -> State {
    let small = min(self.big + self.small, 3);
    State { big: self.big - (small - self.small), small }
}`,
      },
    },
    {
      kind: 'qa',
      id: 'f25a',
      q: ['If the small jug is already full, does this action refuse to pour?'],
      a: [
        'It does not have a guard. The small amount stays at three, its gain is zero, and the action returns the same state. That is different from an action that returns no state.',
      ],
    },
    {
      kind: 'qa',
      id: 'f23',
      q: [
        'We want a recipe that gets the big jug to four. What promise should we deliberately try to break?',
      ],
      a: [
        'Say the big jug **never** has four. A counterexample to `not_solved` is a recipe. If the invariant holds after a complete check, the allowed moves cannot solve the puzzle.',
      ],
      aCode: {
        look: 'editor',
        text: `fn not_solved(self) -> Bool {
    self.big != 4
}`,
      },
    },
    {
      kind: 'qa',
      id: 'f19a',
      q: ['How does the checker know which promise we want it to test?'],
      a: [
        'The model names it in `invariants`, beside the choices for `init` and `next`. Here that promise is `State::not_solved`.',
      ],
      aCode: {
        look: 'editor',
        text: `model die_hard {
    init = State::init;
    next = State::next;
    invariants = [State::not_solved];
}`,
      },
    },
    {
      kind: 'qa',
      id: 'f24',
      q: ['Try starting by filling the big jug. What is the first label after `(0, 0)`?'],
      a: ['`(5, 0)`. Pouring into the small jug then gives `(2, 3)`, with two gallons left over.'],
    },
    {
      kind: 'qa',
      id: 'f26',
      q: [
        'We want to save those two gallons. How can we get them into the small jug without throwing them away?',
      ],
      a: ['Empty the small jug to get `(2, 0)`. Then it has room to receive both gallons.'],
    },
    {
      kind: 'qa',
      id: 'f27',
      q: ['After that pour, where is the two-gallon measure?'],
      a: ['In the small jug: `(0, 2)`. It leaves exactly one gallon of free space.'],
    },
    {
      kind: 'qa',
      id: 'f28',
      q: ['Which jug should we fill now, if we want to keep that one gallon of free space?'],
      a: ['The big one. The state becomes `(5, 2)`.'],
    },
    {
      kind: 'qa',
      id: 'f29',
      q: ['What happens when we pour from big to small one last time?'],
      a: [
        'Only one gallon fits. We get `(4, 3)`, and `not_solved` is false. Count the starting snapshot too: the recipe takes six moves and has seven states.',
      ],
    },

    // 5. The checker leaves breadcrumbs
    {
      kind: 'qa',
      id: 'f30a',
      q: [
        'We found a recipe by hand. What would a checker put on its first row, before trying any moves?',
      ],
      a: [
        'Just `(0, 0)`, the start. Each later row will contain newly found states, one move farther away than the row before.',
      ],
    },
    {
      kind: 'qa',
      id: 'f30b',
      q: ['Try all six commands from `(0, 0)`. Which states go on the second row?'],
      a: [
        'Only `(0, 3)` and `(5, 0)`. Filling either jug changes the state; emptying or pouring returns the start we already wrote down.',
      ],
    },
    {
      kind: 'qa',
      id: 'f30c',
      q: [
        'From `(0, 3)` and `(5, 0)`, which new label can both ways of starting produce on the third row?',
      ],
      a: [
        '`(5, 3)`. Fill the other jug in either case. Write that state once, even though two moves lead to it.',
      ],
    },
    {
      kind: 'qa',
      id: 'f30d',
      q: ['What are the other new labels on the third row?'],
      a: [
        '`(3, 0)` from pouring small into big, and `(2, 3)` from pouring big into small. Nothing with four in the big jug has turned up yet.',
      ],
    },
    {
      kind: 'qa',
      id: 'f30',
      q: ['Why finish a whole row before following one of its routes farther?'],
      a: [
        'Finishing the row tries all opportunities at that distance before using an extra move. That is **breadth-first search**. A longer route to a violation cannot beat a shorter one; equally short routes may tie.',
      ],
    },
    {
      kind: 'qa',
      id: 'f31',
      q: [
        'Can we fill the big jug, empty it, and keep doing that after the checker has finished with the first two rows?',
      ],
      a: [
        'Yes, there is no limit to how often the behavior can revisit those two states. The checker is not trying to list every behavior.',
      ],
    },
    {
      kind: 'qa',
      id: 'f32',
      q: [
        'Why can the checker skip exploring `(0, 0)` again when it gets there by emptying the big jug?',
      ],
      a: [
        'From that snapshot the same moves are available as at the start. The rules read the current jug amounts, not how we got them. Exploring its successors again would add nothing.',
      ],
    },
    {
      kind: 'qa',
      id: 'f32a',
      q: ['When we first reach `(2, 3)`, what breadcrumb should we keep beside it?'],
      a: [
        'Keep the previous state, `(5, 0)`, and the move, `big_into_small`. Follow the breadcrumbs backward from `(4, 3)` to the start, then read the moves in the other direction.',
      ],
    },
    {
      kind: 'qa',
      id: 'f33',
      q: [
        'Could the checker use a short fingerprint as the only test for whether a state is already on the page?',
      ],
      a: [
        'No, different states can have the same fingerprint. Spock can use the fingerprint to find where to look, but compares the actual state before treating it as already seen.',
      ],
    },
    {
      kind: 'qa',
      id: 'f33a',
      q: [
        'The jug report says `14 distinct states` and `73 generated`. What are those two counts counting?',
      ],
      a: [
        'The first counts different jug snapshots found before the check reports the violation. The second counts candidates it generated, including the initial state and repeated snapshots. Neither is the size of the type.',
      ],
    },
    {
      kind: 'qa',
      id: 'f33b',
      q: ['The report has `depth 7`, but our recipe has six moves. Has a move gone missing?'],
      a: [
        'No, the start is state one in the report. Count the arrows between the seven states to get six moves.',
      ],
    },
    {
      kind: 'rule',
      title: 'The Rule of Breadcrumbs',
      body: [
        'Explore by distance, remember each state once, and keep the move that first got you there.',
      ],
    },

    // 6. Stopping on purpose
    {
      kind: 'qa',
      id: 'f34',
      q: ['Back at the lamp, what happens if we ask for another `press` at `(On, 3)`?'],
      a: [
        'The guard fails. `press` gives no successor, and `next` has no other move. A reachable state with no successor is a **deadlock**.',
      ],
    },
    {
      kind: 'qa',
      id: 'f34a',
      q: ['Is that like pouring from an empty jug and getting back the same amounts?'],
      a: [
        'No, the pour still yields a state. At the lamp’s fourth attempt, nothing is yielded at all.',
      ],
    },
    {
      kind: 'qa',
      id: 'f34b',
      q: ['What breadcrumbs does the `switch_deadlock.spock` check give us?'],
      a: [
        'The start and three presses. The report ends at the stopped state: four snapshots including the start, not a fourth successful press.',
      ],
    },
    {
      kind: 'qa',
      id: 'f35',
      q: ['Is the lamp report telling us that stopping after three presses is bad design?'],
      a: [
        'No, it tells us where the moves run out. Only the model’s author knows whether stopping there was intended.',
      ],
    },
    {
      kind: 'qa',
      id: 'f36',
      q: [
        'How can we say that three presses are a good place to stop without accepting every way of getting stuck?',
      ],
      a: [
        'Name a Boolean function that recognizes the finished state, then set `terminal` to it in the model that has `init` and `next`.',
      ],
      aCode: {
        look: 'editor',
        text: `// In impl DeskLamp:
fn worn_out(self) -> Bool { self.presses == 3 }

// In model switch:
terminal = DeskLamp::worn_out;`,
      },
    },
    {
      kind: 'qa',
      id: 'f36a',
      q: [
        'Suppose we accidentally change the guard to `self.presses < 1`. Would that terminal setting hide the mistake?',
      ],
      a: [
        'No, the lamp would stop after one press, where `worn_out` is false. The checker would still report a deadlock.',
      ],
    },
    {
      kind: 'qa',
      id: 'f36b',
      q: ['Does `terminal` make a state stop even if a move is enabled there?'],
      a: [
        'No, it makes the absence of a successor acceptable at that state. The actions still decide which moves are enabled.',
      ],
    },
    {
      kind: 'rule',
      title: 'The Rule of Deadlocks',
      body: [
        'Let the actions say when a system can move. Let `terminal` say where running out of moves is acceptable.',
      ],
    },
    {
      kind: 'interlude',
      heading: 'A moment for your tea.',
      note: 'An answer can be a route, a broken promise, or a place with no way out. In the next chapter we will ask what happens when there is nothing to choose.',
      reserve: 'This space reserved for biscuit crumbs.',
    },
  ],
  files: [
    { filename: 'jugs.spock', content: JUGS_SPEC },
    { filename: 'switch_deadlock.spock', content: SWITCH_DEADLOCK },
  ],
  checks: [
    {
      command: 'check',
      specFile: 'jugs.spock',
      expectExit: 12,
      expectContains: [
        'invariant State::not_solved is violated',
        '7 states:',
        'State::fill_big',
        'State::big_into_small',
        '14 distinct states, depth 7 (73 generated',
      ],
    },
    {
      command: 'check',
      specFile: 'switch_deadlock.spock',
      expectExit: 11,
      expectContains: [
        'error: deadlock',
        '4 distinct states, depth 4 (4 generated',
      ],
    },
  ],
};
