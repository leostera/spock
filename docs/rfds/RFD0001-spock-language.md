# RFD0001 - Spock, the language

- Feature Name: `spock-language`
- Status: Draft
- Author: Leo Ostera
- Start Date: 2026-11-29
- Updated: 2026-11-30

## Summary

Spock is a model-checking language: TLA's logic of actions in a small Rust. A spec is
ordinary data and functions. The state is a struct. An action is a function from a state
to its next states, an invariant is a function to `Bool`, and a model is a block that
picks the actions, the properties and the constants. Every declaration writes its type,
and types look like OCaml's variants and Rust's structs. There is no global mutable state
and there are no primes: an action returns the new state. Spock checks the questions TLA+
answers (invariants, deadlock, step properties, temporal properties under fairness) with
one engine, the compiled one (RFD0004). An external oracle (RFD0003) runs spock and TLC
on the same model and checks that their answers are equivalent.

This RFD replaces the TLA+ prototype (the earlier RFD0001) and the TLA+-shaped `.spock`
syntax (the earlier RFD0003). Spock reads no TLA+.

## Motivation

Leo set the direction on 2026-11-29: "we're building the next TLA+, as in the next
generation model checking language, not the next incremental version of TLA+". Spock has
to express what TLA's logic of actions expresses and give TLC's answers, but nothing else
about TLA+ is a constraint: not its syntax, not its values, not TLC's conventions.

TLA+ is hard to write and to read for reasons that come from its notation, not from its
logic:

- A spec is untyped. `TypeOK` is a convention, and a model may forget to check it.
- Every variable is global and mutable, through primes. An action that forgets an
  `UNCHANGED` allows any value for that variable, and TLC finds it only if an invariant
  happens to look.
- Strings and records with a `type` field stand in for variants, and `CASE` and `IF`
  chains stand in for `match`.
- A model is split between the `.tla` and a `.cfg` with its own grammar.
- Aligned `/\` and `\/` lists are column-sensitive, and operators are `\in`, `\cup`, `\A`.

Programmers already know how to write state machines in Rust or OCaml. Spock lets them
write a spec the same way, and checks it as TLA+ would.

## Goals

- **The logic of actions.** Everything a TLA+ spec checked by TLC expresses can be written
  in spock: assumptions about the constants (`ASSUME`), nondeterministic initial states and
  steps, invariants, deadlock, step properties (`[][P]_vars`), state and step constraints,
  temporal properties (`[]`, `<>`, `~>`) under weak and strong fairness, symmetry and
  views. Refinement follows (Future possibilities).
- **Equivalent to TLC.** On a spec ported from TLA+, spock's answers equal TLC's by
  RFD0003's parity rule: the same verdict, the same distinct states and depth on a
  complete run, and the same length of the shortest counterexample.
- **Typed, with nothing inferred.** Every declaration writes its type. The type checker
  computes an expression's type from its parts and from the declared type it is checked
  against; there are no type variables and no unification.
- **No global mutable state.** A state is a value. An action takes it and returns the next
  ones; what an action doesn't change, it doesn't mention.
- **One engine.** Spock compiles every model; nothing is interpreted (RFD0004).

## Non-goals

- Reading TLA+, PlusCal or `.cfg` files, or translating them. Ports are written by hand.
- TLC's conventions: its value order, its `CHOOSE` witness, its order of exploration and
  its generated-state count (RFD0003).
- Proofs (TLAPS), unbounded data, and symbolic checking (Apalache) in this RFD.
- Modules over several files, in the first version (Unresolved questions).

## Guide-level explanation

### A spec

The lost update: two processes each add one to a shared counter, by reading it into a
register and then writing the register plus one.

```rust
// lost_update.spock

type Proc;

type Pc = | Read | Write | Done

struct State {
    x: Int,
    pc: Map<Proc, Pc>,
    reg: Map<Proc, Int>,
}

impl State {
    action init() -> State {
        State {
            x: 0,
            pc: { p -> Read for p: Proc },
            reg: { p -> 0 for p: Proc },
        }
    }

    action read(self, p: Proc) -> State {
        require self.pc[p] == Read;
        Self { ..self, reg: self.reg.update(p, self.x), pc: self.pc.update(p, Write) }
    }

    action write(self, p: Proc) -> State {
        require self.pc[p] == Write;
        Self { ..self, x: self.reg[p] + 1, pc: self.pc.update(p, Done) }
    }

    action next(self) -> State {
        any p: Proc { self.read(p), self.write(p) }
    }

    fn no_lost_update(self) -> Bool {
        all p: Proc { self.pc[p] == Done } ==> self.x == self.pc.len()
    }
}

model two_procs {
    type Proc = {a, b};
    init = State::init;
    next = State::next;
    invariants = [State::no_lost_update];
}
```

```console
$ spock check lost_update.spock --model two_procs
error: invariant State::no_lost_update is violated
  --> lost_update.spock:37:8
   |
37 |     fn no_lost_update(self) -> Bool {
   |        ^^^^^^^^^^^^^^
a shortest behavior to a state that violates it, 5 states:
  1  State::init
       x = 0
       pc = {a -> Read, b -> Read}
       reg = {a -> 0, b -> 0}
  2  State::read(a)
       pc[a] = Write
  3  State::read(b)
       pc[b] = Write
  4  State::write(a)
       x = 1
       pc[a] = Done
  5  State::write(b)
       pc[b] = Done
two_procs: 12 distinct states, depth 5 (13 generated in 0.04 s)
```

Each state is under the action that reached it, with its arguments. The first is printed
whole, and each later one as the parts its step changed, as `pc[a] = Write`. Values print as
spock writes them.

What to notice:

- **`type Proc;`** is an abstract type: a set of atoms the model chooses
  (`type Proc = {a, b};`). Atoms only compare for equality, so a model can declare their
  type symmetric.
- **`type Pc = | Read | Write | Done`** is a variant. Constructors may carry fields:
  `| Prepared { rm: RM }` or `| Some(Int)`.
- **The state is a struct**, and `init` returns one. The model's state type is whatever
  its `init` returns.
- **An action** returns the next state. `require c;` is a guard: where it is false, the
  action has no successor. `Self { ..self, f: e }` is `self` with the field `f`
  replaced; everything else stays. `self.pc.update(p, Write)` is the map `pc` with `p`'s
  value replaced.
- **`any`** is nondeterminism. `any { a, b }` takes either step, and
  `any p: Proc { self.read(p), self.write(p) }` takes either step for each process, all from
  the same state. The successors are all of theirs. `any` only chooses steps; the Boolean
  "there is" is `exists p: Proc { .. }`.
- **An invariant** is a function from the state to `Bool`.
- **A model** picks the constants, the abstract types, the actions and the properties.

### Types

| Type | Values |
|---|---|
| `Bool` | `true`, `false` |
| `Int` | 64-bit signed integers; overflow is an error in `spock check` (`spock prove` and `--symbolic` use unbounded integers, RFD0009) |
| `Nat` | 0, 1, 2, …; unbounded in SMT, checked i64 representation on CPU, never negative (RFD0018) |
| `lo..hi`, `lo..=hi` | integers in a range, with constant bounds |
| `u8`, `u16`, `u32`, `u64`, `i8`, `i16`, `i32`, `i64` | fixed-width unsigned or signed integers, with checked arithmetic by default |
| `Set<T>` | finite sets |
| `Map<K, V>` | finite maps: a set of keys and a value for each |
| `Seq<T>` | finite sequences, indexed from 0 |
| `(A, B)` | tuples |
| `Option<T>` | `None` or `Some(x)` |
| `struct S { .. }` | structs |
| `type T = \| A \| B { .. }` | variants |
| `type T;` | atoms, given by the model |

Every declaration writes its type: constants, struct fields, constructor fields, function
and action parameters and results. A `let` and a binder take the type of what they are
bound to, which is not inference: that type is already known.

A range is an `Int` with bounds. Arithmetic on ranges gives `Int`, and a range is checked
where types are checked at run time: on every reached state, the way TLC checks `TypeOK`.
Each field of the state whose type has a range anywhere in it (`pc: 0..3`,
`counts: Map<Proc, 0..N>`, a constructor's field) is an invariant named after the field
and its type, as declared: `State.pc: 0..=2`. These come before the model's invariants, in
field order, so a state whose `pc` holds `4` violates `State.pc: 0..=2`. Elsewhere, in
parameters, results and `let`, a range is an `Int`.

**Fixed-width integers** are different from ranges. In [the packet sequence
model](../../specs/packet_sequence.spock), an 8-bit counter goes from 255 to 0 on
`self.number.wrapping_add(1u8)`; ordinary `255u8 + 1u8` is an evaluation error.
`255u8.saturating_add(1u8)` stays at 255. A literal's suffix gives its exact type,
including `-128i8` and `18446744073709551615u64`. There is no implicit widening to
`Int`, or from a smaller width: use a checked conversion such as `n.to_i16()`
or `n.to_int()`. Conversion to `Int` fails above its signed 64-bit maximum.

Two operands of fixed-width arithmetic or comparison must have the same type.
`+`, `-` and `*` check overflow; `.wrapping_*` reduces modulo 2ⁿ and
`.saturating_*` clamps to the type's bounds. Division truncates toward zero.
Division and remainder both fail on zero or signed MIN / −1. On these types
`!` complements the bits; `&`, `|`, `^`, `<<` and `>>` preserve their width.
Shifts check the count (even with a signed operand); use `.wrapping_shl` or
`.wrapping_shr` for a count modulo the width. Signed right shift extends the
sign. Set and map keys and `choose` use mathematical order, so −1i8 precedes 1i8.
Use explicit sets for domains; full-type enumeration is not implemented.

The [contract](../../formal/TypedTLA/TypedTLA/BitVec.lean) covers the
representable values, overflow, shifts and ordering. Both compiled CPU backends
use the same exact arithmetic kernel and intern a scalar by **both** its type and
raw bits, not by an `i64` conversion. GPU and SMT explicitly decline these models
rather than approximate them. A JSON report or log writes the full scalar as
`{"type":"u64","value":"18446744073709551615"}`, including in map keys;
JSON numbers are not a second spelling of fixed-width values.

### Constants

```rust
const N: Int;                  // the model gives it
const LAST: Int = N - 1;       // derived
type Node = 0..N;              // a range type, 0 to N - 1
const QUORUMS: Set<Set<Node>> = majorities();   // derived by a function
```

A constant may use any other constant, and call functions, as long as no constant needs
itself.

### Functions and expressions

Functions are pure and may be recursive:

```rust
fn sum(s: Seq<Int>) -> Int {
    if s.len() == 0 { 0 } else { s.head() + sum(s.tail()) }
}
```

Expressions are Rust's, plus sets, maps and quantifiers:

| Spock | Meaning | TLA+ |
|---|---|---|
| `a && b`, `a \|\| b`, `!a`, `a ==> b` | logic | `/\`, `\/`, `~`, `=>` |
| `a == b`, `a != b` | equality, on any type | `=`, `#` |
| `x in s` | membership | `\in` |
| `s \| t`, `s & t`, `s - t`, `s <= t` | union, intersection, difference, subset | `\cup`, `\cap`, `\`, `\subseteq` |
| `{a, b}`, `{}`, `0..N`, `1..=N` | sets | `{a, b}`, `{}`, `0..N-1`, `1..N` |
| `{ f(x) for x in s if p(x) }` | set comprehension | `{f(x) : x \in {y \in s : p(y)}}` |
| `{ k -> v for k in s }`, `{a -> 1}` | maps | `[k \in s \|-> v]`, `a :> 1` |
| `{ (a, b) -> v for a: A, b: B }` | a map keyed by tuples | `[a \in A, b \in B \|-> v]` |
| `m[k]`, `m.keys()` | lookup, keys | `m[k]`, `DOMAIN m` |
| `m.update(k, v)`, `m.remove(k)` | `m` with `k`'s value `v`, `m` without `k` | `(k :> v) @@ m`, `[x \in DOMAIN m \ {k} \|-> m[x]]` |
| `[a, b]`, `s ++ t`, `s.push(x)` | sequences | `<<a, b>>`, `\o`, `Append` |
| `all x in s { p }`, `exists x: T { p }` | quantifiers | `\A`, `\E` |
| `choose x in s { p }` | the least `x` with `p` | `CHOOSE` |
| `s.len()`, `s.subsets()`, `maps(s, t)` | size, powerset, all maps | `Cardinality`, `SUBSET`, `[s -> t]` |
| `if c { a } else { b }`, `match e { .. }` | conditionals | `IF`, `CASE` |
| `S { ..e, f: 1 }`, `Self { ..self, f }` | a struct with fields replaced | `[e EXCEPT !.f = 1]` |
| `s.update(i, v)` | a sequence with element `i` replaced | `[s EXCEPT ![i + 1] = v]` |
| `enabled(self.a(x))` | `a` has a successor | `ENABLED` |
| `steps_to(self.a(x), t)` | `t` is a successor of `a` | the action `A(x)`, of a step |

A binder is a name, or a tuple of names that takes each element apart:
`{ v for (b, v) in votes if b > 0 }`. A later binder's domain can't use those names, and
the binders of temporal formulas and fairness are names. A map comprehension's key is its
binder, or its binders' names in a tuple.

Braces after a match arm's `=>` start a block, as in Rust, so a set or a map as an arm's
value goes in parentheses: `Some(v) => ({ (v, t) for t in ts })`, `None => ({})`.

### Actions

An action's body is a few statements and then a step:

```rust
action send(self, m: Msg) -> State {
    require self.msgs.len() < CAPACITY;      // a guard
    let msgs = self.msgs | {m};              // a value
    Self { ..self, msgs }                    // the successor, with `msgs: msgs`
}

action receive(self) -> State {
    let m = one_of(self.msgs);               // a branch for each message
    let s = self.deliver(m);                 // a branch for each successor of deliver
    Self { ..s, msgs: s.msgs - {m} }
}
```

- `let x = one_of(s);` branches once for each element of `s`; on an empty set the action
  has no successor.
- `require let Some(x) = e;` is a guard that `e` matches the pattern, and binds the
  pattern's names for the rest of the action: `require let Req(Rd { adr }) = self.buf[p];`.
  A pattern that matches every value guards nothing, so it is an error; write `let`.
- `let t = self.other(..);` with `other` an action branches once for each of its
  successors.
- A step is a state expression, an action call, `any`, `if c { .. } else { .. }` or
  `match`, whose branches are again statements and a step. `any binders { a, b }` is
  `any binders { any { a, b } }`: every arm, for every binding, from the same state, with
  nothing of one arm guarding or binding for another.
- An `action` without `self` is an initial-state action, like `init`.

### Properties and fairness

A step property relates a state to its successor, TLA+'s `[][P]_vars`:

```rust
fn x_grows(self, next: State) -> Bool {
    next.x >= self.x
}
```

A temporal property is a function to `Temporal`. Its predicates are closures over states,
and quantifiers over constant domains work in it as in any expression:

```rust
fn termination() -> Temporal {
    all p: Proc {
        eventually(|s: State| s.pc[p] == Done)
    }
}

fn mutex_progress() -> Temporal {
    all p: Proc {
        leads_to(|s: State| s.pc[p] == Wait, |s: State| s.pc[p] == Critical)
    }
}
```

`always`, `eventually`, `leads_to`, `!`, `&&`, `||` and `==>` build temporal formulas.
A predicate may also be of a step, a closure over a state and its successor. TLA+'s
`[]<><<HCnxt>>_hr`, that infinitely many steps are `HCnxt` steps that change `hr`, is:

```rust
fn always_tick() -> Temporal {
    always(eventually(|s: State, next: State| s.hc_nxt(next) && next.hr != s.hr))
}
```

Under `eventually`, a step counts only if it changes the state, as in TLA+'s `<<A>>_state`,
and `next.hr != s.hr` narrows that to `hr`. A step predicate needs `always` or `eventually`
around it.

To ask about alternative paths instead, `possibly(P)` asks if a target is reachable
and `possibly_fair(P)` additionally requires a fair continuation after visiting it.
Both check every initial state; a successful top-level query can show one shortest
prefix. See [RFD0012](RFD0012-branching-and-bounded-properties.md) for bounds, examples
and the supported combinations. Neither operator is linear `eventually(P)`.

Fairness says which actions must eventually happen:

```rust
model two_procs_live {
    type Proc = {a, b};
    init = State::init;
    next = State::next;
    fairness = [all p: Proc { weakly_fair(|s: State| s.step(p)) }];
    properties = [State::termination];
}
```

`weakly_fair(a)` and `strongly_fair(a)` are TLA+'s `WF` and `SF` of the action the closure
calls. A step counts if it changes the state, or, with `changes: |s: State| (s.x, s.y)`,
if it changes that view.

A fairness may be a property too, as TLA+'s `PROPERTY Liveness` checks `WF_vars(Do(p))`: a
model's `properties` may name a `fn liveness() -> Fairness`, and `weakly_fair(..)` and
`strongly_fair(..)` may be part of a temporal formula. There `weakly_fair(a)` is
`always(eventually(!enabled <a>)) || always(eventually(<a>))` and `strongly_fair(a)` is
`eventually(always(!enabled <a>)) || always(eventually(<a>))`, where `enabled <a>` is that
`a` has a step that counts, and `<a>` that a step is one.

### Models

```rust
model name {
    type Proc = {a, b, c};         // atoms for each abstract type
    const N = 3;                   // a value for each constant without one
    init = State::init;
    next = State::next;
    assumptions = [enough_procs];  // fn() -> Bool of the constants, checked first
    invariants = [State::safe, State::no_overflow];
    inductive = [State::inv1, State::inv2];  // inductive invariant for `spock prove` (RFD0009)
    step_properties = [State::x_grows];
    constraints = [State::bounded];          // states outside it are checked, not explored
    step_constraints = [State::fair_step];   // so are the successors of steps outside it
    properties = [State::termination];
    fairness = [weakly_fair(|s: State| s.next())];
    symmetry = [Proc];
    view = State::view;
    deadlock = false;              // true by default
    terminal = State::is_done;     // states where stopping isn't a deadlock
    hidden = [State::lose];        // steps a system's traces don't log
    check = true;                  // false for a trace-only model
    expect = ok;                   // what `spock check` expects (default: ok)
}
```

Assumptions are TLA+'s `ASSUME`: functions of the constants alone, each of which must be
true, checked in order before any state. A model with assumptions may leave out `init` and
`next`. It then has no states, and checks only its assumptions, as a TLA+ model of ASSUMEs
alone does, so it can't list invariants or properties either.

`symmetry` lists types of atoms that the model may rename: two states that differ by a
renaming count as one (RFD0007). Spock refuses a constant that a renaming changes, but,
as TLC, doesn't check that the spec treats the atoms alike. `choose` among several atoms
of such a type is one place it may not: `choose` answers the least atom, which a renaming
changes, so the model can check fewer states than it should, unnoticed, as in TLC.

`hidden` lists actions that `next` takes steps of but a system doesn't log, as a lost
message. When spock checks a trace of the system against the model, any number of their
steps may come between two lines (RFD0008). Checking the model ignores them.

`terminal` names a `fn(self) -> Bool` of valid terminal states when `deadlock` is true: a
state with no successor where it holds isn't a deadlock (and stutters forever for liveness),
while stopping anywhere else still is. It can't be set alongside `deadlock = false;`.

A model may start from another in the same file with `..base;` first:
`model bug { ..fixed; const CHECK = false; }` keeps `fixed`'s types, constants and
settings, and replaces any it sets itself.

Use `model logs { ..small; check = false; }` when logs need a larger model than
a search can explore. Bare `spock`, `spock check` and `spock prove` load it, report
it as **not checked**, and skip the search or proof even with `--model` or `--filter`.
`spock lint` still runs static checks. `spock trace` validates logs with the original
actions and predicates. Set `check = true;` in a child to include it in checks again.

On unreleased main, `spock check [PATHS...]` and `spock prove [PATHS...]` select every model
under `./spec` by default, or under explicit files/directories.
`--model NAME` selects matching names across files; `--filter SUBSTR` narrows `FILE MODEL`.
A file with several models needs no selector to run them all. `--workers N` is one total
search/solver budget; its default is `$SPOCK_WORKERS`, otherwise the available cores.
`--max-distinct N` caps explicit-state exploration. Full output includes expected failing
traces; `--quiet` changes presentation only. Proof progress reports real phases and
obligation counts on stderr; quiet and JSON suppress it.

Default check/prove exits are 0/all expectations match completely, 1/unexpected semantic
answer, 15/incomplete or unknown, and 150/source/checker/infrastructure error. For raw
actual-outcome exits (0, 10/assumption, 11/deadlock, 12/invariant, 13/property), pass
`--ignore-expect`. `--json` emits actual-report JSONL with additive assessment fields.
RFD0021 is the authoritative suite contract;
[the migration guide](https://spocklang.dev/migration.md) separates main from published 0.13.0 behavior.

`spock trace spec.spock run.jsonl --model name` checks a trace of a system's run against the
model (RFD0008), as JSON lines or as `spock check` prints a behavior. It exits 0 when a
behavior of the model matches the trace, 12/13 for a checked invariant/step-property
violation, 14 when none matches, 16 for a matching trace that fails coverage gates, and
150 for a source/trace/checker error. Trace never grades `expect`.

`spock check [PATHS...]` checks every selected model in parallel, comparing each outcome
against its `expect` setting (`ok` by default, or `deadlock`, `assumption`, `invariant`,
`step_property` or `property`, the last four optionally naming one of the model's items, as
`expect = invariant(State::safe);`), and `spock prove` grades the same way. Bare `spock` is
`spock check` with the same arguments; main removed `spock test` and its 0/1 exits.
An expected counterexample is a passing regression, not a claim that the model is safe.
Unknown, unchecked scope and empty proof scope never become complete proof successes.

## Reference-level explanation

### Lexical structure

- Whitespace and comments (`// ..` and `/* .. */`, which nest) separate tokens. Newlines
  mean nothing.
- Identifiers are `[A-Za-z_][A-Za-z0-9_]*`. Keywords can't be identifiers: `action all
  any as choose const else exists false fn for if impl in let match model require self
  Self spec struct true type use`.
- Integers are decimal, with optional `_` separators.
- Punctuation: `{ } ( ) [ ] < > , ; : :: . .. ..= -> => ==> == != <= >= = ! && || | & + ++
  - * / % _`.

### Grammar

```ebnf
file        = { item } ;
item        = const | type | struct | impl | fn | action | model ;
const       = "const" IDENT ":" type_expr [ "=" expr ] ";" ;
type        = "type" IDENT ";"                                   (* atoms *)
            | "type" IDENT "=" [ "|" ] ctor { "|" ctor } [ ";" ] (* variant *)
            | "type" IDENT "=" type_expr [ "where" expr ] ";" ;   (* alias *)
ctor        = IDENT [ "{" fields "}" | "(" type_expr { "," type_expr } ")" ] ;
struct      = "struct" IDENT "{" fields "}" [ "where" expr ] ;
fields      = [ field { "," field } [ "," ] ] ;
field       = IDENT ":" type_expr [ "where" expr ] ;
impl        = "impl" IDENT "{" { fn | action } "}" ;
fn          = "fn" IDENT "(" params ")" "->" type_expr { clause } block ;
action      = "action" IDENT "(" params ")" "->" type_expr { clause } step_block ;
clause      = ( "requires" | "ensures" ) expr ;
params      = [ "self" [ "," ] ] [ param { "," param } [ "," ] ] ;
param       = IDENT ":" type_expr ;
type_expr   = path [ "<" type_expr { "," type_expr } ">" ]
            | "(" type_expr "," type_expr { "," type_expr } ")"
            | range ;
range       = sum ( ".." | "..=" ) sum ;                         (* constant bounds *)
block       = "{" { "let" pattern "=" expr ";" } expr "}" ;
step_block  = "{" { statement } step "}" ;
statement   = "require" expr ";" | "require" "let" pattern "=" expr ";"
            | "let" pattern "=" expr ";" ;
step        = expr                                (* a state, or an action call *)
            | "any" [ binders ] "{" step_or_block { "," step_or_block } [ "," ] "}"
            | "any" binders step_block
            | "if" expr step_block "else" ( step_block | if_step )
            | "match" expr "{" { pattern "=>" step_or_block "," } "}" ;
model       = "model" IDENT "{" [ ".." IDENT ";" ] { model_item } "}" ;
model_item  = "type" IDENT "=" "{" IDENT { "," IDENT } "}" ";"
            | "const" IDENT "=" expr ";"
            | IDENT "=" expr ";" ;
binders     = binder { "," binder } ;
binder      = pattern ( "in" expr | ":" type_expr ) ;
```

Expressions, from loosest to tightest:

| Level | Operators | Associativity |
|---|---|---|
| 1 | `==>` | right |
| 2 | `\|\|` | left |
| 3 | `&&` | left |
| 4 | `== != < <= > >= in` | none |
| 5 | `\|` | left |
| 6 | `&` | left |
| 7 | `..` `..=` | none |
| 8 | `+ - ++` | left |
| 9 | `* / %` | left |
| 10 | `! -` (prefix) | |
| 11 | `.f` `.0` `.m(..)` `[i]` `(..)` (postfix) | left |

Primary expressions: literals, paths (`x`, `N`, `Read`, `Pc::Read`, `State::init`),
`self`, `( e )`, tuples, set, map and sequence literals and comprehensions, struct
literals `S { f: e, .. }` and `S { ..base, f: e, .. }`, constructor calls `Some(e)` and
`Prepared { rm }`, blocks, `if`, `match`, `all`/`exists`/`choose` with binders and a block,
`any` with arms or with binders and a block, and closures `|s: State| e`. As in Rust, a
struct literal can't be an `if` or `match` scrutinee, or a binder's domain, without
parentheses.

### Names

- A file is one module. Types and constructors share a namespace, and so do constants,
  functions and actions. A constructor is written bare (`Read`) when its name is unique in
  the module or the type expected where it stands says which, and qualified (`Pc::Read`)
  otherwise.
- `impl S { .. }` puts functions and actions in `S`'s namespace: `State::init`. A method's
  first parameter is `self: S`, written `self`, and `Self` in a struct literal is `S`.
- Locals shadow everything; a `let` may shadow an earlier one.

### Types and checking

The checker computes each expression's type from its parts, and checks it against the type
its position declares: a parameter, a field, a result, a `let` with an annotation. Empty
literals (`{}`, `[]`, `None`) need such a position, or another branch of their `if` or
`match`: `if done { None } else { Some(x) }`. Two types are compatible if they are equal
once ranges are read as `Int`, with the Nat rules in RFD0018: Nat widens to Int, and an
Int crossing into a declared Nat is checked by `ToNat` (negative values are errors).
Supported nested boundaries preserve that guarantee; unrebuildable positions are rejected.
Nominal fixed-width integers do not gain implicit width/signedness conversions.

`match` must cover every value of its scrutinee's type, with its arms together:
`match (a, b)` may list the four pairs of `Some(_)` and `None`. The checker names a value
no arm covers, as a pattern: "this `match` doesn't cover `(Some(_), false)`". Only `_` or a
name covers an `Int` or a range.

A `fn` may not call an action, except inside `enabled(..)` and `steps_to(..)`. An action
may call functions and actions. Functions may be recursive; actions may not, since a step
that takes a step of itself has no end. `one_of`, `require` and `any` with steps appear
only in actions; `always`, `eventually`, `leads_to` and closures only in temporal
properties and fairness.

A type alias or struct may end with `where` and a Boolean expression over
`self`. A struct field may refer to its own name in its predicate. The model
checks each occurrence in its constants and reachable states, including
nested values. A concrete function signature that names a refined alias
checks that predicate at the corresponding call boundary.

A function or action may declare Boolean `requires` and `ensures` clauses
after its return type. A call checks every precondition in order, before
any action guards. Each returned value is bound once as `result` for the
postconditions. They see the original parameters, even if the body shadowed
a name. A disabled action has no return to check. A false clause produces
a contract violation with the clause's source location. See
[RFD0009](RFD0009-contracts-and-proofs.md) for the proof obligations and
the distinction between a guard and a contract.

The checker reports the first error in each constant's value and in each function's and
action's body, so one run shows them all, in the order the file has them. An error in a
declaration (a type, a signature, the model) stops it, as a parse error does.

### Values and their order

Values are immutable, and two values are equal when they have the same type and the same
contents. Spock orders the values of each type, which fixes `choose`'s answer, the order
of a set when it is printed, and which state a report shows when several are equally
short:

- `false < true`; integers by number;
- atoms and constructors by their position in the declaration, then a constructor's
  fields in order;
- structs and tuples field by field;
- sets, maps and sequences shorter first, then element by element: a set as its sorted
  elements, a map as its sorted `(key, value)` pairs.

### Meaning

A model is the TLA formula

```text
Init /\ [][Next]_state /\ Fairness
```

where `Init` holds of the states `init` returns, `Next` holds of the steps `(s, t)` with
`t` a successor of `next(s)`, and `state` is the whole state, under its assumptions, which
are formulas of the constants alone, as TLA+'s `ASSUME`s are. So:

- The assumptions must be true: the first false one, in order, stops the check before any
  state, and one whose evaluation fails is an error.
- Behaviors can stutter, as in TLA. A step that returns the same state is a stuttering
  step, and fairness counts only steps that change the state (or the `changes` view).
- An invariant must hold on every reachable state. A constraint bounds the search, as
  TLC's `CONSTRAINT` does: a state that fails it, initial or a successor, is reachable, so
  it is still checked (its range checks, its invariants, and the step properties of the
  step to it), but it isn't counted or explored. A step constraint does the same to the
  successor of a step that fails it, as TLC's `ACTION_CONSTRAINT` does.
- A step property must hold on every step the search finds, to a new state or to one it
  has seen.
- A deadlock is a reachable state where `next` has no successor at all, before
  constraints, when `deadlock` is true.
- `[][P]_state` for a step property `P`: every non-stuttering step satisfies `P`.
- Temporal properties hold on every behavior that satisfies the fairness.
- A step predicate in a temporal formula is TLA+'s `[P]_state` under `always`, which a
  stutter satisfies, and `<<P>>_state` under `eventually`, which a stutter doesn't. The
  operator that counts is the nearest once negations are pushed in, so `!eventually(p)`
  puts `p` under `always`, and `leads_to(p, q)` puts `p` under `always` and `q` under
  `eventually`. So every formula is insensitive to stuttering. A step predicate under
  neither, as in `State::moves ==> always(q)`, is an error, as TLA+'s level check makes it:
  the front end reports it, and `Program::validate` rejects such a program.
- `enabled(a)` is true when `a` has a successor from the current state.
- `steps_to(a, t)` is true when `t` is one of `a`'s successors from the current state. A
  step property asks it of `next` to say which action a step is: `steps_to(self.send(m),
  next)` is TLA+'s `Send(m)` read as a formula of the step.

`a && b`, `a || b` and `a ==> b` evaluate `b` only when `a` doesn't decide them, as TLC
does, so `i < s.len() && s[i] == x` never indexes out of range. A binder over a type
(`exists x: T`) ranges over all its values, which for `Map<K, V>` are the maps with any set of
keys; `maps(s, t)` are those with exactly the keys `s`, TLA+'s `[S -> T]`.

Updates, slices and ranges at their edges:

- `m.update(k, v)` adds `k` to `m` or replaces its value. `s.update(i, v)` replaces the
  element at index `i`, which must be in `s`; sequences grow only by `push` and `++`. A
  part of a part is an update in an update, `m.update(k, S { ..m[k], f: v })`, whose
  `m[k]` needs `k` in `m`.
- `s.slice(i, j)` is the elements from `i` to before `j`, as Rust's `s[i..j]`, and needs
  `0 <= i <= j <= s.len()`.
- `m.remove(k)` is `m` without `k`, or `m` when `k` isn't a key.
- `lo..hi` with `hi <= lo`, and `lo..=hi` with `hi < lo`, are empty.

Errors stop the check and are reported with their source location: integer overflow,
division by zero, a missing map key, a sequence index out of range, `head` or `tail` of
an empty sequence, `choose` with no element, a map literal with a key twice, and a
recursion more than 100,000 calls deep.

### The IR

The front end lowers a module and one model to `spock_ir::Program`
(`crates/spock_ir`), the contract with the engine. Its guarantees:

- every name is resolved to an id, and every expression carries its type;
- the state type's fields, a struct's fields and a variant's constructors are in
  declared order;
- abstract types are atom types with the model's atoms, and every constant is bound to an
  expression of earlier constants, which may call functions that use only earlier constants;
- `require`, `any`, `one_of` and action calls become one small step tree (`Yield`,
  `Stop`, `Let`, `OneOf`, `Any`, `If`, `Match`, `Bind`);
- closures are lifted into functions, with what they capture as extra parameters;
- `steps_to(a, t)` is `enabled` of an action the front end makes, once for each action,
  which takes `a`'s step and stops unless it reaches `t`;
- a fairness in a property is the formula a refinement makes of a fairness (RFD0005), of
  the model's own states;
- each function says whether it is recursive;
- `Option<T>` is a variant with constructors `None` and `Some`.

`Program::validate` checks ids, arities and the model's shapes. The front end owns the
crate; the engine may change it after telling the front end.

### Crates

| Crate | What | Owner |
|---|---|---|
| `spock_syntax` | lexer, parser, syntax tree with spans, diagnostics | front end |
| `spock_types` | names, type checking, lowering to the IR | front end |
| `spock_ir` | the IR | front end, shared |
| `spock_engine` | compiling and checking a `Program` | engine |
| `spock` | the command | front end |
| `spock_oracle` | parity with TLC, an external tool (RFD0003) | front end |

Logos generates the lexer from the token definitions, and the parser is written by hand,
recursive descent over Logos's tokens, so that each error can say what to write (Leo's
decision, 2026-11-29).

### Validation

- The parser and the type checker have tests of every construct and every error.
- Each spec under `specs/` is a port of a TLA+ spec, with the models that check it, and
  is checked on every `cargo gc test`.
- The oracle runs each port against TLC on the original spec (RFD0003).

## Drawbacks

- **No TLA+.** Users bring nothing they wrote in TLA+, and every spec in the corpus has
  to be ported by hand to be checked. The oracle needs ports too.
- **A new language.** People have to learn it, and editors don't know it yet.
- **Types everywhere.** Small specs get longer than their TLA+ versions, and some
  idioms need a declared type (a set of strings becomes a variant).
- **State as one value.** An action that changes one field still names the state it
  returns. `Self { ..self, .. }` keeps that short, but it is never as short as
  `x' = x + 1`.

## Rationale and alternatives

- **Keep TLA+'s syntax, or translate it (the earlier RFD0003).** This was the prototype.
  It kept TLA+'s model of global variables and primes, and every TLC convention, and Leo
  rejected it as "the next incremental version of TLA+".
- **Primes (`x' = e`) instead of returning a state.** That is the logic's own notation,
  and Quint uses it. It brings back the missing-`UNCHANGED` bug, and assignments spread
  over disjunctions are hard to compile and to read.
- **Inference.** It makes small specs shorter, but a spec is read more than written, and
  inference is where a typo becomes a type that nobody wrote.
- **`with` for updates.** Until 2026-11-30, `self with { x = 1, pc[p] = Done }` replaced
  parts of a value by their paths, as TLA+'s `EXCEPT` does. Leo replaced it with functional
  updates (2026-11-30): `Self { ..self, x: 1, pc: self.pc.update(p, Done) }`, Rust's
  struct update with the base first, as in JavaScript, and `update` on maps and sequences.
  Nothing of `with` stays. The IR is the same: both lower to `Update` with paths, and an
  update whose base reads the place it replaces, as `S { ..m[k], f: v }` in
  `m.update(k, ..)`, joins the outer one as the path `[k].f`, so the engine compiles what
  it did before.
- **Strings instead of variants.** TLA+ specs use strings because TLA+ has nothing else.
  Variants are checked, matchable and compact.

## Prior art

- **TLA+ and TLC:** the logic and the answers spock must give. Lesson: the logic is right,
  and the notation and the untyped values are what make specs hard.
- **PlusCal:** imperative algorithms compiled to TLA+, with labels as atomic steps. Spock
  writes the same atomicity with one action per step and a program counter.
- **Quint (Informal Systems):** TLA+ with a programming-language syntax and types, still
  with primes (`x' = e`) and `all { }`/`any { }` blocks. Lesson: the blocks read well,
  and types catch most mistakes before checking starts.
- **P (Microsoft):** state machines that send messages, checked by systematic testing.
  Lesson: programmers model systems readily when the spec looks like code.
- **Verus and Dafny:** Rust and C#-like languages for proofs, with `==>` and quantifiers
  in expressions. Lesson: logic fits in a programming language's syntax.
- **Alloy:** relational specs with a small, typed language and bounded checking. Lesson:
  a few well-chosen constructs go a long way.

## Unresolved questions

### Before acceptance (for Leo)

1. **Annotations on `let` and binders.** They take the type of what they bind, which is
   known, so this RFD doesn't require them. Should they be required anyway?
2. **Strings.** Spock has no `String`, because variants and atoms replace every use the
   corpus has. Should it have one?
3. **Several files (resolved in v0.14.0).** [RFD0020](RFD0020-rooted-modules.md) specifies
   rooted, acyclic `use lib/other` module paths, aliases and instantiation givens.
   RFD0005 separately proposes refinement.
4. **Division.** `/` and `%` round toward zero, as in Rust. TLA+'s `\div` and `%` round
   down. Spock has no `div_euclid` or `rem_euclid` yet, so ports keep the dividend
   nonnegative where it matters: `(p + N - 1) % N` for TLA+'s `(p - 1) % N`. Where they
   can't, they define TLA+'s: Disruptor_MPMC asks whether sequence numbers below zero are
   published, so `disruptor_mpmc.spock` has `modulo` and `floor_div`. Keep Rust's?
5. **Sums.** Spock has no sum or fold, so ports sum with recursive functions: `ewd998.spock`
   sums a range of nodes, and `huang.spock` a set of processes, taking one with `choose`.
   A sum can't go through a set comprehension, which would drop equal values. Add
   `sum x in s { e }`, a binder like `all` and `exists`?

### Out of scope

- Refinement, proofs and symbolic checking.

## Future possibilities

- **Refinement, several files and instances**, which RFD0005 proposes: a function maps a
  state to a higher-level spec's, and `refines = [high::main via State::abs];` checks that
  every step maps to a step or a stutter of the higher spec, and that its fairness holds.
- **The cache (RFD0002)**, keyed on the IR instead of files.
- **Unit tests in specs.** Actions and invariants are functions, so `test` blocks can call
  them on literal states, as assumptions call functions on the constants.
