import type { ReleasePost } from '../types.ts';

const account = `type Balance = Int where self >= 0;

fn debit(b: Balance, n: Int) -> Balance
    requires n > 0 && n <= b
    ensures result == b - n
{ b }

struct Account { balance: Balance }
impl Account {
    action init() -> Account { Account { balance: 2 } }

    action pay(self, n: Int) -> Account
        requires n > 0
        ensures result.balance == self.balance - n
    {
        require self.balance >= n;
        Account { balance: debit(self.balance, n) }
    }

    action next(self) -> Account { self.pay(1) }
}
model payments {
    init = Account::init;
    next = Account::next;
    deadlock = false;
}`;

// Use the playground’s uncompressed link format so the listing and the editor share one source.
const packed = btoa(String.fromCharCode(...new TextEncoder().encode(account)))
  .replace(/\+/g, '-')
  .replace(/\//g, '_')
  .replace(/=+$/, '');
const playground = `/try#file=account.spock&spec=r${packed}`;

export const V0_21: ReleasePost = {
  slug: 'v0.21',
  version: '0.21.0',
  tag: 'v0.21.0',
  prevTag: 'v0.20.0',
  date: '2026-12-28',
  dateLabel: 'Dec. 28, 2026',
  title: 'Who broke the contract?',
  summary:
    'How many one-credit coffees can you buy with two credits? Try a broken payment, find the call your model missed, and prove the fix.',
  ogImage: 'https://spocklang.dev/og/v0.21.png',
  intro: [
    'You’ve got two credits on your coffee card. A coffee costs one credit. How many coffees can you buy?',
    'With the payment code below, **as many as you like**. The café hands you a coffee and your balance stays at two. Your “balance never goes negative” check passes every time.',
    'Spock 0.21.0 lets you say exactly what a payment should do. When something goes wrong, you can tell who broke the contract. Did the caller ask for something it shouldn’t have? Or did the function give back the wrong answer?',
    'Already on Spock 0.19 or later? Run `spock upgrade`. For a fresh install, use the command below.',
  ],
  installCmd: 'curl -fsSL https://spocklang.dev/install.sh | sh',
  sections: [
    {
      id: 'debit',
      heading: 'Catch the first free coffee',
      blocks: [
        {
          kind: 'p',
          text: 'Let’s put the rules right on `debit`. The caller has to spend a positive amount no greater than the balance (**`requires`**). In return, `debit` has to subtract exactly that amount (**`ensures`**). The `where` clause keeps `Balance` nonnegative.',
        },
        {
          kind: 'p',
          text: `[Open the coffee card in the playground](${playground}) and press **Check**, or save this file and follow along in your terminal.`,
        },
        {
          kind: 'code',
          lang: 'spock',
          caption: 'Save as account.spock',
          code: account,
        },
        {
          kind: 'code',
          lang: 'terminal',
          code: `$ spock check account.spock
error: ensures clause failed in debit(2, 1) returning 2
 --> account.spock:5:5
  |
5 |     ensures result == b - n
  |     ^^^^^^^^^^^^^^^^^^^^^^^`,
        },
        {
          kind: 'p',
          text: 'The caller kept its end of the bargain. We had two credits and asked to spend one. But `debit(2, 1)` returned `2`. Right there on line 6, `{ b }` hands back the old balance.',
        },
        {
          kind: 'callout',
          title: 'What would a caller bug look like?',
          text: 'Try changing `self.pay(1)` to `self.pay(0)`. Now Spock points to `requires n > 0` in `pay`. Compare that with `require self.balance >= n`, without the “s”. That’s a guard. When you run out of credit, it stops you from buying another coffee. Change the call back to `self.pay(1)` for the next step.',
        },
      ],
    },
    {
      id: 'proof',
      heading: 'What if someone orders two coffees?',
      blocks: [
        {
          kind: 'p',
          text: 'A coffee costs one credit, so let’s change the body of `debit` from `{ b }` to `{ b - 1 }`. Run `spock check account.spock` again. It passes! Spock visits all three balances, `2 → 1 → 0`.',
        },
        {
          kind: 'p',
          text: 'Look at `next`, though. We only ever call `pay(1)`. What happens when a friend comes along and we buy both coffees in one go? In the playground, try `self.pay(2)` to see it fail. In the terminal, leave `next` alone and let Spock find the missing case for you.',
        },
        {
          kind: 'code',
          lang: 'terminal',
          caption: 'Ask Spock to prove the contract for every allowed input',
          code: `$ spock prove account.spock
error: function debit / ensures debit [b = 5, n = 2]`,
        },
        {
          kind: 'p',
          text: 'In this run, Spock found a card with five credits. Buy two coffees and you’ll have four credits left. You should have three. **`spock check`** explored every payment our model makes. **`spock prove`** found a payment the function promises to handle, even though our model never makes it.',
        },
        {
          kind: 'code',
          lang: 'spock',
          caption: 'Replace debit with the version that charges the full amount',
          code: `fn debit(b: Balance, n: Int) -> Balance
    requires n > 0 && n <= b
    ensures result == b - n
{ b - n }`,
        },
        {
          kind: 'code',
          lang: 'terminal',
          code: `$ spock check account.spock
$ spock check account.spock --symbolic --depth 4
$ spock prove account.spock`,
        },
        {
          kind: 'p',
          text: 'All three pass. The middle command checks paths up to depth four. The last one proves all 12 obligations, including a surprisingly useful check on the contract itself.',
        },
        {
          kind: 'p',
          text: 'Try changing the first `requires` to `requires n > 0 && n <= 0`. No amount could satisfy both conditions. That would make any promise about the result trivially true. By default, `spock prove` catches this and reports a **vacuous proof**. Put `n <= b` back to finish the fix.',
        },
        {
          kind: 'p',
          text: 'You can use `Balance` inside records, collections and enum variants, too. Spock checks each possible result of an enabled action. Models with contracts run on the CPU even with `--gpu`. See the [contract guide](https://github.com/leostera/spock/blob/v0.21.0/docs/rfds/RFD0009-contracts-and-proofs.md) for the limits on symbolic checks of recursive functions and random actions.',
        },
      ],
    },
    {
      id: 'traces',
      heading: 'Replay the one run that failed in CI',
      blocks: [
        {
          kind: 'p',
          text: 'Two seats are booked. You reserve a third. Somehow, the booking system says you have *one* seat. Can you get the same failure on your laptop?',
        },
        {
          kind: 'p',
          text: 'Save [ledger.spock](/examples/v0.21/ledger.spock) and [driver.py](/examples/v0.21/driver.py) in the same directory. The spec tells Spock how reservations work. The Python driver plays the part of our buggy booking system.',
        },
        {
          kind: 'code',
          lang: 'terminal',
          caption: 'With Python 3 installed, run all seeds, then replay the failing one',
          code: `$ spock test ledger.spock
$ spock test ledger.spock --seed 3`,
        },
        {
          kind: 'p',
          text: 'Seeds 0, 1 and 2 release a seat. Seed 3 tries to reserve one. Both commands catch the same mistake. With `mode = drive` and `strategy = coverage`, earlier runs used to influence which action Spock picked next. Now you can skip straight to the failing seed.',
        },
        {
          kind: 'p',
          text: 'There’s a single line to fix in `driver.py`. Both operations subtract one. Make the change below and run `spock test ledger.spock` again. All six runs pass.',
        },
        {
          kind: 'code',
          lang: 'terminal',
          caption: 'The fix in driver.py',
          code: `-        delta = -1
+        delta = 1 if request["action"] == "State::reserve" else -1`,
        },
        {
          kind: 'p',
          text: 'What if the booking system says “sold out” and changes your reservation anyway? Spock now checks that a refused step leaves the state alone. When it shortens a failing run, it also keeps refused and unsupported calls out of the replay.',
        },
      ],
    },
    {
      id: 'temporal',
      heading: 'Could that failure happen on a fair run?',
      blocks: [
        {
          kind: 'p',
          text: 'Suppose your server can get stuck in a loop. It’s ready to acknowledge a request the whole time, but the loop never lets it send the reply. You’ve asked Spock to assume that a reply that stays enabled eventually goes out. Should a bug you can reach only by getting stuck in that loop count?',
        },
        {
          kind: 'p',
          text: 'Under that fairness assumption, no. When checking `guarantees`, Spock now asks whether the steps leading to a failure can be part of a fair run. If there’s another way to reach the bug and still send the reply, Spock can show you that path. If a bounded symbolic check can’t settle the question, it says the result is inconclusive.',
        },
        {
          kind: 'p',
          text: 'Bringing a spec over from TLA+? Run `spock migrate` again if it uses fairness or `EXCEPT`. Spock now tracks the same variables as TLA+ when deciding whether a step counts toward fairness. An `EXCEPT` update at a missing key also leaves the function unchanged.',
        },
      ],
    },
    {
      id: 'performance',
      heading: 'Check nearly ten million states between edits',
      blocks: [
        {
          kind: 'p',
          text: 'When we checked the [Slush](https://github.com/leostera/spock/blob/v0.21.0/specs/slush.spock) consensus protocol, Spock explored **9,886,336 states in 8.55 seconds**, down from 10.41. On x86-64, Spock now asks for the next few states from memory while it’s still checking the current ones.',
        },
        {
          kind: 'code',
          lang: 'terminal',
          caption: 'Try it from the root of the Spock repository',
          code: '$ spock check specs/slush.spock --model medium --workers 4 --no-cache',
        },
        {
          kind: 'table',
          headers: ['Model', 'Distinct states', 'Before prefetch', 'After prefetch'],
          numericCols: [1, 2, 3],
          rows: [
            ['Slush · medium', '9,886,336', '10.41 s', '8.55 s'],
            ['Boulanger · three_procs', '7,866,982', '8.90 s', '7.50 s'],
          ],
        },
        {
          kind: 'p',
          text: 'We isolated the effect of prefetching on a shared Threadripper 2990WX with four workers and caching off. Each time is the median of four runs, alternating between builds. Every pair agreed on the verdict, state counts and search depth.',
        },
        {
          kind: 'p',
          text: 'On Apple Silicon, running out of room in the GPU’s first table used to mean starting the search over. Metal now keeps the levels it’s already explored. On an M1 Ultra, that took [one duplicate-heavy search](https://github.com/leostera/spock/blob/v0.21.0/docs/rfds/RFD0010-gpu-model-checking.md) from 161.5 ms to 113.5 ms. Those are median process times across eight warm pairs on `dup_wide`. Both builds found 278,528 distinct states.',
        },
      ],
    },
    {
      id: 'more',
      heading: 'A few more things to try',
      blocks: [
        {
          kind: 'bullets',
          items: [
            '**Can someone you removed get access back?** In the [revoked delegation example](https://github.com/leostera/spock/blob/v0.21.0/examples/revoked_delegation.spock), you revoke a direct grant from `0` to `2`. Spock finds a way back in through `0 → 1 → 2`. Run `spock check examples/revoked_delegation.spock` from the repo root. Both tests pass because the first expects that loophole and the second closes it.',
            '**Keep a large model just for replay.** Set `check = false;` in the model and you can still validate recorded traces against it. The suite lists it as skipped and leaves it out of the pass count.',
            '**Give each search a deadline.** Try `spock check account.spock --max-seconds 5`. An explicit CPU search that hits its limit reports an error. For symbolic checks, `--timeout` sets a limit per solver query.',
            '**Record what you can see.** If your C++ service logs balances but doesn’t know which action changed them, the recorder now accepts observations without action names. You can also mark a trace complete.',
            '**See what the proofs cover.** The [Lean proof guide](https://github.com/leostera/spock/tree/v0.21.0/formal/TypedTLA) lists each model’s assumptions and which connections to the Rust implementation still need a proof.',
          ],
        },
      ],
    },
    {
      id: 'thanks',
      heading: 'Thanks for the bug reports and examples',
      blocks: [
        {
          kind: 'p',
          text: 'Thanks to [Josh Vera](https://github.com/joshvera) for trace and liveness cases, [Robert Penner](https://github.com/robertpenner) for questions about floating-point numbers and proofs, and [HIIKA](https://github.com/HIIKA) for the question behind the delegation example.',
        },
        {
          kind: 'p',
          text: '[Pablo Seibelt](https://github.com/sicarul) and Claude reported seven workflow and replay issues. [Tomás Senart](https://github.com/tsenart) and [Perfloop Agent](https://github.com/perfloop-agent) spotted the opportunity to prefetch states on x86-64 and a bug in how Spock ordered signed numbers.',
        },
      ],
    },
  ],
};
