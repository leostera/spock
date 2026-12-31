import type { ReleasePost } from '../types.ts';

export const V0_14: ReleasePost = {
  slug: 'v0.14',
  version: '0.14.0',
  tag: 'v0.14.0',
  prevTag: 'v0.13.0',
  date: '2026-12-09',
  dateLabel: 'Dec. 9, 2026',
  title: 'Editor LSP, auto-formatting, checked Nat, and unified project suites',
  summary:
    'Brings compiler-backed editor support (spock lsp, spock fmt, Tree-sitter), checked natural numbers (Nat), a clear exists/any split, unified spock check suites, spock generate, and trace examples in 10 languages.',
  ogImage: 'https://spocklang.dev/og/v0.14.png',
  intro: [
    'Spock 0.14.0 makes writing and maintaining `.spock` specs feel like working in a modern programming language: real-time editor diagnostics, canonical formatting, one-command project checking, and starter trace-checking examples in ten languages.',
  ],
  installCmd: 'cargo install --locked spock-cli --version 0.14.0',
  sections: [
    {
      id: 'authoring',
      heading: 'First-class editor support with spock lsp, spock fmt, and Tree-sitter',
      blocks: [
        {
          kind: 'p',
          text: 'You no longer have to run the CLI just to catch a typo or inspect a binding’s type. `spock lsp` runs a compiler-backed language server over stdio with live diagnostics and hover types for Neovim and VS Code. Alongside it, `spock fmt` formats specs while preserving comments (and now autoformats edits live in the browser playground), and a new Tree-sitter grammar powers syntax highlighting.',
        },
      ],
    },
    {
      id: 'language',
      heading: 'Catching subtle spec mistakes earlier: Nat and exists vs. any',
      blocks: [
        {
          kind: 'bullets',
          items: [
            '**Checked `Nat`:** Natural numbers include `0` and treat any negative result as an explicit error rather than silently clamping or wrapping. In `spock prove` and `--symbolic`, `Nat` is treated as unbounded.',
            '**Clearer quantifiers (`exists` vs. `any`):** `exists x: T { .. }` asks a Boolean question; `any p: Proc { .. }` chooses nondeterministic steps inside an action and is rejected if used in a Boolean expression.',
            '**Fair reachability:** The engine checks fair reachability and reports shortest witnesses.',
          ],
        },
      ],
    },
    {
      id: 'suites',
      heading: 'One command to check a project, generate test inputs, and verify 10 languages',
      blocks: [
        {
          kind: 'bullets',
          items: [
            '**Bare `spock` checks your whole `spec/` directory:** `spock test` is replaced by unified `spock check` (and bare `spock`), grading every model against its `expect` clause with `--quiet`, `--ignore-expect`, and `spock init`.',
            '**Rooted modules:** `use` resolves from one predictable project root (`--root` or nearest `spec/` directory) and catches import cycles immediately.',
            '**`spock generate` & live proof progress:** Generate model-derived test inputs that cover actions, guards, and writes, and watch live obligation progress during `spock prove`.',
            '**Ten language trace examples:** Runnable `spock trace` integrations for Go, pytest, Jest, Ruby, Elixir, Erlang, Gleam, Kotlin, C#, and Swift.',
          ],
        },
      ],
    },
  ],
};
