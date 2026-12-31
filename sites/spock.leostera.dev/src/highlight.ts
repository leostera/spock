/**
 * Zero-dependency, single-pass O(n) syntax highlighter for all code samples on spocklang.dev.
 *
 * Emits semantic `<span class="...">` tokens with strict HTML escaping and zero inline styles
 * (strict-CSP safe). Styled across dark code frames, light/dark comparison cards, The Little
 * Checker book, and the `/try` playground via CSS custom properties.
 *
 * Token classes:
 *  - `c`: comment
 *  - `k`: keyword
 *  - `b`: builtin / temporal / contract operator / enum builtin (Some, None, Ok, Err)
 *  - `t`: type / variant (primitive types + PascalCase identifiers)
 *  - `f`: function / action / method call or definition
 *  - `s`: string or char literal
 *  - `n`: numeric literal
 *  - `g`: ghost field (`#field`), CLI flag (`--gpu`), or attribute (`#[...]`)
 *  - `o`: operator / symbolic punctuation (`==>`, `->`, `..=`, `::`, `\in`, `/\`, `?`, ...)
 */
import { esc } from './html.ts';

export type CodeLang =
  | 'spock'
  | 'rust'
  | 'ts'
  | 'lemmascript'
  | 'tla'
  | 'quint'
  | 'sh'
  | 'terminal';

const span = (cls: string, text: string): string => `<span class="${cls}">${esc(text)}</span>`;

const isIdentStart = (ch: string): boolean => /[A-Za-z_]/.test(ch);
const isIdentCont = (ch: string): boolean => /[A-Za-z0-9_]/.test(ch);
const isDigit = (ch: string): boolean => ch >= '0' && ch <= '9';
const isUpper = (ch: string): boolean => ch >= 'A' && ch <= 'Z';

function nextNonSpace(src: string, idx: number): string {
  while (idx < src.length && (src[idx] === ' ' || src[idx] === '\t')) idx++;
  return src[idx] ?? '';
}

function readString(src: string, start: number, quote: string): number {
  let i = start + 1;
  while (i < src.length) {
    const ch = src[i]!;
    if (ch === '\\') {
      i += 2;
      continue;
    }
    if (ch === quote) return i + 1;
    if (ch === '\n' && quote !== '`') return i;
    i++;
  }
  return i;
}

function readNumber(src: string, start: number, allowSuffix: boolean): number {
  let i = start;
  if (src[i] === '0' && (src[i + 1] === 'x' || src[i + 1] === 'X' || src[i + 1] === 'b' || src[i + 1] === 'B' || src[i + 1] === 'o' || src[i + 1] === 'O')) {
    i += 2;
    while (i < src.length && /[0-9a-fA-F_]/.test(src[i]!)) i++;
  } else {
    while (i < src.length && (isDigit(src[i]!) || src[i] === '_')) i++;
    if (src[i] === '.' && src[i + 1] !== '.' && isDigit(src[i + 1] ?? '')) {
      i++;
      while (i < src.length && (isDigit(src[i]!) || src[i] === '_')) i++;
    }
    if ((src[i] === 'e' || src[i] === 'E') && (isDigit(src[i + 1] ?? '') || ((src[i + 1] === '+' || src[i + 1] === '-') && isDigit(src[i + 2] ?? '')))) {
      i++;
      if (src[i] === '+' || src[i] === '-') i++;
      while (i < src.length && (isDigit(src[i]!) || src[i] === '_')) i++;
    }
  }
  if (allowSuffix) {
    // Type suffixes such as `u8`, `i64`, `f16`, `f32`, `f64`, `f8`, `r`, `usize`
    if (i < src.length && isIdentStart(src[i]!)) {
      let j = i;
      while (j < src.length && isIdentCont(src[j]!)) j++;
      const suf = src.slice(i, j);
      if (/^(?:[ui](?:8|16|32|64|128|size)|f(?:8|16|32|64)|r)$/.test(suf)) {
        i = j;
      }
    }
  }
  return i;
}

// ── Spock ───────────────────────────────────────────────────────────────────────────────────

const SPOCK_KEYWORDS = new Set([
  'use', 'const', 'type', 'enum', 'struct', 'actor', 'trait', 'impl', 'fn', 'action',
  'spec', 'test', 'model', 'let', 'require', 'requires', 'ensures', 'invariant', 'any', 'all', 'exists',
  'choose', 'random', 'as', 'in', 'if', 'else', 'match', 'receive', 'send', 'send_all',
  'for', 'self', 'Self', 'true', 'false', 'via', 'where', 'extends', 'expect',
]);

const SPOCK_BUILTINS = new Set([
  'always', 'eventually', 'leads_to', 'weakly_fair', 'strongly_fair',
  'possibly', 'possibly_next', 'possibly_fair', 'inevitably', 'potentially_always',
  'once', 'historically', 'since', 'previously', 'weak_previously', 'prev_distinct',
  'within', 'almost_surely', 'positively', 'enabled', 'one_of', 'subsets', 'maps',
  'Some', 'None', 'Ok', 'Err',
]);

const SPOCK_TYPES = new Set([
  'Int', 'Nat', 'Bool', 'String', 'Char', 'Rational', 'Set', 'Map', 'Seq',
  'Option', 'Result', 'Temporal', 'Fairness',
  'u8', 'u16', 'u32', 'u64', 'i8', 'i16', 'i32', 'i64',
  'f8', 'f16', 'f32', 'f64',
]);

const SPOCK_OPS = ['==>', '..=', '::', '->', '..', '==', '!=', '<=', '>=', '&&', '||', '?'];

function highlightSpock(src: string): string {
  let out = '';
  let i = 0;
  let prevWord = '';

  while (i < src.length) {
    const ch = src[i]!;

    // Line comment
    if (ch === '/' && src[i + 1] === '/') {
      const nl = src.indexOf('\n', i);
      const end = nl < 0 ? src.length : nl;
      out += span('c', src.slice(i, end));
      i = end;
      continue;
    }
    // Block comment
    if (ch === '/' && src[i + 1] === '*') {
      const close = src.indexOf('*/', i + 2);
      const end = close < 0 ? src.length : close + 2;
      out += span('c', src.slice(i, end));
      i = end;
      continue;
    }
    // String or char literal
    if (ch === '"' || ch === "'") {
      const end = readString(src, i, ch);
      out += span('s', src.slice(i, end));
      prevWord = '';
      i = end;
      continue;
    }
    // Ghost field (`#field`)
    if (ch === '#' && isIdentStart(src[i + 1] ?? '')) {
      let j = i + 2;
      while (j < src.length && isIdentCont(src[j]!)) j++;
      out += span('g', src.slice(i, j));
      prevWord = '';
      i = j;
      continue;
    }
    // Numeric literal
    if (isDigit(ch)) {
      const end = readNumber(src, i, true);
      out += span('n', src.slice(i, end));
      prevWord = '';
      i = end;
      continue;
    }
    // Identifier
    if (isIdentStart(ch)) {
      let j = i + 1;
      while (j < src.length && isIdentCont(src[j]!)) j++;
      const word = src.slice(i, j);
      if (SPOCK_KEYWORDS.has(word)) {
        out += span('k', word);
      } else if (SPOCK_BUILTINS.has(word)) {
        out += span('b', word);
      } else if (SPOCK_TYPES.has(word) || (isUpper(word[0]!) && /[a-z0-9]/.test(word))) {
        out += span('t', word);
      } else if (
        prevWord === 'fn' ||
        prevWord === 'action' ||
        prevWord === 'invariant' ||
        nextNonSpace(src, j) === '('
      ) {
        out += span('f', word);
      } else if (isUpper(word[0]!) && word.length > 1) {
        // ALL_CAPS constants (e.g. MAX, RM, PROC)
        out += span('t', word);
      } else {
        out += esc(word);
      }
      prevWord = word;
      i = j;
      continue;
    }
    // Multi-char operators
    const op = SPOCK_OPS.find((o) => src.startsWith(o, i));
    if (op) {
      out += span('o', op);
      prevWord = '';
      i += op.length;
      continue;
    }
    out += esc(ch);
    if (ch !== ' ' && ch !== '\t' && ch !== '\n') prevWord = '';
    i++;
  }
  return out;
}

// ── Rust ────────────────────────────────────────────────────────────────────────────────────

const RUST_KEYWORDS = new Set([
  'as', 'async', 'await', 'break', 'const', 'continue', 'crate', 'else', 'enum', 'extern',
  'false', 'fn', 'for', 'if', 'impl', 'in', 'let', 'loop', 'match', 'mod', 'move', 'mut',
  'pub', 'ref', 'return', 'self', 'Self', 'static', 'struct', 'super', 'trait', 'true',
  'type', 'unsafe', 'use', 'where', 'while', 'dyn',
]);

const RUST_BUILTINS = new Set(['Some', 'None', 'Ok', 'Err', 'Box', 'Vec', 'String', 'Option', 'Result']);

const RUST_TYPES = new Set([
  'bool', 'char', 'str', 'u8', 'u16', 'u32', 'u64', 'u128', 'usize',
  'i8', 'i16', 'i32', 'i64', 'i128', 'isize', 'f32', 'f64',
]);

function highlightRust(src: string): string {
  let out = '';
  let i = 0;
  let prevWord = '';

  while (i < src.length) {
    const ch = src[i]!;
    if (ch === '/' && src[i + 1] === '/') {
      const nl = src.indexOf('\n', i);
      const end = nl < 0 ? src.length : nl;
      out += span('c', src.slice(i, end));
      i = end;
      continue;
    }
    if (ch === '/' && src[i + 1] === '*') {
      const close = src.indexOf('*/', i + 2);
      const end = close < 0 ? src.length : close + 2;
      out += span('c', src.slice(i, end));
      i = end;
      continue;
    }
    if (ch === '#' && (src[i + 1] === '[' || (src[i + 1] === '!' && src[i + 2] === '['))) {
      const close = src.indexOf(']', i);
      const end = close < 0 ? src.length : close + 1;
      out += span('g', src.slice(i, end));
      prevWord = '';
      i = end;
      continue;
    }
    if (ch === '"') {
      const end = readString(src, i, '"');
      out += span('s', src.slice(i, end));
      prevWord = '';
      i = end;
      continue;
    }
    if (ch === "'" && src[i + 1] && src[i + 2] === "'" && src[i + 1] !== '\\') {
      out += span('s', src.slice(i, i + 3));
      prevWord = '';
      i += 3;
      continue;
    }
    if (isDigit(ch)) {
      const end = readNumber(src, i, true);
      out += span('n', src.slice(i, end));
      prevWord = '';
      i = end;
      continue;
    }
    if (isIdentStart(ch)) {
      let j = i + 1;
      while (j < src.length && isIdentCont(src[j]!)) j++;
      const word = src.slice(i, j);
      if (src[j] === '!' && !RUST_KEYWORDS.has(word)) {
        out += span('b', `${word}!`);
        prevWord = '';
        i = j + 1;
        continue;
      }
      if (RUST_KEYWORDS.has(word)) out += span('k', word);
      else if (RUST_BUILTINS.has(word)) out += span('b', word);
      else if (RUST_TYPES.has(word) || isUpper(word[0]!)) out += span('t', word);
      else if (prevWord === 'fn' || nextNonSpace(src, j) === '(') out += span('f', word);
      else out += esc(word);
      prevWord = word;
      i = j;
      continue;
    }
    const op = ['::', '->', '=>', '..=', '..', '==', '!=', '<=', '>=', '&&', '||', '?'].find((o) => src.startsWith(o, i));
    if (op) {
      out += span('o', op);
      prevWord = '';
      i += op.length;
      continue;
    }
    out += esc(ch);
    if (ch !== ' ' && ch !== '\t' && ch !== '\n') prevWord = '';
    i++;
  }
  return out;
}

// ── TypeScript / LemmaScript ────────────────────────────────────────────────────────────────

const TS_KEYWORDS = new Set([
  'as', 'async', 'await', 'break', 'case', 'catch', 'class', 'const', 'continue', 'default',
  'else', 'enum', 'export', 'extends', 'false', 'finally', 'for', 'from', 'function', 'if',
  'implements', 'import', 'in', 'instanceof', 'interface', 'let', 'new', 'null', 'of',
  'readonly', 'return', 'static', 'switch', 'this', 'throw', 'true', 'try', 'type', 'typeof',
  'undefined', 'var', 'while', 'yield',
]);

const TS_TYPES = new Set([
  'number', 'string', 'boolean', 'void', 'any', 'unknown', 'never', 'bigint', 'symbol', 'object',
]);

function highlightTs(src: string, lemma: boolean): string {
  let out = '';
  let i = 0;
  let prevWord = '';

  while (i < src.length) {
    const ch = src[i]!;
    if (ch === '/' && src[i + 1] === '/') {
      const nl = src.indexOf('\n', i);
      const end = nl < 0 ? src.length : nl;
      const line = src.slice(i, end);
      if (lemma && line.startsWith('//@')) {
        // Highlight LemmaScript specification annotations (`//@ requires ...`) distinctly.
        out += span('b', '//@') + highlightTs(line.slice(3), false);
      } else {
        out += span('c', line);
      }
      i = end;
      continue;
    }
    if (ch === '/' && src[i + 1] === '*') {
      const close = src.indexOf('*/', i + 2);
      const end = close < 0 ? src.length : close + 2;
      out += span('c', src.slice(i, end));
      i = end;
      continue;
    }
    if (ch === '"' || ch === "'" || ch === '`') {
      const end = readString(src, i, ch);
      out += span('s', src.slice(i, end));
      prevWord = '';
      i = end;
      continue;
    }
    if (isDigit(ch)) {
      const end = readNumber(src, i, false);
      out += span('n', src.slice(i, end));
      prevWord = '';
      i = end;
      continue;
    }
    if (isIdentStart(ch)) {
      let j = i + 1;
      while (j < src.length && isIdentCont(src[j]!)) j++;
      const word = src.slice(i, j);
      if (TS_KEYWORDS.has(word) || word === 'requires' || word === 'ensures' || word === 'invariant') {
        out += span('k', word);
      } else if (TS_TYPES.has(word) || isUpper(word[0]!)) {
        out += span('t', word);
      } else if (prevWord === 'function' || nextNonSpace(src, j) === '(') {
        out += span('f', word);
      } else {
        out += esc(word);
      }
      prevWord = word;
      i = j;
      continue;
    }
    const op = ['===', '!==', '=>', '..', '==', '!=', '<=', '>=', '&&', '||', '+=', '-='].find((o) => src.startsWith(o, i));
    if (op) {
      out += span('o', op);
      prevWord = '';
      i += op.length;
      continue;
    }
    out += esc(ch);
    if (ch !== ' ' && ch !== '\t' && ch !== '\n') prevWord = '';
    i++;
  }
  return out;
}

// ── TLA+ ────────────────────────────────────────────────────────────────────────────────────

const TLA_KEYWORDS = new Set([
  'MODULE', 'EXTENDS', 'VARIABLES', 'VARIABLE', 'CONSTANTS', 'CONSTANT', 'UNCHANGED',
  'IF', 'THEN', 'ELSE', 'LET', 'IN', 'CASE', 'OTHER', 'CHOOSE', 'EXCEPT', 'DOMAIN',
  'SUBSET', 'UNION', 'ENABLED', 'ASSUME', 'THEOREM', 'PROOF', 'QED', 'LOCAL', 'INSTANCE',
  'WITH', 'TRUE', 'FALSE', 'BOOLEAN', 'STRING',
]);

function highlightTla(src: string): string {
  let out = '';
  let i = 0;

  while (i < src.length) {
    const ch = src[i]!;
    // Line comment `\* ...`
    if (ch === '\\' && src[i + 1] === '*') {
      const nl = src.indexOf('\n', i);
      const end = nl < 0 ? src.length : nl;
      out += span('c', src.slice(i, end));
      i = end;
      continue;
    }
    // Block comment `(* ... *)`
    if (ch === '(' && src[i + 1] === '*') {
      const close = src.indexOf('*)', i + 2);
      const end = close < 0 ? src.length : close + 2;
      out += span('c', src.slice(i, end));
      i = end;
      continue;
    }
    // String
    if (ch === '"') {
      const end = readString(src, i, '"');
      out += span('s', src.slice(i, end));
      i = end;
      continue;
    }
    // LaTeX-style operators (`\in`, `\subseteq`, `\cup`, `\cap`, `\A`, `\E`, `\notin`, etc.)
    if (ch === '\\' && isIdentStart(src[i + 1] ?? '')) {
      let j = i + 2;
      while (j < src.length && isIdentCont(src[j]!)) j++;
      out += span('b', src.slice(i, j));
      i = j;
      continue;
    }
    // Number
    if (isDigit(ch)) {
      const end = readNumber(src, i, false);
      out += span('n', src.slice(i, end));
      i = end;
      continue;
    }
    // Identifier (plus optional prime `'`)
    if (isIdentStart(ch)) {
      let j = i + 1;
      while (j < src.length && isIdentCont(src[j]!)) j++;
      const word = src.slice(i, j);
      const primed = src[j] === "'";
      if (TLA_KEYWORDS.has(word)) {
        out += span('k', word);
      } else if (nextNonSpace(src, j) === '=' && src.slice(j).trimStart().startsWith('==')) {
        out += span('f', word);
      } else if (isUpper(word[0]!) && word.length >= 2) {
        out += span('t', word);
      } else {
        out += esc(word);
      }
      if (primed) {
        out += span('o', "'");
        j++;
      }
      i = j;
      continue;
    }
    const op = ['|->', '==', '/\\', '\\/', '->', '<<', '>>', '<=', '>=', '~=', '#'].find((o) => src.startsWith(o, i));
    if (op) {
      out += span('o', op);
      i += op.length;
      continue;
    }
    out += esc(ch);
    i++;
  }
  return out;
}

// ── Quint ───────────────────────────────────────────────────────────────────────────────────

const QUINT_KEYWORDS = new Set([
  'module', 'import', 'export', 'from', 'as', 'type', 'const', 'var', 'val', 'def', 'pure',
  'action', 'temporal', 'nondet', 'oneOf', 'all', 'any', 'if', 'else', 'match', 'let', 'in',
  'true', 'false', 'and', 'or', 'iff', 'implies', 'assume', 'run',
]);

const QUINT_TYPES = new Set(['bool', 'int', 'str', 'Set', 'Map', 'List']);

function highlightQuint(src: string): string {
  let out = '';
  let i = 0;
  let prevWord = '';

  while (i < src.length) {
    const ch = src[i]!;
    if (ch === '/' && src[i + 1] === '/') {
      const nl = src.indexOf('\n', i);
      const end = nl < 0 ? src.length : nl;
      out += span('c', src.slice(i, end));
      i = end;
      continue;
    }
    if (ch === '/' && src[i + 1] === '*') {
      const close = src.indexOf('*/', i + 2);
      const end = close < 0 ? src.length : close + 2;
      out += span('c', src.slice(i, end));
      i = end;
      continue;
    }
    if (ch === '"') {
      const end = readString(src, i, '"');
      out += span('s', src.slice(i, end));
      prevWord = '';
      i = end;
      continue;
    }
    if (isDigit(ch)) {
      const end = readNumber(src, i, false);
      out += span('n', src.slice(i, end));
      prevWord = '';
      i = end;
      continue;
    }
    if (isIdentStart(ch)) {
      let j = i + 1;
      while (j < src.length && isIdentCont(src[j]!)) j++;
      const word = src.slice(i, j);
      const primed = src[j] === "'";
      if (QUINT_KEYWORDS.has(word)) out += span('k', word);
      else if (QUINT_TYPES.has(word) || isUpper(word[0]!)) out += span('t', word);
      else if (prevWord === 'action' || prevWord === 'def' || nextNonSpace(src, j) === '(') out += span('f', word);
      else out += esc(word);
      if (primed) {
        out += span('o', "'");
        j++;
      }
      prevWord = word;
      i = j;
      continue;
    }
    const op = ['->', '=>', '==', '!=', '<=', '>=', '&&', '||'].find((o) => src.startsWith(o, i));
    if (op) {
      out += span('o', op);
      prevWord = '';
      i += op.length;
      continue;
    }
    out += esc(ch);
    if (ch !== ' ' && ch !== '\t' && ch !== '\n') prevWord = '';
    i++;
  }
  return out;
}

// ── Shell (`sh`) ────────────────────────────────────────────────────────────────────────────

const SH_SUBCMDS = new Set([
  'check', 'prove', 'trace', 'test', 'generate', 'lint', 'fmt', 'migrate', 'init', 'skill', 'cloud',
]);

function highlightSh(src: string): string {
  return src
    .split('\n')
    .map((line) => {
      if (line.trimStart().startsWith('#')) return span('c', line);
      let out = '';
      let i = 0;
      let atCmdStart = true;

      while (i < line.length) {
        const ch = line[i]!;
        if (ch === '#' && (i === 0 || line[i - 1] === ' ' || line[i - 1] === '\t')) {
          out += span('c', line.slice(i));
          break;
        }
        if (ch === '"' || ch === "'") {
          const end = readString(line, i, ch);
          out += span('s', line.slice(i, end));
          atCmdStart = false;
          i = end;
          continue;
        }
        if (ch === ' ' || ch === '\t') {
          out += ch;
          i++;
          continue;
        }
        // Read shell word
        let j = i;
        while (j < line.length && line[j] !== ' ' && line[j] !== '\t') j++;
        const word = line.slice(i, j);
        if (word === '$') {
          out += span('k', word);
        } else if (atCmdStart && (word === 'spock' || word === 'cargo' || word === 'bun' || word === 'npm' || word === 'curl')) {
          out += span('f', word);
          atCmdStart = false;
        } else if (word.startsWith('--') || /^-[a-zA-Z]$/.test(word)) {
          out += span('g', word);
          atCmdStart = false;
        } else if (SH_SUBCMDS.has(word)) {
          out += span('k', word);
          atCmdStart = false;
        } else if (word.endsWith('.spock') || word.endsWith('.jsonl') || word.endsWith('.ndjson') || word.includes('/')) {
          out += span('s', word);
          atCmdStart = false;
        } else if (/^\d+$/.test(word)) {
          out += span('n', word);
          atCmdStart = false;
        } else {
          out += esc(word);
          atCmdStart = false;
        }
        i = j;
      }
      return out;
    })
    .join('\n');
}

/** Syntax-highlight `code` for `lang`, returning safe HTML with semantic `<span>` tokens. */
export function highlight(code: string, lang: Exclude<CodeLang, 'terminal'>): string {
  switch (lang) {
    case 'spock':
      return highlightSpock(code);
    case 'rust':
      return highlightRust(code);
    case 'ts':
      return highlightTs(code, false);
    case 'lemmascript':
      return highlightTs(code, true);
    case 'tla':
      return highlightTla(code);
    case 'quint':
      return highlightQuint(code);
    case 'sh':
      return highlightSh(code);
  }
}
