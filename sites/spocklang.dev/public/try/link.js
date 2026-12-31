// A spec in a link's hash: its UTF-8 text deflated and written in base64url after a `d`, or
// as it is after an `r` where the browser has no CompressionStream.
//
// A link is input from anyone, so unpacking is bounded: the packed text by MAX_PACKED
// characters, and what it inflates to by MAX_SPEC bytes, counted as the chunks come, so a
// few bytes of deflate can't make the page allocate without end.

/** The most bytes of UTF-8 a spec in a link may have: 1 MiB. The examples are under 16 KiB. */
export const MAX_SPEC = 1 << 20;

/**
 * The most lines of one. The editor paints every line and its number, so its time goes with
 * the lines: a third of a second for these, and over a minute in Safari for 1 MiB of newlines.
 */
export const MAX_LINES = 20_000;

/** The most characters of a packed spec: base64 of MAX_SPEC bytes, and its prefix. */
export const MAX_PACKED = Math.ceil((MAX_SPEC * 4) / 3) + 4;

/** `text` packed for a link, or null if it is more than a link carries. */
export async function pack(text) {
  const bytes = new TextEncoder().encode(text);
  if (bytes.length > MAX_SPEC || tooManyLines(text)) return null;
  if (typeof CompressionStream !== 'function') return `r${base64(bytes)}`;
  const stream = new Blob([bytes]).stream().pipeThrough(new CompressionStream('deflate-raw'));
  return `d${base64(new Uint8Array(await new Response(stream).arrayBuffer()))}`;
}

/** The text `packed` holds. Throws if it isn't a packed spec, or is more than MAX_SPEC bytes. */
export async function unpack(packed) {
  if (typeof packed !== 'string' || packed.length > MAX_PACKED) throw new Error('the spec is too long');
  const bytes = unbase64(packed.slice(1));
  if (packed[0] === 'r') return decode([bytes], bytes.length);
  if (packed[0] !== 'd') throw new Error('not a packed spec');
  const reader = new Blob([bytes]).stream().pipeThrough(new DecompressionStream('deflate-raw')).getReader();
  const chunks = [];
  let size = 0;
  for (;;) {
    const { done, value } = await reader.read();
    if (done) break;
    size += value.length;
    if (size > MAX_SPEC) {
      await reader.cancel().catch(() => {});
      throw new Error('the spec is too long');
    }
    chunks.push(value);
  }
  return decode(chunks, size);
}

function decode(chunks, size) {
  if (size > MAX_SPEC) throw new Error('the spec is too long');
  const bytes = new Uint8Array(size);
  let at = 0;
  for (const chunk of chunks) {
    bytes.set(chunk, at);
    at += chunk.length;
  }
  // Not UTF-8 is not a spec: a link someone made by hand, or cut short.
  const text = new TextDecoder('utf-8', { fatal: true }).decode(bytes);
  if (tooManyLines(text)) throw new Error('the spec has too many lines');
  return text;
}

function tooManyLines(text) {
  let lines = 1;
  for (let at = text.indexOf('\n'); at >= 0; at = text.indexOf('\n', at + 1)) {
    if (++lines > MAX_LINES) return true;
  }
  return false;
}

function base64(bytes) {
  let s = '';
  for (let i = 0; i < bytes.length; i += 0x8000) s += String.fromCharCode(...bytes.subarray(i, i + 0x8000));
  return btoa(s).replace(/\+/g, '-').replace(/\//g, '_').replace(/=+$/, '');
}

function unbase64(s) {
  if (!/^[A-Za-z0-9_-]*$/.test(s)) throw new Error('not base64url');
  const bin = atob(s.replace(/-/g, '+').replace(/_/g, '/'));
  return Uint8Array.from(bin, (c) => c.charCodeAt(0));
}
