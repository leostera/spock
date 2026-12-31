// The playground's links (public/try/link.js): a spec packed into a hash comes back the same,
// and a hash from anyone can't make the page allocate without end.
import { describe, expect, test } from 'bun:test';

import { MAX_LINES, MAX_PACKED, MAX_SPEC, pack, unpack } from '../public/try/link.js';
import { V0_21 } from '../src/changelog/posts/v0.21.ts';
import { changelogPost } from '../src/changelog/render.ts';
import { EXAMPLES } from '../src/try/examples.ts';

const base64url = (bytes) =>
  Buffer.from(bytes).toString('base64').replace(/\+/g, '-').replace(/\//g, '_').replace(/=+$/, '');

const deflate = async (bytes) =>
  new Uint8Array(
    await new Response(new Blob([bytes]).stream().pipeThrough(new CompressionStream('deflate-raw'))).arrayBuffer(),
  );

describe('a spec in a link', () => {
  test('the v0.21 playground link opens the exact payment example shown in the post', async () => {
    const html = changelogPost(V0_21);
    const hash = html.match(/href="\/try#([^"]+)"/)?.[1];
    const params = new URLSearchParams(hash?.replaceAll('&amp;', '&'));
    const listing = V0_21.sections.flatMap((section) => section.blocks)
      .find((block) => block.kind === 'code' && block.lang === 'spock');
    expect(params.get('file')).toBe('account.spock');
    expect(await unpack(params.get('spec'))).toBe(listing.code);
  });

  test('comes back as it went in', async () => {
    for (const { source } of EXAMPLES) {
      const packed = await pack(source);
      expect(packed[0]).toBe('d');
      expect(packed).toMatch(/^d[A-Za-z0-9_-]+$/);
      expect(await unpack(packed)).toBe(source);
    }
    const odd = '// ∀ p ∈ Proc: 🖖 "quotes" <b>&amp;</b>\n\tfn f() {}\r\n';
    expect(await unpack(await pack(odd))).toBe(odd);
    expect(await unpack(await pack(''))).toBe('');
  });

  test('reads the form a browser without CompressionStream writes', async () => {
    const text = 'model m { init = State::init; }';
    expect(await unpack(`r${base64url(new TextEncoder().encode(text))}`)).toBe(text);
  });

  test('is at most MAX_SPEC bytes, going in', async () => {
    expect(await pack('x'.repeat(MAX_SPEC))).not.toBeNull();
    expect(await pack('x'.repeat(MAX_SPEC + 1))).toBeNull();
    // Counted in bytes of UTF-8, not in characters.
    expect(await pack('é'.repeat(MAX_SPEC / 2 + 1))).toBeNull();
  });

  test('is at most MAX_SPEC bytes, coming out: a deflate bomb is refused', async () => {
    // 64 MiB of zeros deflate to about 64 KiB, well under MAX_PACKED.
    const bomb = `d${base64url(await deflate(new Uint8Array(64 << 20)))}`;
    expect(bomb.length).toBeLessThan(MAX_PACKED);
    await expect(unpack(bomb)).rejects.toThrow('too long');
    // The most that fits does.
    const most = `d${base64url(await deflate(new Uint8Array(MAX_SPEC).fill(0x61)))}`;
    expect((await unpack(most)).length).toBe(MAX_SPEC);
    const over = `d${base64url(await deflate(new Uint8Array(MAX_SPEC + 1).fill(0x61)))}`;
    await expect(unpack(over)).rejects.toThrow('too long');
    await expect(unpack(`r${base64url(new Uint8Array(MAX_SPEC + 1).fill(0x61))}`)).rejects.toThrow('too long');
    await expect(unpack(`d${'A'.repeat(MAX_PACKED)}`)).rejects.toThrow('too long');
  });

  test('has at most MAX_LINES lines, both ways: the editor paints each', async () => {
    const most = 'x\n'.repeat(MAX_LINES - 1) + 'x';
    expect(await unpack(await pack(most))).toBe(most);
    expect(await pack(`${most}\n`)).toBeNull();
    // 2M newlines deflate to 2 KB: under every limit on bytes.
    const newlines = `d${base64url(await deflate(new Uint8Array(MAX_SPEC).fill(0x0a)))}`;
    expect(newlines.length).toBeLessThan(4096);
    await expect(unpack(newlines)).rejects.toThrow('too many lines');
    await expect(unpack(`d${base64url(await deflate(new TextEncoder().encode(`${most}\n`)))}`)).rejects.toThrow('too many lines');
  });

  test('is refused when it is not one', async () => {
    const packed = await pack(EXAMPLES[0].source);
    // Cut short, another prefix, not base64url, not deflate, not UTF-8, not a string.
    await expect(unpack(packed.slice(0, packed.length / 2))).rejects.toThrow();
    await expect(unpack(`x${packed.slice(1)}`)).rejects.toThrow('not a packed spec');
    await expect(unpack('d!!!')).rejects.toThrow('not base64url');
    await expect(unpack('dAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA_w')).rejects.toThrow();
    await expect(unpack(`r${base64url(new Uint8Array([0xff, 0xfe, 0xfd]))}`)).rejects.toThrow();
    await expect(unpack(undefined)).rejects.toThrow();
    await expect(unpack('')).rejects.toThrow();
  });
});
