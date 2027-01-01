import { Marked } from 'marked';
import { esc } from './html.ts';
import { INSTALL_GUIDE_PATH, ORIGIN, onboarding } from './onboarding.ts';
import { pageShell } from './ui.ts';

// Only bundled onboarding Markdown. Keep commands literal and raw HTML inert.
const markdown = new Marked({
  renderer: {
    html: ({ text }) => esc(text),
    link({ href, tokens }) {
      const label = this.parser.parseInline(tokens);
      const url = new URL(href, ORIGIN);
      if (url.protocol !== 'https:') return label;
      const target = url.origin === ORIGIN ? url.pathname + url.search + url.hash : url.href;
      return `<a href="${esc(target)}">${label}</a>`;
    },
  },
});

export function installPage(): string {
  return pageShell({
    active: 'learn',
    title: 'Install Spock',
    description: 'Install Spock with npm, Bun, the standalone installer or Cargo, then verify your setup and check a project.',
    ogUrl: ORIGIN + '/install',
    body: `<article class="container install-guide">
      <a href="${INSTALL_GUIDE_PATH}">Raw Markdown for agents</a>
      ${markdown.parse(onboarding, { async: false })}
    </article>`,
  });
}
