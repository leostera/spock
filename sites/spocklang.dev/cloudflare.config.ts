import { bindings, defineConfig } from 'cf/config';

import * as entrypoint from './src/worker.ts' with { type: 'cf-worker' };

/**
 * The spock website, served only on spocklang.dev: the page, the playground at /try, the
 * Markdown guides at /install.md and sibling /*.md routes, and the rest from static assets.
 */
export default defineConfig(({ mode }) => {
  const local = mode === 'development';
  return {
    accountId: '0f436d2aabf1f872be90b8dd9d5715e6',
    worker: {
      name: 'spock-site',
      compatibilityDate: '2026-11-01',
      entrypoint,
      assets: {
        notFoundHandling: 'none',
        runWorkerFirst: [
          '/',
          '/install',
          '/install/',
          '/install.md',
          '/syntax.md',
          '/migrate_from_tla.md',
          '/migrate_from_quint.md',
          '/daemon.md',
          '/bug_hunting.md',
          '/migration.md',
          '/diff.md',
          '/llms.txt',
          '/sitemap.xml',
          '/try',
          '/try/',
          '/book',
          '/book/*',
        ],
      },
      domains: local ? [] : ['spocklang.dev', 'www.spocklang.dev'],
      workersDev: false,
      previewUrls: false,
      env: {
        ASSETS: bindings.assets(),
      },
      observability: {
        enabled: true,
        logs: { enabled: true, invocationLogs: true, persist: true },
      },
    },
  };
});
