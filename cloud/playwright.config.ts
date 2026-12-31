import { defineConfig } from "@playwright/test";

export default defineConfig({
  testDir: "./test/browser",
  outputDir: process.env.RESPONSIVE_OUTPUT ?? "/tmp/cloud-web-responsive/results",
  workers: 2,
  use: { baseURL: process.env.RESPONSIVE_URL ?? "http://127.0.0.1:4179" },
  webServer: process.env.RESPONSIVE_URL ? undefined : {
    command: "npx vite --config test/responsive.vite.config.ts --host 127.0.0.1 --port 4179 --strictPort",
    url: "http://127.0.0.1:4179",
    reuseExistingServer: false,
  },
  projects: [
    { name: "chromium", use: { browserName: "chromium" } },
    { name: "webkit", use: { browserName: "webkit" } },
  ],
});
