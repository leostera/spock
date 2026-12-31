import react from "@vitejs/plugin-react";
import tailwindcss from "@tailwindcss/vite";
import { defineConfig } from "vite";

// Browser-only server: APIs are mocked by Playwright, never production auth.
export default defineConfig({ plugins: [react(), tailwindcss()] });
