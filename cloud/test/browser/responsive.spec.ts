import { expect, test, type Page } from "@playwright/test";
import { mkdir } from "node:fs/promises";
import { mockPortal } from "./fixtures";

const widths = [320, 375, 390, 768, 820, 834, 1024, 1280, 1440];
const routes = [
  "/", "/settings", "/settings/campaigns", "/settings/runners", "/settings/users",
  "/settings/cli", "/settings/defaults", "/settings/github", "/settings/appearance",
  "/campaigns", "/campaigns/new", "/campaigns/campaign-1", "/findings", "/advisories",
  "/findings/finding-1", "/findings/finding-1?tab=diff", "/findings/finding-1?tab=log",
  "/findings/finding-1?tab=reproduce", "/repos", "/repos/-/example/a-long-repository-name",
  "/nodes", "/nodes/node-1", "/jobs", "/jobs/job-1", "/onboard", "/connect",
  "/cli/login?code=ABCD-EFGH", "/playground",
];
const screenshotRoot = process.env.RESPONSIVE_SCREENSHOTS;

async function assertFits(page: Page) {
  const overflow = await page.evaluate(() => {
    const out: Array<{ tag: string; class: string; width: number; scrollWidth: number; kind: string }> = [];
    const seen = new Set<Element>();
    const add = (el: Element, kind: string) => {
      if (seen.has(el)) return;
      seen.add(el);
      const html = el as HTMLElement;
      out.push({
        tag: el.tagName.toLowerCase(),
        class: String(el.className ?? "").slice(0, 80),
        width: html.clientWidth,
        scrollWidth: html.scrollWidth,
        kind,
      });
    };
    for (const el of [document.documentElement, ...document.querySelectorAll(".cloud-content, main")]) {
      const html = el as HTMLElement;
      if (html.clientWidth && html.scrollWidth > html.clientWidth + 1) add(el, "page");
    }
    const isCodeOrTable = (el: Element) => {
      const tag = el.tagName.toLowerCase();
      if (["pre", "textarea", "table", "code"].includes(tag)) return true;
      return el.classList.contains("spock-paint") || el.classList.contains("spock-code");
    };
    const isAllowedScroller = (el: Element) => {
      if (isCodeOrTable(el)) return true;
      if (el.classList.contains("overflow-x-auto") && el.querySelector("pre, table, code")) return true;
      if (el.classList.contains("overflow-x-auto") && el.classList.contains("font-mono")) return true;
      return false;
    };
    const insideCodeOrTable = (el: Element) => {
      for (let parent = el.parentElement; parent; parent = parent.parentElement) {
        if (isCodeOrTable(parent)) return true;
        if (parent.classList.contains("overflow-x-auto") && parent.querySelector("pre, table, code")) return true;
      }
      return false;
    };
    for (const el of document.querySelectorAll("body *")) {
      if (el.closest("dialog:not([open]), .cloud-mobile-bar")) continue;
      const html = el as HTMLElement;
      const cs = getComputedStyle(el);
      if (cs.display === "none" || cs.visibility === "hidden" || !html.clientWidth) continue;
      const tag = el.tagName.toLowerCase();
      if (tag === "svg" || tag === "path") continue;
      if ((cs.overflowX === "auto" || cs.overflowX === "scroll") && html.scrollWidth > html.clientWidth + 1) {
        if (!isAllowedScroller(el)) add(el, "inner-scroller");
      }
      if (
        (cs.display === "flex" || cs.display === "inline-flex") &&
        cs.overflowX === "visible" &&
        html.scrollWidth > html.clientWidth + 2 &&
        !insideCodeOrTable(el)
      ) {
        add(el, "visible-flex-spill");
      }
    }
    return out;
  });
  expect(
    overflow,
    "Page, content panes, inner scrollers, and overflow-visible flex rows must not spill horizontally (tables/code may scroll locally)",
  ).toEqual([]);
  await expect(page.getByText("Something went wrong", { exact: true })).toHaveCount(0);
}

for (const width of widths) {
  test(`all populated views fit at ${width}px`, async ({ page }, info) => {
    test.setTimeout(180000);
    await page.setViewportSize({ width, height: 844 });
    const errors: string[] = [];
    page.on("pageerror", (error) => errors.push(error.message));
    await mockPortal(page);
    for (const route of routes) {
      await test.step(route, async () => {
        await page.goto(route);
        if (route === "/connect") await expect(page.getByRole("heading", { name: "Connect repositories" })).toBeVisible();
        else if (route.startsWith("/cli/")) await expect(page.locator(".cloud-device-login")).toBeVisible();
        else await expect(page.locator(".cloud-content")).toHaveCount(1);
        await expect(page.getByText("Checking device code…")).toHaveCount(0);
        await page.waitForTimeout(150);
        await assertFits(page);
        if (width <= 768 && route.startsWith("/settings/")) {
          await expect(page.locator(".cloud-settings-pane")).toBeVisible();
          expect(await page.locator(".cloud-settings-pane").evaluate((el) => el.clientWidth)).toBe(width);
        }
        if (screenshotRoot) {
          await mkdir(screenshotRoot, { recursive: true });
          const name = route.replace(/[^a-z0-9]+/gi, "-") || "dashboard";
          await page.screenshot({ path: `${screenshotRoot}/${info.project.name}-${width}${name}.png` });
        }
      });
    }
    expect(errors).toEqual([]);
  });
}

test("mobile navigation, settings back stack, search sheet and long model options", async ({ page }) => {
  await page.setViewportSize({ width: 390, height: 844 });
  await mockPortal(page);
  await page.goto("/");
  const navButton = page.getByRole("button", { name: "Open navigation", exact: true });
  await expect(navButton).toHaveAttribute("aria-expanded", "false");
  await navButton.click();
  await expect(navButton).toHaveAttribute("aria-expanded", "true");
  const drawer = page.getByRole("dialog", { name: "Navigation", exact: true });
  await expect(drawer).toBeVisible();
  await drawer.getByRole("link", { name: "Settings", exact: true }).click();
  await expect(drawer).not.toBeVisible();
  await expect(navButton).toHaveAttribute("aria-expanded", "false");
  await expect(page.locator(".cloud-settings-menu")).toBeVisible();
  await page.getByRole("link", { name: "Campaign Defaults", exact: true }).click();
  await expect(page.locator(".cloud-settings-menu")).not.toBeVisible();
  await expect(page.getByText("Default model", { exact: true })).toBeVisible();
  await page.getByRole("link", { name: "All settings" }).click();
  await expect(page.locator(".cloud-settings-menu")).toBeVisible();
  await page.goBack();
  await expect(page.getByText("Default model", { exact: true })).toBeVisible();
  const searchButton = page.getByRole("button", { name: "Search and jump", exact: true });
  await searchButton.click();
  await expect(page.locator(".cloud-command-sheet")).toBeVisible();
  await assertFits(page);
  await page.keyboard.press("Escape");
  await expect(page.locator(".cloud-command-sheet")).not.toBeVisible();
  await expect(searchButton).toBeFocused();
  await navButton.click();
  await page.keyboard.press("Escape");
  await expect(drawer).not.toBeVisible();
  await expect(navButton).toBeFocused();
});

test.describe("touch dismissal", () => {
  test.use({ hasTouch: true, viewport: { width: 390, height: 844 } });

  test("search sheet has a tappable close button and restores focus", async ({ page }) => {
    await mockPortal(page);
    await page.goto("/findings/finding-1");
    await expect(page.locator(".cloud-content")).toHaveCount(1);
    await assertFits(page);
    const trigger = page.getByRole("button", { name: "Search and jump", exact: true });
    await trigger.tap();
    const sheet = page.locator(".cloud-command-sheet");
    await expect(sheet).toBeVisible();
    const close = page.getByRole("button", { name: "Close search", exact: true });
    await expect(close).toBeVisible();
    const box = await close.boundingBox();
    expect(box).not.toBeNull();
    expect(box!.width).toBeGreaterThanOrEqual(44);
    expect(box!.height).toBeGreaterThanOrEqual(44);
    await close.tap();
    await expect(sheet).not.toBeVisible();
    await expect(trigger).toBeFocused();
  });
});

for (const width of widths) {
  test(`sign in and ordinary-user settings fit at ${width}px`, async ({ page }, info) => {
    await page.setViewportSize({ width, height: 844 });
    await mockPortal(page, false);
    await page.goto("/");
    await expect(page.getByRole("button", { name: "Continue with GitHub" })).toBeVisible();
    await assertFits(page);
    if (screenshotRoot) await page.screenshot({ path: `${screenshotRoot}/${info.project.name}-${width}-login.png` });
    await page.unroute("**/api/**");
    await mockPortal(page, true, false);
    await page.goto("/settings/defaults");
    await expect(page.getByText("Default DST Schedule", { exact: true })).toBeVisible();
    await assertFits(page);
  });
}
