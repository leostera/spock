import { expect, test, type Page } from "@playwright/test";
import { mkdir } from "node:fs/promises";
import { mockPortal } from "./fixtures";

const widths = [320, 375, 390, 768, 1024, 1440];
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
    const containers = [document.documentElement, ...document.querySelectorAll(".cloud-content, main")];
    return containers.filter((el) => el.clientWidth && el.scrollWidth > el.clientWidth + 1)
      .map((el) => ({ tag: el.tagName, class: el.className, width: el.clientWidth, scrollWidth: el.scrollWidth }));
  });
  expect(overflow, "Page and content panes must not scroll horizontally (tables/code may scroll locally)").toEqual([]);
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
  await page.getByRole("button", { name: "Open navigation", exact: true }).click();
  const drawer = page.getByRole("dialog", { name: "Navigation", exact: true });
  await expect(drawer).toBeVisible();
  await drawer.getByRole("link", { name: "Settings", exact: true }).click();
  await expect(drawer).not.toBeVisible();
  await expect(page.locator(".cloud-settings-menu")).toBeVisible();
  await page.getByRole("link", { name: "Campaign Defaults", exact: true }).click();
  await expect(page.locator(".cloud-settings-menu")).not.toBeVisible();
  await expect(page.getByText("Default model", { exact: true })).toBeVisible();
  await page.getByRole("link", { name: "All settings" }).click();
  await expect(page.locator(".cloud-settings-menu")).toBeVisible();
  await page.goBack();
  await expect(page.getByText("Default model", { exact: true })).toBeVisible();
  await page.getByRole("button", { name: "Search and jump", exact: true }).click();
  await expect(page.locator(".cloud-command-sheet")).toBeVisible();
  await assertFits(page);
  await page.keyboard.press("Escape");
  await expect(page.locator(".cloud-command-sheet")).not.toBeVisible();
  await page.getByRole("button", { name: "Open navigation", exact: true }).click();
  await page.keyboard.press("Escape");
  await expect(drawer).not.toBeVisible();
  await expect(page.getByRole("button", { name: "Open navigation", exact: true })).toBeFocused();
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
