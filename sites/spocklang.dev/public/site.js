// Leave the links in flow until the mobile disclosure is ready (including without JS).
function initNavigation() {
  const toggle = document.querySelector('.nav-toggle');
  if (!toggle) return;
  const nav = document.getElementById(toggle.getAttribute('aria-controls'));
  const mobile = matchMedia('(max-width: 720px)');
  const expanded = () => toggle.getAttribute('aria-expanded') === 'true';
  const close = () => toggle.setAttribute('aria-expanded', 'false');
  const update = () => {
    const focusInNav = nav.contains(document.activeElement);
    const focusOnToggle = document.activeElement === toggle;
    if (mobile.matches) {
      toggle.hidden = false;
      if (focusInNav) toggle.focus();
    } else {
      if (focusOnToggle) nav.querySelector('a').focus();
      toggle.hidden = true;
    }
    close();
  };
  toggle.addEventListener('click', () => toggle.setAttribute('aria-expanded', String(!expanded())));
  document.addEventListener('keydown', (event) => {
    if (event.key === 'Escape' && expanded()) {
      close();
      toggle.focus();
    }
  });
  const closeOutside = (event) => {
    if (expanded() && !toggle.contains(event.target) && !nav.contains(event.target)) close();
  };
  document.addEventListener('click', closeOutside);
  document.addEventListener('focusin', closeOutside);
  mobile.addEventListener('change', update);
  update();
}
initNavigation();

// Shared live toast for all copy buttons on the landing page.
const liveToast = document.querySelector('.live-toast');
let toastTimer;
function showToast(message) {
  if (!liveToast) return;
  liveToast.textContent = message;
  liveToast.hidden = false;
  clearTimeout(toastTimer);
  toastTimer = setTimeout(() => {
    liveToast.hidden = true;
  }, 2400);
}

// Copy buttons (agent onboarding prompt, split code-stage snippets, install chips).
for (const button of document.querySelectorAll('[data-copy]')) {
  button.addEventListener('click', async () => {
    const text = button.dataset.copy || '';
    let copied = false;
    try {
      await navigator.clipboard.writeText(text);
      copied = true;
    } catch {
      const field = Object.assign(document.createElement('textarea'), { value: text });
      field.setAttribute('aria-hidden', 'true');
      document.body.append(field);
      field.select();
      copied = document.execCommand('copy');
      field.remove();
    }
    showToast(copied ? button.dataset.toast || 'Copied' : 'Could not copy. Select and copy manually.');
  });
}

// Wall-clock replay for the hero benchmark dot plot: each tool's line runs along the log axis
// until it reaches that tool's measured time. The first 4 seconds are exact real time, then any
// remaining work is accelerated over 2 more seconds (6 s total) with the multiplier shown.
// The dots and measured times never change, so the chart reads the same mid-replay.
// Uses SVG presentation attributes (setAttribute) only — 100% strict CSP style-src 'self' compliant.
const reducedMotion = () => window.matchMedia('(prefers-reduced-motion: reduce)').matches;
const HERO_REALTIME_SECS = 4.0;
const HERO_WARP_SECS = 2.0;

// Map wall-clock seconds to simulated benchmark seconds with C¹ continuity at t = 4 s:
// - t <= 4 s (or totalSecs <= 6 s): exact 1:1 wall-clock time.
// - t in (4 s, 6 s] when totalSecs > 6 s: smooth cubic acceleration from 1× up to finish at 6 s.
function benchSimState(wallSecs, totalSecs) {
  if (wallSecs >= HERO_REALTIME_SECS + HERO_WARP_SECS) return { simSecs: totalSecs, speed: 1 };
  const needsWarp = totalSecs > HERO_REALTIME_SECS + HERO_WARP_SECS;
  if (!needsWarp || wallSecs <= HERO_REALTIME_SECS) {
    return { simSecs: Math.min(totalSecs, wallSecs), speed: 1 };
  }
  const u = Math.min(1, (wallSecs - HERO_REALTIME_SECS) / HERO_WARP_SECS);
  const rem = totalSecs - HERO_REALTIME_SECS;
  const extra = rem - HERO_WARP_SECS;
  const simSecs = Math.min(totalSecs, HERO_REALTIME_SECS + HERO_WARP_SECS * u + extra * u * u * u);
  const speed = 1 + (3 * extra * u * u) / HERO_WARP_SECS;
  return { simSecs, speed };
}

const activeFrames = new WeakMap();

function replayPanel(panel) {
  if (!panel || panel.hidden) return;
  const prev = activeFrames.get(panel);
  if (prev) cancelAnimationFrame(prev);

  const chart = panel.closest('[data-hero-chart]');
  const logMin = Number(chart?.dataset.logMin);
  const logMax = Number(chart?.dataset.logMax);
  const rows = [...panel.querySelectorAll('[data-bench-row]')].map((row) => ({
    row,
    secs: Number(row.dataset.secs),
    run: row.querySelector('[data-bar-run]'),
  }));
  if (rows.length === 0 || !(logMax > logMin)) return;

  const warpPill = panel.querySelector('[data-bench-warp]');
  const totalSecs = Math.max(...rows.map((r) => r.secs));

  const setWarp = (speed, done) => {
    if (!warpPill) return;
    if (done || speed < 1.5) {
      warpPill.hidden = true;
      warpPill.textContent = '';
    } else {
      warpPill.hidden = false;
      warpPill.textContent = `⏩ ${Math.round(speed)}×`;
    }
  };

  const renderAt = (elapsedSecs) => {
    for (const { row, secs, run } of rows) {
      const reached = Math.log10(Math.max(Math.min(secs, elapsedSecs), 10 ** logMin));
      run.setAttribute('x2', (((reached - logMin) / (logMax - logMin)) * 100).toFixed(2) + '%');
      row.classList.toggle('is-done', elapsedSecs >= secs);
    }
  };

  if (reducedMotion()) {
    setWarp(1, true);
    renderAt(totalSecs);
    return;
  }

  const start = performance.now();
  const tick = (now) => {
    if (panel.closest('[hidden]')) {
      setWarp(1, true);
      activeFrames.delete(panel);
      return;
    }
    const wallSecs = Math.max(0, (now - start) / 1000);
    const { simSecs, speed } = benchSimState(wallSecs, totalSecs);
    const done = simSecs >= totalSecs;
    renderAt(simSecs);
    setWarp(speed, done);
    if (!done) {
      activeFrames.set(panel, requestAnimationFrame(tick));
    } else {
      activeFrames.delete(panel);
    }
  };
  setWarp(1, false);
  renderAt(0);
  activeFrames.set(panel, requestAnimationFrame(tick));
}

// Generic accessible tablist controller (hero chart tabs, integration stage tabs, walkthrough tabs).
for (const list of document.querySelectorAll('[role="tablist"]')) {
  // Nested tablists (the platform switch contains a protocol tablist) must own only their own tabs.
  const tabs = [...list.querySelectorAll('[role="tab"]')].filter(
    (tab) => tab.closest('[role="tablist"]') === list,
  );
  const show = (tab) => {
    let activePanel = null;
    for (const t of tabs) {
      const on = t === tab;
      t.setAttribute('aria-selected', String(on));
      t.tabIndex = on ? 0 : -1;
      const panelId = t.getAttribute('aria-controls');
      const panel = panelId ? document.getElementById(panelId) : null;
      if (panel) {
        panel.hidden = !on;
        if (on) activePanel = panel;
      }
    }
    if (activePanel && activePanel.classList.contains('hero-chart-body')) {
      replayPanel(activePanel);
    }
    if (activePanel && activePanel.classList.contains('hero-platform-panel')) {
      const body = activePanel.querySelector('.hero-chart-body:not([hidden])');
      if (body) replayPanel(body);
    }
  };
  for (const tab of tabs) {
    tab.addEventListener('click', () => show(tab));
    tab.addEventListener('keydown', (e) => {
      const i = tabs.indexOf(tab);
      const to = {
        ArrowDown: i + 1,
        ArrowRight: i + 1,
        ArrowUp: i - 1,
        ArrowLeft: i - 1,
        Home: 0,
        End: tabs.length - 1,
      }[e.key];
      if (to === undefined) return;
      e.preventDefault();
      const next = tabs[(to + tabs.length) % tabs.length];
      show(next);
      next.focus();
    });
  }
}

// Wire replay buttons & run initial entrance replay on visible hero chart panel.
for (const btn of document.querySelectorAll('[data-bench-replay]')) {
  btn.addEventListener('click', () => {
    const panel = btn.closest('.hero-chart-body');
    if (panel) replayPanel(panel);
  });
}
const initialHeroPanel = document.querySelector('.hero-platform-panel:not([hidden]) .hero-chart-body:not([hidden])');
if (initialHeroPanel) replayPanel(initialHeroPanel);

// Mobile Spec / Test pane switcher inside the split code stage.
for (const stage of document.querySelectorAll('[data-code-stage]')) {
  const sideBtns = [...stage.querySelectorAll('.mobile-side-switch button[data-side]')];
  const splits = [...stage.querySelectorAll('.code-split')];
  for (const btn of sideBtns) {
    btn.addEventListener('click', () => {
      const side = btn.dataset.side === 'left' ? 'left' : 'right';
      for (const b of sideBtns) {
        b.setAttribute('aria-pressed', String(b === btn));
      }
      for (const s of splits) {
        s.classList.toggle('mobile-show-left', side === 'left');
        s.classList.toggle('mobile-show-right', side === 'right');
      }
    });
  }
}

// Articulated Spock hand mark (Vulcan salute -> fist -> crisp lock-in thumbs up, v5).
// Renders on HiDPI canvas using destination-out cutouts so it composites transparently
// over the frosted navbar in both light and dark color schemes.
(function mountSpockHand() {
  if (reducedMotion()) return;
  const wordmark = document.querySelector('.wordmark');
  const img = wordmark ? wordmark.querySelector('img.mark-sm') : null;
  if (!wordmark || !img) return;

  const canvas = document.createElement('canvas');
  canvas.className = 'mark-canvas';
  canvas.width = 96;
  canvas.height = 96;
  canvas.setAttribute('aria-hidden', 'true');
  const ctx = canvas.getContext('2d');
  if (!ctx) return;

  const darkMQ = window.matchMedia('(prefers-color-scheme: dark)');
  const clamp01 = (x) => (x < 0 ? 0 : x > 1 ? 1 : x);
  const lerp = (a, b, t) => a + (b - a) * t;
  const smooth = (t) => {
    t = clamp01(t);
    return t * t * (3 - 2 * t);
  };
  const easeInOutCubic = (t) => {
    t = clamp01(t);
    return t < 0.5 ? 4 * t * t * t : 1 - Math.pow(-2 * t + 2, 3) / 2;
  };
  const easeOutSnap = (t) => {
    t = clamp01(t);
    return 1 + 1.35 * Math.pow(t - 1, 3) + 0.35 * Math.pow(t - 1, 2);
  };
  const spring = (t, omega, zeta) => {
    if (t <= 0) return 0;
    const wd = omega * Math.sqrt(Math.max(1e-6, 1 - zeta * zeta));
    return (
      1 -
      Math.exp(-zeta * omega * t) *
        (Math.cos(wd * t) + ((zeta * omega) / wd) * Math.sin(wd * t))
    );
  };

  function drawTaperedCapsule(c, x0, y0, r0, x1, y1, r1) {
    const dx = x1 - x0;
    const dy = y1 - y0;
    const d = Math.hypot(dx, dy);
    if (d <= Math.abs(r0 - r1) + 0.001) {
      c.beginPath();
      c.arc(r0 >= r1 ? x0 : x1, r0 >= r1 ? y0 : y1, Math.max(r0, r1), 0, Math.PI * 2);
      c.fill();
      return;
    }
    const base = Math.atan2(dy, dx);
    const delta = Math.acos(Math.max(-1, Math.min(1, (r0 - r1) / d)));
    c.beginPath();
    c.arc(x1, y1, r1, base - delta, base + delta, false);
    c.arc(x0, y0, r0, base + delta, base - delta, false);
    c.closePath();
    c.fill();
  }

  function renderHand(u) {
    const dark = darkMQ.matches;
    const primary = dark ? '#38b2c4' : '#167282';
    const darker = dark ? '#166372' : '#0b4651';
    const dur = 2.4;

    const anticSpread = Math.sin(clamp01((u - 0.04) / 0.1) * Math.PI) * 0.14;
    const closeV = easeInOutCubic((u - 0.12) / 0.13);
    const curls = [
      easeInOutCubic((u - 0.17) / 0.18),
      easeInOutCubic((u - 0.2) / 0.18),
      easeInOutCubic((u - 0.23) / 0.18),
      easeInOutCubic((u - 0.26) / 0.18),
    ];
    const thumbWrap = easeInOutCubic((u - 0.26) / 0.17);
    const dip = Math.sin(clamp01((u - 0.46) / 0.11) * Math.PI);

    const popSec = Math.max(0, (u - 0.56) * dur);
    const rotSettle = u < 0.56 ? 0 : spring(popSec, 17.5, 0.72);
    const fistLean = easeInOutCubic((u - 0.2) / 0.2) * (1 - clamp01((u - 0.54) / 0.1));
    const rotationDeg = fistLean * 5.5 - rotSettle * 88;
    const thumbPop = u < 0.57 ? 0 : easeOutSnap((u - 0.57) / 0.11);

    const fistImpact = Math.sin(clamp01((u - 0.36) / 0.1) * Math.PI) * 0.05;
    const punchRecoil = u < 0.57 ? 0 : Math.exp(-popSec * 12) * Math.sin(popSec * 22) * 0.055;
    const scaleX = 1 + fistImpact + dip * 0.055 - punchRecoil;
    const scaleY = 1 - fistImpact - dip * 0.06 + punchRecoil;
    const popKick = u < 0.57 ? 0 : Math.exp(-popSec * 9.5) * Math.sin(popSec * 15) * 5.8;
    const shiftY = dip * 6.0 - popKick + clamp01(rotSettle) * 11.0;
    const shiftX = -clamp01(rotSettle) * 4.5;
    const burst = u < 0.62 ? 0 : clamp01((u - 0.62) / 0.18);

    ctx.save();
    ctx.clearRect(0, 0, 96, 96);
    ctx.scale(96 / 90, 96 / 90);
    ctx.translate(-15, -16);

    if (burst > 0 && burst < 1) {
      ctx.save();
      ctx.strokeStyle = primary;
      ctx.globalAlpha = Math.sin(burst * Math.PI) * 0.88;
      ctx.lineCap = 'round';
      for (const deg of [-142, -112, -82, -52, -22]) {
        const a = (deg * Math.PI) / 180;
        const r0 = 8 + burst * 7;
        const r1 = 12 + burst * 14;
        ctx.lineWidth = (1 - burst) * 2.4 + 1.0;
        ctx.beginPath();
        ctx.moveTo(68 + Math.cos(a) * r0, 27 + Math.sin(a) * r0);
        ctx.lineTo(68 + Math.cos(a) * r1, 27 + Math.sin(a) * r1);
        ctx.stroke();
      }
      ctx.restore();
    }

    ctx.translate(60 + shiftX, 66 + shiftY);
    ctx.rotate((rotationDeg * Math.PI) / 180);
    ctx.scale(scaleX, scaleY);

    const palmCompact = smooth(curls[1]);
    const up = clamp01(rotSettle);
    const palmW = lerp(24.0, 21.8, palmCompact);
    const palmTopY = lerp(-8.5, -10.5, palmCompact);
    const palmBotY = lerp(27.5, lerp(22.0, 25.0, up), palmCompact);

    const vSplit = 1 - closeV + anticSpread;
    const fingerDefs = [
      { bx: lerp(-16.0, -14.0, closeV), by: lerp(-5.5, -7.2, curls[0]), ang: lerp(-4, -17.5, vSplit), len: 27.5, rb: 5.5, rt: 4.8, curl: curls[0] },
      { bx: lerp(-7.8, -4.6, closeV), by: lerp(-8.2, -8.8, curls[1]), ang: lerp(-1.5, -16.0, vSplit), len: 35.5, rb: 5.7, rt: 5.1, curl: curls[1] },
      { bx: lerp(4.6, 4.7, closeV), by: lerp(-9.2, -9.2, curls[2]), ang: lerp(1.5, 6.0, vSplit), len: 41.0, rb: 5.9, rt: 5.3, curl: curls[2] },
      { bx: lerp(14.8, 13.8, closeV), by: lerp(-7.2, -8.0, curls[3]), ang: lerp(3.5, 5.2, vSplit), len: 35.0, rb: 5.7, rt: 5.1, curl: curls[3] },
    ];

    const cmcX = lerp(17.5, 16.5, palmCompact);
    const cmcY = lerp(11.0, lerp(9.5, 15.8, up), palmCompact);

    let thumbMidX, thumbMidY, thumbTipX, thumbTipY, rBase, rMid, rTip, thumbInFront;
    if (thumbPop <= 0.001) {
      const w = thumbWrap;
      thumbMidX = lerp(28.5, 7.5, w);
      thumbMidY = lerp(2.5, 3.5, w) + Math.sin(w * Math.PI) * 2.5;
      thumbTipX = lerp(39.0, -5.5, w);
      thumbTipY = lerp(-5.0, -0.5, w) + Math.sin(w * Math.PI) * 3.5;
      rBase = 7.8;
      rMid = 6.2;
      rTip = 5.2;
      thumbInFront = w;
    } else {
      const t = thumbPop;
      const tc = clamp01(t);
      thumbMidX = lerp(7.5, 29.0, t);
      thumbMidY = lerp(3.5, 15.5, tc) - Math.sin(tc * Math.PI) * 2.5;
      thumbTipX = lerp(-5.5, 44.0, t);
      thumbTipY = lerp(-0.5, 15.8, tc) - Math.sin(tc * Math.PI) * 4.0;
      rBase = lerp(7.6, 8.2, tc);
      rMid = lerp(6.0, 6.8, tc);
      rTip = lerp(5.2, 5.8, tc);
      thumbInFront = clamp01(1 - tc * 2.6);
    }

    // Layer 1: Palm + extended fingers + back-plane thumb
    ctx.fillStyle = primary;
    ctx.beginPath();
    ctx.moveTo(-palmW + 2, palmTopY + 3);
    ctx.quadraticCurveTo(0, palmTopY - 4.5, palmW - 2, palmTopY + 3);
    ctx.bezierCurveTo(lerp(palmW + 1.5, 19.5, up), lerp(6, 7, up), lerp(palmW - 1.0, 19.5, up), lerp(19.5, 17, up), palmW - 5.5, palmBotY - 1.5);
    ctx.bezierCurveTo(10, palmBotY + 3.5, -12, palmBotY + 3.5, -palmW + 5.5, palmBotY - 4.5);
    ctx.bezierCurveTo(-palmW - 1, 14, -palmW - 1, 2, -palmW + 2, palmTopY + 3);
    ctx.closePath();
    ctx.fill();

    const webStrength = 1 - smooth(curls[0] * 2.4);
    if (webStrength > 0.02) {
      for (const [iA, iB] of [[0, 1], [2, 3]]) {
        const fA = fingerDefs[iA];
        const fB = fingerDefs[iB];
        const extA = Math.max(0, Math.cos(fA.curl * Math.PI * 0.55));
        const extB = Math.max(0, Math.cos(fB.curl * Math.PI * 0.55));
        const aA = (fA.ang * Math.PI) / 180;
        const aB = (fB.ang * Math.PI) / 180;
        ctx.beginPath();
        ctx.moveTo(fA.bx, fA.by);
        ctx.lineTo(fA.bx + Math.sin(aA) * fA.len * extA * 0.78 * webStrength, fA.by - Math.cos(aA) * fA.len * extA * 0.78 * webStrength);
        ctx.lineTo(fB.bx + Math.sin(aB) * fB.len * extB * 0.78 * webStrength, fB.by - Math.cos(aB) * fB.len * extB * 0.78 * webStrength);
        ctx.lineTo(fB.bx, fB.by);
        ctx.closePath();
        ctx.fill();
      }
    }

    for (const f of fingerDefs) {
      const rad = (f.ang * Math.PI) / 180;
      const ext = Math.max(0, Math.cos(f.curl * Math.PI * 0.54));
      if (ext > 0.02) {
        drawTaperedCapsule(ctx, f.bx, f.by, f.rb, f.bx + Math.sin(rad) * f.len * ext, f.by - Math.cos(rad) * f.len * ext, f.rt);
      }
    }

    if (thumbInFront < 0.35) {
      ctx.fillStyle = primary;
      if (thumbPop > 0.001) {
        ctx.beginPath();
        ctx.moveTo(18.6, 1.0);
        ctx.quadraticCurveTo(18.8, 9.5, thumbMidX - 1.5, thumbMidY - rMid * 0.92);
        ctx.lineTo(thumbTipX - 2.0, thumbTipY - rTip * 0.85);
        ctx.quadraticCurveTo(thumbTipX + rTip * 1.15, thumbTipY, thumbTipX - 1.5, thumbTipY + rTip * 0.95);
        ctx.bezierCurveTo(thumbMidX + 1.0, thumbMidY + rMid * 1.08, 22.0, 23.5, 6.0, palmBotY + 2.2);
        ctx.lineTo(8.0, 4.0);
        ctx.closePath();
        ctx.fill();
      } else {
        ctx.beginPath();
        ctx.moveTo(15.5, -4.5);
        ctx.quadraticCurveTo(20.5, 2.5, thumbMidX - 1.0, thumbMidY - rMid * 0.86);
        ctx.lineTo(thumbMidX + 1.5, thumbMidY + rMid * 0.88);
        ctx.bezierCurveTo(25.0, 16.0, 21.0, 22.0, 6.0, palmBotY + 2.0);
        ctx.lineTo(8.0, 6.0);
        ctx.closePath();
        ctx.fill();
        drawTaperedCapsule(ctx, cmcX - 1.0, cmcY + 1.0, rBase, thumbMidX, thumbMidY, rMid);
        drawTaperedCapsule(ctx, thumbMidX, thumbMidY, rMid, thumbTipX, thumbTipY, rTip);
      }
    }

    // Layer 2: True transparent cutouts (salute finger seams + curved palm crease)
    ctx.save();
    ctx.globalCompositeOperation = 'destination-out';
    ctx.strokeStyle = '#000';
    ctx.lineCap = 'round';
    const seamAlpha = 1 - smooth(curls[0] * 1.9);
    if (seamAlpha > 0.02) {
      ctx.globalAlpha = seamAlpha;
      ctx.lineWidth = 2.2;
      const f0 = fingerDefs[0], f1 = fingerDefs[1];
      const aL = (((f0.ang + f1.ang) * 0.5) * Math.PI) / 180;
      const mxL = (f0.bx + f1.bx) * 0.5, myL = (f0.by + f1.by) * 0.5;
      ctx.beginPath();
      ctx.moveTo(mxL + Math.sin(aL) * 4.5, myL - Math.cos(aL) * 4.5);
      ctx.lineTo(mxL + Math.sin(aL) * 25.5, myL - Math.cos(aL) * 25.5);
      ctx.stroke();
      const f2 = fingerDefs[2], f3 = fingerDefs[3];
      const aR = (((f2.ang + f3.ang) * 0.5) * Math.PI) / 180;
      const mxR = (f2.bx + f3.bx) * 0.5, myR = (f2.by + f3.by) * 0.5;
      ctx.beginPath();
      ctx.moveTo(mxR + Math.sin(aR) * 5.0, myR - Math.cos(aR) * 5.0);
      ctx.lineTo(mxR + Math.sin(aR) * 32.5, myR - Math.cos(aR) * 32.5);
      ctx.stroke();
    }
    const creaseAlpha = 1 - smooth(thumbInFront * 1.4);
    if (creaseAlpha > 0.02) {
      ctx.globalAlpha = creaseAlpha * lerp(1, 0.88, up);
      ctx.lineWidth = lerp(2.5, 2.2, up);
      ctx.beginPath();
      ctx.moveTo(lerp(20.5, 17.5, up), lerp(4.0, 7.5, up));
      ctx.bezierCurveTo(lerp(10.5, 10.5, up), lerp(3.8, 9.0, up), lerp(1.5, 4.5, up), lerp(9.5, 14.0, up), lerp(-3.5, 2.5, up), lerp(20.5, 21.8, up));
      ctx.stroke();
    }
    ctx.restore();

    // Layer 3: 4 curled fingers with transparent cutout separation
    for (let i = 0; i < 4; i++) {
      const f = fingerDefs[i];
      const k = smooth((f.curl - 0.34) / 0.66);
      if (k <= 0.02) continue;

      const cx = lerp(f.bx, [-14.2, -4.8, 4.7, 14.0][i], k);
      const cyTop = lerp(f.by - 2, [-11.5, -13.2, -13.6, -12.4][i] - up * [0.0, 1.8, 2.6, 2.2][i], k);
      const cyBot = lerp(f.by + 3, [2.2, 3.6, 4.0, 3.0][i] + up * [0.8, 1.6, 1.8, 1.4][i], k);
      const w = lerp(4.65, 4.9, up);
      const h = Math.max(w * 2, cyBot - cyTop);
      const alpha = smooth(k * 2.4);

      ctx.save();
      ctx.fillStyle = darker;
      ctx.globalAlpha = k * 0.35;
      drawTaperedCapsule(ctx, cx, cyBot + 1.2, 4.1, cx, cyBot + 2.2, 3.9);
      ctx.restore();

      ctx.save();
      ctx.globalCompositeOperation = 'destination-out';
      ctx.strokeStyle = '#000';
      ctx.lineWidth = 2.8;
      ctx.globalAlpha = alpha;
      ctx.beginPath();
      ctx.roundRect(cx - w, cyTop, w * 2, h, w);
      ctx.stroke();
      ctx.restore();

      ctx.save();
      ctx.fillStyle = primary;
      ctx.globalAlpha = alpha;
      ctx.beginPath();
      ctx.roundRect(cx - w, cyTop, w * 2, h, w);
      ctx.fill();
      ctx.restore();
    }

    // Layer 4: Front-plane wrapped thumb with transparent knockout halo
    if (thumbInFront >= 0.35) {
      const halo = smooth((thumbInFront - 0.35) / 0.3);
      ctx.save();
      ctx.lineCap = 'round';
      ctx.strokeStyle = darker;
      ctx.globalAlpha = 0.42 * halo;
      ctx.lineWidth = 11.0;
      ctx.beginPath();
      ctx.moveTo(cmcX + 1.5, cmcY + 1.5);
      ctx.quadraticCurveTo(thumbMidX, thumbMidY + 2.4, thumbTipX, thumbTipY + 2.4);
      ctx.stroke();

      ctx.globalCompositeOperation = 'destination-out';
      ctx.strokeStyle = '#000';
      ctx.globalAlpha = 1;
      ctx.lineWidth = 10.6 + 4.0 * halo;
      ctx.beginPath();
      ctx.moveTo(cmcX + 1.5, cmcY - 0.5);
      ctx.quadraticCurveTo(thumbMidX, thumbMidY, thumbTipX, thumbTipY);
      ctx.stroke();

      ctx.globalCompositeOperation = 'source-over';
      ctx.strokeStyle = primary;
      ctx.lineWidth = 10.6;
      ctx.beginPath();
      ctx.moveTo(cmcX + 1.5, cmcY - 0.5);
      ctx.quadraticCurveTo(thumbMidX, thumbMidY, thumbTipX, thumbTipY);
      ctx.stroke();
      ctx.restore();
    }

    ctx.restore();
  }

  let raf = 0;
  let u = 0;
  let mode = 'idle'; // 'idle' | 'forward' | 'hold' | 'return'
  let hovered = false;
  let lastTs = 0;
  let holdLeft = 0;
  let idleTimer = 0;

  // Always show the articulated canvas mark (idle at u = 0), falling back to static SVG
  // only when JavaScript is disabled or prefers-reduced-motion is enabled.
  img.hidden = true;
  wordmark.insertBefore(canvas, img);
  renderHand(0);

  function scheduleNextGesture() {
    clearTimeout(idleTimer);
    const delayMs = 13000 + Math.random() * 7000;
    idleTimer = setTimeout(() => {
      if (mode === 'idle' && document.visibilityState === 'visible') {
        playSaluteToThumbsUp();
      } else {
        scheduleNextGesture();
      }
    }, delayMs);
  }

  function step(ts) {
    if (!lastTs) lastTs = ts;
    const dt = Math.min(0.05, (ts - lastTs) / 1000);
    lastTs = ts;

    if (mode === 'forward') {
      u += dt / 2.25;
      if (u >= 0.96) {
        u = 0.96;
        mode = 'hold';
        holdLeft = 1.15;
      }
      renderHand(u);
      raf = requestAnimationFrame(step);
    } else if (mode === 'hold') {
      renderHand(0.96);
      if (hovered) {
        raf = 0;
      } else {
        holdLeft -= dt;
        if (holdLeft <= 0) {
          mode = 'return';
        }
        raf = requestAnimationFrame(step);
      }
    } else if (mode === 'return') {
      u -= dt / 0.75;
      if (u <= 0) {
        u = 0;
        mode = 'idle';
        raf = 0;
        renderHand(0);
        scheduleNextGesture();
        return;
      }
      renderHand(u);
      raf = requestAnimationFrame(step);
    }
  }

  function playSaluteToThumbsUp() {
    clearTimeout(idleTimer);
    if (mode === 'idle' || mode === 'return') {
      mode = 'forward';
      lastTs = 0;
      if (!raf) raf = requestAnimationFrame(step);
    }
  }

  wordmark.addEventListener('pointerenter', () => {
    hovered = true;
    playSaluteToThumbsUp();
  });
  wordmark.addEventListener('pointerleave', () => {
    hovered = false;
    if (mode === 'hold' && !raf) {
      holdLeft = 0.25;
      lastTs = 0;
      raf = requestAnimationFrame(step);
    }
  });
  wordmark.addEventListener('focus', () => {
    hovered = true;
    playSaluteToThumbsUp();
  });
  wordmark.addEventListener('blur', () => {
    hovered = false;
    if (mode === 'hold' && !raf) {
      holdLeft = 0.2;
      lastTs = 0;
      raf = requestAnimationFrame(step);
    }
  });
  darkMQ.addEventListener('change', () => {
    renderHand(u);
  });

  // On the landing page, celebrate once right after Spock's first benchmark finishes;
  // on every page, stay idle and occasionally perform the gesture.
  if (initialHeroPanel) {
    idleTimer = setTimeout(() => {
      if (mode === 'idle' && document.visibilityState === 'visible') {
        playSaluteToThumbsUp();
      } else {
        scheduleNextGesture();
      }
    }, 550);
  } else {
    scheduleNextGesture();
  }
})();

// Expandable rows + URL sync + copy buttons for the Unified Benchmark Matrix (/benchmarks).
(function initBenchmarkMatrix() {
  const root = document.querySelector('[data-benchmarks-root]');
  if (!root) return;

  const tabs = [...root.querySelectorAll('button[data-bench-tab]')];
  const panels = [...root.querySelectorAll('[data-bench-panel]')];
  const activateTab = (tabName) => {
    for (const tab of tabs) {
      tab.setAttribute('aria-selected', String(tab.dataset.benchTab === tabName));
    }
    for (const panel of panels) {
      panel.hidden = tabName !== 'all' && panel.dataset.benchPanel !== tabName;
    }
  };
  for (const tab of tabs) {
    tab.addEventListener('click', () => activateTab(tab.dataset.benchTab || 'all'));
    tab.addEventListener('keydown', (e) => {
      // Same key map as every other tablist on the site: arrows wrap, Home/End jump.
      const idx = tabs.indexOf(tab);
      const to = {
        ArrowLeft: idx - 1,
        ArrowRight: idx + 1,
        Home: 0,
        End: tabs.length - 1,
      }[e.key];
      if (to === undefined) return;
      e.preventDefault();
      const next = tabs[(to + tabs.length) % tabs.length];
      if (next) {
        next.focus();
        activateTab(next.dataset.benchTab || 'all');
      }
    });
  }

  const findDetail = (slug) => root.querySelector('tr.umatrix-detail-row[data-detail-for="' + slug + '"]');

  const setExpanded = (row, expanded) => {
    row.classList.toggle('is-open', expanded);
    row.querySelector('.umatrix-disclosure')?.setAttribute('aria-expanded', String(expanded));
  };

  const toggle = (row) => {
    const slug = row.dataset.benchSlug;
    if (!slug) return;
    const detail = findDetail(slug);
    if (!detail) return;
    const opening = detail.hidden;

    const tbody = row.closest('tbody');
    if (tbody) {
      for (const other of tbody.querySelectorAll('tr.umatrix-row.is-open')) {
        if (other === row) continue;
        setExpanded(other, false);
        const od = other.dataset.benchSlug ? findDetail(other.dataset.benchSlug) : null;
        if (od) od.hidden = true;
      }
    }

    detail.hidden = !opening;
    setExpanded(row, opening);

    if (window.history && window.history.replaceState) {
      const nextUrl = opening ? '/benchmarks/' + encodeURIComponent(slug) : '/benchmarks';
      window.history.replaceState(null, '', nextUrl);
    }
  };

  for (const row of root.querySelectorAll('tr.umatrix-row[data-bench-slug]')) {
    // The disclosure button's own click (pointer, Enter or Space) bubbles here, so one
    // listener serves the whole row and nothing toggles twice.
    row.addEventListener('click', () => toggle(row));
  }

  // Signal columns past the right edge, and keep a tab stop only where there is something to scroll.
  const updateScroll = (scroller) => {
    const wrap = scroller.querySelector('.umatrix-wrap');
    const max = wrap.scrollWidth - wrap.clientWidth;
    const overflows = max > 1;
    scroller.classList.toggle('has-overflow', overflows);
    scroller.classList.toggle('has-more', overflows && wrap.scrollLeft < max - 1);
    if (overflows) wrap.tabIndex = 0;
    else wrap.removeAttribute('tabindex');
  };
  const resizes = new ResizeObserver((entries) => {
    for (const entry of entries) updateScroll(entry.target.closest('[data-umatrix-scroll]'));
  });
  for (const scroller of root.querySelectorAll('[data-umatrix-scroll]')) {
    const wrap = scroller.querySelector('.umatrix-wrap');
    wrap.addEventListener('scroll', () => updateScroll(scroller), { passive: true });
    // Mobile WebKit focuses overflow regions but does not scroll them with arrow keys.
    // Only handle the focused region itself, never its controls or touch gestures.
    wrap.addEventListener('keydown', (event) => {
      if (event.target !== wrap || event.altKey || event.ctrlKey || event.metaKey || event.shiftKey) return;
      if (event.key !== 'ArrowLeft' && event.key !== 'ArrowRight') return;
      event.preventDefault();
      wrap.scrollLeft += event.key === 'ArrowRight' ? 80 : -80;
    });
    resizes.observe(wrap);
    resizes.observe(wrap.querySelector('table'));
    updateScroll(scroller);
  }

  for (const btn of root.querySelectorAll('button[data-copy-cmd], button[data-copy-link]')) {
    btn.addEventListener('click', async () => {
      const cmd = btn.getAttribute('data-copy-cmd');
      const link = btn.getAttribute('data-copy-link');
      const text = cmd ?? (link ? window.location.origin + link : '');
      if (!text) return;
      const orig = btn.textContent;
      try {
        await navigator.clipboard.writeText(text);
        btn.textContent = 'Copied!';
      } catch {
        btn.textContent = 'Copied';
      }
      setTimeout(() => { btn.textContent = orig; }, 1400);
    });
  }
})();

// ── Landing timeline terminal typing & streaming output animation ─────────
(() => {
  const terminals = Array.from(document.querySelectorAll('[data-term-animate]'));
  if (terminals.length === 0) return;

  const prefersReduced = () =>
    typeof window.matchMedia === 'function' &&
    window.matchMedia('(prefers-reduced-motion: reduce)').matches;

  const escHtml = (s) =>
    s.replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;');

  const unescHtml = (s) => {
    const tmp = document.createElement('textarea');
    tmp.innerHTML = s;
    return tmp.value;
  };

  for (const fig of terminals) {
    const pre = fig.querySelector('pre');
    if (!pre) continue;
    const replayBtn = fig.querySelector('[data-term-replay]');
    const fullHtml = pre.innerHTML;
    const rawLines = fullHtml.split('\n');
    const parsed = rawLines.map((html) => {
      const cmdMatch = html.match(/^<span class="p">\$<\/span> <span class="cmd">([\s\S]*)<\/span>$/);
      if (cmdMatch) {
        return { kind: 'cmd', text: unescHtml(cmdMatch[1]), html };
      }
      const isDiff =
        html.includes('class="d"') || html.includes('class="del"') || html.includes('class="add"');
      const isHighlight =
        html.includes('class="err"') || html.includes('class="ok"') || html.includes('🖖');
      return { kind: isDiff ? 'diff' : 'out', html, isHighlight };
    });

    let runId = 0;
    let lockedHeight = 0;

    const sleep = (ms) => new Promise((r) => setTimeout(r, ms));

    const play = async () => {
      const id = ++runId;
      if (prefersReduced()) {
        pre.innerHTML = fullHtml;
        return;
      }
      if (!lockedHeight) {
        lockedHeight = pre.getBoundingClientRect().height;
        if (lockedHeight > 40) pre.style.minHeight = Math.ceil(lockedHeight) + 'px';
      }

      const committed = [];
      const render = (activeLineHtml) => {
        if (id !== runId) return;
        const lines = activeLineHtml !== null ? committed.concat([activeLineHtml]) : committed;
        pre.innerHTML = lines.join('\n');
      };

      render('<span class="p">$</span> <span class="term-cursor"></span>');
      await sleep(180);
      if (id !== runId) return;

      for (let i = 0; i < parsed.length; i++) {
        if (id !== runId) return;
        const line = parsed[i];
        if (line.kind === 'cmd') {
          if (i > 0 && committed.length > 0) {
            render('<span class="p">$</span> <span class="term-cursor"></span>');
            await sleep(260);
            if (id !== runId) return;
          }
          const chars = Array.from(line.text);
          let typed = '';
          for (let c = 0; c < chars.length; c++) {
            typed += chars[c];
            render(
              '<span class="p">$</span> <span class="cmd">' +
                escHtml(typed) +
                '</span><span class="term-cursor"></span>',
            );
            const delay = chars[c] === ' ' ? 42 : 20 + ((c * 7) % 14);
            await sleep(delay);
            if (id !== runId) return;
          }
          committed.push(line.html);
          render(null);
          await sleep(240);
        } else if (line.kind === 'diff') {
          committed.push(line.html);
          render(null);
          await sleep(75);
        } else {
          committed.push(line.html);
          render(null);
          const delay = line.html.trim() === '' ? 70 : line.isHighlight ? 85 : 32;
          await sleep(delay);
        }
      }
      if (id === runId) {
        pre.innerHTML = fullHtml;
      }
    };

    if (replayBtn) {
      replayBtn.addEventListener('click', () => {
        play();
      });
    }

    if (prefersReduced()) continue;

    let started = false;
    if ('IntersectionObserver' in window) {
      const obs = new IntersectionObserver(
        (entries) => {
          for (const entry of entries) {
            if (entry.isIntersecting && !started) {
              started = true;
              obs.disconnect();
              play();
            }
          }
        },
        { threshold: 0.35 },
      );
      obs.observe(fig);
    } else {
      play();
    }
  }
})();

