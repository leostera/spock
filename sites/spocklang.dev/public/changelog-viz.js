/**
 * Pure animated Cone-of-Influence (COI) state-reduction graph for /changelog/v0.16.
 * Strict-CSP safe (external script, zero inline styles, HiDPI canvas).
 */
(() => {
  const roots = document.querySelectorAll('[data-viz="coi"]');
  if (roots.length === 0) return;

  const prefersReducedMotion = () => window.matchMedia('(prefers-reduced-motion: reduce)').matches;
  const prefersDark = () => window.matchMedia('(prefers-color-scheme: dark)').matches;

  const clamp01 = (x) => (x < 0 ? 0 : x > 1 ? 1 : x);
  const easeInOut = (t) => (t < 0.5 ? 4 * t * t * t : 1 - Math.pow(-2 * t + 2, 3) / 2);
  const lerp = (a, b, t) => a + (b - a) * t;
  const smoothstep = (a, b, x) => easeInOut(clamp01((x - a) / (b - a)));

  const VALS = [0, 1, 2];
  const RETRIES = [0, 1, 2, 3];
  const CYCLE = 9.0; // seconds per full loop

  function palette() {
    return prefersDark()
      ? {
          bg: '#0d1e23',
          grid: '#18323a',
          ink: '#e8f1f3',
          ink2: '#a5bbc1',
          ink3: '#739098',
          teal: '#38b2c4',
          tealSoft: 'rgba(56, 178, 196, 0.16)',
          tealGlow: 'rgba(56, 178, 196, 0.34)',
          amber: '#f39962',
          amberSoft: 'rgba(243, 153, 98, 0.16)',
          nodeBg: '#122830',
          edge: '#2d515c',
          edgeActive: '#38b2c4',
          edgeDead: 'rgba(243, 153, 98, 0.45)',
          panelBg: '#11252c',
          panelBorder: '#23424c',
        }
      : {
          bg: '#fbfdfe',
          grid: '#e7eff2',
          ink: '#0f1a1d',
          ink2: '#44575d',
          ink3: '#6c8086',
          teal: '#167282',
          tealSoft: 'rgba(22, 114, 130, 0.12)',
          tealGlow: 'rgba(22, 114, 130, 0.24)',
          amber: '#c85818',
          amberSoft: 'rgba(200, 88, 24, 0.12)',
          nodeBg: '#ffffff',
          edge: '#b8ccd2',
          edgeActive: '#167282',
          edgeDead: 'rgba(200, 88, 24, 0.45)',
          panelBg: '#f3f7f9',
          panelBorder: '#d2e2e7',
        };
  }

  function roundedRect(ctx, x, y, w, h, r) {
    ctx.beginPath();
    ctx.roundRect(x, y, w, h, r);
  }

  function drawArrow(ctx, x1, y1, x2, y2, color, alpha, width, dashed) {
    if (alpha <= 0.01) return;
    ctx.save();
    ctx.globalAlpha = alpha;
    ctx.strokeStyle = color;
    ctx.fillStyle = color;
    ctx.lineWidth = width;
    if (dashed) ctx.setLineDash([4, 4]);
    ctx.beginPath();
    ctx.moveTo(x1, y1);
    ctx.lineTo(x2, y2);
    ctx.stroke();
    ctx.setLineDash([]);

    const ang = Math.atan2(y2 - y1, x2 - x1);
    const head = 6;
    ctx.beginPath();
    ctx.moveTo(x2, y2);
    ctx.lineTo(x2 - head * Math.cos(ang - 0.45), y2 - head * Math.sin(ang - 0.45));
    ctx.lineTo(x2 - head * Math.cos(ang + 0.45), y2 - head * Math.sin(ang + 0.45));
    ctx.closePath();
    ctx.fill();
    ctx.restore();
  }

  function initCoiViz(root) {
    const canvas = root.querySelector('canvas');
    if (!canvas) return;
    const ctx = canvas.getContext('2d');
    if (!ctx) return;

    let cssW = 720;
    let cssH = 290;
    let clock = prefersReducedMotion() ? 6.2 : 0;
    let lastTs = 0;
    let inView = true;

    function resize() {
      const rect = canvas.parentElement.getBoundingClientRect();
      cssW = Math.max(280, Math.floor(rect.width));
      cssH = cssW < 560 ? 340 : 290;
      const dpr = Math.min(window.devicePixelRatio || 1, 2);
      canvas.width = Math.round(cssW * dpr);
      canvas.height = Math.round(cssH * dpr);
      ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
      draw(clock);
    }

    function draw(tSec) {
      const c = palette();
      const compact = cssW < 560;
      const t = tSec % CYCLE;

      // Timeline envelopes:
      // 0.0..2.4: BFS wavefront across full 12-state graph
      // 2.4..4.0: Slice backward from invariant -> val kept, retries dead
      // 4.0..5.2: Smooth collapse of 12 -> 3 states
      // 5.2..8.0: Hold on projected 3-state graph with subtle pulse
      // 8.0..9.0: Smooth uncollapse back to 12 states
      const bfsPulse = t < 2.4 ? (t / 2.2) * 1.15 : -1;
      const sliceIn = smoothstep(2.4, 3.3, t);
      const sliceOut = smoothstep(8.1, 8.9, t);
      const s = clamp01(sliceIn - sliceOut);

      const collapseIn = smoothstep(4.0, 5.2, t);
      const collapseOut = smoothstep(8.0, 8.9, t);
      const k = clamp01(collapseIn - collapseOut);

      const postPulse = t >= 5.2 && t < 8.0 ? ((t - 5.2) / 1.4) % 1 : -1;

      // Background + subtle dot grid
      ctx.fillStyle = c.bg;
      ctx.fillRect(0, 0, cssW, cssH);

      ctx.fillStyle = c.grid;
      for (let gx = 16; gx < cssW; gx += 24) {
        for (let gy = 16; gy < cssH; gy += 24) {
          ctx.fillRect(gx, gy, 1.5, 1.5);
        }
      }

      const depBox = compact
        ? { x: 14, y: 12, w: cssW - 28, h: 88 }
        : { x: 18, y: 20, w: Math.min(236, cssW * 0.3), h: cssH - 40 };

      const graphBox = compact
        ? { x: 16, y: 112, w: cssW - 32, h: cssH - 124 }
        : {
            x: depBox.x + depBox.w + 22,
            y: 20,
            w: cssW - (depBox.x + depBox.w + 38),
            h: cssH - 40,
          };

      const mono = '600 12px SFMono-Regular, ui-monospace, Menlo, monospace';
      const monoSmall = '500 11px SFMono-Regular, ui-monospace, Menlo, monospace';
      const sansBold = '700 10.5px ui-sans-serif, -apple-system, BlinkMacSystemFont, sans-serif';

      // ── 1. Dependency panel (invariant -> val, retries unused) ──────────────
      ctx.save();
      roundedRect(ctx, depBox.x, depBox.y, depBox.w, depBox.h, 10);
      ctx.fillStyle = c.panelBg;
      ctx.fill();
      ctx.strokeStyle = c.panelBorder;
      ctx.lineWidth = 1;
      ctx.stroke();

      if (!compact) {
        const pad = 14;
        const innerW = depBox.w - pad * 2;

        ctx.fillStyle = c.ink3;
        ctx.font = sansBold;
        ctx.fillText('INVARIANT', depBox.x + pad, depBox.y + 23);

        const invY = depBox.y + 31;
        const invH = 36;
        roundedRect(ctx, depBox.x + pad, invY, innerW, invH, 8);
        ctx.fillStyle = s > 0.08 ? c.tealSoft : c.nodeBg;
        ctx.fill();
        ctx.strokeStyle = s > 0.08 ? c.teal : c.panelBorder;
        ctx.lineWidth = s > 0.08 ? 1.5 : 1;
        ctx.stroke();

        ctx.fillStyle = c.ink;
        ctx.font = mono;
        ctx.fillText('val <= 2', depBox.x + pad + 10, invY + 22);

        ctx.fillStyle = c.ink3;
        ctx.font = sansBold;
        ctx.fillText('STATE FIELDS', depBox.x + pad, depBox.y + 108);

        const f1Y = depBox.y + 118;
        const fH = 40;
        roundedRect(ctx, depBox.x + pad, f1Y, innerW, fH, 8);
        ctx.fillStyle = s > 0.08 ? c.tealSoft : c.nodeBg;
        ctx.fill();
        ctx.strokeStyle = s > 0.08 ? c.teal : c.panelBorder;
        ctx.lineWidth = s > 0.08 ? 1.5 : 1;
        ctx.stroke();

        ctx.fillStyle = c.ink;
        ctx.font = mono;
        ctx.fillText('val: 0..=2', depBox.x + pad + 10, f1Y + 17);
        ctx.fillStyle = s > 0.08 ? c.teal : c.ink3;
        ctx.font = monoSmall;
        ctx.fillText(s > 0.08 ? 'kept (in cone)' : '3 values', depBox.x + pad + 10, f1Y + 32);

        const f2Y = depBox.y + 168;
        const f2Dead = s > 0.08;
        roundedRect(ctx, depBox.x + pad, f2Y, innerW, fH, 8);
        ctx.fillStyle = f2Dead ? c.amberSoft : c.nodeBg;
        ctx.fill();
        ctx.strokeStyle = f2Dead ? c.amber : c.panelBorder;
        ctx.lineWidth = f2Dead ? 1.5 : 1;
        ctx.stroke();

        ctx.save();
        ctx.globalAlpha = f2Dead ? lerp(1, 0.55, k) : 1;
        ctx.fillStyle = c.ink;
        ctx.font = mono;
        const rText = 'retries: 0..=3';
        ctx.fillText(rText, depBox.x + pad + 10, f2Y + 17);
        if (f2Dead) {
          const tw = ctx.measureText(rText).width;
          ctx.strokeStyle = c.amber;
          ctx.lineWidth = 1.5;
          ctx.beginPath();
          ctx.moveTo(depBox.x + pad + 10, f2Y + 13);
          ctx.lineTo(depBox.x + pad + 10 + tw * s, f2Y + 13);
          ctx.stroke();
        }
        ctx.fillStyle = f2Dead ? c.amber : c.ink3;
        ctx.font = monoSmall;
        ctx.fillText(
          f2Dead ? (k > 0.5 ? 'dropped in search' : 'unused (dead)') : '4 values',
          depBox.x + pad + 10,
          f2Y + 32,
        );
        ctx.restore();

        const wireX = depBox.x + pad + 20;
        drawArrow(ctx, wireX, invY + invH + 2, wireX, f1Y - 3, c.teal, 0.25 + 0.75 * s, 1.75, false);
      } else {
        const pad = 10;
        ctx.fillStyle = c.ink3;
        ctx.font = sansBold;
        ctx.fillText('INVARIANT: val <= 2', depBox.x + pad, depBox.y + 19);

        const halfW = (depBox.w - pad * 3) / 2;
        const fy = depBox.y + 28;
        const fh = 48;
        roundedRect(ctx, depBox.x + pad, fy, halfW, fh, 8);
        ctx.fillStyle = s > 0.08 ? c.tealSoft : c.nodeBg;
        ctx.fill();
        ctx.strokeStyle = s > 0.08 ? c.teal : c.panelBorder;
        ctx.stroke();
        ctx.fillStyle = c.ink;
        ctx.font = mono;
        ctx.fillText('val: 0..=2', depBox.x + pad + 8, fy + 20);
        ctx.fillStyle = s > 0.08 ? c.teal : c.ink3;
        ctx.font = monoSmall;
        ctx.fillText(s > 0.08 ? 'kept' : '3 values', depBox.x + pad + 8, fy + 36);

        const f2x = depBox.x + pad * 2 + halfW;
        const f2Dead = s > 0.08;
        roundedRect(ctx, f2x, fy, halfW, fh, 8);
        ctx.fillStyle = f2Dead ? c.amberSoft : c.nodeBg;
        ctx.fill();
        ctx.strokeStyle = f2Dead ? c.amber : c.panelBorder;
        ctx.stroke();
        ctx.fillStyle = c.ink;
        ctx.font = mono;
        ctx.fillText('retries: 0..=3', f2x + 8, fy + 20);
        ctx.fillStyle = f2Dead ? c.amber : c.ink3;
        ctx.font = monoSmall;
        ctx.fillText(f2Dead ? 'dropped' : '4 values', f2x + 8, fy + 36);
      }
      ctx.restore();

      // ── 2. State graph ──────────────────────────────────────────────────────
      const leftMargin = 54;
      const rightMargin = 24;
      const topMargin = 30;
      const bottomMargin = 28;
      const innerX = graphBox.x + leftMargin;
      const innerY = graphBox.y + topMargin;
      const innerW = Math.max(140, graphBox.w - leftMargin - rightMargin);
      const innerH = Math.max(115, graphBox.h - topMargin - bottomMargin);

      const colX = (vi) => innerX + (vi / (VALS.length - 1)) * innerW;
      const fullRowY = (ri) => innerY + ((RETRIES.length - 1 - ri) / (RETRIES.length - 1)) * innerH;
      const mergedY = innerY + innerH * 0.56;
      const nodeY = (ri) => lerp(fullRowY(ri), mergedY, k);
      const nodeR = compact ? 15 : 18;

      // Top-right crisp state counter inside canvas
      ctx.save();
      ctx.font = '700 12px SFMono-Regular, ui-monospace, Menlo, monospace';
      ctx.textAlign = 'right';
      const labelText =
        k > 0.65
          ? '3 states  (4× smaller)'
          : s > 0.25
            ? 'projecting out retries…'
            : '12 states  (val × retries)';
      ctx.fillStyle = k > 0.65 ? c.teal : s > 0.25 ? c.amber : c.ink2;
      ctx.fillText(labelText, graphBox.x + graphBox.w - 4, graphBox.y + 11);
      ctx.restore();

      // Axis labels
      ctx.save();
      ctx.font = monoSmall;
      ctx.fillStyle = c.ink3;
      ctx.textAlign = 'center';
      for (let vi = 0; vi < VALS.length; vi++) {
        ctx.fillText(`val = ${VALS[vi]}`, colX(vi), graphBox.y + graphBox.h - 4);
      }
      ctx.textAlign = 'right';
      const rowAlpha = 1 - k * 0.94;
      if (rowAlpha > 0.04) {
        ctx.globalAlpha = rowAlpha;
        for (let ri = 0; ri < RETRIES.length; ri++) {
          ctx.fillStyle = s > 0.1 && ri > 0 ? c.amber : c.ink3;
          ctx.fillText(`r=${RETRIES[ri]}`, innerX - nodeR - 10, nodeY(ri) + 4);
        }
      }
      ctx.restore();

      // Soft column brackets showing equivalence classes merging
      if (s > 0.05) {
        ctx.save();
        for (let vi = 0; vi < VALS.length; vi++) {
          const x = colX(vi);
          const topY = nodeY(RETRIES.length - 1);
          const botY = nodeY(0);
          if (Math.abs(botY - topY) > 6) {
            roundedRect(ctx, x - nodeR - 6, topY - nodeR - 4, (nodeR + 6) * 2, botY - topY + (nodeR + 4) * 2, 14);
            ctx.fillStyle = c.tealSoft;
            ctx.globalAlpha = 0.35 * s * (1 - k * 0.7);
            ctx.fill();
          }
        }
        ctx.restore();
      }

      // Vertical retry edges (fade out on collapse)
      const vertAlpha = 1 - k * 1.15;
      if (vertAlpha > 0.02) {
        for (let vi = 0; vi < VALS.length; vi++) {
          const x = colX(vi);
          for (let ri = 0; ri < RETRIES.length - 1; ri++) {
            const y1 = nodeY(ri) - nodeR - 2;
            const y2 = nodeY(ri + 1) + nodeR + 3;
            const col = s > 0.1 ? c.edgeDead : c.edge;
            drawArrow(ctx, x, y1, x, y2, col, clamp01(vertAlpha) * 0.85, 1.4, s > 0.1);
          }
        }
      }

      // Horizontal step edges
      for (let ri = 0; ri < RETRIES.length; ri++) {
        const alpha = ri === 0 ? 1 : clamp01(1 - k * 1.12);
        if (alpha <= 0.02) continue;
        const y = nodeY(ri);
        const col = ri === 0 && (s > 0.1 || k > 0.1) ? c.edgeActive : c.edge;
        const w = ri === 0 ? 1.8 : 1.3;
        for (let vi = 0; vi < VALS.length - 1; vi++) {
          drawArrow(ctx, colX(vi) + nodeR + 3, y, colX(vi + 1) - nodeR - 4, y, col, alpha * 0.9, w, false);
        }
      }

      // Travelling dot on the collapsed 3-state chain during hold phase
      if (postPulse >= 0 && k > 0.9) {
        const px = lerp(colX(0), colX(2), easeInOut(postPulse));
        ctx.save();
        ctx.beginPath();
        ctx.arc(px, mergedY, 4.5, 0, Math.PI * 2);
        ctx.fillStyle = c.teal;
        ctx.globalAlpha = 0.85;
        ctx.fill();
        ctx.restore();
      }

      // Nodes
      for (let ri = RETRIES.length - 1; ri >= 0; ri--) {
        const isCanonical = ri === 0;
        const fade = isCanonical ? 1 : clamp01(1 - k * 1.05);
        if (fade <= 0.02) continue;

        for (let vi = 0; vi < VALS.length; vi++) {
          const x = colX(vi);
          const y = nodeY(ri);

          const waveDist = (vi + ri) / 5;
          const waveHit = bfsPulse >= 0 ? Math.max(0, 1 - Math.abs(bfsPulse - waveDist) * 3.8) : 0;

          const isRedundant = !isCanonical && s > 0.1;
          const isProjected = isCanonical && k > 0.5;

          ctx.save();
          ctx.globalAlpha = fade;

          if (waveHit > 0.05 || isProjected) {
            ctx.beginPath();
            ctx.arc(x, y, nodeR + 5 + waveHit * 3, 0, Math.PI * 2);
            ctx.fillStyle = c.tealGlow;
            ctx.globalAlpha = fade * (isProjected ? 0.5 * k : 0.65 * waveHit);
            ctx.fill();
            ctx.globalAlpha = fade;
          }

          ctx.beginPath();
          ctx.arc(x, y, nodeR, 0, Math.PI * 2);
          ctx.fillStyle = isRedundant ? c.amberSoft : isCanonical && s > 0.1 ? c.tealSoft : c.nodeBg;
          ctx.fill();
          ctx.strokeStyle = isRedundant ? c.amber : isCanonical && s > 0.1 ? c.teal : waveHit > 0.2 ? c.teal : c.edge;
          ctx.lineWidth = isCanonical && s > 0.1 ? 2 : 1.5;
          ctx.stroke();

          ctx.fillStyle = isRedundant ? c.amber : c.ink;
          ctx.font = compact
            ? '600 10px SFMono-Regular, ui-monospace, Menlo, monospace'
            : '600 11px SFMono-Regular, ui-monospace, Menlo, monospace';
          ctx.textAlign = 'center';
          ctx.textBaseline = 'middle';
          const label = isCanonical && k > 0.65 ? `v=${VALS[vi]}` : `${VALS[vi]},${RETRIES[ri]}`;
          ctx.fillText(label, x, y + 0.5);
          ctx.restore();
        }
      }
    }

    function tick(ts) {
      if (!lastTs) lastTs = ts;
      const dt = Math.min(0.05, (ts - lastTs) / 1000);
      lastTs = ts;

      if (inView && !prefersReducedMotion()) {
        clock = (clock + dt) % CYCLE;
        draw(clock);
      }
      requestAnimationFrame(tick);
    }

    const ro = new ResizeObserver(resize);
    ro.observe(canvas.parentElement);

    if ('IntersectionObserver' in window) {
      const io = new IntersectionObserver(
        (entries) => {
          inView = entries.some((e) => e.isIntersecting);
        },
        { threshold: 0.05 },
      );
      io.observe(root);
    }

    window.matchMedia('(prefers-color-scheme: dark)').addEventListener('change', () => draw(clock));
    resize();
    requestAnimationFrame(tick);
  }

  for (const root of roots) initCoiViz(root);
})();
