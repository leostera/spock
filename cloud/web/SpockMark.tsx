import { useEffect, useRef } from "react";

// Articulated Spock hand mark (Vulcan salute -> fist -> crisp lock-in thumbs up, v5)
// matching spocklang.dev. Falls back to static /spock.svg under prefers-reduced-motion.
export function SpockMark({
  mode,
  size = 28,
}: {
  mode: "light" | "dark";
  size?: number;
}) {
  const canvasRef = useRef<HTMLCanvasElement | null>(null);
  const modeRef = useRef<"light" | "dark">(mode);
  const triggerRef = useRef<{ enter: () => void; leave: () => void; rerender: () => void } | null>(
    null,
  );

  modeRef.current = mode;

  useEffect(() => {
    triggerRef.current?.rerender();
  }, [mode]);

  useEffect(() => {
    const canvas = canvasRef.current;
    if (!canvas) return;
    if (
      typeof window !== "undefined" &&
      window.matchMedia("(prefers-reduced-motion: reduce)").matches
    ) {
      return;
    }
    const ctx = canvas.getContext("2d");
    if (!ctx) return;

    const clamp01 = (x: number) => (x < 0 ? 0 : x > 1 ? 1 : x);
    const lerp = (a: number, b: number, t: number) => a + (b - a) * t;
    const smooth = (t: number) => {
      const c = clamp01(t);
      return c * c * (3 - 2 * c);
    };
    const easeInOutCubic = (t: number) => {
      const c = clamp01(t);
      return c < 0.5 ? 4 * c * c * c : 1 - Math.pow(-2 * c + 2, 3) / 2;
    };
    const easeOutSnap = (t: number) => {
      const c = clamp01(t);
      return 1 + 1.35 * Math.pow(c - 1, 3) + 0.35 * Math.pow(c - 1, 2);
    };
    const spring = (t: number, omega: number, zeta: number) => {
      if (t <= 0) return 0;
      const wd = omega * Math.sqrt(Math.max(1e-6, 1 - zeta * zeta));
      return (
        1 -
        Math.exp(-zeta * omega * t) *
          (Math.cos(wd * t) + ((zeta * omega) / wd) * Math.sin(wd * t))
      );
    };

    function drawTaperedCapsule(
      c: CanvasRenderingContext2D,
      x0: number,
      y0: number,
      r0: number,
      x1: number,
      y1: number,
      r1: number,
    ) {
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

    function renderHand(u: number) {
      if (!ctx) return;
      const dark = modeRef.current === "dark";
      const primary = dark ? "#38b2c4" : "#167282";
      const darker = dark ? "#166372" : "#0b4651";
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
        ctx.lineCap = "round";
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
        {
          bx: lerp(-16.0, -14.0, closeV),
          by: lerp(-5.5, -7.2, curls[0]),
          ang: lerp(-4, -17.5, vSplit),
          len: 27.5,
          rb: 5.5,
          rt: 4.8,
          curl: curls[0],
        },
        {
          bx: lerp(-7.8, -4.6, closeV),
          by: lerp(-8.2, -8.8, curls[1]),
          ang: lerp(-1.5, -16.0, vSplit),
          len: 35.5,
          rb: 5.7,
          rt: 5.1,
          curl: curls[1],
        },
        {
          bx: lerp(4.6, 4.7, closeV),
          by: lerp(-9.2, -9.2, curls[2]),
          ang: lerp(1.5, 6.0, vSplit),
          len: 41.0,
          rb: 5.9,
          rt: 5.3,
          curl: curls[2],
        },
        {
          bx: lerp(14.8, 13.8, closeV),
          by: lerp(-7.2, -8.0, curls[3]),
          ang: lerp(3.5, 5.2, vSplit),
          len: 35.0,
          rb: 5.7,
          rt: 5.1,
          curl: curls[3],
        },
      ];

      const cmcX = lerp(17.5, 16.5, palmCompact);
      const cmcY = lerp(11.0, lerp(9.5, 15.8, up), palmCompact);

      let thumbMidX: number;
      let thumbMidY: number;
      let thumbTipX: number;
      let thumbTipY: number;
      let rBase: number;
      let rMid: number;
      let rTip: number;
      let thumbInFront: number;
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
      ctx.bezierCurveTo(
        lerp(palmW + 1.5, 19.5, up),
        lerp(6, 7, up),
        lerp(palmW - 1.0, 19.5, up),
        lerp(19.5, 17, up),
        palmW - 5.5,
        palmBotY - 1.5,
      );
      ctx.bezierCurveTo(10, palmBotY + 3.5, -12, palmBotY + 3.5, -palmW + 5.5, palmBotY - 4.5);
      ctx.bezierCurveTo(-palmW - 1, 14, -palmW - 1, 2, -palmW + 2, palmTopY + 3);
      ctx.closePath();
      ctx.fill();

      const webStrength = 1 - smooth(curls[0] * 2.4);
      if (webStrength > 0.02) {
        for (const [iA, iB] of [
          [0, 1],
          [2, 3],
        ] as const) {
          const fA = fingerDefs[iA];
          const fB = fingerDefs[iB];
          const extA = Math.max(0, Math.cos(fA.curl * Math.PI * 0.55));
          const extB = Math.max(0, Math.cos(fB.curl * Math.PI * 0.55));
          const aA = (fA.ang * Math.PI) / 180;
          const aB = (fB.ang * Math.PI) / 180;
          ctx.beginPath();
          ctx.moveTo(fA.bx, fA.by);
          ctx.lineTo(
            fA.bx + Math.sin(aA) * fA.len * extA * 0.78 * webStrength,
            fA.by - Math.cos(aA) * fA.len * extA * 0.78 * webStrength,
          );
          ctx.lineTo(
            fB.bx + Math.sin(aB) * fB.len * extB * 0.78 * webStrength,
            fB.by - Math.cos(aB) * fB.len * extB * 0.78 * webStrength,
          );
          ctx.lineTo(fB.bx, fB.by);
          ctx.closePath();
          ctx.fill();
        }
      }

      for (const f of fingerDefs) {
        const rad = (f.ang * Math.PI) / 180;
        const ext = Math.max(0, Math.cos(f.curl * Math.PI * 0.54));
        if (ext > 0.02) {
          drawTaperedCapsule(
            ctx,
            f.bx,
            f.by,
            f.rb,
            f.bx + Math.sin(rad) * f.len * ext,
            f.by - Math.cos(rad) * f.len * ext,
            f.rt,
          );
        }
      }

      if (thumbInFront < 0.35) {
        ctx.fillStyle = primary;
        if (thumbPop > 0.001) {
          ctx.beginPath();
          ctx.moveTo(18.6, 1.0);
          ctx.quadraticCurveTo(18.8, 9.5, thumbMidX - 1.5, thumbMidY - rMid * 0.92);
          ctx.lineTo(thumbTipX - 2.0, thumbTipY - rTip * 0.85);
          ctx.quadraticCurveTo(
            thumbTipX + rTip * 1.15,
            thumbTipY,
            thumbTipX - 1.5,
            thumbTipY + rTip * 0.95,
          );
          ctx.bezierCurveTo(
            thumbMidX + 1.0,
            thumbMidY + rMid * 1.08,
            22.0,
            23.5,
            6.0,
            palmBotY + 2.2,
          );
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

      // Layer 2: True transparent cutouts
      ctx.save();
      ctx.globalCompositeOperation = "destination-out";
      ctx.strokeStyle = "#000";
      ctx.lineCap = "round";
      const seamAlpha = 1 - smooth(curls[0] * 1.9);
      if (seamAlpha > 0.02) {
        ctx.globalAlpha = seamAlpha;
        ctx.lineWidth = 2.2;
        const f0 = fingerDefs[0];
        const f1 = fingerDefs[1];
        const aL = (((f0.ang + f1.ang) * 0.5) * Math.PI) / 180;
        const mxL = (f0.bx + f1.bx) * 0.5;
        const myL = (f0.by + f1.by) * 0.5;
        ctx.beginPath();
        ctx.moveTo(mxL + Math.sin(aL) * 4.5, myL - Math.cos(aL) * 4.5);
        ctx.lineTo(mxL + Math.sin(aL) * 25.5, myL - Math.cos(aL) * 25.5);
        ctx.stroke();

        const f2 = fingerDefs[2];
        const f3 = fingerDefs[3];
        const aR = (((f2.ang + f3.ang) * 0.5) * Math.PI) / 180;
        const mxR = (f2.bx + f3.bx) * 0.5;
        const myR = (f2.by + f3.by) * 0.5;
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
        ctx.bezierCurveTo(
          lerp(10.5, 10.5, up),
          lerp(3.8, 9.0, up),
          lerp(1.5, 4.5, up),
          lerp(9.5, 14.0, up),
          lerp(-3.5, 2.5, up),
          lerp(20.5, 21.8, up),
        );
        ctx.stroke();
      }
      ctx.restore();

      // Layer 3: 4 curled fingers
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
        ctx.globalCompositeOperation = "destination-out";
        ctx.strokeStyle = "#000";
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

      // Layer 4: Front-plane wrapped thumb
      if (thumbInFront >= 0.35) {
        const halo = smooth((thumbInFront - 0.35) / 0.3);
        ctx.save();
        ctx.lineCap = "round";
        ctx.strokeStyle = darker;
        ctx.globalAlpha = 0.42 * halo;
        ctx.lineWidth = 11.0;
        ctx.beginPath();
        ctx.moveTo(cmcX + 1.5, cmcY + 1.5);
        ctx.quadraticCurveTo(thumbMidX, thumbMidY + 2.4, thumbTipX, thumbTipY + 2.4);
        ctx.stroke();

        ctx.globalCompositeOperation = "destination-out";
        ctx.strokeStyle = "#000";
        ctx.globalAlpha = 1;
        ctx.lineWidth = 10.6 + 4.0 * halo;
        ctx.beginPath();
        ctx.moveTo(cmcX + 1.5, cmcY - 0.5);
        ctx.quadraticCurveTo(thumbMidX, thumbMidY, thumbTipX, thumbTipY);
        ctx.stroke();

        ctx.globalCompositeOperation = "source-over";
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
    let animMode: "idle" | "forward" | "hold" | "return" = "idle";
    let hovered = false;
    let lastTs = 0;
    let holdLeft = 0;
    let idleTimer: ReturnType<typeof setTimeout> | null = null;

    function scheduleNextGesture() {
      if (idleTimer) clearTimeout(idleTimer);
      const delayMs = 13000 + Math.random() * 7000;
      idleTimer = setTimeout(() => {
        if (animMode === "idle" && document.visibilityState === "visible") {
          playSaluteToThumbsUp();
        } else {
          scheduleNextGesture();
        }
      }, delayMs);
    }

    function step(ts: number) {
      if (!lastTs) lastTs = ts;
      const dt = Math.min(0.05, (ts - lastTs) / 1000);
      lastTs = ts;

      if (animMode === "forward") {
        u += dt / 2.25;
        if (u >= 0.96) {
          u = 0.96;
          animMode = "hold";
          holdLeft = 1.15;
        }
        renderHand(u);
        raf = requestAnimationFrame(step);
      } else if (animMode === "hold") {
        renderHand(0.96);
        if (hovered) {
          raf = 0;
        } else {
          holdLeft -= dt;
          if (holdLeft <= 0) {
            animMode = "return";
          }
          raf = requestAnimationFrame(step);
        }
      } else if (animMode === "return") {
        u -= dt / 0.75;
        if (u <= 0) {
          u = 0;
          animMode = "idle";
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
      if (idleTimer) clearTimeout(idleTimer);
      if (animMode === "idle" || animMode === "return") {
        animMode = "forward";
        lastTs = 0;
        if (!raf) raf = requestAnimationFrame(step);
      }
    }

    renderHand(0);
    scheduleNextGesture();

    triggerRef.current = {
      enter: () => {
        hovered = true;
        playSaluteToThumbsUp();
      },
      leave: () => {
        hovered = false;
        if (animMode === "hold" && !raf) {
          holdLeft = 0.25;
          lastTs = 0;
          raf = requestAnimationFrame(step);
        }
      },
      rerender: () => renderHand(u),
    };

    const parent = canvas.closest(".spock-wordmark");
    const onEnter = () => triggerRef.current?.enter();
    const onLeave = () => triggerRef.current?.leave();
    parent?.addEventListener("pointerenter", onEnter);
    parent?.addEventListener("pointerleave", onLeave);
    parent?.addEventListener("focus", onEnter);
    parent?.addEventListener("blur", onLeave);

    return () => {
      if (raf) cancelAnimationFrame(raf);
      if (idleTimer) clearTimeout(idleTimer);
      parent?.removeEventListener("pointerenter", onEnter);
      parent?.removeEventListener("pointerleave", onLeave);
      parent?.removeEventListener("focus", onEnter);
      parent?.removeEventListener("blur", onLeave);
      triggerRef.current = null;
    };
  }, []);

  const reduced =
    typeof window !== "undefined" &&
    window.matchMedia("(prefers-reduced-motion: reduce)").matches;

  if (reduced) {
    return (
      <img
        className="spock-mark"
        src="/spock.svg"
        width={size}
        height={size}
        alt="spock"
      />
    );
  }

  return (
    <canvas
      ref={canvasRef}
      width={96}
      height={96}
      aria-hidden="true"
      style={{ width: size, height: size }}
      className="block shrink-0"
    />
  );
}
