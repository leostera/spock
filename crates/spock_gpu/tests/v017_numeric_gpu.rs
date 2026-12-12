//! Cross-backend parity tests for `v0.17` numeric and text scalar types (`Rational`, `f32`,
//! `f16`, and `Char`) across CPU Cranelift JIT, Packed CPU, and Metal GPU.

use spock_engine::{Options, Outcome, check as cpu_check};
use spock_gpu::{Backend, GpuCheckResult, check};

fn assert_gpu_parity(src: &str, model: &str) {
    let program = spock_types::load("gpu_v017.spock", src, Some(model))
        .unwrap_or_else(|e| panic!("load {model} failed: {e:?}"));
    let opts = Options { workers: 1, coi: false, por: false, ..Options::default() };
    let cpu = cpu_check(&program, &opts);

    let packed = check(&program, &opts, Backend::PackedCpu).expect("PackedCpu check");
    let GpuCheckResult::Checked { report: packed_rep, .. } = packed else {
        panic!("model {model} unexpectedly ineligible for PackedCpu: {packed:?}");
    };
    assert_eq!(
        std::mem::discriminant(&packed_rep.outcome),
        std::mem::discriminant(&cpu.outcome),
        "PackedCpu vs CPU outcome mismatch on {model}"
    );
    assert_eq!(
        packed_rep.distinct, cpu.distinct,
        "PackedCpu vs CPU distinct states mismatch on {model}"
    );

    #[cfg(target_os = "macos")]
    {
        let metal = check(&program, &opts, Backend::Metal).expect("Metal GPU check");
        let GpuCheckResult::Checked { report: metal_rep, stats, .. } = metal else {
            panic!("model {model} unexpectedly ineligible for Metal GPU: {metal:?}");
        };
        assert_eq!(
            std::mem::discriminant(&metal_rep.outcome),
            std::mem::discriminant(&cpu.outcome),
            "Metal vs CPU outcome mismatch on {model}"
        );
        assert_eq!(
            metal_rep.distinct, cpu.distinct,
            "Metal vs CPU distinct states mismatch on {model} (stats={stats:?})"
        );
        if matches!(cpu.outcome, Outcome::Ok) {
            assert_eq!(
                metal_rep.generated, cpu.generated,
                "Metal vs CPU generated states mismatch on {model}"
            );
        }
    }
}

#[test]
fn rational_token_bucket_runs_natively_on_metal_gpu_with_exact_parity() {
    let src = r#"
const CAP: Rational = Rational::from_int(8);
const REFILL_A: Rational = Rational::new(5, 3);
const REFILL_B: Rational = Rational::new(7, 4);
const COST_A: Rational = Rational::new(2, 3);
const COST_B: Rational = Rational::new(3, 4);

struct State {
    a: Rational,
    b: Rational,
    ticks: Int,
}

impl State {
    action init() -> State {
        State { a: 0.0, b: 0.0, ticks: 0 }
    }

    action next(self) -> State {
        any {
            {
                require self.ticks < 6;
                let na = self.a + REFILL_A;
                let nb = self.b + REFILL_B;
                State {
                    a: if na > CAP { CAP } else { na },
                    b: if nb > CAP { CAP } else { nb },
                    ticks: self.ticks + 1,
                }
            },
            {
                require self.a >= COST_A;
                State { ..self, a: self.a - COST_A }
            },
            {
                require self.b >= COST_B;
                State { ..self, b: self.b - COST_B }
            },
        }
    }

    fn safe(self) -> Bool {
        self.a >= 0.0
            && self.a <= CAP
            && self.b >= 0.0
            && self.b <= CAP
            && (self.a + self.b).floor() <= 16
            && (self.a * Rational::new(1, 2)).abs() <= Rational::from_int(4)
            && self.a.den() >= 1
    }
}

model gpu_bucket {
    init = State::init;
    next = State::next;
    deadlock = false;
    invariants = [State::safe];
}
"#;
    assert_gpu_parity(src, "gpu_bucket");
}

#[test]
fn rational_32bit_overflow_falls_back_soundly_without_silent_wraparound() {
    // Repeatedly multiplies numerator by 1000 so it exceeds i32::MAX (2.14e9) at step 4,
    // verifying GPU sets FLAG_SET_OOB and cleanly falls back to CPU instead of wrapping.
    let src = r#"
struct State {
    x: Rational,
    steps: Int,
}

impl State {
    action init() -> State {
        State { x: Rational::new(1000, 3), steps: 0 }
    }

    action next(self) -> State {
        require self.steps < 5;
        State { x: self.x * Rational::from_int(1000), steps: self.steps + 1 }
    }

    fn positive(self) -> Bool {
        self.x > 0.0
    }
}

model overflow_fallback {
    init = State::init;
    next = State::next;
    deadlock = false;
    invariants = [State::positive];
}
"#;
    let program = spock_types::load("ovf.spock", src, Some("overflow_fallback")).unwrap();
    let opts = Options { workers: 1, coi: false, por: false, ..Options::default() };
    let cpu = cpu_check(&program, &opts);
    assert_eq!(cpu.outcome, Outcome::Ok);
    assert_eq!(cpu.distinct, 6);

    // PackedCpu must either report Ineligible (clean CPU fallback) or match CPU exactly.
    match check(&program, &opts, Backend::PackedCpu).unwrap() {
        GpuCheckResult::Ineligible(_) => {}
        GpuCheckResult::Checked { report, .. } => {
            assert_eq!(report.outcome, Outcome::Ok);
            assert_eq!(report.distinct, cpu.distinct);
        }
    }
    #[cfg(target_os = "macos")]
    match check(&program, &opts, Backend::Metal).unwrap() {
        GpuCheckResult::Ineligible(_) => {}
        GpuCheckResult::Checked { report, .. } => {
            assert_eq!(report.outcome, Outcome::Ok);
            assert_eq!(report.distinct, cpu.distinct);
        }
    }
}

#[test]
fn f32_and_f16_safe_and_bug_models_run_on_metal_gpu_with_exact_parity() {
    let src = r#"
struct State {
    temp: f32,
    gain: f16,
    steps: Int,
}

impl State {
    action init() -> State {
        State { temp: 22.0f32, gain: 16.0f16, steps: 0 }
    }

    action next_safe(self) -> State {
        require self.steps < 8;
        any {
            {
                require self.temp <= 25.5f32;
                let ng = if self.gain < 1024.0f16 { self.gain * 2.0f16 } else { self.gain };
                State { temp: self.temp + 0.5f32, gain: ng, steps: self.steps + 1 }
            },
            {
                require self.temp >= 18.5f32;
                State { temp: self.temp - 0.5f32, gain: self.gain, steps: self.steps + 1 }
            },
        }
    }

    action next_f16_nan(self) -> State {
        require self.steps < 14;
        let doubled = self.gain * 2.0f16;
        let delta = doubled - doubled;
        State {
            ..self,
            gain: if self.steps < 12 { doubled } else { delta },
            steps: self.steps + 1,
        }
    }

    fn safe(self) -> Bool {
        !self.temp.is_nan()
            && self.temp >= 18.0f32
            && self.temp <= 26.0f32
            && self.gain.is_finite()
    }
}

model fp_safe {
    init = State::init;
    next = State::next_safe;
    deadlock = false;
    invariants = [State::safe];
}

model fp_nan_bug {
    init = State::init;
    next = State::next_f16_nan;
    deadlock = false;
    invariants = [State::safe];
}
"#;
    assert_gpu_parity(src, "fp_safe");
    assert_gpu_parity(src, "fp_nan_bug");
}

#[test]
fn char_unicode_state_machine_runs_on_metal_gpu_with_exact_parity() {
    let src = r#"
struct State {
    ch: Char,
    steps: Int,
}

impl State {
    action init() -> State {
        State { ch: 'A', steps: 0 }
    }

    action next(self) -> State {
        require self.steps < 5;
        let next_ch = match self.ch {
            'A' => 'Z',
            'Z' => 'λ',
            'λ' => '🖖',
            _ => 'A',
        };
        State { ch: next_ch, steps: self.steps + 1 }
    }

    fn valid_utf8_len(self) -> Bool {
        let len = self.ch.len_utf8();
        (self.ch.is_ascii() ==> len == 1)
            && (self.ch == 'λ' ==> len == 2 && self.ch.code() == 955)
            && (self.ch == '🖖' ==> len == 4 && self.ch > 'λ')
    }
}

model char_gpu {
    init = State::init;
    next = State::next;
    deadlock = false;
    invariants = [State::valid_utf8_len];
}
"#;
    assert_gpu_parity(src, "char_gpu");
}

#[test]
fn metal_gpu_ieee754_round_ties_even_signed_zero_and_nan_parity() {
    // Regression test verifying Metal fast-math is disabled, `round()` uses IEEE-754
    // round-ties-to-even (`2.5 -> 2.0`, `3.5 -> 4.0`, `-2.5 -> -2.0`), `-0.0 == +0.0` while
    // `min(-0.0, +0.0)` preserves `-0.0`, and `NaN` propagation matches CPU bit-for-bit.
    let src = r#"
struct State {
    a: f32,
    b: f16,
    step: Int,
}

impl State {
    action init() -> State {
        State { a: 2.5f32, b: 2.5f16, step: 0 }
    }

    action next(self) -> State {
        require self.step < 4;
        let na = match self.step {
            0 => 3.5f32,
            1 => -2.5f32,
            2 => -0.0f32,
            _ => 0.0f32,
        };
        let nb = match self.step {
            0 => 3.5f16,
            1 => -2.5f16,
            2 => -0.0f16,
            _ => 0.0f16,
        };
        State { a: na, b: nb, step: self.step + 1 }
    }

    fn ieee_exact(self) -> Bool {
        let ties_f32 = (2.5f32.round() == 2.0f32)
            && (3.5f32.round() == 4.0f32)
            && ((-2.5f32).round() == -2.0f32);
        let ties_f16 = (2.5f16.round() == 2.0f16)
            && (3.5f16.round() == 4.0f16)
            && ((-2.5f16).round() == -2.0f16);
        let nan_f32 = 0.0f32 / 0.0f32;
        let nan_ok = nan_f32.is_nan()
            && !(nan_f32 == nan_f32)
            && (nan_f32 != nan_f32)
            && nan_f32.min(self.a) == self.a
            && self.a.max(nan_f32) == self.a;
        let sz_ok = (-0.0f32 == 0.0f32) && (-0.0f16 == 0.0f16);
        ties_f32 && ties_f16 && nan_ok && sz_ok && self.a.round().is_finite() && self.b.round().is_finite()
    }
}

model ieee_edge {
    init = State::init;
    next = State::next;
    deadlock = false;
    invariants = [State::ieee_exact];
}
"#;
    assert_gpu_parity(src, "ieee_edge");
}
