//! Exact rational numbers (`Rational`) with canonical `gcd`-normalized `(num, den)` representation.
//!
//! Invariants maintained for every [`Rational`]:
//! - `den > 0`
//! - `gcd(|num|, den) == 1`
//! - `num == 0 => den == 1`
//!
//! Intermediate arithmetic runs in `i128` before reducing by `gcd` and checking `i64` range,
//! matching Spock's checked-overflow `Int` semantics while keeping equality and hashing exact.

use std::cmp::Ordering;
use std::fmt;

use serde::{Deserialize, Serialize};

#[derive(Serialize, Deserialize, Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Rational {
    num: i64,
    den: i64,
}

impl Rational {
    pub const ZERO: Self = Self { num: 0, den: 1 };
    pub const ONE: Self = Self { num: 1, den: 1 };

    /// Constructs a canonical rational `num / den`. Returns `None` if `den == 0` or if the
    /// reduced numerator/denominator overflows `i64`.
    pub fn new(num: i128, den: i128) -> Option<Self> {
        if den == 0 {
            return None;
        }
        if num == 0 {
            return Some(Self::ZERO);
        }
        let (n, d) = if den < 0 { (num.checked_neg()?, den.checked_neg()?) } else { (num, den) };
        let g = gcd_u128(n.unsigned_abs(), d.unsigned_abs()) as i128;
        let rn = n / g;
        let rd = d / g;
        let num = i64::try_from(rn).ok()?;
        let den = i64::try_from(rd).ok()?;
        Some(Self { num, den })
    }

    pub const fn from_i64(n: i64) -> Self {
        Self { num: n, den: 1 }
    }

    /// Reconstructs from already-normalized parts (e.g., packed runtime/IR words).
    pub const fn from_parts_unchecked(num: i64, den: i64) -> Self {
        Self { num, den }
    }

    pub const fn num(self) -> i64 {
        self.num
    }

    pub const fn den(self) -> i64 {
        self.den
    }

    pub const fn is_int(self) -> bool {
        self.den == 1
    }

    /// Parses an exact decimal literal (`"0.25"`, `"-3.5"`, `"1.25e-2"`, `"42"`) into a canonical
    /// `Rational` without passing through binary floating-point rounding.
    pub fn parse_decimal(text: &str) -> Option<Self> {
        let s = text.trim().replace('_', "");
        if s.is_empty() {
            return None;
        }
        if let Some((a, b)) = s.split_once('/') {
            let n: i128 = a.trim().parse().ok()?;
            let d: i128 = b.trim().parse().ok()?;
            return Self::new(n, d);
        }
        let (neg, rest) = match s.strip_prefix('-') {
            Some(r) => (true, r),
            None => (false, s.strip_prefix('+').unwrap_or(&s)),
        };
        let (mantissa, exp10): (&str, i32) = match rest.find(['e', 'E']) {
            Some(idx) => (&rest[..idx], rest[idx + 1..].parse().ok()?),
            None => (rest, 0),
        };
        let (int_part, frac_part) = match mantissa.split_once('.') {
            Some((a, b)) => (a, b),
            None => (mantissa, ""),
        };
        if int_part.is_empty() && frac_part.is_empty() {
            return None;
        }
        if !int_part.bytes().all(|b| b.is_ascii_digit())
            || !frac_part.bytes().all(|b| b.is_ascii_digit())
        {
            return None;
        }
        let frac_trimmed = frac_part.trim_end_matches('0');
        let int_trimmed = int_part.trim_start_matches('0');
        if int_trimmed.is_empty() && frac_trimmed.is_empty() {
            return Some(Self::ZERO);
        }
        let digits = format!("{int_trimmed}{frac_trimmed}");
        let mut num: i128 = digits.parse().ok()?;
        if neg {
            num = num.checked_neg()?;
        }
        let scale = exp10.checked_sub(i32::try_from(frac_trimmed.len()).ok()?)?;
        if scale >= 0 {
            let pow = pow10_i128(scale as u32)?;
            Self::new(num.checked_mul(pow)?, 1)
        } else {
            let pow = pow10_i128(scale.unsigned_abs())?;
            Self::new(num, pow)
        }
    }

    pub fn checked_neg(self) -> Option<Self> {
        Some(Self { num: self.num.checked_neg()?, den: self.den })
    }

    pub fn abs(self) -> Option<Self> {
        if self.num < 0 { self.checked_neg() } else { Some(self) }
    }

    pub fn checked_add(self, rhs: Self) -> Option<Self> {
        let a = self.num as i128;
        let b = self.den as i128;
        let c = rhs.num as i128;
        let d = rhs.den as i128;
        let g = gcd_u128(b as u128, d as u128) as i128;
        let b_g = b / g;
        let d_g = d / g;
        let num = a.checked_mul(d_g)?.checked_add(c.checked_mul(b_g)?)?;
        let den = b_g.checked_mul(d)?;
        Self::new(num, den)
    }

    pub fn checked_sub(self, rhs: Self) -> Option<Self> {
        let a = self.num as i128;
        let b = self.den as i128;
        let c = rhs.num as i128;
        let d = rhs.den as i128;
        let g = gcd_u128(b as u128, d as u128) as i128;
        let b_g = b / g;
        let d_g = d / g;
        let num = a.checked_mul(d_g)?.checked_sub(c.checked_mul(b_g)?)?;
        let den = b_g.checked_mul(d)?;
        Self::new(num, den)
    }

    pub fn checked_mul(self, rhs: Self) -> Option<Self> {
        let a = self.num as i128;
        let b = self.den as i128;
        let c = rhs.num as i128;
        let d = rhs.den as i128;
        // Cross-cancel before multiplying to maximize exact i128 headroom.
        let g1 = gcd_u128(a.unsigned_abs(), d as u128) as i128;
        let g2 = gcd_u128(c.unsigned_abs(), b as u128) as i128;
        let num = (a / g1).checked_mul(c / g2)?;
        let den = (b / g2).checked_mul(d / g1)?;
        Self::new(num, den)
    }

    pub fn checked_div(self, rhs: Self) -> Option<Self> {
        if rhs.num == 0 {
            return None;
        }
        let inv_num = rhs.den as i128;
        let inv_den = rhs.num as i128;
        let (a, b) = (self.num as i128, self.den as i128);
        let g1 = gcd_u128(a.unsigned_abs(), inv_den.unsigned_abs()) as i128;
        let g2 = gcd_u128(inv_num.unsigned_abs(), b as u128) as i128;
        let num = (a / g1).checked_mul(inv_num / g2)?;
        let den = (b / g2).checked_mul(inv_den / g1)?;
        Self::new(num, den)
    }

    pub fn floor(self) -> i64 {
        let n = self.num as i128;
        let d = self.den as i128;
        n.div_euclid(d) as i64
    }

    pub fn ceil(self) -> Option<i64> {
        let n = self.num as i128;
        let d = self.den as i128;
        let q = n.div_euclid(d);
        let r = n.rem_euclid(d);
        let res = if r == 0 { q } else { q + 1 };
        i64::try_from(res).ok()
    }

    pub fn trunc(self) -> i64 {
        ((self.num as i128) / (self.den as i128)) as i64
    }

    /// Rounds to nearest integer, ties away from zero (matching `f64::round` in Rust/Spock).
    pub fn round(self) -> Option<i64> {
        let n = self.num as i128;
        let d = self.den as i128;
        let q = n / d;
        let rem = (n % d).abs();
        let res = if rem * 2 >= d { if n >= 0 { q + 1 } else { q - 1 } } else { q };
        i64::try_from(res).ok()
    }
}

impl Ord for Rational {
    fn cmp(&self, other: &Self) -> Ordering {
        let lhs = (self.num as i128) * (other.den as i128);
        let rhs = (other.num as i128) * (self.den as i128);
        lhs.cmp(&rhs)
    }
}

impl PartialOrd for Rational {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Display for Rational {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.den == 1 {
            write!(f, "{}", self.num)
        } else {
            write!(f, "{}/{}", self.num, self.den)
        }
    }
}

fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

fn pow10_i128(exp: u32) -> Option<i128> {
    10i128.checked_pow(exp)
}
