// Copyright 2018 Developers of the Rand project.
//
// Licensed under the Apache License, Version 2.0 <LICENSE-APACHE or
// https://www.apache.org/licenses/LICENSE-2.0> or the MIT license
// <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your
// option. This file may not be copied, modified, or distributed
// except according to those terms.
// Modified by Anthropic, 2026-12-14

#![dialect(Rust)]

//! Measures how far each elementary function is from the real value, in units in the last place.
//! A first argument that is a number says how many inputs to draw from each range, and any others name the
//! functions to test.
//!
//! The reference sums series on floats of 128 bits, and is good to about 110. It has no tables, and of the
//! library's floats it uses only division and the square root, as first guesses.

use std::ops::{Add, Div, Mul, Neg, Sub};

/// The bounds that follow from the contracts.
const DOUBLE_BOUND: f64 = 0.625;
const SUBNORMAL_BOUND: f64 = 0.8125;
const SINGLE_BOUND: f64 = 0.500000004;

#[derive(Clone, Copy)]
enum Range {
    Between(f64, f64),
    /// Above the number by 2^low to 2^high, with each exponent as likely.
    Above(f64, i32, i32),
    Below(f64, i32, i32),
    Around(f64, i32, i32),
    /// Within a few floats of a multiple of the number, up to this many.
    Multiples(f64, u64),
}

use Range::{Above, Around, Below, Between, Multiples};

struct Random(u64);

impl Random {
    fn word(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mixed = (self.0 ^ self.0 >> 30).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        let mixed = (mixed ^ mixed >> 27).wrapping_mul(0x94d0_49bb_1331_11eb);
        mixed ^ mixed >> 31
    }

    fn size(&mut self, low: i32, high: i32) -> f64 {
        let exponent = low + (self.word() % (high - low) as u64) as i32;
        let fraction = self.word() >> 12;
        if exponent >= -1022 {
            f64::from_bits(((exponent + 1023) as u64) << 52 | fraction)
        } else {
            f64::from_bits((1 << 52 | fraction) >> (-1022 - exponent) as u32)
        }
    }

    fn draw(&mut self, range: Range) -> f64 {
        match range {
            Between(low, high) => low + (high - low) * (self.size(0, 1) - 1.0),
            Above(center, low, high) => center + self.size(low, high),
            Below(center, low, high) => center - self.size(low, high),
            Around(center, low, high) => {
                let sign = if self.word() % 2 == 0 { 1.0 } else { -1.0 };
                center + sign * self.size(low, high)
            }
            Multiples(step, most) => {
                let multiple = step * (1 + self.word() % most) as f64;
                f64::from_bits(multiple.to_bits() - 4 + self.word() % 9)
            }
        }
    }
}

/// A format's digits, and its least and greatest exponents.
struct Format(i32, i32, i32);

const DOUBLE: Format = Format(53, -1022, 1023);
const SINGLE: Format = Format(24, -126, 127);

fn error(result: f64, exact: Wide, format: &Format) -> f64 {
    if result.is_nan() || exact.is_zero() {
        return if result == 0.0 { 0.0 } else { f64::INFINITY };
    }
    if result.is_sign_negative() != exact.negative {
        return f64::INFINITY;
    }
    if exact.magnitude() > format.2 && result.is_infinite() {
        return 0.0;
    }
    let result = if result.is_infinite() { Wide::of(result.signum()).scaled(format.2 + 1) } else { Wide::of(result) };
    (result - exact).scaled(format.0 - 1 - exact.magnitude().max(format.1)).rough().abs()
}

/// The worst error, as a part of what is allowed.
struct Worst {
    part: f64,
    error: f64,
    x: f64,
    y: f64,
}

impl Worst {
    fn note(&mut self, error: f64, bound: f64, x: f64, y: f64) {
        if error / bound > self.part {
            *self = Worst { part: error / bound, error, x, y };
        }
    }
}

struct Test {
    reference: Reference,
    count: u32,
    names: Vec<String>,
    passes: bool,
}

type Exact = fn(&Reference, f64, f64) -> Wide;

impl Test {
    /// Prints a digest of the real values, which don't depend on the library's functions. The worst errors at
    /// 64 and at 32 bits go to standard error.
    fn check(
        &mut self,
        name: &str,
        double: fn(f64, f64) -> f64,
        single: fn(f32, f32) -> f32,
        exact: Exact,
        ranges: &[(Range, Range)],
    ) {
        if !self.names.is_empty() && !self.names.iter().any(|it| it.as_str() == name) {
            return;
        }

        let (mut random, mut digest) = (Random(1), 0u64);
        let mut worst = [0, 1].map(|_| Worst { part: 0.0, error: 0.0, x: 0.0, y: 0.0 });
        for &(first, second) in ranges {
            for _ in 0..self.count {
                let (x, y) = (random.draw(first), random.draw(second));
                let value = exact(&self.reference, x, y);
                let allowed = if value.magnitude() < DOUBLE.1 { SUBNORMAL_BOUND } else { DOUBLE_BOUND };
                worst[0].note(error(double(x, y), value, &DOUBLE), allowed, x, y);
                digest = digest.wrapping_mul(3) ^ value.digest();

                // Rounding can leave the inputs at an end of the domain, which another test covers.
                let (x, y) = (x as f32, y as f32);
                if x.is_finite() && y.is_finite() && x != 0.0 && x.abs() != 1.0 {
                    let value = exact(&self.reference, x as f64, y as f64);
                    worst[1].note(error(single(x, y) as f64, value, &SINGLE), SINGLE_BOUND, x as f64, y as f64);
                }
            }
        }

        println!("{name} {digest:x}");
        for it in &worst {
            eprint!("{:.4} at {:e}, {:e}; ", it.error, it.x, it.y);
            self.passes &= it.part <= 1.0;
        }
        eprintln!("{name}");
    }
}

macro_rules! one {
    ($test:ident, $name:ident $(as $exact:ident)?; $($range:expr),*) => {
        $test.check(
            stringify!($name),
            |x, _| x.$name(),
            |x, _| x.$name(),
            |it, x, _| one!(@exact it, x, $name $($exact)?),
            &[$(($range, Between(0.0, 0.0))),*],
        )
    };
    (@exact $it:ident, $x:ident, $name:ident) => { $it.$name($x) };
    (@exact $it:ident, $x:ident, $name:ident $exact:ident) => { $it.$exact($x) };
}

macro_rules! two {
    ($test:ident, $name:ident; $($ranges:expr),*) => {
        $test.check(
            stringify!($name),
            |x, y| x.$name(y),
            |x, y| x.$name(y),
            |it, x, y| it.$name(x, y),
            &[$($ranges),*],
        )
    };
}

fn main() {
    use std::f64::consts::{FRAC_PI_2, FRAC_PI_4, LN_2};

    let count = std::env::args().nth(1).and_then(|word| word.parse().ok()).unwrap_or(300);
    let names = std::env::args().skip(2).collect();
    let mut test = Test { reference: Reference::new(), count, names, passes: true };
    let (any, positive, small) = (Around(0.0, -1074, 1024), Above(0.0, -1074, 1024), Around(0.0, -1074, 0));
    let large = Around(0.0, 9, 1024);

    one!(test, exp; Between(-20.0, 20.0), Around(0.0, -70, 11), Between(-750.0, -700.0),
        Between(700.0, 712.0), Between(-110.0, 90.0), Multiples(LN_2 / 512.0, 100000), small, large);
    one!(test, exp2; Between(-20.0, 20.0), Around(0.0, -70, 11), Between(-1080.0, -1015.0),
        Between(1015.0, 1026.0), Between(-155.0, 130.0), Multiples(1.0 / 512.0, 100000), small, large);
    one!(test, exp_m1; Between(-2.0, 2.0), Around(0.0, -70, 11), Around(0.0, -12, 0), Between(-45.0, 45.0),
        Between(700.0, 712.0), Multiples(LN_2 / 512.0, 2000), small, large);
    one!(test, sinh; Between(-4.0, 4.0), Around(0.0, -40, 11), Around(0.0, -12, 0), Between(-45.0, 45.0),
        Between(700.0, 712.0), small, large);
    one!(test, cosh; Between(-4.0, 4.0), Around(0.0, -40, 11), Around(0.0, -12, 0), Between(-45.0, 45.0),
        Between(700.0, 712.0), small, large);
    one!(test, tanh; Between(-4.0, 4.0), Around(0.0, -40, 11), Around(0.0, -12, 0), Between(-25.0, 25.0),
        small, large);

    one!(test, ln as ln_of; Between(0.001, 1000.0), Between(0.5, 2.0), Around(1.0, -53, -1), positive);
    one!(test, log2; Between(0.001, 1000.0), Between(0.5, 2.0), Around(1.0, -53, -1), positive);
    one!(test, log10; Between(0.001, 1000.0), Between(0.5, 2.0), Around(1.0, -53, -1), positive);
    one!(test, ln_1p; Between(-0.99, 4.0), Around(0.0, -70, -1), Above(-1.0, -53, 0), positive, small);
    one!(test, asinh; Between(-20.0, 20.0), Around(0.0, -40, 70), Around(0.0, -10, 3), any);
    one!(test, acosh; Between(1.0, 40.0), Above(1.0, -52, 70), Above(1.0, -10, 3), Above(1.0, 0, 1023));
    one!(test, atanh; Between(-0.99, 0.99), Around(0.0, -40, 0), Below(1.0, -53, 0), small);

    one!(test, cbrt; Between(-1000.0, 1000.0), Between(1.0, 8.0), any);
    two!(test, hypot; (Between(-1000.0, 1000.0), Between(-1.0, 1.0)), (Between(0.5, 2.0), Between(0.5, 2.0)),
        (Around(0.0, -40, 40), Around(0.0, -40, 40)), (Around(0.0, 1000, 1024), Around(0.0, 1000, 1024)),
        (Around(0.0, -1074, -1000), Around(0.0, -1074, -1000)), (any, any));
    two!(test, powf; (Between(0.5, 1.5), Between(0.0, 8.0)), (Above(0.0, -10, 10), Around(0.0, -10, 6)),
        (Around(1.0, -24, -4), Around(0.0, 0, 14)), (positive, Between(-1.1, 1.1)));

    one!(test, sin; Between(-10.0, 10.0), Between(0.0, 1e4), Around(0.0, -40, 40), Multiples(FRAC_PI_2, 100),
        Multiples(FRAC_PI_2, 1 << 40), Multiples(FRAC_PI_4 / 64.0, 1000), any);
    one!(test, cos; Between(-10.0, 10.0), Between(0.0, 1e4), Around(0.0, -40, 40), Multiples(FRAC_PI_2, 100),
        Multiples(FRAC_PI_2, 1 << 40), Multiples(FRAC_PI_4 / 64.0, 1000), any);
    let angles = [Between(-10.0, 10.0), Around(0.0, -40, 40), Multiples(FRAC_PI_2, 100), any];
    let angles = angles.map(|it| (it, Between(0.0, 0.0)));
    test.check("sin_cos.0", |x, _| x.sin_cos().0, |x, _| x.sin_cos().0, |it, x, _| it.sin(x), &angles);
    test.check("sin_cos.1", |x, _| x.sin_cos().1, |x, _| x.sin_cos().1, |it, x, _| it.cos(x), &angles);
    one!(test, tan; Between(-10.0, 10.0), Between(0.0, 1e4), Around(0.0, -40, 40), Multiples(FRAC_PI_2, 100),
        Multiples(FRAC_PI_2, 1 << 40), Multiples(FRAC_PI_4 / 64.0, 1000), any);
    one!(test, asin; Between(-1.0, 1.0), Around(0.0, -40, 0), Below(1.0, -53, 0), Above(-1.0, -53, 0), small);
    one!(test, acos; Between(-1.0, 1.0), Around(0.0, -40, 0), Below(1.0, -53, 0), Above(-1.0, -53, 0), small);
    one!(test, atan; Between(-20.0, 20.0), Between(-2.0, 2.0), Around(0.0, -40, 70), any);
    two!(test, atan2; (Between(-1.0, 1.0), Between(-1.0, 1.0)), (Around(0.0, -40, 40), Around(0.0, -40, 40)),
        (Around(0.0, 1000, 1024), Around(0.0, 1000, 1024)), (Around(0.0, -1074, -1000), Around(0.0, -1074, -1000)),
        (any, any));

    let mut random = Random(2);
    for (range, _) in angles {
        for _ in 0..count {
            let x = random.draw(range);
            assert!(x.sin_cos() == (x.sin(), x.cos()));
            let x = (x as f32).clamp(f32::MIN, f32::MAX);
            assert!(x.sin_cos() == (x.sin(), x.cos()));
        }
    }

    assert!(test.passes);
}

// ---- The reference

/// `digits * 2^exponent`, where the top digit is 1 unless the number is 0.
#[derive(Clone, Copy)]
struct Wide {
    negative: bool,
    exponent: i32,
    digits: u128,
}

impl Wide {
    fn new(negative: bool, exponent: i32, digits: u128) -> Wide {
        if digits == 0 {
            return Wide { negative, exponent: 0, digits };
        }
        let zeros = digits.leading_zeros();
        Wide { negative, exponent: exponent - zeros as i32, digits: digits << zeros }
    }

    /// The float is finite.
    fn of(x: f64) -> Wide {
        let (bits, biased) = (x.to_bits(), (x.to_bits() >> 52 & 0x7ff) as i32);
        let fraction = bits & ((1 << 52) - 1);
        let digits = if biased == 0 { fraction } else { fraction | 1 << 52 };
        Wide::new(bits >> 63 == 1, biased.max(1) - 1075, digits as u128)
    }

    fn is_zero(self) -> bool {
        self.digits == 0
    }

    /// The exponent of the top digit.
    fn magnitude(self) -> i32 {
        self.exponent + 127
    }

    fn scaled(self, exponent: i32) -> Wide {
        Wide { exponent: self.exponent + exponent, ..self }
    }

    fn abs(self) -> Wide {
        Wide { negative: false, ..self }
    }

    fn signed(self, negative: bool) -> Wide {
        Wide { negative, ..self }
    }

    /// The size over 2^magnitude, from 1 to 2.
    fn leading(self) -> f64 {
        f64::from_bits(1023 << 52 | (self.digits >> 75) as u64 & ((1 << 52) - 1))
    }

    /// A float nearby. Sizes are kept from 2^-1000 to 2^1000.
    fn rough(self) -> f64 {
        if self.is_zero() {
            return 0.0;
        }
        let size = self.leading() * f64::from_bits(((self.magnitude().clamp(-1000, 1000) + 1023) as u64) << 52);
        if self.negative { -size } else { size }
    }

    /// The top 96 digits, the exponent and the sign, mixed into a word.
    fn digest(self) -> u64 {
        let mixed = ((self.digits >> 64) as u64).wrapping_mul(31) ^ (self.digits >> 32) as u64;
        mixed.wrapping_mul(31) ^ (self.exponent as u64) << 1 ^ self.negative as u64
    }

    /// Each step of Newton's method doubles the good digits of the guess.
    fn reciprocal(self) -> Wide {
        let mut guess = Wide::of(1.0 / self.leading()).scaled(-self.magnitude()).signed(self.negative);
        for _ in 0..2 {
            guess = guess + guess * (whole(1) - self * guess);
        }
        guess
    }

    fn sqrt(self) -> Wide {
        if self.is_zero() {
            return self;
        }
        let half = self.magnitude() >> 1;
        let mut guess = Wide::of(self.scaled(-2 * half).rough().sqrt()).scaled(half);
        let inverse = guess.reciprocal().scaled(-1);
        for _ in 0..2 {
            guess = guess + (self - guess * guess) * inverse;
        }
        guess
    }
}

fn whole(n: i32) -> Wide {
    Wide::new(n < 0, 0, n.unsigned_abs() as u128)
}

impl Add for Wide {
    type Output = Wide;

    fn add(self, other: Wide) -> Wide {
        if self.is_zero() || other.is_zero() {
            return if self.is_zero() { other } else { self };
        }
        let is_larger = self.exponent > other.exponent || self.exponent == other.exponent && self.digits >= other.digits;
        let (large, small) = if is_larger { (self, other) } else { (other, self) };
        let shift = large.exponent - small.exponent + 1;
        if shift > 127 {
            return large;
        }
        let (a, b) = (large.digits >> 1, small.digits >> shift as u32);
        Wide::new(large.negative, large.exponent + 1, if large.negative == small.negative { a + b } else { a - b })
    }
}

impl Neg for Wide {
    type Output = Wide;

    fn neg(self) -> Wide {
        self.signed(!self.negative)
    }
}

impl Sub for Wide {
    type Output = Wide;

    fn sub(self, other: Wide) -> Wide {
        self + -other
    }
}

impl Mul for Wide {
    type Output = Wide;

    fn mul(self, other: Wide) -> Wide {
        let (a, b) = (self.digits >> 64, self.digits as u64 as u128);
        let (c, d) = (other.digits >> 64, other.digits as u64 as u128);
        let high = a * c + (a * d >> 64) + (b * c >> 64);
        Wide::new(self.negative != other.negative, self.exponent + other.exponent + 128, high)
    }
}

impl Div for Wide {
    type Output = Wide;

    fn div(self, other: Wide) -> Wide {
        self * other.reciprocal()
    }
}

/// A number below 2^32, with `PLACES` binary digits after its point, from the lowest word up.
type Long = [u32; WORDS];

const WORDS: usize = 45;
const PLACES: usize = 32 * (WORDS - 1);

fn long(n: u32) -> Long {
    let mut number = [0; WORDS];
    number[WORDS - 1] = n;
    number
}

fn divide(number: &mut Long, divisor: u32) {
    let mut rest = 0u64;
    for word in number.iter_mut().rev() {
        let part = rest << 32 | *word as u64;
        *word = (part / divisor as u64) as u32;
        rest = part % divisor as u64;
    }
}

/// Adds `sign * other`, modulo 2^32, and says whether the sum is below 0.
fn add_long(number: &mut Long, other: &Long, sign: i64) -> bool {
    let mut carry = 0i64;
    for (word, part) in number.iter_mut().zip(other.iter()) {
        let sum = *word as i64 + sign * *part as i64 + carry;
        *word = sum as u32;
        carry = sum >> 32;
    }
    carry < 0
}

/// Adds `factor * atan(1 / n)`.
fn add_arctangent(sum: &mut Long, factor: i32, n: u32) {
    let (mut power, mut sign, mut odd) = (long(factor.unsigned_abs()), factor.signum() as i64, 1);
    divide(&mut power, n);
    while power.iter().any(|word| *word != 0) {
        let mut term = power;
        divide(&mut term, odd);
        add_long(sum, &term, sign);
        divide(&mut power, n * n);
        (sign, odd) = (-sign, odd + 2);
    }
}

/// `1 / divisor`, a digit at a time. The divisor is from 1 to 2.
fn invert(divisor: &Long) -> Long {
    let (mut rest, mut quotient) = (long(1), long(0));
    for place in (0..PLACES).rev() {
        let once = rest;
        add_long(&mut rest, &once, 1);
        if add_long(&mut rest, divisor, -1) {
            add_long(&mut rest, divisor, 1);
        } else {
            quotient[place / 32] |= 1 << (place % 32);
        }
    }
    quotient
}

/// The 32 digits from this place up.
fn digits_at(words: &[u32], place: usize) -> u32 {
    let word = |index: usize| words.get(index).copied().unwrap_or(0) as u64;
    ((word(place / 32) | word(place / 32 + 1) << 32) >> (place % 32)) as u32
}

/// The 256 digits below this place, as a fraction. Each is flipped if `flip` is all ones.
fn fraction_below(words: &[u32], place: usize, flip: u32) -> Wide {
    let mut sum = whole(0);
    for part in 1..9 {
        sum = sum + Wide::new(false, -32 * part as i32, (digits_at(words, place - 32 * part) ^ flip) as u128);
    }
    sum
}

struct Reference {
    ln_2: Wide,
    ln_10: Wide,
    quarter_turn: Wide,
    two_over_pi: Long,
    /// 1 / n! and 1 / (2n + 1)
    factorials: Vec<Wide>,
    odds: Vec<Wide>,
}

impl Reference {
    fn new() -> Reference {
        // Machin's formula for pi / 2
        let mut half_pi = long(0);
        add_arctangent(&mut half_pi, 8, 5);
        add_arctangent(&mut half_pi, -2, 239);

        let mut factorials = vec![whole(1)];
        for n in 1..36 {
            factorials.push(factorials[n - 1] / whole(n as i32));
        }
        let mut it = Reference {
            ln_2: whole(0),
            ln_10: whole(0),
            quarter_turn: whole(1) + fraction_below(&half_pi, PLACES, 0),
            two_over_pi: invert(&half_pi),
            factorials,
            odds: (0..44).map(|n| whole(2 * n + 1).reciprocal()).collect(),
        };
        it.ln_2 = it.odd_series(whole(3).reciprocal(), false).scaled(1);
        it.ln_10 = it.ln(whole(10));
        it
    }

    /// `x + x^3/3 + x^5/5 + ..`, or with alternating signs, for a size of at most 1/3.
    fn odd_series(&self, x: Wide, alternates: bool) -> Wide {
        let square = (x * x).signed(alternates);
        let count = if x.magnitude() < -3 { 22 } else { 44 };
        x * self.odds[..count].iter().rev().fold(whole(0), |sum, odd| sum * square + *odd)
    }

    /// `1/first! + x/(first + step)! + ..`, up to `1/last!`
    fn factorial_series(&self, x: Wide, first: usize, step: usize, last: usize) -> Wide {
        self.factorials[first..last + 1].iter().step_by(step).rev().fold(whole(0), |sum, it| sum * x + *it)
    }

    // ---- Exponentials

    /// e^x as `2^k * (1 + rest)`
    fn exp_parts(&self, x: Wide) -> (i32, Wide) {
        let k = (x.rough() * std::f64::consts::LOG2_E).round() as i32;
        let small = (x - self.ln_2 * whole(k)).scaled(-6);
        let mut rest = small * self.factorial_series(small, 1, 1, 14);
        for _ in 0..6 {
            rest = rest * (rest + whole(2));
        }
        (k, rest)
    }

    fn exp_wide(&self, x: Wide) -> Wide {
        let (k, rest) = self.exp_parts(x);
        (whole(1) + rest).scaled(k)
    }

    fn exp_m1_wide(&self, x: Wide) -> Wide {
        let (k, rest) = self.exp_parts(x);
        if k == 0 { rest } else { (whole(1) + rest).scaled(k) - whole(1) }
    }

    /// Beyond 2000 in size, every format rounds these functions as it does at 2000.
    fn exponent(x: f64) -> f64 {
        x.clamp(-2000.0, 2000.0)
    }

    fn exp(&self, x: f64) -> Wide {
        self.exp_wide(Wide::of(Reference::exponent(x)))
    }

    fn exp2(&self, x: f64) -> Wide {
        let x = Reference::exponent(x);
        let k = x.round();
        self.exp_wide(Wide::of(x - k) * self.ln_2).scaled(k as i32)
    }

    fn exp_m1(&self, x: f64) -> Wide {
        self.exp_m1_wide(Wide::of(Reference::exponent(x)))
    }

    fn sinh(&self, x: f64) -> Wide {
        let rest = self.exp_m1(x.abs());
        (rest + rest / (rest + whole(1))).scaled(-1).signed(x < 0.0)
    }

    fn cosh(&self, x: f64) -> Wide {
        let up = self.exp(x);
        (up + up.reciprocal()).scaled(-1)
    }

    fn tanh(&self, x: f64) -> Wide {
        let rest = self.exp_m1_wide(Wide::of(Reference::exponent(x).abs()).scaled(1));
        (rest / (rest + whole(2))).signed(x < 0.0)
    }

    // ---- Logarithms

    fn ln_near_1(&self, rest: Wide) -> Wide {
        self.odd_series(rest / (rest + whole(2)), false).scaled(1)
    }

    fn ln(&self, x: Wide) -> Wide {
        let k = x.magnitude() + (x.leading() > 1.5) as i32;
        self.ln_2 * whole(k) + self.ln_near_1(x.scaled(-k) - whole(1))
    }

    fn ln_1p_wide(&self, x: Wide) -> Wide {
        if x.is_zero() || x.magnitude() < -2 { self.ln_near_1(x) } else { self.ln(x + whole(1)) }
    }

    fn ln_of(&self, x: f64) -> Wide {
        self.ln(Wide::of(x))
    }

    fn log2(&self, x: f64) -> Wide {
        self.ln_of(x) / self.ln_2
    }

    fn log10(&self, x: f64) -> Wide {
        self.ln_of(x) / self.ln_10
    }

    fn ln_1p(&self, x: f64) -> Wide {
        self.ln_1p_wide(Wide::of(x))
    }

    fn asinh(&self, x: f64) -> Wide {
        let (size, one) = (Wide::of(x.abs()), whole(1));
        self.ln_1p_wide(size + size * size / (one + (one + size * size).sqrt())).signed(x < 0.0)
    }

    fn acosh(&self, x: f64) -> Wide {
        let above = Wide::of(x) - whole(1);
        self.ln_1p_wide(above + (above * (above + whole(2))).sqrt())
    }

    fn atanh(&self, x: f64) -> Wide {
        let size = Wide::of(x.abs());
        self.ln_1p_wide(size.scaled(1) / (whole(1) - size)).scaled(-1).signed(x < 0.0)
    }

    // ---- Powers and roots

    /// The base is above 0.
    fn powf(&self, x: f64, y: f64) -> Wide {
        self.exp_wide(self.ln_of(x) * Wide::of(y))
    }

    fn cbrt(&self, x: f64) -> Wide {
        self.exp_wide(self.ln_of(x.abs()) * self.odds[1]).signed(x < 0.0)
    }

    fn hypot(&self, x: f64, y: f64) -> Wide {
        (Wide::of(x) * Wide::of(x) + Wide::of(y) * Wide::of(y)).sqrt()
    }

    // ---- Trigonometry

    /// The nearest number of quarter turns in the angle's size, and what is left.
    fn reduce(&self, angle: f64) -> (u32, Wide) {
        let size = Wide::of(angle).abs();
        if angle.abs() < 0.5 {
            return (0, size);
        }

        let (significand, mut carry) = (size.digits >> 75, 0u128);
        let mut product = [0u32; WORDS + 2];
        for (index, word) in product.iter_mut().enumerate() {
            carry += significand * self.two_over_pi.get(index).copied().unwrap_or(0) as u128;
            *word = carry as u32;
            carry >>= 32;
        }

        let point = (PLACES as i32 + 52 - size.magnitude()) as usize;
        let is_past_half = digits_at(&product, point - 1) & 1;
        let rest = fraction_below(&product, point, 0u32.wrapping_sub(is_past_half)).signed(is_past_half == 1);
        (digits_at(&product, point).wrapping_add(is_past_half), rest * self.quarter_turn)
    }

    fn sine(&self, turns: u32, rest: Wide) -> Wide {
        let square = -(rest * rest);
        let size = if turns % 2 == 0 {
            rest * self.factorial_series(square, 1, 2, 35)
        } else {
            self.factorial_series(square, 0, 2, 34)
        };
        if turns & 2 == 0 { size } else { -size }
    }

    fn sin(&self, x: f64) -> Wide {
        let (turns, rest) = self.reduce(x);
        if x < 0.0 { -self.sine(turns, rest) } else { self.sine(turns, rest) }
    }

    fn cos(&self, x: f64) -> Wide {
        let (turns, rest) = self.reduce(x);
        self.sine(turns.wrapping_add(1), rest)
    }

    fn tan(&self, x: f64) -> Wide {
        self.sin(x) / self.cos(x)
    }

    /// It halves the angle three times first. The slope is from 0 to 1.
    fn small_angle(&self, mut slope: Wide) -> Wide {
        for _ in 0..3 {
            slope = slope / (whole(1) + (whole(1) + slope * slope).sqrt());
        }
        self.odd_series(slope, true).scaled(3)
    }

    /// The point isn't the origin.
    fn angle(&self, y: Wide, x: Wide) -> Wide {
        let (up, along) = (y.abs(), x.abs());
        let first = if (up - along).negative {
            self.small_angle(up / along)
        } else {
            self.quarter_turn - self.small_angle(along / up)
        };
        (if x.negative { self.quarter_turn.scaled(1) - first } else { first }).signed(y.negative)
    }

    fn other_side(x: f64) -> Wide {
        ((whole(1) - Wide::of(x)) * (whole(1) + Wide::of(x))).sqrt().abs()
    }

    fn asin(&self, x: f64) -> Wide {
        self.angle(Wide::of(x), Reference::other_side(x))
    }

    fn acos(&self, x: f64) -> Wide {
        self.angle(Reference::other_side(x), Wide::of(x))
    }

    fn atan(&self, x: f64) -> Wide {
        self.angle(Wide::of(x), whole(1))
    }

    fn atan2(&self, y: f64, x: f64) -> Wide {
        self.angle(Wide::of(y), Wide::of(x))
    }
}
