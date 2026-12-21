// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Numbers with hundreds of bits after the point.

use std::ops::{Add, Div, Mul, Neg, Sub};

/// How many words are before the point.
const WHOLE_WORDS: usize = 3;

/// 2^64
const RADIX: f64 = 18446744073709551616.0;

/// In two's complement, from the least significant word.
#[derive(Clone, Copy)]
pub struct Fixed<const N: usize> {
    words: [u64; N],
}

/// It has 384 bits after the point.
pub type Wide = Fixed<9>;

pub fn exact(value: f64) -> Wide {
    Wide::new(value)
}

pub fn ratio(top: usize, under: usize) -> Wide {
    exact(top as f64).over(under)
}

impl<const N: usize> Fixed<N> {
    pub fn new(value: f64) -> Self {
        let mut words = [0; N];
        let mut rest = value.abs() / RADIX.powi(WHOLE_WORDS as i32);
        for at in (0..N).rev() {
            rest *= RADIX;
            words[at] = rest as u64;
            rest = rest.fract();
        }
        Fixed { words }.negated_if(value < 0.0)
    }

    /// The nearest float. The last two words may be noise, so they are rounded away first.
    pub fn nearest(self) -> f64 {
        let mut half = [0; N];
        half[1] = 1 << 63;
        let words = (self.abs() + Fixed { words: half }).words;

        // The two leading words, with the last bit set if anything follows them.
        let (mut leading, mut place) = (0u128, RADIX.powi(WHOLE_WORDS as i32));
        for at in (2..N).rev() {
            if leading >> 64 == 0 {
                leading = leading << 64 | words[at] as u128;
                place /= RADIX;
            } else if words[at] != 0 {
                leading |= 1;
            }
        }
        let size = leading as f64 * place;
        if self.is_negative() && size != 0.0 {
            -size
        } else {
            size
        }
    }

    /// The nearest float, and the one nearest to what that leaves.
    pub fn pair(self) -> [f64; 2] {
        let high = self.nearest();
        [high, (self - Self::new(high)).nearest()]
    }

    /// Word 0 is the first after the point.
    pub fn word_after_point(self, index: usize) -> u64 {
        self.words[N - WHOLE_WORDS - 1 - index]
    }

    pub fn is_negative(self) -> bool {
        self.words[N - 1] >> 63 == 1
    }

    pub fn is_zero(self) -> bool {
        self.words == [0; N]
    }

    pub fn is_below(self, other: Self) -> bool {
        (self - other).is_negative()
    }

    pub fn abs(self) -> Self {
        self.negated_if(self.is_negative())
    }

    pub fn max(self, other: Self) -> Self {
        if self.is_below(other) { other } else { self }
    }

    pub fn floor(mut self) -> Self {
        for at in 0..N - WHOLE_WORDS {
            self.words[at] = 0;
        }
        self
    }

    /// Divides by a small number, toward zero.
    pub fn over(self, divisor: usize) -> Self {
        let (mut words, mut rest) = (self.abs().words, 0u128);
        for at in (0..N).rev() {
            rest = rest << 64 | words[at] as u128;
            words[at] = (rest / divisor as u128) as u64;
            rest %= divisor as u128;
        }
        Fixed { words }.negated_if(self.is_negative())
    }

    fn negated_if(self, condition: bool) -> Self {
        if condition { -self } else { self }
    }
}

impl<const N: usize> Add for Fixed<N> {
    type Output = Self;

    fn add(mut self, other: Self) -> Self {
        let mut carry = false;
        for at in 0..N {
            (self.words[at], carry) = self.words[at].carrying_add(other.words[at], carry);
        }
        self
    }
}

impl<const N: usize> Sub for Fixed<N> {
    type Output = Self;

    fn sub(mut self, other: Self) -> Self {
        let mut borrow = false;
        for at in 0..N {
            (self.words[at], borrow) = self.words[at].borrowing_sub(other.words[at], borrow);
        }
        self
    }
}

impl<const N: usize> Neg for Fixed<N> {
    type Output = Self;

    fn neg(self) -> Self {
        Fixed { words: [0; N] } - self
    }
}

impl<const N: usize> Mul for Fixed<N> {
    type Output = Self;

    /// Its last word is rough. It errs toward zero, so a series' terms reach zero.
    fn mul(self, other: Self) -> Self {
        let (left, right) = (self.abs().words, other.abs().words);
        let point = N - WHOLE_WORDS;
        let mut words = [0; N];
        for i in 0..N {
            if left[i] == 0 {
                continue;
            }

            // The products below the last word are left out.
            let mut carry = 0;
            for j in point.saturating_sub(i)..N.min(N + point - i) {
                let at = i + j - point;
                (words[at], carry) = left[i].carrying_mul_add(right[j], carry, words[at]);
            }
            if i < point {
                words[i + WHOLE_WORDS] = carry;
            }
        }
        Fixed { words }.negated_if(self.is_negative() != other.is_negative())
    }
}

impl<const N: usize> Div for Fixed<N> {
    type Output = Self;

    /// Newton's method finds the reciprocal.
    fn div(self, other: Self) -> Self {
        let (mut reciprocal, mut good_bits) = (Self::new(1.0 / other.nearest()), 50);
        while good_bits < 64 * (N - WHOLE_WORDS) {
            reciprocal = reciprocal * (Self::new(2.0) - other * reciprocal);
            good_bits *= 2;
        }
        self * reciprocal
    }
}
