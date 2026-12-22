// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Natural numbers of any size by the schoolbook's methods, for tests to hold `nat`'s answers to. This file must call
//! neither the extension nor its library, so that no error of theirs can be repeated here. A reader has to believe
//! [`Big::compare`], [`Big::add`], [`Big::mul`] and [`Big::bytewise`]: `monus`, `div_rem` and `to_decimal` test each answer by the first three before they give it.
#![allow(dead_code)] // (each test crate that takes this file uses its part)

use std::cmp::Ordering;

/// A natural number as its digits in base 2⁶⁴, called limbs, the least significant first. The last
/// limb is never zero. So each number is written in exactly one way, zero is the empty list, and
/// the derived `==` is equality of numbers.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Big(Vec<u64>);

const BASE: u128 = 1 << 64;

impl Big {
    /// The number with these limbs, the least significant first. Zero limbs at the end are dropped.
    pub fn from_limbs(mut limbs: Vec<u64>) -> Big {
        while limbs.last() == Some(&0) {
            limbs.pop();
        }
        Big(limbs)
    }

    pub fn from_u128(n: u128) -> Big {
        Big::from_limbs(vec![n as u64, (n >> 64) as u64])
    }

    /// The number, if it is below 2¹²⁸.
    pub fn to_u128(&self) -> Option<u128> {
        (self.0.len() <= 2).then(|| self.limb(1) << 64 | self.limb(0))
    }

    /// How many limbs the number has: none for zero.
    pub fn limbs(&self) -> usize {
        self.0.len()
    }

    /// How many binary digits the number has: none for zero.
    pub fn bits(&self) -> u64 {
        let top = self.0.last().map_or(0, |limb| 64 - limb.leading_zeros());
        64 * self.0.len().saturating_sub(1) as u64 + u64::from(top)
    }

    pub fn is_zero(&self) -> bool {
        self.0.is_empty()
    }

    /// The limb at 2⁶⁴ᵏ, which is zero past the end. It is widened so that sums and products of limbs fit.
    fn limb(&self, k: usize) -> u128 {
        self.0.get(k).copied().unwrap_or(0).into()
    }

    /// The number whose digits in base 256 are these, the least significant first. A payload of the
    /// `nat` extension is read so.
    pub fn from_bytes(bytes: &[u8]) -> Big {
        let limb = |eight: &[u8]| {
            let place = |(k, byte): (usize, &u8)| u64::from(*byte) << (8 * k);
            eight.iter().enumerate().map(place).sum::<u64>()
        };
        Big::from_limbs(bytes.chunks(8).map(limb).collect())
    }

    /// The number's digits in base 256, the least significant first, the last of them not zero.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut bytes: Vec<u8> = self.0.iter().flat_map(|limb| limb.to_le_bytes()).collect();
        while bytes.last() == Some(&0) {
            bytes.pop();
        }
        bytes
    }

    /// `f` at each pair of bytes, the shorter number filled up with zeros.
    pub fn bytewise(&self, other: &Big, f: fn(u8, u8) -> u8) -> Big {
        let (a, b) = (self.to_bytes(), other.to_bytes());
        let at = |bytes: &[u8], k: usize| bytes.get(k).copied().unwrap_or(0);
        let all = (0..a.len().max(b.len())).map(|k| f(at(&a, k), at(&b, k)));
        Big::from_bytes(&all.collect::<Vec<u8>>())
    }

    /// The longer number is the greater. Of two of one length, the first limb from the top that
    /// differs decides.
    pub fn compare(&self, other: &Big) -> Ordering {
        let lengths = self.0.len().cmp(&other.0.len());
        lengths.then_with(|| self.0.iter().rev().cmp(other.0.iter().rev()))
    }

    /// Limb by limb from the bottom, carrying 0 or 1.
    pub fn add(&self, other: &Big) -> Big {
        let mut sum = Vec::new();
        let mut carry = 0;
        for k in 0..self.0.len().max(other.0.len()) {
            let t = self.limb(k) + other.limb(k) + carry;
            sum.push(t as u64);
            carry = t >> 64;
        }
        sum.push(carry as u64);
        Big::from_limbs(sum)
    }

    /// Truncated subtraction: zero where `other` is the greater.
    pub fn monus(&self, other: &Big) -> Big {
        if self.compare(other) == Ordering::Less {
            return Big(vec![]);
        }
        let mut difference = Vec::new();
        let mut borrowed = 0;
        for k in 0..self.0.len() {
            // each place is lent 2⁶⁴, which the next place pays if it was used
            let t = BASE + self.limb(k) - other.limb(k) - borrowed;
            difference.push(t as u64);
            borrowed = 1 - (t >> 64);
        }
        let difference = Big::from_limbs(difference);
        assert!(
            difference.add(other) == *self,
            "the oracle's own subtraction is wrong"
        );
        difference
    }

    /// Each limb of the one by each limb of the other, added in at the sum of their places.
    pub fn mul(&self, other: &Big) -> Big {
        let mut product = vec![0; self.0.len() + other.0.len()];
        for (i, a) in self.0.iter().enumerate() {
            let mut carry = 0;
            for (j, b) in other.0.iter().enumerate() {
                // at most (2⁶⁴ − 1)² + 2 (2⁶⁴ − 1) = 2¹²⁸ − 1, so it fits
                let t = u128::from(*a) * u128::from(*b) + u128::from(product[i + j]) + carry;
                product[i + j] = t as u64;
                carry = t >> 64;
            }
            // (no earlier row has reached this place)
            product[i + other.0.len()] = carry as u64;
        }
        Big::from_limbs(product)
    }

    /// The quotient and the remainder. By zero they are zero and the dividend, as the first clauses of
    /// `/` and `%` in `modules/Nat.antt` have it. For any other divisor they are the one pair with
    /// `quotient * divisor + remainder = dividend` and `remainder < divisor`, and that is tested here of
    /// whatever the division found.
    pub fn div_rem(&self, divisor: &Big) -> (Big, Big) {
        if divisor.is_zero() {
            return (Big(vec![]), self.clone());
        }
        let (quotient, remainder) = match divisor.0[..] {
            [d] => {
                let (quotient, remainder) = self.short_division(d);
                (quotient, Big::from_limbs(vec![remainder]))
            }
            _ => self.long_division(divisor),
        };
        assert!(
            quotient.mul(divisor).add(&remainder) == *self
                && remainder.compare(divisor) == Ordering::Less,
            "the oracle's own division is wrong"
        );
        (quotient, remainder)
    }

    /// Division by one limb that is not zero, from the top: what is left over at a place goes in front of the next limb.
    fn short_division(&self, divisor: u64) -> (Big, u64) {
        let mut quotient = vec![0; self.0.len()];
        let mut left = 0;
        for k in (0..self.0.len()).rev() {
            let t = left << 64 | self.limb(k);
            // (`left` is below the divisor, so the digit is below 2⁶⁴)
            quotient[k] = (t / u128::from(divisor)) as u64;
            left = t % u128::from(divisor);
        }
        (Big::from_limbs(quotient), left as u64)
    }

    /// Division by two limbs or more: Knuth, The Art of Computer Programming, volume 2, 4.3.1,
    /// Algorithm D, whose steps the comments name. [`Big::div_rem`] tests the answer.
    fn long_division(&self, divisor: &Big) -> (Big, Big) {
        if self.compare(divisor) == Ordering::Less {
            return (Big(vec![]), self.clone());
        }
        // D1: scale both so that the divisor's top bit is set. The quotient stays; the remainder is scaled.
        let scale = 1 << divisor.0[divisor.0.len() - 1].leading_zeros();
        let v = divisor.mul(&Big(vec![scale])).0;
        let mut u = self.mul(&Big(vec![scale])).0;
        u.resize(self.0.len() + 1, 0);
        let n = v.len();
        let wide = |limb: u64| u128::from(limb);
        let mut quotient = vec![0; u.len() - n];
        // D2, D7: one digit of the quotient at a time, from the top
        for j in (0..u.len() - n).rev() {
            // D3: guess the digit from the top two limbs of what is left and the top limb of the divisor,
            // and lower the guess while the divisor's second limb shows it too high. It is then right or 1 too high.
            let top = wide(u[j + n]) << 64 | wide(u[j + n - 1]);
            let (mut digit, mut left) = (top / wide(v[n - 1]), top % wide(v[n - 1]));
            while digit >= BASE || digit * wide(v[n - 2]) > (left << 64 | wide(u[j + n - 2])) {
                digit -= 1;
                left += wide(v[n - 1]);
                if left >= BASE {
                    break;
                }
            }
            // D4: take digit * divisor away at this place
            let (mut carry, mut borrowed) = (0, 0);
            for i in 0..n {
                let p = digit * wide(v[i]) + carry;
                carry = p >> 64;
                let t = BASE + wide(u[j + i]) - wide(p as u64) - borrowed;
                u[j + i] = t as u64;
                borrowed = 1 - (t >> 64);
            }
            let t = BASE + wide(u[j + n]) - carry - borrowed;
            u[j + n] = t as u64;
            // D5, D6: if that was too much, the digit was 1 too high: add the divisor back once.
            // The carry out of the top cancels what was borrowed there.
            if t >> 64 == 0 {
                digit -= 1;
                let mut carry = 0;
                for i in 0..n {
                    let t = wide(u[j + i]) + wide(v[i]) + carry;
                    u[j + i] = t as u64;
                    carry = t >> 64;
                }
                u[j + n] = (wide(u[j + n]) + carry) as u64;
            }
            quotient[j] = digit as u64;
        }
        // D8: undo the scaling of the remainder
        u.truncate(n);
        let (remainder, none) = Big::from_limbs(u).short_division(scale);
        assert_eq!(none, 0, "the oracle's own division is wrong");
        (Big::from_limbs(quotient), remainder)
    }

    /// The power by the two clauses of `modules/Nat.antt`: `n ^ zero = 1` (for zero too) and `n ^ suc m = n ^ m * n`.
    pub fn pow_by_the_clauses(&self, exponent: u64) -> Big {
        (0..exponent).fold(Big(vec![1]), |power, _| power.mul(self))
    }

    /// The power by squaring, for exponents at which the clauses take too long: through the exponent's bits from the top,
    /// `n ^ (2 k) = (n ^ k)²` and `n ^ (2 k + 1) = (n ^ k)² * n`.
    pub fn pow(&self, exponent: u64) -> Big {
        let mut power = Big(vec![1]);
        for bit in (0..64).rev() {
            power = power.mul(&power);
            if exponent >> bit & 1 == 1 {
                power = power.mul(self);
            }
        }
        power
    }

    /// In decimal, with no leading zero; zero is "0". Nineteen digits at a time, since 10¹⁹ is below 2⁶⁴.
    pub fn to_decimal(&self) -> String {
        let (mut rest, mut groups) = (self.clone(), Vec::new());
        while !rest.is_zero() {
            let (quotient, group) = rest.short_division(TEN_TO_THE_19);
            groups.push(group);
            rest = quotient;
        }
        let first = groups.pop().unwrap_or(0).to_string();
        let text = (groups.iter().rev()).fold(first, |text, group| text + &format!("{group:019}"));
        assert!(
            Big::from_decimal(&text) == *self,
            "the oracle's own decimal is wrong"
        );
        text
    }

    /// The number that these decimal digits write: from the left, nineteen digits at a time. The first group takes what is left over.
    pub fn from_decimal(text: &str) -> Big {
        let shift = Big(vec![TEN_TO_THE_19]);
        text.as_bytes()
            .rchunks(19)
            .rev()
            .fold(Big(vec![]), |n, group| {
                let digit = |value: u64, c: &u8| {
                    10 * value + u64::from((*c as char).to_digit(10).expect("a decimal digit"))
                };
                n.mul(&shift)
                    .add(&Big::from_limbs(vec![group.iter().fold(0, digit)]))
            })
    }

    /// The remainder by one limb that is not zero.
    pub fn modulo(&self, divisor: u64) -> u64 {
        self.short_division(divisor).1
    }
}

const TEN_TO_THE_19: u64 = 10_000_000_000_000_000_000;
