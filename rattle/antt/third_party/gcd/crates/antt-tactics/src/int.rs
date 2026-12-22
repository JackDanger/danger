// Copyright 2013-2014 The Rust Project Developers. See the COPYRIGHT
// file at the top-level directory of this distribution and at
// http://rust-lang.org/COPYRIGHT.
//
// Licensed under the Apache License, Version 2.0 <LICENSE-APACHE or
// http://www.apache.org/licenses/LICENSE-2.0> or the MIT license
// <LICENSE-MIT or http://opensource.org/licenses/MIT>, at your
// option. This file may not be copied, modified, or distributed
// except according to those terms.
// Modified by Anthropic, 2026-12-15

//! A signed whole number of any size.

use std::cmp::Ordering;
use std::fmt;
use std::ops::{Add, Mul, Neg, Sub};

#[derive(Clone, PartialEq, Eq, Hash)]
pub struct Int(Repr);

/// A number is `Big` (sign, then limbs from the lowest, the last not 0) just if it does not fit `i128`, so equal numbers are equal data.
#[derive(Clone, PartialEq, Eq, Hash)]
enum Repr {
    Small(i128),
    Big(bool, Vec<u64>),
}
use Repr::{Big, Small};

fn mag_cmp(a: &[u64], b: &[u64]) -> Ordering {
    a.len()
        .cmp(&b.len())
        .then_with(|| a.iter().rev().cmp(b.iter().rev()))
}

fn mag_add(a: &[u64], b: &[u64]) -> Vec<u64> {
    let (a, b) = if a.len() >= b.len() { (a, b) } else { (b, a) };
    let mut out = Vec::with_capacity(a.len() + 1);
    let mut carry = 0u128;
    for (i, x) in a.iter().enumerate() {
        carry += u128::from(*x) + u128::from(b.get(i).copied().unwrap_or(0));
        out.push(carry as u64);
        carry >>= 64;
    }
    out.push(carry as u64);
    out
}

/// `a - b`, for `a ≥ b`.
fn mag_sub(a: &[u64], b: &[u64]) -> Vec<u64> {
    let mut out = Vec::with_capacity(a.len());
    let mut borrow = false;
    for (i, x) in a.iter().enumerate() {
        let (d, b1) = x.overflowing_sub(b.get(i).copied().unwrap_or(0));
        let (d, b2) = d.overflowing_sub(u64::from(borrow));
        out.push(d);
        borrow = b1 || b2;
    }
    out
}

fn mag_mul(a: &[u64], b: &[u64]) -> Vec<u64> {
    let mut out = vec![0u64; a.len() + b.len()];
    for (i, x) in a.iter().enumerate() {
        let mut carry = 0u128;
        for (j, y) in b.iter().enumerate() {
            carry += u128::from(*x) * u128::from(*y) + u128::from(out[i + j]);
            out[i + j] = carry as u64;
            carry >>= 64;
        }
        out[i + b.len()] = carry as u64;
    }
    out
}

/// Quotient and remainder (Knuth's algorithm D). `b` is not 0 and has no leading 0.
fn mag_divrem(a: &[u64], b: &[u64]) -> (Vec<u64>, Vec<u64>) {
    if mag_cmp(a, b) == Ordering::Less {
        return (Vec::new(), a.to_vec());
    }
    if b.len() == 1 {
        let (d, mut rem) = (u128::from(b[0]), 0u128);
        let mut q = vec![0u64; a.len()];
        for i in (0..a.len()).rev() {
            let cur = (rem << 64) | u128::from(a[i]);
            q[i] = (cur / d) as u64;
            rem = cur % d;
        }
        return (q, vec![rem as u64]);
    }
    let s = b[b.len() - 1].leading_zeros();
    let shl = |v: &[u64]| -> Vec<u64> {
        let mut out = Vec::with_capacity(v.len() + 1);
        let mut carry = 0u64;
        for x in v {
            out.push((x << s) | carry);
            carry = if s == 0 { 0 } else { x >> (64 - s) };
        }
        out.push(carry);
        out
    };
    let (mut u, mut v) = (shl(a), shl(b));
    v.pop();
    let (n, m) = (v.len(), a.len() - b.len());
    let mut q = vec![0u64; m + 1];
    let (top, second) = (u128::from(v[n - 1]), u128::from(v[n - 2]));
    for j in (0..=m).rev() {
        let head = (u128::from(u[j + n]) << 64) | u128::from(u[j + n - 1]);
        let (mut qh, mut rh) = (head / top, head % top);
        while qh >> 64 != 0 || qh * second > ((rh << 64) | u128::from(u[j + n - 2])) {
            qh -= 1;
            rh += top;
            if rh >> 64 != 0 {
                break;
            }
        }
        let (mut carry, mut borrow) = (0u128, false);
        for i in 0..n {
            carry += qh * u128::from(v[i]);
            let (d, b1) = u[i + j].overflowing_sub(carry as u64);
            let (d, b2) = d.overflowing_sub(u64::from(borrow));
            u[i + j] = d;
            borrow = b1 || b2;
            carry >>= 64;
        }
        let (d, b1) = u[j + n].overflowing_sub(carry as u64);
        let (d, b2) = d.overflowing_sub(u64::from(borrow));
        u[j + n] = d;
        if b1 || b2 {
            qh -= 1;
            let mut carry = 0u128;
            for i in 0..n {
                carry += u128::from(u[i + j]) + u128::from(v[i]);
                u[i + j] = carry as u64;
                carry >>= 64;
            }
            u[j + n] = u[j + n].wrapping_add(carry as u64);
        }
        q[j] = qh as u64;
    }
    let rem = (0..n)
        .map(|i| {
            if s == 0 {
                u[i]
            } else {
                (u[i] >> s) | (u[i + 1] << (64 - s))
            }
        })
        .collect();
    (q, rem)
}

pub(super) fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    if a == 0 || b == 0 {
        return a | b;
    }
    let shift = (a | b).trailing_zeros();
    (a, b) = (a >> a.trailing_zeros(), b >> b.trailing_zeros());
    while (a | b) >> 64 != 0 {
        (a, b) = (a.min(b), a.max(b));
        b = if b >> 16 > a { b % a } else { b - a };
        if b == 0 {
            return a << shift;
        }
        b >>= b.trailing_zeros();
    }
    let (mut a, mut b) = (a as u64, b as u64);
    loop {
        b >>= b.trailing_zeros();
        if a > b {
            std::mem::swap(&mut a, &mut b);
        }
        b -= a;
        if b == 0 || a == 1 {
            return u128::from(a) << shift;
        }
    }
}

impl Int {
    pub const ZERO: Int = Int(Small(0));
    pub const ONE: Int = Int(Small(1));

    fn from_mag(neg: bool, mut m: Vec<u64>) -> Int {
        while m.last() == Some(&0) {
            m.pop();
        }
        if m.len() <= 2 {
            let v = u128::from(m.first().copied().unwrap_or(0))
                | (u128::from(m.get(1).copied().unwrap_or(0)) << 64);
            if v <= i128::MAX as u128 {
                return Int(Small(if neg { -(v as i128) } else { v as i128 }));
            }
            if neg && v == 1 << 127 {
                return Int(Small(i128::MIN));
            }
        }
        Int(Big(neg, m))
    }

    fn from_u128(v: u128) -> Int {
        i128::try_from(v).map_or_else(
            |_| Int(Big(false, vec![v as u64, (v >> 64) as u64])),
            |v| Int(Small(v)),
        )
    }

    /// Sign and limbs; `buf` holds the limbs of a small number.
    fn parts<'a>(&'a self, buf: &'a mut [u64; 2]) -> (bool, &'a [u64]) {
        match &self.0 {
            Small(v) => {
                let m = v.unsigned_abs();
                *buf = [m as u64, (m >> 64) as u64];
                let len = if buf[1] != 0 {
                    2
                } else {
                    usize::from(buf[0] != 0)
                };
                (*v < 0, &buf[..len])
            }
            Big(neg, m) => (*neg, m),
        }
    }

    /// From a sign and the bytes of the magnitude, the lowest first.
    pub fn from_le_bytes(neg: bool, bytes: &[u8]) -> Int {
        let limb = |c: &[u8]| c.iter().rev().fold(0u64, |s, b| (s << 8) | u64::from(*b));
        Int::from_mag(neg, bytes.chunks(8).map(limb).collect())
    }

    /// The bytes of the magnitude, the lowest first, the last not 0.
    pub fn to_le_bytes(&self) -> Vec<u8> {
        let mut buf = [0; 2];
        let limbs = self.parts(&mut buf).1;
        let mut out: Vec<u8> = limbs.iter().flat_map(|l| l.to_le_bytes()).collect();
        while out.last() == Some(&0) {
            out.pop();
        }
        out
    }

    pub fn to_i128(&self) -> Option<i128> {
        match self.0 {
            Small(v) => Some(v),
            Big(..) => None,
        }
    }

    pub fn pow2(k: u32) -> Int {
        if k < 127 {
            return Int(Small(1 << k));
        }
        let mut m = vec![0u64; k as usize / 64 + 1];
        m[k as usize / 64] = 1 << (k % 64);
        Int::from_mag(false, m)
    }

    /// The number of bits of the magnitude.
    pub fn bits(&self) -> u32 {
        match &self.0 {
            Small(v) => 128 - v.unsigned_abs().leading_zeros(),
            Big(_, m) => 64 * m.len() as u32 - m[m.len() - 1].leading_zeros(),
        }
    }

    /// Its length for the budget: the limbs, and 1 if it is small.
    #[inline]
    pub(super) fn words(&self) -> usize {
        match &self.0 {
            Small(_) => 1,
            Big(_, m) => m.len(),
        }
    }

    #[inline]
    pub fn is_zero(&self) -> bool {
        matches!(self.0, Small(0))
    }

    #[inline]
    pub fn is_one(&self) -> bool {
        matches!(self.0, Small(1))
    }

    #[inline]
    pub fn is_neg(&self) -> bool {
        match self.0 {
            Small(v) => v < 0,
            Big(neg, _) => neg,
        }
    }

    #[inline]
    pub fn is_pos(&self) -> bool {
        match self.0 {
            Small(v) => v > 0,
            Big(neg, _) => !neg,
        }
    }

    pub fn signum(&self) -> i32 {
        i32::from(self.is_pos()) - i32::from(self.is_neg())
    }

    pub fn abs(&self) -> Int {
        if self.is_neg() { -self } else { self.clone() }
    }

    #[cold]
    fn add_slow(&self, o: &Int, flip: bool) -> Int {
        let (mut b1, mut b2) = ([0; 2], [0; 2]);
        let ((s, a), (t, b)) = (self.parts(&mut b1), o.parts(&mut b2));
        let t = t != flip;
        if s == t {
            Int::from_mag(s, mag_add(a, b))
        } else if mag_cmp(a, b) == Ordering::Less {
            Int::from_mag(t, mag_sub(b, a))
        } else {
            Int::from_mag(s, mag_sub(a, b))
        }
    }

    #[cold]
    fn mul_slow(&self, o: &Int) -> Int {
        if let (Small(a), Small(b)) = (&self.0, &o.0)
            && let Some(p) = a.checked_mul(*b)
        {
            return Int(Small(p));
        }
        let (mut b1, mut b2) = ([0; 2], [0; 2]);
        let ((s, a), (t, b)) = (self.parts(&mut b1), o.parts(&mut b2));
        Int::from_mag(s != t, mag_mul(a, b))
    }

    /// The quotient rounded toward 0, and its remainder. Panics if `d` is 0.
    fn div_trunc(&self, d: &Int) -> (Int, Int) {
        if let (Small(a), Small(b)) = (&self.0, &d.0) {
            if let (Ok(a), Ok(b)) = (i64::try_from(*a), i64::try_from(*b))
                && b != -1
            {
                return (Int(Small((a / b).into())), Int(Small((a % b).into())));
            }
            if *b != -1 {
                let q = a / b;
                return (Int(Small(q)), Int(Small(a - q * b)));
            }
            return (-self, Int::ZERO);
        }
        assert!(!d.is_zero(), "division by 0");
        let (mut b1, mut b2) = ([0; 2], [0; 2]);
        let ((s, a), (t, b)) = (self.parts(&mut b1), d.parts(&mut b2));
        let k = d.twos();
        if k + 1 == d.bits() {
            let (at, low) = (k as usize / 64, (1u64 << (k % 64)) - 1);
            let r = a
                .iter()
                .take(at + 1)
                .enumerate()
                .map(|(i, l)| if i < at { *l } else { l & low })
                .collect();
            let q = self.shr(k);
            return (if s != t { -q } else { q }, Int::from_mag(s, r));
        }
        let (q, r) = mag_divrem(a, b);
        (Int::from_mag(s != t, q), Int::from_mag(s, r))
    }

    /// The greatest whole number that is at most `self / d`.
    pub fn div_floor(&self, d: &Int) -> Int {
        if d.is_one() {
            return self.clone();
        }
        let (q, r) = self.div_trunc(d);
        if !r.is_zero() && r.is_neg() != d.is_neg() {
            &q - &Int::ONE
        } else {
            q
        }
    }

    /// The least whole number that is at least `self / d`.
    pub fn div_ceil(&self, d: &Int) -> Int {
        -&(-self).div_floor(d)
    }

    /// A whole number nearest to `self / d`, for `d > 0`.
    pub fn div_round(&self, d: &Int) -> Int {
        (&(self + self) + d).div_floor(&(d + d))
    }

    /// `self / d`, where `d` divides `self`.
    pub fn div_exact(&self, d: &Int) -> Int {
        if d.is_one() {
            self.clone()
        } else {
            self.div_trunc(d).0
        }
    }

    /// The remainder in `0 .. |d|`.
    pub fn rem_euclid(&self, d: &Int) -> Int {
        if d.is_one() {
            return Int::ZERO;
        }
        let r = self.div_trunc(d).1;
        if r.is_neg() { &r + &d.abs() } else { r }
    }

    /// The greatest common divisor, at least 0.
    pub fn gcd(&self, o: &Int) -> Int {
        if let (Small(a), Small(b)) = (&self.0, &o.0) {
            return Int::from_u128(gcd_u128(a.unsigned_abs(), b.unsigned_abs()));
        }
        if self.is_zero() || o.is_zero() {
            return (self + o).abs();
        }
        // (the powers of 2 apart, then Lehmer's algorithm: Euclid's steps on the leading bits, applied together)
        let (s, t) = (self.twos(), o.twos());
        if s + 1 == self.bits() || t + 1 == o.bits() {
            return Int::pow2(s.min(t));
        }
        let (mut a, mut b) = (self.shr(s), o.shr(t));
        if a < b {
            std::mem::swap(&mut a, &mut b);
        }
        while matches!(a.0, Big(..)) && !b.is_zero() {
            let drop = a.bits() - 62;
            let top = |n: &Int| n.shr(drop).to_i128().expect("62 bits") as i64;
            let (mut x, mut y, mut m) = (top(&a), top(&b), [1i64, 0, 0, 1]);
            while y + m[2] != 0 && y + m[3] != 0 {
                let q = (x + m[0]) / (y + m[2]);
                if q != (x + m[1]) / (y + m[3]) {
                    break;
                }
                m = [m[2], m[3], m[0] - q * m[2], m[1] - q * m[3]];
                (x, y) = (y, x - q * y);
            }
            let mix = |p: i64, q: i64| {
                &(&a * &Int::from(i128::from(p))) + &(&b * &Int::from(i128::from(q)))
            };
            (a, b) = if m[1] == 0 {
                (b.clone(), a.div_trunc(&b).1)
            } else {
                (mix(m[0], m[1]), mix(m[2], m[3]))
            };
        }
        let g = match (&a.0, &b.0) {
            (Small(a), Small(b)) => Int::from_u128(gcd_u128(a.unsigned_abs(), b.unsigned_abs())),
            // (`b` is 0)
            _ => a,
        };
        if s.min(t) == 0 {
            g
        } else {
            &g * &Int::pow2(s.min(t))
        }
    }

    /// How many times 2 divides a number that is not 0.
    fn twos(&self) -> u32 {
        let mut buf = [0; 2];
        let m = self.parts(&mut buf).1;
        let at = m.iter().position(|l| *l != 0).expect("not 0");
        64 * at as u32 + m[at].trailing_zeros()
    }

    /// The magnitude without its lowest `k` bits.
    pub(super) fn shr(&self, k: u32) -> Int {
        if let Small(v) = self.0 {
            return Int::from_u128(v.unsigned_abs().checked_shr(k).unwrap_or(0));
        }
        let mut buf = [0; 2];
        let (m, s) = (
            self.parts(&mut buf).1.get(k as usize / 64..).unwrap_or(&[]),
            k % 64,
        );
        let limb = |i: usize| {
            if s == 0 {
                m[i]
            } else {
                (m[i] >> s) | (m.get(i + 1).copied().unwrap_or(0) << (64 - s))
            }
        };
        Int::from_mag(false, (0..m.len()).map(limb).collect())
    }
}

impl From<i128> for Int {
    fn from(v: i128) -> Int {
        Int(Small(v))
    }
}

impl Add for &Int {
    type Output = Int;
    #[inline]
    fn add(self, o: &Int) -> Int {
        if let (Small(a), Small(b)) = (&self.0, &o.0)
            && let Some(s) = a.checked_add(*b)
        {
            return Int(Small(s));
        }
        self.add_slow(o, false)
    }
}

impl Sub for &Int {
    type Output = Int;
    #[inline]
    fn sub(self, o: &Int) -> Int {
        if let (Small(a), Small(b)) = (&self.0, &o.0)
            && let Some(s) = a.checked_sub(*b)
        {
            return Int(Small(s));
        }
        self.add_slow(o, true)
    }
}

impl Mul for &Int {
    type Output = Int;
    #[inline]
    fn mul(self, o: &Int) -> Int {
        if let (Small(a), Small(b)) = (&self.0, &o.0)
            && *a as i64 as i128 == *a
            && *b as i64 as i128 == *b
        {
            return Int(Small((*a as i64 as i128) * (*b as i64 as i128)));
        }
        self.mul_slow(o)
    }
}

impl Neg for &Int {
    type Output = Int;
    #[inline]
    fn neg(self) -> Int {
        &Int::ZERO - self
    }
}

impl Add for Int {
    type Output = Int;
    fn add(self, o: Int) -> Int {
        &self + &o
    }
}

impl Sub for Int {
    type Output = Int;
    fn sub(self, o: Int) -> Int {
        &self - &o
    }
}

impl Mul for Int {
    type Output = Int;
    fn mul(self, o: Int) -> Int {
        &self * &o
    }
}

impl Neg for Int {
    type Output = Int;
    fn neg(self) -> Int {
        match self.0 {
            Big(neg, m) => Int::from_mag(!neg, m),
            Small(_) => -&self,
        }
    }
}

impl Ord for Int {
    #[inline]
    fn cmp(&self, o: &Int) -> Ordering {
        match (&self.0, &o.0) {
            (Small(a), Small(b)) => a.cmp(b),
            (Big(s, a), Big(t, b)) if s == t => {
                if *s {
                    mag_cmp(b, a)
                } else {
                    mag_cmp(a, b)
                }
            }
            (Big(s, _), _) => {
                if *s {
                    Ordering::Less
                } else {
                    Ordering::Greater
                }
            }
            (_, Big(t, _)) => {
                if *t {
                    Ordering::Greater
                } else {
                    Ordering::Less
                }
            }
        }
    }
}

impl PartialOrd for Int {
    fn partial_cmp(&self, o: &Int) -> Option<Ordering> {
        Some(self.cmp(o))
    }
}

impl fmt::Display for Int {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.0 {
            Small(v) => write!(f, "{v}"),
            Big(neg, m) => {
                let (mut m, mut groups) = (m.to_vec(), Vec::new());
                while !m.is_empty() {
                    let (q, r) = mag_divrem(&m, &[10_000_000_000_000_000_000]);
                    groups.push(r.first().copied().unwrap_or(0));
                    m = q;
                    while m.last() == Some(&0) {
                        m.pop();
                    }
                }
                write!(
                    f,
                    "{}{}",
                    if *neg { "-" } else { "" },
                    groups.pop().unwrap_or(0)
                )?;
                groups.iter().rev().try_for_each(|g| write!(f, "{g:019}"))
            }
        }
    }
}

impl fmt::Debug for Int {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

#[cfg(test)]
mod tests;
