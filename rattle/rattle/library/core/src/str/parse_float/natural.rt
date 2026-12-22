// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A large number of fixed room.

use crate::cmp::Ordering;
use crate::intrinsics::truncating_cast;
use crate::marker::Model;
use crate::num::ten_to;

/// The lowest limb is first. Those below `start` and from `end` on are 0, so a number that is shifted by whole
/// limbs is built in place.
#[derive(Drop)]
pub(crate) struct Natural {
    limbs: [u64; 74],
    start: usize,
    end: usize,
    ghost is_placed: { specs.limbs.IsPlaced limbs start end },
}

impl Model for Natural {
    ghost Value = { specs.limbs.Natural };

    ghost Natural = {
        λ limbs start end. record { value = specs.limbs.value_below limbs end; unit = specs.limbs.limb_weight start }
    };
}

impl Natural {
    /// `word * 10^zeros * 2^twos`
    pub(crate) fn of_word(word: u64, zeros: u64, twos: u64) -> Natural
        requires { (twos ≤ 4000) × (word * 10 ^ zeros * 2 ^ twos < specs.limbs.limb_weight 74) }
        ensures { result.value ≡ word * 10 ^ zeros * 2 ^ twos }
    {
        let mut number = Natural::zero((twos / 64) as usize);
        number.multiply_add(1, word);
        number.scale(zeros, twos % 64);
        number
    }

    /// The same of the number that the digits of both parts write.
    pub(super) fn of_digits(front: &[u8], back: &[u8], zeros: u64, twos: u64) -> Natural
        requires are_digits { specs.decimal.AreDigits (front.now ++ back.now) }
        requires room {
            (twos ≤ 4000)
                × (specs.decimal.value_after 0 (front.now ++ back.now) * 10 ^ zeros * 2 ^ twos
                    < specs.limbs.limb_weight 74)
        }
        ensures { result.value ≡ specs.decimal.value_after 0 (front.now ++ back.now) * 10 ^ zeros * 2 ^ twos }
    {
        let mut number = Natural::zero((twos / 64) as usize);
        number.add_digits(front);
        number.add_digits(back);
        number.scale(zeros, twos % 64);
        number
    }

    /// It counts in units of `2^(64 * start)`.
    fn zero(start: usize) -> Natural
        requires { start ≤ 74 }
        ensures { (result.value ≡ 0) × (result.unit ≡ specs.limbs.limb_weight start) }
    {
        Natural {
            limbs: [0; 74],
            start,
            end: start,
        }
    }

    pub(crate) fn multiply_add(&mut self, factor: u64, units: u64)
        requires { self.old.value * factor + units * self.old.unit < specs.limbs.limb_weight 74 }
        ensures value { self.new.value ≡ self.old.value * factor + units * self.old.unit }
        ensures unit { self.new.unit ≡ self.old.unit }
    {
        let end = self.end;
        let carry = multiply_add_limbs(&mut self.limbs, self.start, end, factor, units);
        if carry > 0 {
            self.limbs[end] = carry;
            self.end = end + 1;
        }
    }

    /// Multiplies it by `10^zeros * 2^twos`, 19 zeros a step.
    fn scale(&mut self, mut zeros: u64, twos: u64)
        requires { (twos < 64) × (self.old.value * 10 ^ zeros * 2 ^ twos < specs.limbs.limb_weight 74) }
        ensures { self.new.value ≡ self.old.value * 10 ^ zeros * 2 ^ twos }
    {
        while zeros > 19 {
            self.multiply_add(10_000_000_000_000_000_000, 0);
            zeros -= 19;
        }
        self.multiply_add(ten_to(zeros as u32), 0);
        self.multiply_add(1 << twos, 0);
    }

    /// Appends decimal digits, up to 19 a step.
    fn add_digits(&mut self, digits: &[u8])
        requires are_digits { specs.decimal.AreDigits digits.now }
        requires room {
            self.old.value * 10 ^ length digits.now + specs.decimal.value_after 0 digits.now * self.old.unit
                < specs.limbs.limb_weight 74
        }
        ensures value {
            self.new.value
                ≡ self.old.value * 10 ^ length digits.now + specs.decimal.value_after 0 digits.now * self.old.unit
        }
        ensures unit { self.new.unit ≡ self.old.unit }
    {
        let (mut index, mut factor, mut step) = (0, 1u64, 0u64);
        while index < digits.len() {
            if factor > 1_000_000_000_000_000_000 {
                self.multiply_add(factor, step);
                (factor, step) = (1, 0);
            }
            step = step * 10 + (digits[index] - b'0') as u64;
            factor *= 10;
            index += 1;
        }
        self.multiply_add(factor, step);
    }

    /// It gives the remainder.
    pub(crate) fn divide(&mut self, divisor: u64) -> u64
        requires { 0 < divisor }
        ensures value { self.new.value * divisor + result ≡ self.old.value }
        ensures rest { result < divisor }
        ensures unit { self.new.unit ≡ 1 }
    {
        let end = self.end;
        let rest = divide_limbs(&mut self.limbs, end, divisor);
        self.start = 0;
        self.end = needed_limbs(&self.limbs, end);
        rest
    }

    /// Divides it by `10^count`, 19 zeros a step, and says whether nothing was lost.
    pub(crate) fn drop_digits(&mut self, mut count: u64) -> bool
        ensures { specs.limbs.IsQuotient self.old.value (10 ^ count) self.new.value result }
    {
        let mut is_exact = true;
        while count > 0 {
            let step = if count < 19 { count } else { 19 };
            is_exact &= self.divide(ten_to(step as u32)) == 0;
            count -= step;
        }
        is_exact
    }

    /// The same for whole limbs.
    pub(crate) fn drop_limbs(&mut self, count: usize) -> bool
        requires { count ≤ 74 }
        ensures { specs.limbs.IsQuotient self.old.value (specs.limbs.limb_weight count) self.new.value result }
    {
        let end = self.end;
        let is_exact = needed_limbs(&self.limbs, count) == 0;
        lower_limbs(&mut self.limbs, end, count);
        self.start = 0;
        self.end = needed_limbs(&self.limbs, end);
        is_exact
    }

    pub(crate) fn is_zero(&self) -> bool
        ensures { result ≡ eqb self.now.value 0 }
    {
        needed_limbs(&self.limbs, self.end) == 0
    }

    pub(crate) fn compare(&self, other: &Natural) -> Ordering
        ensures { result ≡ specs.cmp.nat_cmp self.now.value other.now.value }
    {
        let end = if self.end < other.end {
            other.end
        } else {
            self.end
        };
        compare_limbs(&self.limbs, &other.limbs, end)
    }
}

/// It gives the carry out of the last limb.
fn multiply_add_limbs(
    limbs: &mut [u64; 74],
    start: usize,
    end: usize,
    factor: u64,
    units: u64,
) -> u64
    requires { specs.limbs.IsPlaced limbs.old start end }
    ensures value {
        specs.limbs.value_below limbs.new end + result * specs.limbs.limb_weight end
            ≡ specs.limbs.value_below limbs.old end * factor + units * specs.limbs.limb_weight start
    }
    ensures is_placed { specs.limbs.IsPlaced limbs.new start end }
{
    let (mut index, mut carry) = (start, units);
    while index < end {
        let wide = limbs[index] as u128 * factor as u128 + carry as u128;
        limbs[index] = truncating_cast(wide);
        carry = (wide >> 64) as u64;
        index += 1;
    }
    carry
}

/// It gives the remainder.
fn divide_limbs(limbs: &mut [u64; 74], end: usize, divisor: u64) -> u64
    requires { specs.limbs.IsPlaced limbs.old 0 end × (0 < divisor) }
    ensures value { specs.limbs.value_below limbs.new end * divisor + result ≡ specs.limbs.value_below limbs.old end }
    ensures rest { result < divisor }
    ensures is_placed { specs.limbs.IsPlaced limbs.new 0 end }
{
    let (mut index, mut rest) = (end, 0u64);
    while index > 0 {
        index -= 1;
        let wide = rest as u128 * 0x1_0000_0000_0000_0000 + limbs[index] as u128;
        let quotient = (wide / divisor as u128) as u64;
        limbs[index] = quotient;
        rest = (wide - quotient as u128 * divisor as u128) as u64;
    }
    rest
}

/// Moves each limb down by `count` places.
fn lower_limbs(limbs: &mut [u64; 74], end: usize, count: usize)
    requires { specs.limbs.IsPlaced limbs.old 0 end }
    ensures { specs.limbs.AreLowered limbs.old count limbs.new }
{
    let mut index = 0;
    while index < end {
        limbs[index] = if count < end - index {
            limbs[index + count]
        } else {
            0
        };
        index += 1;
    }
}

/// How many of the limbs below `end` are left without the zeros at their top.
#[inline]
fn needed_limbs(limbs: &[u64; 74], end: usize) -> usize
    requires { end ≤ 74 }
    ensures { specs.limbs.AreNeeded limbs.now end result }
{
    let mut count = end;
    while count > 0 && limbs[count - 1] == 0 {
        count -= 1;
    }
    count
}

fn compare_limbs(left: &[u64; 74], right: &[u64; 74], end: usize) -> Ordering
    requires { (end ≤ 74) × specs.limbs.AreLimbs left.now × specs.limbs.AreLimbs right.now }
    ensures { result ≡ specs.cmp.nat_cmp (specs.limbs.value_below left.now end) (specs.limbs.value_below right.now end) }
{
    let mut index = end;
    while index > 0 {
        index -= 1;
        if left[index] < right[index] {
            return Ordering::Less;
        }
        if left[index] > right[index] {
            return Ordering::Greater;
        }
    }
    Ordering::Equal
}
