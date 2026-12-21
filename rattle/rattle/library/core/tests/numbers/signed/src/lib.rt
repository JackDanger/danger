// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Each function needs a clause of the signed arithmetic.

#![total]
#![never_panics]

pub fn sums(a: i32, b: i32) -> i32
    requires { pos 0 ≤ℤ a × a ≤ℤ pos 1000 × pos 0 ≤ℤ b × b ≤ℤ pos 1000 }
    ensures { result ≡ (a +ℤ b) +ℤ (a -ℤ b) }
{
    a.checked_add(b).unwrap() + a.checked_sub(b).unwrap()
}

pub fn refuses_a_large_sum() -> bool
    ensures { result ≡ true }
{
    i32::MAX.checked_add(1).is_none() && i32::MIN.checked_sub(1).is_none()
}

pub fn product_or_zero(a: i32, b: i32) -> i32
    ensures { (result ≡ a *ℤ b) ⊎ (result ≡ pos 0) }
{
    a.checked_mul(b).unwrap_or(0)
}

pub fn divides() -> bool
    ensures { result ≡ true }
{
    (-7i32).checked_div(2).unwrap() == -3
        && (-7i32).checked_rem(2).unwrap() == -1
        && (-7i32).checked_div_euclid(-2).unwrap() == 4
        && (-7i32).checked_rem_euclid(-2).unwrap() == 1
        && (-7i32).div_euclid(2) == -4
        && i32::MIN.checked_div(-1).is_none()
        && 1i32.checked_rem(0).is_none()
}

pub fn bucket(key: i32) -> usize
    ensures { result < 16 }
{
    key.rem_euclid(16) as usize
}

pub fn sizes(a: i32) -> u32
    requires { pos 0 -ℤ pos 100 ≤ℤ a × a ≤ℤ pos 100 }
    ensures { result ≤ 400 }
{
    a.unsigned_abs() + a.abs() as u32 + a.checked_abs().unwrap() as u32 + a.abs_diff(0)
}

pub fn negates(a: i32) -> i32
    requires { pos 0 <ℤ a }
    ensures { result ≡ a }
{
    a.checked_neg().unwrap().wrapping_neg() * a.signum()
}

pub fn wraps() -> bool
    ensures { result ≡ true }
{
    i32::MAX.wrapping_add(1) == i32::MIN
        && i32::MIN.wrapping_sub(1) == i32::MAX
        && i32::MIN.wrapping_mul(-1) == i32::MIN
        && i32::MIN.wrapping_abs() == i32::MIN
        && 3i32.wrapping_pow(21) == 1870418611
        && (-1i32).cast_unsigned() == 0xffff_ffff
}

pub fn small_sums_stay(a: i32, b: i32) -> i32
    requires { pos 0 ≤ℤ a × a ≤ℤ pos 9 × pos 0 ≤ℤ b × b ≤ℤ pos 9 }
    ensures { result ≡ a +ℤ b }
{
    a.wrapping_add(b)
}

pub fn overflows() -> bool
    ensures { result ≡ true }
{
    i32::MAX.overflowing_add(1).1 && !0i32.overflowing_sub(1).1 && i32::MIN.overflowing_mul(2).0 == 0
}

pub fn saturates(a: i32) -> bool
    requires { pos 0 <ℤ a }
    ensures { result ≡ true }
{
    i32::MAX.saturating_add(a) == i32::MAX
        && i32::MIN.saturating_sub(a) == i32::MIN
        && i32::MIN.saturating_mul(2) == i32::MIN
        && (-2i32).saturating_pow(33) == i32::MIN
}

pub fn raises() -> bool
    ensures { result ≡ true }
{
    (-2i32).pow(31) == i32::MIN && 2i32.checked_pow(31).is_none()
}

pub fn signs(a: i32) -> bool
    requires { pos 0 <ℤ a }
    ensures { result ≡ true }
{
    a.is_positive() && !a.is_negative() && a.saturating_neg() == -a && a.saturating_abs() == a && !a.overflowing_neg().1
}

pub fn ends() -> bool
    ensures { result ≡ true }
{
    i32::MIN.saturating_neg() == i32::MAX
        && i32::MIN.saturating_abs() == i32::MAX
        && i32::MIN.overflowing_abs().1
        && i32::MIN.overflowing_neg().0 == i32::MIN
        && i32::MIN.wrapping_div(-1) == i32::MIN
        && i32::MIN.wrapping_rem(-1) == 0
        && i32::MIN.saturating_div(-1) == i32::MAX
        && i32::MIN.overflowing_div(-1).1
        && i32::MIN.overflowing_rem(-1).1
        && i32::MIN.midpoint(i32::MAX) == 0
        && (-3i32).midpoint(-4) == -3
        && 2i32.overflowing_pow(31).1
}

pub fn mixes(a: i32, b: u32) -> i32
    requires { pos 0 ≤ℤ a × a ≤ℤ pos 1000 × b ≤ 1000 }
    ensures { result ≡ (a +ℤ pos b) +ℤ (a -ℤ pos b) }
{
    a.checked_add_unsigned(b).unwrap() + a.saturating_sub_unsigned(b)
}

pub fn mixes_at_the_ends() -> bool
    ensures { result ≡ true }
{
    i32::MIN.checked_add_unsigned(0xffff_ffff).unwrap() == i32::MAX
        && i32::MAX.checked_sub_unsigned(0xffff_ffff).unwrap() == i32::MIN
        && 0i32.saturating_add_unsigned(0x8000_0000) == i32::MAX
        && 0i32.wrapping_add_unsigned(0x8000_0000) == i32::MIN
        && 0i32.wrapping_sub_unsigned(0xffff_ffff) == 1
        && 0i32.overflowing_add_unsigned(0x8000_0000).1
        && !0i32.overflowing_sub_unsigned(0x8000_0000).1
}

pub fn shifts() -> bool
    ensures { result ≡ true }
{
    1i32.checked_shl(31).unwrap() == i32::MIN
        && 1i32.checked_shl(32).is_none()
        && (-7i32).checked_shr(1).unwrap() == -4
        && 1i32.wrapping_shl(33) == 2
        && (-8i32).wrapping_shr(33) == -4
        && 1i32.overflowing_shl(32).1
        && !1i32.overflowing_shr(31).1
        && 1i32.unbounded_shl(32) == 0
        && (-7i32).unbounded_shr(99) == -1
        && 1i32.strict_shl(3) == 8
        && 9i32.strict_shr(3) == 1
}

pub fn strictly(a: i32, b: i32) -> i32
    requires { pos 1 ≤ℤ a × a ≤ℤ pos 1000 × pos 1 ≤ℤ b × b ≤ℤ pos 1000 }
    ensures { result ≡ a +ℤ a }
{
    a.strict_add(b).strict_sub(b) + a.strict_neg().strict_abs()
}

pub fn strict_numbers() -> bool
    ensures { result ≡ true }
{
    6i32.strict_mul(-7) == -42 && (-7i32).strict_div(2) == -3 && (-7i32).strict_rem(2) == -1 && (-2i32).strict_pow(3) == -8
}

pub fn logs(a: i32) -> u32
    requires { pos 0 <ℤ a }
    ensures { 2 ^ result ≤ 2147483647 }
{
    a.ilog2()
}

pub fn no_logs() -> bool
    ensures { result ≡ true }
{
    0i32.checked_ilog2().is_none()
        && (-5i32).checked_ilog10().is_none()
        && 5i32.checked_ilog(1).is_none()
        && 5i32.checked_ilog(2).is_some()
        && (-1i32).checked_isqrt().is_none()
}

pub fn root(a: i32) -> i32
    requires { pos 0 ≤ℤ a }
    ensures { pos 0 ≤ℤ result }
{
    a.isqrt()
}

pub fn a_word_divides_by_three(x: isize) -> isize
    ensures { pos 0 ≤ℤ result }
{
    x.rem_euclid(3)
}
