// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Callers that rely on each contract of an unsigned integer's arithmetic.

#![total]

fn wraps(x: u32) -> bool
    requires { 0 < x }
    ensures { result ≡ true }
{
    x.wrapping_add(!0) == x - 1
        && 0u32.wrapping_sub(x) == x.wrapping_neg()
        && 0x8000_0000u32.wrapping_mul(2) == 0
        && 2u32.wrapping_pow(33) == 0
}

fn checks(x: u32) -> u32
    requires { x < 1000 }
    ensures { result ≡ x * 3 + 8 }
{
    let tripled = x.checked_mul(3).unwrap();
    let more = tripled.checked_add(10).unwrap().checked_sub(2).unwrap();
    let (whole, part) = (more.checked_div(1).unwrap(), more.checked_rem(1).unwrap());
    whole + part + 0u32.checked_neg().unwrap()
}

fn refuses(x: u32) -> bool
    requires { 0x1_0000 ≤ x }
    ensures { result ≡ true }
{
    x.checked_add(!0).is_none()
        && 0u32.checked_sub(x).is_none()
        && x.checked_mul(0x1_0000).is_none()
        && x.checked_div(0).is_none()
        && x.checked_rem(0).is_none()
        && x.checked_neg().is_none()
        && 2u32.checked_pow(32).is_none()
        && x.checked_next_multiple_of(0).is_none()
        && (!0u32).checked_next_multiple_of(2).is_none()
}

fn saturates(x: u32) -> bool
    requires { 0x1_0000 ≤ x }
    ensures { result ≡ true }
{
    x.saturating_add(!0) == !0
        && 1u32.saturating_sub(x) == 0
        && x.saturating_mul(0x1_0000) == !0
        && 3u32.saturating_pow(21) == !0
        && 3u32.saturating_pow(2) == 9
}

fn tells(x: u32) -> bool
    requires { 0 < x }
    ensures { result ≡ true }
{
    let ((sum, carries), (difference, borrows)) = (x.overflowing_add(!0), 0u32.overflowing_sub(x));
    let (product, overflows) = x.overflowing_mul(1);
    carries && sum == x - 1 && borrows && difference == !(x - 1) && !overflows && product == x
}

fn divides(x: u32) -> bool
    requires { x < 1000 }
    ensures { result ≡ true }
{
    let up = x.next_multiple_of(8);
    up.is_multiple_of(8)
        && up.abs_diff(x) < 8
        && x.div_ceil(8) == up.div_euclid(8)
        && up.rem_euclid(8) == 0
        && 2u32.pow(31) == 0x8000_0000
        && 10u32.checked_pow(9).unwrap() == 1_000_000_000
}

fn carries(x: u32) -> bool
    requires { 1 < x }
    ensures { result ≡ true }
{
    let ((sum, carry), (difference, borrow)) = ((!0u32).carrying_add(x, true), 0u32.borrowing_sub(x, true));
    let ((low, high), (all, ones)) = (x.carrying_mul(1, 0), (!0u32).carrying_mul_add(!0, !0, !0));
    carry && sum == x && borrow && difference == !x && low == x && high == 0 && all == !0 && ones == !0
}

fn mixes(x: u32) -> bool
    requires { (0 < x) × (x < 1000) }
    ensures { result ≡ true }
{
    x.checked_add_signed(-1).unwrap() == x - 1
        && x.checked_sub_signed(1000).is_none()
        && x.saturating_add_signed(-1000) == 0
        && (!0u32).saturating_sub_signed(-1) == !0
        && 0u32.wrapping_add_signed(-1) == !0
        && 0u32.wrapping_sub_signed(1) == !0
        && x.overflowing_add_signed(-1000).1
        && !x.overflowing_sub_signed(1).1
        && (!0u32).cast_signed() == -1
}

fn shifts(x: u32) -> bool
    requires { x < 1000 }
    ensures { result ≡ true }
{
    x.wrapping_shl(33) == x * 2
        && x.wrapping_shr(33) == x / 2
        && x.checked_shl(32).is_none()
        && x.checked_shr(1).unwrap() == x / 2
        && x.overflowing_shl(32).1
        && x.overflowing_shr(32).0 == x
        && 1u32.unbounded_shl(40) == 0
        && 1u32.unbounded_shr(40) == 0
        && x.strict_shl(1).strict_shr(1) == x
}

fn divides_more(x: u32) -> bool
    requires { x < 1000 }
    ensures { result ≡ true }
{
    x.checked_div_euclid(0).is_none()
        && x.checked_rem_euclid(1).unwrap() == 0
        && x.wrapping_div(1) == x.saturating_div(1)
        && x.wrapping_rem(1) == x.strict_rem(1)
        && x.overflowing_div(1).0 == x.strict_div(1)
        && !x.overflowing_rem(1).1
        && x.midpoint(x + 2) == x + 1
        && x.strict_add(1).strict_mul(2).strict_sub(2) == x * 2
        && 2u32.strict_pow(3) == 8
        && 0u32.strict_neg() == 0
        && 1u32.overflowing_neg().1
        && 2u32.overflowing_pow(32).1
}

fn root(x: u32) -> u32
    ensures { result * result ≤ x }
{
    x.isqrt()
}

fn logarithm(x: u32) -> u32
    requires { 0 < x }
    ensures { (2 ^ result ≤ x) × (x < 2 ^ result * 2) }
{
    let _others = (x.ilog(3), x.ilog10());
    x.ilog2()
}

fn has_no_logarithm(x: u32) -> bool
    ensures { result ≡ true }
{
    x.checked_ilog(1).is_none() && 0u32.checked_ilog2().is_none() && 0u32.checked_ilog10().is_none()
}

fn is_aligned(x: u32) -> bool
    ensures { result ≡ true → (exponent : ℕ) × (x ≡ 2 ^ exponent) }
{
    x.is_power_of_two()
}

fn capacity(x: u32) -> u32
    requires { x < 1000 }
    ensures { (x ≤ result) × (result / 2 < max 1 x) }
{
    if (!0u32).checked_next_power_of_two().is_some() && x > 1000 {
        return 0;
    }
    x.next_power_of_two()
}

fn total(a: usize, b: usize) -> Option<usize>
    ensures { result ≡ None → 2 ^ usize_bits ≤ a + b }
{
    a.checked_add(b)
}

fn main() -> u8
    ensures { result ≡ 0 }
{
    let large = 0x1_0000;
    let _values = (root(17), logarithm(9), capacity(9), is_aligned(8), total(1, 2));
    let first = carries(9) && has_no_logarithm(3) && mixes(3) && shifts(5) && divides_more(4);
    let second = wraps(5) && checks(2) == 14 && refuses(large) && saturates(large) && tells(7) && divides(13);
    if first && second { 0 } else { 1 }
}
