// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use core::ops::{AddAssign, BitOrAssign, DivAssign, Neg, Not, Shl, ShlAssign, SubAssign};

fn add_twice(total: &mut u8)
    requires { total.old < 100 }
    ensures { total.new ≡ total.old + 3 }
{
    total.add_assign(1);
    total.add_assign(&2u8);
}

fn halve(value: &mut i32)
    requires { pos 0 ≤ℤ value.old }
{
    value.sub_assign(1);
    value.div_assign(2);
    *value = value.neg();
}

fn set<T: BitOrAssign>(flags: &mut T, more: T)
    ensures { T-BitOrAssign.gives flags.old more flags.new }
{
    *flags |= more;
}

fn set_both(flags: &mut u8, is_set: &mut bool)
    ensures { (flags.new ≡ bit_or flags.old 4) × (is_set.new ≡ true) }
{
    set(flags, 4);
    set(is_set, true);
}

fn add_to<T: AddAssign>(total: &mut T, more: T)
    ensures { T-AddAssign.gives total.old more total.new }
    panics_only_if { T-AddAssign.add_assign-allows this-call total more panic }
{
    *total += more;
}

fn count(total: &mut u32, sum: &mut f64)
    requires { total.old < 1000 }
    ensures { total.new ≡ total.old + 1 }
{
    add_to(total, 1);
    add_to(sum, 0.5);
}

fn flipped(value: i8, bits: u8) -> (i8, u8)
    requires { value ≡ pos 0 }
    ensures { result ≡ (pos 0 -ℤ pos 1, 255 - bits) }
{
    (value.not(), bits.not())
}

fn bit(place: i32) -> u16
    requires { place ≡ pos 3 }
    ensures { result ≡ 8 }
{
    let mut bits = 1u16;
    bits.shl_assign(place);
    bits
}

/// A signed shift keeps the low bits, and the highest of them is the sign.
fn into_sign() -> i8
    ensures { result ≡ pos 0 -ℤ pos 128 }
{
    64i8.shl(1u32)
}

fn past_sign(mut value: i64, places: usize) -> i64
    requires { places < 64 }
    ensures { result ≡ specs.int.shifted_left 64 value places }
{
    value.shl_assign(places);
    value
}
