//===-- TargetLowering.cpp - Implement the TargetLowering class -----------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
// Modified by Anthropic, 2026-12-14

//! The machine's widths, and its arithmetic on 64-bit words, which wraps.

ghost { from Rattle.machine.specs.Sizes use width };
ghost { from Rattle.support.specs.Support use OnesOver, size_for, width_of };
ghost { from RattleLemmas.Bits use count_leading_zeros };
ghost { from RattleLemmas.Widths use bits, bytes, of_ℤ as of_z, to_ℤ as to_z, w32, w64 };
ghost { from RattleLemmas.Words use sign_extend as extend };

use machine::{Size, Width};

pub fn bytes(w: Width) -> u32
    ensures { result ≡ bytes (width w) }
{
    match w {
        Width::W8 => 1,
        Width::W16 => 2,
        Width::W32 => 4,
        Width::W64 => 8,
    }
}

pub fn bits(w: Width) -> u32
    ensures { result ≡ bits (width w) }
{
    8 * bytes(w)
}

/// All ones, up to the highest set bit of the number.
pub fn ones_to(most: u64) -> u64
    ensures {
        OnesOver most result
        × (most ≡ 0 → result ≡ 0)
        × (0 < most → result ≡ (2 ^ 64 - 1) / 2 ^ count_leading_zeros 64 most)
    }
{
    if most == 0 {
        0
    } else {
        u64::MAX >> u64::leading_zeros(most)
    }
}

pub fn width_of(s: Size) -> Width
    ensures { result ≡ width_of s }
{
    match s {
        Size::S32 => Width::W32,
        Size::S64 => Width::W64,
    }
}

/// The least size that holds the width.
pub fn size_for(w: Width) -> Size
    ensures { result ≡ size_for w }
{
    match w {
        Width::W64 => Size::S64,
        Width::W8 | Width::W16 | Width::W32 => Size::S32,
    }
}

/// The greatest number of the width.
pub fn mask(w: Width) -> u64
    ensures { result ≡ 2 ^ bits (width w) - 1 }
{
    u64::MAX >> (64 - bits(w))
}

/// The low w bits.
pub fn low(w: Width, x: u64) -> u64
    ensures { result ≡ x % 2 ^ bits (width w) }
{
    x & mask(w)
}

/// The low w bits, their sign extended to 64.
pub fn sign_extend(w: Width, x: u64) -> u64
    ensures { result ≡ extend (width w) w64 (x % 2 ^ bits (width w)) }
{
    if (x >> (bits(w) - 1)) & 1 == 1 {
        x | !mask(w)
    } else {
        x & mask(w)
    }
}

pub fn add(a: u64, b: u64) -> u64
    ensures { result ≡ (a + b) % 2 ^ 64 }
{
    a.wrapping_add(b)
}

pub fn sub(a: u64, b: u64) -> u64
    ensures { result ≡ (a + 2 ^ 64 - b) % 2 ^ 64 }
{
    a.wrapping_sub(b)
}

pub fn neg(a: u64) -> u64
    ensures { result ≡ (2 ^ 64 - a) % 2 ^ 64 }
{
    0u64.wrapping_sub(a)
}

pub fn mul(a: u64, b: u64) -> u64
    ensures { result ≡ a * b % 2 ^ 64 }
{
    a.wrapping_mul(b)
}

/// The upper half of the 128-bit product.
pub fn mul_high(a: u64, b: u64) -> u64
    ensures { result ≡ a * b / 2 ^ 64 }
{
    let low = (a & 0xffff_ffff) * (b & 0xffff_ffff);
    let first = (a >> 32) * (b & 0xffff_ffff) + (low >> 32);
    let second = (a & 0xffff_ffff) * (b >> 32) + (first & 0xffff_ffff);
    (a >> 32) * (b >> 32) + (first >> 32) + (second >> 32)
}

/// The word read in two's complement.
pub fn signed(x: u64) -> i64
    ensures { result ≡ to_z w64 x }
{
    if x >> 63 == 0 {
        x as i64
    } else {
        -1 - (!x) as i64
    }
}

/// The bits of a number in two's complement.
pub fn unsigned(x: i64) -> u64
    ensures { result ≡ of_z w64 x }
{
    if x >= 0 { x as u64 } else { !((-1 - x) as u64) }
}

/// Whether the word is 32 bits with their sign extended.
pub fn fits_i32(x: u64) -> bool
    ensures { result ≡ eqb (extend w32 w64 (x % 2 ^ 32)) x }
{
    sign_extend(Width::W32, x) == x
}

/// The low 32 bits read in two's complement.
pub fn low_i32(x: u64) -> i32
    ensures { result ≡ to_z w32 (x % 2 ^ 32) }
{
    signed(sign_extend(Width::W32, x)) as i32
}
