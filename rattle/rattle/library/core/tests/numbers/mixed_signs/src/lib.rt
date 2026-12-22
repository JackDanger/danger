// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Strict arithmetic of mixed signs is exact, and doesn't panic when its result fits.

#![total]
#![never_panics]

pub fn adds_signed(a: u8, b: i8) -> u8
    requires { pos 0 ≤ℤ pos a +ℤ b × pos a +ℤ b ≤ℤ pos 255 }
    ensures { pos result ≡ pos a +ℤ b }
{
    a.strict_add_signed(b)
}

pub fn subtracts_signed(a: u16, b: i16) -> u16
    requires { pos 0 ≤ℤ pos a -ℤ b × pos a -ℤ b ≤ℤ pos 65535 }
    ensures { pos result ≡ pos a -ℤ b }
{
    a.strict_sub_signed(b)
}

pub fn adds_to_the_least(b: u8) -> i8
    ensures { result ≡ pos b -ℤ pos 128 }
{
    i8::MIN.strict_add_unsigned(b)
}

pub fn subtracts_from_the_greatest(b: u8) -> i8
    ensures { result ≡ pos 127 -ℤ pos b }
{
    i8::MAX.strict_sub_unsigned(b)
}

pub fn steps_a_word_back(index: usize) -> usize
    requires { 0 < index }
    ensures { result + 1 ≡ index }
{
    index.strict_add_signed(-1)
}
