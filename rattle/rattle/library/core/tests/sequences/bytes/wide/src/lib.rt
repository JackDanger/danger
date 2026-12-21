// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a client can prove of the bits and bytes of words, of 128 bits, of signed integers and of floats.

#![total]

pub fn through_a_number(bytes: [u8; 16]) -> [u8; 16]
    ensures { result ≡ bytes }
{
    u128::from_be_bytes(bytes).to_be_bytes()
}

pub fn through_memory_order(n: u32) -> u32
    ensures { result ≡ n }
{
    u32::from_ne_bytes(n.to_ne_bytes())
}

pub fn through_network_order(port: u16) -> u16
    ensures { result ≡ port }
{
    u16::from_be(port.to_be())
}

pub fn bits_through_bytes(x: f64) -> bool
    ensures { result ≡ true }
{
    u64::from_be_bytes(x.to_be_bytes()) == x.to_bits()
}

pub fn is_read_as_bits(bytes: [u8; 4]) -> bool
    ensures { result ≡ true }
{
    f32::from_le_bytes(bytes).to_bits() == f32::from_bits(u32::from_le_bytes(bytes)).to_bits()
}

pub fn swap_halves(n: u128) -> u128
    ensures { result ≡ n % 2 ^ 64 * 2 ^ 64 + n / 2 ^ 64 }
{
    n.rotate_left(64)
}

pub fn digits(n: u128) -> u32
    ensures { result ≤ 128 }
{
    128 - n.leading_zeros()
}

pub fn lowest_place(n: usize) -> u32
    requires { 0 < n }
    ensures { result < usize_bits × (n % 2 ^ result ≡ 0) }
{
    n.trailing_zeros()
}

pub fn ones_and_zeros(n: i64) -> u32
    ensures { result ≡ 64 }
{
    n.count_ones() + n.count_zeros()
}

pub fn is_odd(n: u8) -> u8
    ensures { result ≡ n % 2 }
{
    n.reverse_bits() >> 7
}

pub fn sign_comes_around() -> i8
    ensures { result ≡ pos 1 }
{
    i8::MIN.rotate_left(1)
}
