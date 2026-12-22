// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a client can prove of bytes, bits and conversions, by the default tactic.

pub fn through_little_endian(n: u64) -> u64
    ensures { result ≡ n }
{
    u64::from_le_bytes(n.to_le_bytes())
}

pub fn through_big_endian(n: u32) -> u32
    ensures { result ≡ n }
{
    u32::from_be_bytes(n.to_be_bytes())
}

pub fn through_a_number(bytes: [u8; 4]) -> [u8; 4]
    ensures { result ≡ bytes }
{
    u32::from_be_bytes(bytes).to_be_bytes()
}

pub fn port(high: u8, low: u8) -> u16
    ensures { result ≡ high * 256 + low }
{
    u16::from_be_bytes([high, low])
}

pub fn swap_halves(n: u32) -> u32
    ensures { result ≡ n % 65536 * 65536 + n / 65536 }
{
    n.rotate_left(16)
}

pub fn ones(n: u8) -> u8
    ensures { result ≤ 8 }
{
    n.count_ones() as u8
}

pub fn widened(n: u8) -> usize
    ensures { result ≡ n }
{
    core::hint::black_box(usize::from(n))
}
