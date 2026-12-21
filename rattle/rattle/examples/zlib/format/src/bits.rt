// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! RFC 1951, 3.1.1: bytes as a stream of bits, and numbers in it.

use crate::parser::require;
use core::marker::Model;

ghost { use Rattle.format.specs.Bits as twin };
ghost { from Rattle.format.specs.Parser use expect, next, ◌leaving◌ };

/// The bits that haven't been read.
#[derive(Clone, Copy)]
pub struct Bits<'a> {
    bytes: &'a [u8],
    /// How many bits of the first byte have been read
    read: u8,
    ghost within: { (read < 8) × (read ≤ 8 * length bytes.now) },
}

impl<'a> Model for Bits<'a> {
    ghost Value = { List ℕ };
    ghost Bits = { λ bytes read. drop read (twin.bits bytes.now) };
}

pub fn bits(bytes: &[u8]) -> Bits<'_>
    ensures { result ≡ twin.bits bytes.now }
{
    Bits { bytes, read: 0 }
}

impl<'a> Bits<'a> {
    /// Each byte's lowest bit comes first.
    pub fn next(&mut self) -> Option<usize>
        ensures twin { result leaving self.new ≡ next self.old }
        ensures fits { (bit : ℕ) → result ≡ Some bit → bit < 2 }
    {
        let [first, rest @ ..] = self.bytes else {
            return None
        };
        let bit = *first >> self.read & 1;
        if self.read == 7 {
            *self = bits(rest);
        } else {
            self.read += 1;
        }
        Some(bit as usize)
    }

    /// A number of `k` bits, the lowest first
    pub fn number(&mut self, k: usize) -> Option<usize>
        requires { k ≤ 16 }
        ensures twin { result leaving self.new ≡ twin.number k self.old }
        ensures fits { (n : ℕ) → result ≡ Some n → n < 2 ^ k }
    {
        let mut number = 0;
        for place in 0..k {
            number += self.next()? << place;
        }
        Some(number)
    }

    pub fn expect(&mut self, word: &[usize]) -> Option<()>
        ensures { result leaving self.new ≡ expect word.now self.old }
    {
        for &bit in word {
            require(self.next()? == bit)?;
        }
        Some(())
    }

    /// The bytes of which no bit has been read
    pub fn whole_bytes(self) -> &'a [u8]
        ensures { twin.bits result.now ≡ drop (length self % 8) self }
    {
        if self.read == 0 {
            self.bytes
        } else {
            &self.bytes[1..]
        }
    }
}

/// The `k` low bits of `v`, the highest first
pub fn msb(mut k: usize, v: usize) -> Vec<usize>
    requires { k ≤ 16 }
    ensures { result ≡ twin.msb k v }
{
    let mut bits = Vec::new();
    while k > 0 {
        k -= 1;
        bits.push(v >> k & 1);
    }
    bits
}
