// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A token has a literal, or 253 plus a match's length, in its low nine bits. A match has its distance less 1
//! in the next fifteen bits, and then its distance symbol plus 1. The high nine bits of a literal's may have
//! 256 plus a second literal.

use core::simd::{ToBytes, u8x16, u16x8, u32x8};

/// The symbol that ends a block.
pub(crate) const END: usize = 256;

/// Where the distance symbols are in a list of counts, after those of literals and lengths.
pub const NEAR: usize = 288;

/// How long a list of counts is.
pub const ALL: usize = 320;

/// So many tokens stand for fewer than 2^32 bytes.
const SHORT: usize = 65536;

/// Eight tokens of two literals.
#[inline(always)]
pub(crate) fn pairs(bytes: [u8; 16]) -> [u32; 8]
    ensures { (i : ℕ) → i < 8 → specs.IsPair (specs.at result i) (specs.at bytes (2 * i)) (specs.at bytes (2 * i + 1)) }
{
    let both: u32x8 = u16x8::from_le_bytes(u8x16::from_array(bytes)).cast();
    ((both & u32x8::splat(255)) + (both >> 8 << 23) + u32x8::splat(0x8000_0000)).to_array()
}

/// How many bytes the tokens stand for.
pub(crate) fn span(tokens: &[u32], most: usize) -> usize
    requires { specs.All specs.IsToken tokens.now × (specs.span tokens.now ≤ most) }
    ensures { result ≡ specs.span tokens.now }
{
    let (mut rest, mut sum) = (tokens, 0);
    'parts: while rest.len() > 0 {
        let (part, later) = rest.split_at(if rest.len() < SHORT {
            rest.len()
        } else {
            SHORT
        });
        sum += short_span(part) as usize;
        rest = later;
    }
    sum
}

/// A narrow sum with no branch suits vectors.
fn short_span(tokens: &[u32]) -> u32
    requires { specs.All specs.IsToken tokens.now × (length tokens.now ≤ types.tokens-SHORT) }
    ensures { result ≡ specs.span tokens.now }
{
    let (mut i, mut sum) = (0, 0);
    'tokens: while i < tokens.len() {
        let t = tokens[i];
        sum += 1 + t / 0x8000_0000 + t / 256 % 2 * (t % 256 + 2);
        i += 1;
    }
    sum
}

/// Moves the tokens from `from` to `to` to the front.
pub(crate) fn move_down(tokens: &mut [u32], from: usize, to: usize)
    requires { (from ≤ to) × (to ≤ length tokens.old) }
    ensures { take (to - from) tokens.new ≡ drop from (take to tokens.old) }
{
    if from == 0 {
        return;
    }
    let mut i = 0;
    'tokens: while i < to - from {
        tokens[i] = tokens[from + i];
        i += 1;
    }
}
