// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Reads the numbers as bytes.

ghost { from Rattle.machine.specs.Sizes use width };
ghost { from Rattle.simplify_theory.specs.Pooled use byte_at };
ghost { from RattleLemmas.Memory use load_bytes as load_le };
ghost { from RattleLemmas.Widths use bytes };

use machine::Width;
use support::word;

/// What a load of `w` gives `off` bytes into the numbers.
///
/// TODO(slice-bytes): drop the bound on the length, once a goal knows that a slice's bytes fit a `usize`.
pub fn number_at(numbers: &[u64], off: usize, w: Width) -> u64
    requires { (off + bytes (width w) ≤ 8 * length numbers.now) × (length numbers.now < 2 ^ 32) }
    ensures { result ≡ load_le (byte_at numbers.now) (bytes (width w)) off }
{
    let mut bits = 0;
    let mut left = word::bytes(w) as usize;
    while left > 0 {
        left -= 1;
        let at = off + left;
        bits = (numbers[at / 8] >> (8 * (at % 8)) & 0xFF) + 256 * bits;
    }
    bits
}
