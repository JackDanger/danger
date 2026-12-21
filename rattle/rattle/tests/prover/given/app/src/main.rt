// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use packed::{Packed, pair};

#[derive(Clone, Copy)]
struct Spare {
    half: Option<Packed<u16>>,
}

fn half_in(spare: Spare) -> u16
    ensures { (half : ℕ) → spare.half ≡ Some half → result ≡ half }
{
    match spare.half {
        Some(half) => half.get(),
        None => 0,
    }
}

fn main() -> u8
    ensures { result ≡ 19 }
{
    let mut both = pair(14);
    both.whole.set(12);
    both.whole.get() + half_in(Spare { half: Some(both.half) }) as u8
}
