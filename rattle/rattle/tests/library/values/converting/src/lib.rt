// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Callers that rely on what conversions give.

use std::num::NonZeroU8;

pub fn wrapped(value: u8) -> Option<u8>
    ensures { result ≡ Some value }
{
    Option::from(value)
}

pub fn last_of_three(all: [u8; 3]) -> u8
    ensures { (first second : ℕ) × (all ≡ [ first, second, result ]) }
{
    let (_, _, last) = <(u8, u8, u8)>::from(all);
    last
}

pub fn listed(pair: (u8, u8)) -> [u8; 2]
    ensures { result ≡ [ pair.0, pair.1 ] }
{
    pair.into()
}

pub fn share(total: u8, text: &str) -> Option<u8> {
    let parts: NonZeroU8 = text.parse().ok()?;
    let parts = u8::from(parts);
    Some(total / parts)
}

pub fn first_pair(all: &[u8]) -> Option<&[u8; 2]>
    ensures { elim result [ Some it ↦ it.now ≡ take 2 all.now | None ↦ length all.now < 2 ] }
{
    all.array_windows::<2>().next()
}

pub fn add(all: &mut Vec<u8>, item: &u8)
    ensures { all.new ≡ all.old ++ [ item.now ] }
{
    Extend::extend_one(all, item);
}
