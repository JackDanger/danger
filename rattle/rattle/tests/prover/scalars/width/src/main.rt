// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A clause, an invariant and a ghost member each name a `usize`'s width.

#![total]

fn add(a: usize, b: usize) -> usize
    requires { a + b < 2 ^ usize_bits }
    ensures { result ≡ a + b }
{
    a + b
}

#[derive(Drop)]
struct Half {
    value: usize,
    ghost can_double: { 2 * value < 2 ^ usize_bits },
}

fn double(half: Half) -> usize {
    add(half.value, half.value)
}

// In `types`, this one's name takes the target, and a constant takes nothing.
pub struct Shown(pub Option<usize>);

pub const STATUS: u8 = 6;

trait Bounded {
    ghost most: { ℕ };

    fn most(&self) -> usize
        ensures { result ≡ most };
}

impl Bounded for u8 {
    ghost most = { 2 ^ usize_bits - 1 };

    fn most(&self) -> usize {
        !0
    }
}

fn most_of<T: Bounded>(it: &T) -> usize
    ensures { result ≡ T-Bounded.most }
{
    it.most()
}

fn main() -> u8
    ensures { result < 2 ^ usize_bits }
{
    let half = Half { value: most_of(&0u8) / 2 };
    if double(half) > 0 { STATUS } else { 0 }
}
