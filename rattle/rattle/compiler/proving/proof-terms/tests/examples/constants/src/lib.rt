// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Constants that are more than one integer literal.

#![total]

const DOWN: i32 = -1;
const PAGE: usize = 4 * 1024;
const HALF: f64 = 0.5;

fn is_below_zero() -> bool
    ensures { result ≡ true }
{
    DOWN < 0
}

fn page() -> usize
    ensures { result ≡ 4096 }
{
    PAGE
}

fn is_below_one() -> bool
    ensures { result ≡ true }
{
    HALF < 1.0
}

// A constant ends whatever its impl's bounds do.
trait Unit {
    fn scale(&self) -> u8;
}

impl Unit for u8 {
    #[partial]
    fn scale(&self) -> u8 {
        loop {}
    }
}

struct Amount<U>(U);

impl<U: Unit> Amount<U> {
    const PAIR: (u8, u8) = (1, 2);
}

const COPY: (u8, u8) = Amount::<u8>::PAIR;

trait Seeded {
    const SEED: u32;
}

impl Seeded for u8 {
    const SEED: u32 = {
        let _unused = |it: u32| it;
        7
    };
}
