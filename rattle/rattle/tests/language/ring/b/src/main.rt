// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Uses the ring at capacities that its crate computes, and at ones that it never saw.

use a::{Bounded, CAPACITY, Recent, Ring, capacity_in, describe};
use core::mem::size_of;

/// Each of these needs the one before it, through a header. So the crate resolves three times.
const COUNT: usize = capacity_in::<&u8>(6);
const PRIMES: [u8; COUNT] = [2, 3, 5, 7];
const LARGEST: usize = PRIMES[COUNT - 1] as usize;
type Large = Ring<&'static str, LARGEST>;

struct Shared<B>(B);

impl<B: Bounded> Bounded for Shared<B> {
    const NAME: &'static str = B::NAME;
    const LIMIT: usize = B::LIMIT;
}

struct Pair;

impl Bounded for Pair {
    const LIMIT: usize = 2 * <Shared<Recent<'static>>>::LIMIT;
}

fn check(holds: bool) {
    if !holds {
        abort();
    }
}

fn is_described<B: Bounded>(name: &str, limit: usize) -> bool {
    let found = describe::<B>();
    found.0 == name && found.1 == limit
}

fn main() -> u8 {
    let mut recent: Ring<&str, CAPACITY> = Recent::new();
    recent.push("pear");
    recent.push("caf\u{e9}");
    recent.push("fig");
    check(recent.count(&"café") == 1);

    let Some(oldest) = recent.push("fig") else { abort() };
    let Some(largest) = recent.max() else { abort() };
    check(oldest == "pear" && *largest == "fig" && recent.count(largest) == 2);

    // The slots are inline, and use the niche in a string's pointer.
    check(size_of::<Recent<'_>>() == size_of::<[usize; 8]>());

    check(is_described::<Large>("ring", 7));
    check(is_described::<Shared<Shared<Ring<u8, 0>>>>("ring", 0));
    check(is_described::<Pair>("unnamed", 6));

    (Large::LIMIT * Pair::LIMIT) as u8
}
