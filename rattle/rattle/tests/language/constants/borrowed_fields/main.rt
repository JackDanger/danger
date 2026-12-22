// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

// A constant may keep a borrow of a field of a value that it computes.

struct Limits {
    low: u8,
    names: (&'static str, [u16; 2]),
}

const fn pair() -> (u8, u8) {
    (1, 2)
}

const fn limits(low: u8) -> Limits {
    Limits {
        low,
        names: ("high", [300, 400]),
    }
}

static SECOND: &u8 = &pair().1;
const LOW: &u8 = &limits(3).low;
const NAME: &&str = &limits(4).names.0;
static NUMBERS: &[u16] = &limits(5).names.1;
const BOTH: (&u8, Option<&u8>) = (&pair().0, Some(&limits(6).low));

fn main() {
    let in_block: &'static u8 = const { &pair().1 };
    println!("{SECOND} {LOW} {NAME} {NUMBERS:?} {BOTH:?} {in_block}");
}
