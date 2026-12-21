// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A function that promotes one more borrow as each scalar gets its value, and constants that point
//! into it before then.

const fn make() -> (fn() -> u32, &'static u32) {
    (|| *&LOW ^ *&HIGH, &7)
}

const SEVEN: &u32 = make().1;

/// It names neither scalar, and doesn't run the function.
const COPY: &u32 = SEVEN;

const LOW: u32 = *make().1 + 10;

const HIGH: u32 = *NEEDED + *COPY + 100;

/// It is computed on the way to `HIGH`.
const NEEDED: &u32 = make().1;

static ALL: [&u32; 3] = [SEVEN, COPY, NEEDED];

fn main() {
    println!("{} {} {} {} {}", ALL[0], ALL[1], ALL[2], LOW, HIGH);
}
