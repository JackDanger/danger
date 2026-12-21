// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Thread locals with initializers, and no proof by hand. The status is 0 if each did what `main` expects.

#![total]

use access::thread_local;
use std::alloc::Global;
use std::thread;

#[derive(Drop)]
struct Pair(Box<u32>, bool);

thread_local! {
    static COUNT: u32 = 5;

    #[uses(COUNT, Global)]
    static BOXED: Box<u8> = Box::new(7);

    #[uses(BOXED, COUNT)]
    static PAIR: Pair = Pair(Box::new(9), true);

    // These two types depend on the target.
    static SIZE: usize = 3;
    static LAST: Option<usize> = None;
}

static STEP: usize = 2;

fn swap_all() -> (u32, u8, bool) {
    let count = COUNT.replace(6);
    let boxed = BOXED.replace(Box::new(8));
    let pair = PAIR.replace(Pair(Box::new(1), false));
    (count, *boxed, pair.1)
}

fn swap_words() -> bool {
    match (SIZE.replace(STEP), SIZE.replace(0), LAST.replace(Some(1))) {
        (first, second, None) => first == 3 && second == 2,
        _ => false,
    }
}

fn starts_afresh() -> bool {
    let (first, second) = (swap_all(), swap_all());
    first.0 == 5 && first.1 == 7 && first.2 && second.0 == 6 && second.1 == 8 && !second.2
}

fn main() -> u8 {
    let here = starts_afresh();
    let (there, _) = thread::join(|| starts_afresh(), || {});
    if here && there && swap_words() { 0 } else { 1 }
}
