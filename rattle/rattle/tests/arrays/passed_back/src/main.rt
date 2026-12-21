// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

// A large argument may be where the result goes.

#[derive(Clone, Copy)]
struct Row([u64; 8]);

#[derive(Clone, Copy)]
struct Pair {
    left: Row,
    right: Row,
}

#[inline(never)]
fn marked(mut pair: Pair, place: usize) -> Pair {
    pair.left.0[place % 8] += 1;
    pair
}

#[inline(never)]
fn flipped(pair: Pair) -> Pair {
    Pair { left: pair.right, right: pair.left }
}

#[inline(never)]
fn passed_on(pair: Pair) -> Pair {
    flipped(pair)
}

#[inline(never)]
fn chosen(first: Pair, second: Pair, is_first: bool) -> Pair {
    if is_first { Pair { left: second.right, right: first.left } } else { second }
}

#[inline(never)]
fn summed(pair: Pair) -> Pair {
    let mut total = Row([0; 8]);
    for place in 0..8 {
        total.0[place] = pair.left.0[place] + pair.right.0[7 - place];
    }
    Pair { left: total, right: pair.left }
}

fn main() {
    let mut pair = Pair { left: Row([1, 2, 3, 4, 5, 6, 7, 8]), right: Row([9; 8]) };
    for turn in 0..12 {
        pair = marked(pair, turn);
        pair = flipped(pair);
        pair = passed_on(pair);
        pair = chosen(pair, pair, turn % 3 == 0);
        pair = summed(pair);
    }
    println!("{:?} {:?}", pair.left.0, pair.right.0);
}
