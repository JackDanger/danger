// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= 02 01 80 01 returns 0

mod support;

use support::*;

#[derive(Drop)]
struct Page<S> {
    slice: S,
    array: Box<[u32; 1]>,
    other: W<[u32; 1]>,
}

fn turn<T: Drop>(at: &mut T, next: T) -> usize {
    *at = next;
    0
}

fn main() -> u8 {
    let page = |n: u32| {
        let mut all = Vec::new();
        all.push(n);
        Page {
            slice: all.into_boxed_slice(),
            array: Box::new([n]),
            other: W([n]),
        }
    };
    let (a, b) = (page(1), page(2));
    let mut at = &a;
    say(at.slice[turn(&mut at, &b)]);
    say(at.array[turn(&mut at, &a)]);
    say(at.other[turn(&mut at, &b)]);
    0
}
