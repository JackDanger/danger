// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::hint::black_box;

trait Weigh {
    fn weigh(&self) -> u64;
}

struct Noisy<T>(T, &'static str);

impl<T> Drop for Noisy<T> {
    fn drop(&mut self) {
        println!("drop {}", self.1);
    }
}

macro_rules! weigh {
    ($($T:ty => $body:expr),*) => {
        $(impl Weigh for $T {
            fn weigh(&self) -> u64 {
                $body(self)
            }
        })*
    };
}

weigh!(
    () => |_: &()| 0,
    u8 => |it: &u8| *it as u64,
    [u16; 3] => |it: &[u16; 3]| it[2] as u64,
    (u32, u8) => |it: &(u32, u8)| it.0 as u64,
    Noisy<u64> => |it: &Noisy<u64>| it.0,
    Noisy<[u8; 5000]> => |it: &Noisy<[u8; 5000]>| it.0[4999] as u64
);

#[inline(never)]
fn make(kind: u32) -> Box<dyn Weigh> {
    match kind {
        0 => Box::new(()),
        1 => Box::new(1u8),
        2 => Box::new([2u16; 3]),
        3 => Box::new((3u32, 0u8)),
        4 => Box::new(Noisy(4u64, "word")),
        _ => Box::new(Noisy([5u8; 5000], "array")),
    }
}

/// Each block goes back with its own size and alignment, so it can be handed out again.
#[inline(never)]
fn weigh_all(rounds: u32, kinds: u32) -> u64 {
    let mut sum = 0;
    for round in 0..rounds {
        let it = make(round % kinds);
        sum += it.weigh();
    }
    sum
}

#[inline(never)]
fn large<const N: usize>(at: usize) -> u64 {
    let mut bytes = [1u8; N];
    bytes[at] = 7;
    let seen = black_box(&mut bytes);
    seen[0] as u64 + seen[N / 2] as u64 + seen[N - 1] as u64
}

fn main() {
    println!("{} {}", weigh_all(6, 6), weigh_all(1000, 4));
    println!("{} {}", large::<65_537>(65_536), large::<1_000_003>(1_000_002));
}
