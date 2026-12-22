// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `contains` at each width, around the lengths where a search goes by blocks.

fn misses<T: Copy + PartialEq>(filler: T, wanted: T) -> usize {
    let mut wrong = 0;
    for len in [0, 1, 15, 16, 31, 32, 33, 64, 65, 100, 132, 133, 300] {
        let mut items = vec![filler; len];
        wrong += usize::from(items.contains(&wanted));
        for at in 0..len {
            items[at] = wanted;
            wrong += usize::from(!items.contains(&wanted));
            wrong += usize::from(items[..at].contains(&wanted) || items[at + 1..].contains(&wanted));
            items[at] = filler;
        }
    }
    wrong
}

fn main() {
    println!("{} {} {}", misses(1u8, 0x81), misses(1u16, 0x101), misses(1u32, 0x1_0001));
    println!("{} {} {}", misses(1u64, 1 << 32 | 1), misses(-1i8, 1), misses(1u128, 1 << 64 | 1));
    println!("{} {} {}", misses('a', 'é'), misses(false, true), misses(1.5f32, -1.5));

    let floats = [f64::NAN; 40];
    println!("{} {}", floats.contains(&f64::NAN), [0.0f64; 40].contains(&-0.0));
}
