// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::hint::black_box;

#[derive(Clone, Copy)]
struct Wide {
    words: [u64; 5],
}

fn sum<T: Copy, const N: usize>(items: &[T; N], weigh: impl Fn(T) -> u64) -> u64 {
    let mut total = 0u64;
    for item in black_box(items) {
        total = total.wrapping_mul(31).wrapping_add(weigh(*item));
    }
    total
}

#[inline(never)]
fn returned(byte: u8) -> [u8; 67] {
    [byte; 67]
}

#[inline(never)]
fn stored(place: &mut [i16; 41], value: i16) {
    *place = [value; 41];
}

/// The element is in the place that the array goes to.
#[inline(never)]
fn from_itself(place: &mut [Wide; 3]) {
    *place = [place[2]; 3];
}

#[inline(never)]
fn again(rounds: u64) -> [Wide; 2] {
    let mut pair = [Wide { words: [1; 5] }; 2];
    for round in 0..rounds {
        pair[1].words[4] += round;
        pair = [pair[1]; 2];
    }
    pair
}

fn main() {
    println!("{}", sum(&[0u8; 100], |it| it as u64 + 1));
    println!("{}", sum(&[0xA5u8; 33], |it| it as u64));
    println!("{}", sum(&[-1i32; 25], |it| it as u32 as u64));
    println!("{}", sum(&[0x0707u16; 51], |it| it as u64));
    println!("{}", sum(&[0x0708u16; 52], |it| it as u64));
    println!("{}", sum(&[0x0101_0101_0101_0101u64; 9], |it| it));
    println!("{}", sum(&[0x0101_0101u64; 9], |it| it));
    println!("{}", sum(&[true; 40], |it| it as u64));
    println!("{}", sum(&[0.0f64; 12], |it| it.to_bits() + 1));
    println!("{}", sum(&[-0.0f32; 13], |it| it.to_bits() as u64));
    println!("{}", sum(&[1.5f32; 14], |it| it.to_bits() as u64));
    println!("{}", sum(&[None::<u32>; 10], |it| it.map_or(7, |n| n as u64)));
    println!("{}", sum(&[(1u8, 2u16); 21], |it| it.0 as u64 + it.1 as u64));
    println!("{}", sum(&returned(black_box(200)), |it| it as u64));

    let mut halves = [0; 41];
    stored(&mut halves, black_box(-2));
    println!("{}", sum(&halves, |it| it as u16 as u64));

    let mut wide = [Wide { words: [0; 5] }; 3];
    wide[2].words = [1, 2, 3, 4, 5];
    from_itself(&mut wide);
    println!("{}", sum(&wide, |it| sum(&it.words, |word| word)));
    println!("{}", sum(&again(5), |it| sum(&it.words, |word| word)));
}
