// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Arrays that repeat a small value that isn't a scalar, or one with no byte set. Each line counts
//! the elements that are right.

use std::hint::black_box;
use std::mem::MaybeUninit;

#[derive(Clone, Copy, PartialEq)]
struct Padded {
    low: u8,
    high: u16,
}

#[derive(Clone, Copy, PartialEq)]
struct Length(f64);

#[inline(never)]
fn right<T: Copy + PartialEq, const N: usize>(value: T) -> usize {
    let all = [value; N];
    black_box(&all).iter().filter(|it| **it == value).count()
}

fn report<T: Copy + PartialEq>(name: &str, value: T) {
    let value = black_box(value);
    let short = (right::<T, 1>(value), right::<T, 4>(value), right::<T, 7>(value));
    let long = (right::<T, 100>(value), right::<T, 1001>(value));
    println!("{name} {} {} {} {} {}", short.0, short.1, short.2, long.0, long.1);
}

#[inline(never)]
fn known() -> usize {
    let (zeros, nines, mixed) = ([(0u8, 0u8); 300], [(9u8, 9u8); 300], [(1u8, 2u8); 300]);
    let none = [None::<u8>; 300];
    black_box(&zeros).iter().filter(|it| **it == (0, 0)).count()
        + black_box(&nines).iter().filter(|it| **it == (9, 9)).count()
        + black_box(&mixed).iter().filter(|it| **it == (1, 2)).count()
        + black_box(&none).iter().filter(|it| it.is_none()).count()
}

#[inline(never)]
fn unset() -> u8 {
    let mut room = [MaybeUninit::<u8>::uninit(); 300];
    black_box(&mut room)[299] = MaybeUninit::new(7);
    unsafe { room[299].assume_init() }
}

fn main() {
    report("one", (3u8,));
    report("bytes", (1u8, 2u8));
    report("three", (1u8, 2u8, 3u8));
    report("padded", Padded { low: 5, high: 0x1234 });
    report("some", Some(200u8));
    report("none", None::<u16>);
    report("halves", (0x8000_0001u32, -2i32));
    report("floats", (1.5f32, -0.25f32));
    report("length", Length(2.5));
    report("words", (u64::MAX, 1u64));
    println!("known {}", known());
    println!("unset {}", unset());
}
