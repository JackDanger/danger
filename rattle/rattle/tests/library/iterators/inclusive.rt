// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::fmt::Debug;
use std::ops::RangeInclusive;

/// Takes items from alternating ends, and then asks both ends again.
fn both_ends<I: DoubleEndedIterator>(mut items: I)
where
    I::Item: Debug,
{
    let mut taken = Vec::new();
    while let Some(front) = items.next() {
        taken.push(front);
        if let Some(back) = items.next_back() {
            taken.push(back);
        }
    }
    println!("{taken:?} {:?} {:?}", items.next(), items.next_back());
}

macro_rules! extremes {
    ($($integer:ty)*) => {$(
        both_ends(<$integer>::MAX - 2..=<$integer>::MAX);
        both_ends(<$integer>::MIN..=<$integer>::MIN + 1);
        both_ends(<$integer>::MAX..=<$integer>::MIN);
        println!("{:?}", (<$integer>::MIN..=<$integer>::MAX).next_back());
    )*};
}

#[inline(never)]
fn sum_forward(items: &[u32], range: RangeInclusive<usize>) -> u32 {
    let mut sum = 0u32;
    for index in range {
        sum = sum.wrapping_add(items[index]);
    }
    sum
}

#[inline(never)]
fn copy_through(into: &mut [u32], from: &[u32], last: usize) {
    for index in 0..=last {
        into[index] = from[index] ^ 7;
    }
}

#[inline(never)]
fn shift_up(items: &mut [u32], last: usize) {
    for index in (0..=last).rev() {
        items[index + 1] = items[index];
    }
}

#[inline(never)]
fn triangle(last: u64) -> u64 {
    let mut sum = 0;
    for row in 1..=last {
        for column in row..=last {
            sum += row ^ column;
        }
    }
    sum
}

fn loops() {
    let items: Vec<u32> = (0..=70u32).map(|n| n * n + 1).collect();
    let mut mixed = 0u64;
    for last in 0..=69 {
        for first in 0..=71 {
            mixed = mixed.wrapping_mul(31).wrapping_add(sum_forward(&items, first..=last) as u64);
        }

        let mut copy = vec![0; 71];
        copy_through(&mut copy, &items, last);
        shift_up(&mut copy, last);
        for item in &copy {
            mixed = mixed.wrapping_mul(31).wrapping_add(*item as u64);
        }
        mixed ^= triangle(last as u64);
    }
    println!("{mixed}");

    let mut spent = 3..=3;
    spent.next();
    println!("{} {}", spent.is_empty(), sum_forward(&items, spent));
    println!("{} {}", (0..=255u8).map(u32::from).sum::<u32>(), (-128..=127i8).rev().count());
}

fn main() {
    for last in 0..5 {
        both_ends(1..=last);
    }
    extremes!(u8 u16 u32 u64 u128 usize i8 i16 i32 i64 i128 isize);
    both_ends('\u{d7fe}'..='\u{e001}');
    both_ends('\u{10fffe}'..=char::MAX);
    both_ends('\0'..='\0');
    both_ends('b'..='a');
    loops();
}
