// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Iterators' methods and sources, with the order in which they clone and drop.

#![dialect(Rust)]

use std::iter::{empty, from_fn, repeat_n, repeat_with, successors};

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
struct Loud(u8);

impl Drop for Loud {
    fn drop(&mut self) {
        print!("drop {}, ", self.0);
    }
}

fn show<I: Iterator<Item = u32>>(items: I) {
    println!("{:?}", items.collect::<Vec<u32>>());
}

fn sources() {
    show(empty());
    show(repeat_n(7, 3));
    show(repeat_n(7, 0));
    show(successors(Some(1u32), |last| last.checked_mul(1000)));

    let mut count = 0;
    show(repeat_with(|| { count += 1; count }).take(3));
    show(from_fn(|| { count += 1; if count < 6 { Some(count) } else { None } }));
}

fn adapters() {
    show((1..4).inspect(|item| print!("{item} ")).rev());
    show([3, 2, 0, 5u32].into_iter().map_while(|item| item.checked_sub(1)));
    show((1..5).scan(0, |total, item| { *total += item; Some(*total) }));
    show((1..3).cycle().take(5));
    show((1..1).cycle());

    let mut count = 0;
    let mut gapped = from_fn(|| { count += 1; if count == 2 { None } else { Some(count) } }).fuse();
    println!("{:?} {:?} {:?}", gapped.next(), gapped.next(), gapped.next());
}

fn peeking() {
    let mut items = (1..5u32).peekable();
    println!("{:?} {:?}", items.next_if(|item| *item > 1), items.next_if(|item| *item == 1));
    println!("{:?} {:?}", items.next_if_eq(&3), items.next_if_eq(&2));
    if let Some(item) = items.peek_mut() {
        *item = 9;
    }
    show(items);
}

fn consumers() {
    let (even, odd): (Vec<u32>, Vec<u32>) = (1..6).partition(|item| item % 2 == 0);
    let (numbers, letters): (Vec<u32>, String) = (1..3).zip('a'..).unzip();
    println!("{even:?} {odd:?} {numbers:?} {letters}");

    let mut items = [100, 100, 100, 7u8].into_iter();
    println!("{:?}", items.try_fold(0u8, |total, item| total.checked_add(item)));
    println!("{:?}", items.try_fold(0u8, |total, item| total.checked_add(item)));
    println!("{:?}", (1..5u32).try_for_each(|item| if item < 3 { Ok(()) } else { Err(item) }));

    println!("{}", (1..4u32).rfold(0, |digits, item| digits * 10 + item));
    println!("{:?} {:?}", (1..9u32).rposition(|item| item % 3 == 0), [1u8].iter().rposition(|item| *item == 2));
}

fn comparisons() {
    println!("{} {} {}", (1..3u32).eq([1, 2]), (1..3u32).eq([1]), (1..3u32).ne([1, 2, 3]));
    println!("{:?} {:?} {:?}", (1..3u32).cmp([1, 2]), (1..3u32).cmp([1]), (1..3u32).cmp([2]));
    println!("{} {}", (1..4u32).is_sorted(), (1..4u32).rev().is_sorted());

    // What isn't an iterator keeps its own `cmp`.
    println!("{:?}", Box::new(1).cmp(&Box::new(2)));

    (1..4).map(Loud).max_by_key(|item| Loud(10 + item.0 % 3));
    (1..4).map(Loud).min_by_key(|item| Loud(10 + item.0 % 3));
    println!();
}

fn ranges() {
    println!("{} {} {}", (1..1).is_empty(), (1..=1).is_empty(), (0.0..f64::NAN).is_empty());
    println!("{} {} {}", (2..).contains(&2), (..2).contains(&2), (..=2).contains(&2));
}

fn main() {
    sources();
    adapters();
    peeking();
    consumers();
    comparisons();
    ranges();
}
