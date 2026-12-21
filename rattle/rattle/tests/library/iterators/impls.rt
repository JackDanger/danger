// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The impls of ranges and iterators, and the look-ups that turn on them.

#![dialect(Rust)]

use std::collections::HashSet;
use std::iter::{once, repeat};
use std::ops::{Bound, RangeBounds, RangeInclusive};

/// Defines a method that says whether look-up found the bound to hold.
macro_rules! detect {
    ($method:ident, $bound:path, $bounded:ident, $fallback:ident) => {
        trait $bounded: Drop {
            fn $method(self) -> bool {
                true
            }
        }

        impl<T: $bound> $bounded for T {}

        trait $fallback {
            fn $method(&self) -> bool {
                false
            }
        }

        impl<T> $fallback for T {}
    };
}

detect!(has_eq, Eq, HasEq, LacksEq);
detect!(has_hash, std::hash::Hash, HasHash, LacksHash);
detect!(has_default, Default, HasDefault, LacksDefault);
detect!(has_len, ExactSizeIterator, HasLen, LacksLen);
detect!(has_back, DoubleEndedIterator, HasBack, LacksBack);

macro_rules! show {
    ($method:ident: $($value:expr),*) => { println!("{:?}", [$($value.$method()),*]) };
}

fn look_ups() {
    show!(has_eq: 1..=2u8, 1u8.., ..2u8, ..=2u8, ..);
    show!(has_hash: 1..2u8, 1..=2u8, 1u8.., ..2u8, ..=2u8, ..);
    show!(has_default: 1..2u8, 1..=2u8, ..);
    show!(has_len: 1..=2u8, 1..=2u32, once(1u8), (1..2u8).peekable());
    show!(has_back: repeat(1u8), (1..2u8).peekable(), 1..2u128, 1u8..);
}

fn ends<R: RangeBounds<u8> + std::fmt::Debug>(range: R) {
    println!("{range:?} {:?} {:?} {}", range.start_bound(), range.end_bound(), range.contains(&3));
}

fn ranges() {
    ends(1..3u8);
    ends(1..=3u8);
    ends(4u8..);
    ends(..3u8);
    ends(..=3u8);
    ends(..);
    ends((Bound::Excluded(3u8), Bound::Unbounded));

    let distinct: HashSet<RangeInclusive<u8>> = [1..=2u8, 1..=3, 1..=2].into_iter().collect();
    println!("{} {} {}", distinct.len(), (-128..=127i8).len(), (2..=1u16).len());

    let past_64_bits = u64::MAX as u128;
    println!("{}", (past_64_bits..past_64_bits + 3).sum::<u128>());
    println!("{}", (-25..0i128).rev().product::<i128>());
}

fn from_both_ends() {
    let mut items = (1..4u8).peekable();
    while items.peek().is_some() {
        println!("{} {:?}", items.len(), items.next_back());
    }
    println!("{} {:?}", items.len(), items.next_back());
}

fn accumulating() {
    let mut terms = [Some(1u8), None, Some(2), Some(3)].into_iter();
    println!("{:?}", terms.by_ref().sum::<Option<u8>>());
    println!("{:?}", terms.product::<Option<u8>>());

    let mut terms = [Ok(2u8), Err('a'), Ok(3), Ok(4)].into_iter();
    println!("{:?}", terms.by_ref().product::<Result<u8, char>>());
    println!("{:?}", terms.sum::<Result<u8, char>>());

    println!("{:?}", [Ok(()), Err(1u8), Err(2)].into_iter().collect::<Result<(), u8>>());

    let mut halves: (Vec<u8>, String) = (1..3u8).zip('a'..).collect();
    halves.extend([(9u8, 'z')]);
    println!("{halves:?}");
}

fn evens_or_all<'a>(items: &'a [u8], only_evens: bool) -> Box<dyn Iterator<Item = u8> + 'a> {
    if only_evens {
        Box::new(items.iter().copied().filter(|item| item % 2 == 0))
    } else {
        Box::new(items.iter().copied())
    }
}

fn total(items: &mut dyn Iterator<Item = u8>) -> u8 {
    let mut total = 0;
    for item in items {
        total += item;
    }
    total
}

fn objects() {
    let items = [1, 2, 3, 4];
    println!("{:?}", evens_or_all(&items, true).map(|item| item + 1).collect::<Vec<u8>>());

    let mut all = evens_or_all(&items, false);
    println!("{:?} {}", all.next(), total(&mut all));
}

fn main() {
    look_ups();
    ranges();
    from_both_ends();
    accumulating();
    objects();
}
