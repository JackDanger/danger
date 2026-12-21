// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::cmp;
use std::collections::{BTreeMap, HashMap, VecDeque};
use std::iter::{self, FusedIterator};
use std::ops::ControlFlow;

fn stays_ended<I: FusedIterator>(mut items: I) {
    println!("{} {}", items.by_ref().count(), items.next().is_none() && items.next().is_none());
}

fn main() {
    stays_ended(iter::once_with(|| 1).chain(2..=3).rev());
    stays_ended([1, 2, 3].iter_mut().filter(|n| **n > 1));
    stays_ended("a,b,".split(',').flat_map(|part| part.chars()));
    stays_ended(vec![1, 2].into_iter().zip("x\ny".lines()));
    stays_ended((0..3).map(|n| (n, n)).collect::<BTreeMap<u8, u8>>().values());
    stays_ended((0..3).map(|n| (n, n)).collect::<HashMap<u8, u8>>().keys());
    stays_ended((0..3).collect::<VecDeque<u8>>().iter());

    println!("{} {}", cmp::min_by_key(-2, 2, |n| n * n), cmp::max_by_key(-2, 2, |n| n * n));
    println!("{} {}", cmp::min_by(1u8, 2, |a, b| b.cmp(a)), cmp::max_by(1u8, 2, |a, b| b.cmp(a)));

    let (low, high, odd) = ([1.0, 2.0], [1.0, 3.0], [1.0, f64::NAN]);
    println!("{:?} {:?}", low.iter().partial_cmp(&high), low.iter().partial_cmp(&odd));
    println!("{} {} {} {}", (0..2).lt(0..3), (0..2).le(0..2), (0..2).gt(0..2), low.iter().ge(&odd));
    println!("{} {}", (0..3).rev().is_sorted_by(|a, b| a > b), (-1..2).is_sorted_by_key(|n| n * n));
    let add_large = |sum, n| if n > 2 { ControlFlow::Continue(sum + n) } else { ControlFlow::Break(sum) };
    println!("{:?}", (1..5).try_rfold(0, add_large));
}
