// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::collections::{BTreeMap, HashMap, VecDeque};
use std::iter::{self, FusedIterator};

/// Prints the hint before each of the first few items.
fn show<I: Iterator>(mut items: I) {
    for _ in 0..4 {
        print!("{:?} ", items.size_hint());
        items.next();
    }
    println!();
}

fn show_fused<I: FusedIterator>(items: I) {
    show(items);
}

struct Countdown(usize);

impl Iterator for Countdown {
    type Item = usize;

    fn next(&mut self) -> Option<usize> {
        self.0 = self.0.checked_sub(1)?;
        Some(self.0)
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        (self.0 / 2, Some(self.0))
    }
}

impl FusedIterator for Countdown {}

fn main() {
    show_fused(-1..1);
    show_fused(0..=u64::MAX);
    show_fused(i128::MIN..i128::MAX);
    show_fused('\u{d7ff}'..='\u{e000}');
    show((1u8..).skip(2).step_by(3));
    show(Countdown(9).step_by(4).enumerate());
    show_fused(Countdown(6).take(4).chain(0..2).map(|n| n + 1));
    show_fused(Countdown(3).zip(iter::repeat(0)).filter(|pair| pair.0 != 1));
    show_fused((0..2).flat_map(|n| n..3));
    show_fused((0..2).cycle());
    show_fused((0..9).take_while(|n| *n < 1));
    show_fused(iter::successors(Some(1u8), |n| n.checked_mul(16)));
    show_fused(iter::once_with(|| 1).chain(iter::repeat_n(2, 2)).rev());
    show_fused(iter::from_fn(|| None::<u8>).fuse());
    show((0..3).scan(0, |_, n| Some(n)));

    show([1, 2, 3].iter().chain(vec![&4]));
    show("aé€".char_indices());
    show(VecDeque::<u8>::from([1, 2]).iter());
    show((0..2).map(|n| (n, n)).collect::<HashMap<u8, u8>>().values());
    show((0..2).map(|n| (n, n)).collect::<BTreeMap<u8, u8>>().into_keys());

    let mut boxed: Box<dyn Iterator<Item = usize>> = Box::new(Countdown(9));
    show(&mut *boxed);
    show(boxed);

    let mut ahead = Countdown(3).peekable();
    ahead.peek();
    show_fused(ahead.by_ref());
}
