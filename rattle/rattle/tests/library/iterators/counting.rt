// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

struct Loud(u8);

impl Drop for Loud {
    fn drop(&mut self) {
        print!("drop {} ", self.0);
    }
}

fn main() {
    let items = [3, 1, 4, 1, 5, 9, 2, 6];
    println!("{}", items.iter().filter(|item| **item % 2 == 0).count());
    println!("{} {}", items.iter().filter(|_| true).count(), items.iter().filter(|_| false).count());
    println!("{}", items[..0].iter().filter(|_| true).count());
    println!("{}", items.iter().filter(|item| **item > 1).filter(|item| **item < 6).count());

    // What was taken from either end isn't counted.
    let mut odd = items.iter().filter(|item| **item % 2 == 1);
    println!("{:?} {:?} {}", odd.next(), odd.next_back(), odd.count());

    // The predicate sees each item once and in order, and each is dropped after that.
    let mut calls = 0;
    let kept = (0..4).map(Loud).filter(|item| {
        calls += 1;
        print!("see {} ", item.0);
        calls % 2 == 0
    });
    println!("{}", kept.count());

    // It stops at the first `None`, and leaves the rest.
    let mut answers = [Some(1), Some(2), None, Some(4)].into_iter();
    let until_none = std::iter::from_fn(|| answers.next().flatten());
    println!("{} {:?}", until_none.filter(|item| *item > 1).count(), answers.next());
}
