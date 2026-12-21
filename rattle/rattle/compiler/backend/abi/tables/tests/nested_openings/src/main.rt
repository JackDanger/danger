// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Keeps values of 200 hidden types at once, so its last scope is inside 199 others.

trait Parent: Drop {
    fn child(&self) -> Self;

    fn age(&self) -> u32;
}

#[derive(Drop)]
struct One(u8);

#[derive(Drop)]
struct Two(u64);

impl Parent for One {
    fn child(&self) -> Self {
        One(self.0)
    }

    fn age(&self) -> u32 {
        self.0 as u32
    }
}

impl Parent for Two {
    fn child(&self) -> Self {
        Two(self.0)
    }

    fn age(&self) -> u32 {
        self.0 as u32
    }
}

macro_rules! keep {
    ($all:ident $sum:ident $($n:literal)*) => {
        $(
            let child = $all[$n % 2].child();
            $sum += child.age();
        )*
    };
}

macro_rules! keep_twenty {
    ($all:ident $sum:ident $($n:literal)*) => {
        $(keep!($all $sum $n 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19);)*
    };
}

fn ages<T: Copy + Into<u32>>(all: &[&dyn Parent; 2], start: T) -> u32 {
    let mut sum = start.into();
    keep_twenty!(all sum 0 0 0 0 0 0 0 0 0 0);
    sum + start.into()
}

fn main() {
    assert_eq!(ages(&[&One(1), &Two(2)], 5u8), 310);
    assert_eq!(ages(&[&Two(3), &One(4)], 1u16), 702);
}
