// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Clones and fills that are copies, beside those that have to call `clone`.

use std::cell::Cell;
use std::collections::VecDeque;

trait Total {
    fn total(&self) -> usize;
}

impl<const N: usize> Total for [u8; N] {
    fn total(&self) -> usize {
        self.iter().map(|&it| it as usize).sum()
    }
}

fn long() -> impl Clone + Drop + Total {
    [1u8; 4096]
}

fn short() -> impl Clone + Drop + Total {
    [2u8; 3]
}

/// It could be copied, but its clones differ.
#[derive(Copy)]
struct Aging(u8);

impl Clone for Aging {
    fn clone(&self) -> Self {
        Aging(self.0 + 1)
    }
}

struct Counted<'a>(&'a Cell<usize>);

impl Clone for Counted<'_> {
    fn clone(&self) -> Self {
        Counted(self.0)
    }
}

impl Drop for Counted<'_> {
    fn drop(&mut self) {
        self.0.set(self.0.get() + 1);
    }
}

fn filled<T: Clone + Drop>(len: usize, old: T, new: T) -> Vec<T> {
    let mut all = Vec::new();
    all.resize(len, old);
    all.fill(new);
    all
}

fn sum(words: &[u32]) -> u64 {
    words.iter().map(|&it| it as u64).sum()
}

fn main() {
    println!("{} {}", long().clone().total(), short().clone().total());

    for len in [0, 1, 15, 16, 17, 33, 5000] {
        let words = filled(len, 1u32, 3);
        let mut others = vec![9u32; len];
        others.clone_from_slice(&words);
        others.extend_from_slice(&words);
        let mut queue = VecDeque::new();
        queue.resize(len, 2u32);
        println!("{} {} {}", sum(&words.clone()), sum(&others), queue.iter().sum::<u32>());
    }

    let aged = filled(20, Aging(0), Aging(5));
    println!("{} {} {}", aged[0].0, aged[19].0, aged.clone()[19].0);
    println!("{}", filled(40, (), ()).clone().len());

    let drops = Cell::new(0);
    drop(filled(20, Counted(&drops), Counted(&drops)));
    println!("{}", drops.get());
}
