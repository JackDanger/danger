// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Pinned slices. This exits with 0, or with the number of the case that failed.

#[derive(Clone, Copy)]
struct Fixed(u8);

impl !Unpin for Fixed {}

impl Fixed {
    fn get(&pin const self) -> u8 {
        self.0
    }

    fn step(&pin mut self) {
        self.0 = self.0.wrapping_add(1);
    }
}

fn step_at(all: &pin mut [Fixed], index: usize) {
    if index < all.len() {
        all[index].step();
    }
}

fn first(all: &pin const [Fixed]) -> u8 {
    if 0 < all.len() { all[0].get() } else { 0 }
}

fn count(all: &[Fixed]) -> usize {
    all.len()
}

fn is_reborrowed(all: &pin mut [Fixed]) -> bool {
    step_at(all, 0);
    step_at(&pin mut *all, 0);
    first(all) == 3 && count(all) == 2
}

fn swap_ends(numbers: &pin mut [u8]) {
    if 2 == numbers.len() {
        numbers.swap(0, 1);
    }
}

/// Elements that are `Unpin` can be pinned anywhere, and can still move.
fn may_move() -> bool {
    let mut numbers = [1, 2, 3];
    swap_ends(&pin mut numbers[1..]);
    numbers[1] == 3
}

fn main() -> u8 {
    let mut all = [Fixed(1), Fixed(2)];
    if !is_reborrowed(&pin mut all) {
        1
    } else if first(&pin mut all) != 3 {
        2
    } else if !may_move() {
        3
    } else {
        0
    }
}
