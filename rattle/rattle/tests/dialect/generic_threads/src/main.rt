// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Generic code whose bounds run on scoped threads, with no `proofs/`.

#![dialect(Rust)]

use std::lang::rust::native::thread;

fn elsewhere<F: FnOnce() + Send>(work: F) {
    thread::scope(|scope| {
        scope.spawn(work);
    });
}

/// `change` is only `Sync`, and an inner closure starts each thread.
fn change_all<T: Send, F: Fn(&mut T) + Sync>(items: &mut [T], change: &F) {
    thread::scope(|scope| {
        items.iter_mut().for_each(|item| {
            scope.spawn(move || change(item));
        });
    });
}

/// The thread owns both the function and its argument.
fn hand_over<T: Send, F: FnOnce(T) + Send>(item: T, take: F) {
    thread::scope(|scope| {
        scope.spawn(move || take(item));
    });
}

fn main() -> u8 {
    let mut numbers = [0, 20];
    elsewhere(|| numbers[0] = 1);
    change_all(&mut numbers, &|number: &mut u8| *number *= 2);
    hand_over(2, |number: u8| numbers[0] = number);
    numbers[0] + numbers[1]
}
