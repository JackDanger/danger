// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A thread runs a closure that borrows from a scope which it isn't part of.

use std::thread::{self, Deferred};

#[partial]
fn run_elsewhere(work: Deferred) {
    thread::spawn(move || work.run()).join();
}

#[partial]
fn add(total: &mut u32, amount: u32) {
    thread::scope(move |scope| {
        if let Ok(work) = scope.defer(move || *total = total.wrapping_add(amount)) {
            run_elsewhere(work);
        }
    });
}

#[partial]
fn set_by_drop(flag: &mut bool) {
    thread::scope(move |scope| drop(scope.defer(move || *flag = true)));
}

#[partial]
fn main() {
    let mut total = 1;
    add(&mut total, 2);
    assert!(total == 3);

    let mut has_run = false;
    set_by_drop(&mut has_run);
    assert!(has_run);
}
