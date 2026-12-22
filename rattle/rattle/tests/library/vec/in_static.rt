// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A static can start with an empty vector.

use std::sync::Mutex;
use std::thread;

static NUMBERS: Mutex<Vec<u32>> = Mutex::new(Vec::new());

fn note(number: u32) {
    NUMBERS.lock().push(number);
}

#[unconfined]
fn main() {
    thread::join(|| note(1), || note(2));
    let count = NUMBERS.lock().len();
    println!("{}", count);
}
