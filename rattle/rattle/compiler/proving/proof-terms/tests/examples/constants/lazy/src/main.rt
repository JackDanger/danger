// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Statics that hold a cell and a pointer to an unconfined function.

#![dialect(Rust)]

use std::sync::atomic::{AtomicU32, Ordering};
use std::sync::{LazyLock, Mutex};

static START: LazyLock<u8> = LazyLock::new(|| 20);

static STEPS: LazyLock<Vec<fn(u8) -> u8>> = LazyLock::new(steps);

static LOG: LazyLock<Mutex<Vec<u8>>> = LazyLock::new(|| Mutex::new(vec![*START]));

static BYTES: LazyLock<Vec<u8>> = LazyLock::new(Vec::new);

static SIZES: LazyLock<Mutex<Vec<(u8, String)>>> = LazyLock::new(Default::default);

fn by_generic_functions() -> bool {
    BYTES.is_empty() && SIZES.lock().unwrap().is_empty()
}

struct Counted {
    calls: AtomicU32,
    read: fn(&u8) -> u8,
    steps: [fn(u8) -> u8; 2],
}

static COUNTED: Counted = Counted {
    calls: AtomicU32::new(0),
    read: |number| *number,
    steps: [next; 2],
};

struct Hook<T> {
    run: fn(T) -> T,
}

static HOOKS: Mutex<(Hook<u8>, Hook<bool>)> = Mutex::new((
    Hook { run: next },
    Hook { run: |it| !it },
));

/// These differ only in their lifetimes.
static LENGTHS: Mutex<(fn(&'static str) -> usize, fn(&str) -> usize)> = Mutex::new((
    length, length,
));

fn length(text: &str) -> usize {
    text.len()
}

fn under_locks(text: &str) -> (bool, usize) {
    let negate = HOOKS.lock().unwrap().1.run;
    let measure = LENGTHS.lock().unwrap().1;
    (negate(true), measure(text))
}

fn steps() -> Vec<fn(u8) -> u8> {
    vec![double]
}

fn double(number: u8) -> u8 {
    2 * number
}

fn next(number: u8) -> u8 {
    number + 1
}

fn main() -> u8 {
    LOG.lock().unwrap().push(1);
    COUNTED.calls.fetch_add(1, Ordering::Relaxed);

    let doubled = STEPS[0]((COUNTED.read)(&START));
    COUNTED.steps[1](COUNTED.steps[0](doubled))
}
