// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Closures behind bounds, with no proof written. The status is that of the first check to fail.

#![dialect(Rust)]

fn once<T, U, F: FnOnce(T) -> U>(value: T, function: F) -> U {
    function(value)
}

fn twice<F: FnMut(u8) -> u8>(mut function: F) -> u8 {
    let first = function(1);
    function(first)
}

/// An `Fn` is an `FnMut` and an `FnOnce`, and so is a reference to one.
fn weakened<F: Fn(u8) -> u8>(function: F) -> u8 {
    twice(&function) + once(1, &function) + twice(function)
}

fn lent<F: FnMut(u8) -> u8>(mut function: F) -> u8 {
    twice(&mut function);
    once(1, function)
}

fn pick<F: Fn(&(u8, u8)) -> &u8>(function: F) -> u8 {
    let pair = (3, 4);
    *function(&pair)
}

fn pick_by<F: Fn(&(u8, u8)) -> bool>(is_first: F) -> u8 {
    pick(|pair| if is_first(pair) { &pair.0 } else { &pair.1 })
}

struct Guard<F: FnMut()>(F);

impl<F: FnMut()> Drop for Guard<F> {
    fn drop(&mut self) {
        (self.0)()
    }
}

struct Meters(u8);

impl Meters {
    fn get(&self) -> u8 {
        self.0
    }
}

trait Double {
    fn double(self) -> u8;
}

impl Double for u8 {
    fn double(self) -> u8 {
        self * 2
    }
}

fn second(pair: &(u8, u8)) -> &u8 {
    &pair.1
}

fn counts_calls() -> bool {
    let mut calls = 0u8;
    lent(|n| {
        calls += 1;
        n
    });

    // Dropping a closure drops what it owns.
    let guard = Guard(|| calls += 1);
    twice(move |n| {
        let _held = &guard;
        n
    });
    calls == 4
}

fn calls_paths() -> bool {
    let length = once(7, Meters);
    let pair = (1, 2);
    once(&length, Meters::get) == 7
        && once(2u8, Double::double) == 4
        && pick(second) == 4
        && *once(&pair, second) == 2
}

fn main() -> u8 {
    if weakened(u8::double) != 10 {
        1
    } else if !counts_calls() {
        2
    } else if !calls_paths() {
        3
    } else if pick_by(|pair| pair.0 < pair.1) != 3 {
        4
    } else {
        once(0, Some).unwrap_or(5)
    }
}
