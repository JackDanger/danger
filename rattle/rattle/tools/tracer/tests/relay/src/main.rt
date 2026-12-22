// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A program whose trace is known. `../trace_test.sh` says what that has.

#![dialect(Rust)]

use std::hint::black_box;
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::Duration;

#[unconfined]
fn main() {
    for round in 0..3u64 {
        let _zone = trace::zone("round");
        trace::label("a \"label\"");
        trace::count("laps", round);
        let it = black_box(round);
        let (sum, mixed) = spread(it, it + 1, it + 2, it + 3, it + 4, it + 5, it + 6, it + 7);
        println!("{sum} {mixed} {} {:?}", half(it as f64), triple(it));
    }
    println!("{}", descend(black_box(3000)));
    for index in 0..black_box(20_000u64) {
        black_box(next(index));
    }
    black_box(allocate(black_box(1 << 20)));
    overlap();
    let mut bytes = [0u8; 256];
    bytes[20] = 7;
    println!("{}", skip_zeros(black_box(&bytes), black_box(1)));
    hand_over();

    if std::env::args().count() > 1 {
        let _zone = trace::zone("dying");
        thread::sleep(Duration::from_millis(1));
        std::process::abort();
    }
}

/// The second zone begins before the first ends.
#[unconfined]
fn overlap() {
    let first = trace::zone("brief");
    let _second = trace::zone("lasting");
    drop(first);
    thread::sleep(Duration::from_millis(100));
}

/// A second thread waits for this one's lock, and then this one waits for it.
#[unconfined]
fn hand_over() {
    let lock = Arc::new(Mutex::new(0u64));
    let shared = Arc::clone(&lock);
    let _zone = trace::zone("first leg");
    trace::label("baton");
    black_box(offer(black_box(77)));

    let guard = lock.lock().unwrap();
    let other = thread::spawn(move || take_over(&shared));
    thread::sleep(Duration::from_millis(200));
    drop(guard);
    other.join().unwrap();
}

#[unconfined]
fn take_over(lock: &Mutex<u64>) {
    black_box(help(black_box(77)));
    let _zone = trace::zone("second leg");
    *lock.lock().unwrap() += 1;
    thread::sleep(Duration::from_millis(200));
}

/// Some of its arguments are on the stack.
#[inline(never)]
fn spread(a: u64, b: u64, c: u64, d: u64, e: u64, f: u64, g: u64, h: u64) -> (u64, u64) {
    (a + 2 * b + 3 * c + 4 * d, 5 * e + 6 * f + 7 * g + 8 * h)
}

#[inline(never)]
fn half(number: f64) -> f64 {
    number * 0.5
}

#[inline(never)]
fn triple(number: u64) -> [u64; 3] {
    [number, number + 1, number + 2]
}

#[inline(never)]
fn descend(depth: u64) -> u64 {
    if depth == 0 {
        fill_chunks();
        0
    } else {
        black_box(descend(depth - 1)) + 1
    }
}

/// `half` is too deep for a zone here, but its probe is the one that finds each chunk full.
#[inline(never)]
fn fill_chunks() {
    for index in 0..black_box(5000u64) {
        trace::count("deepest", 1);
        black_box(half(index as f64));
    }
}

#[inline(never)]
fn next(number: u64) -> u64 {
    number.wrapping_add(1)
}

#[inline(never)]
fn allocate(bytes: usize) -> usize {
    let _zone = trace::zone("allocating");
    let block: Vec<u8> = Vec::with_capacity(bytes);
    black_box(block).len()
}

#[inline(never)]
fn offer(key: u64) -> u64 {
    key ^ 1
}

#[inline(never)]
fn help(key: u64) -> u64 {
    key ^ 2
}

/// At O3 its table leads back to its first bytes, so it mustn't get a probe.
#[inline(never)]
fn skip_zeros(bytes: &[u8; 256], number: u64) -> u64 {
    let mut at = 0u8;
    loop {
        let byte = bytes[at as usize];
        at = at.wrapping_add(1);
        match byte {
            0 => {}
            1 => return number.wrapping_add(3),
            2 => return number ^ 5,
            3 => return number.wrapping_mul(at as u64),
            4 => return number >> 3,
            5 => return number | 77,
            6 => return number << 2,
            7 => return at as u64,
            8 => return number & 99,
            9 => return !number,
            _ => return 0,
        }
    }
}
