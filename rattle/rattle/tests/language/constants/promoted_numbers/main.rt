// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A borrow of numbers that are computed from constants can be `'static`.

#![dialect(Rust)]

const BYTES: [u8; 3] = [1, 2, 3];
const PAIRS: [(u8, u16); 2] = [(1, 10), (2, 20)];
const LAST: usize = 2;

fn sum() -> &'static i32 {
    &(1 + 2 * -6 / -2)
}

fn flags() -> &'static [u8] {
    &[1 << 2, 8 | 1, !0, BYTES[1] + 1]
}

fn element() -> &'static u8 {
    &BYTES[LAST]
}

fn chosen(index: usize) -> (&'static u8, &'static u16) {
    (&[7, 8][index], &PAIRS[index].1)
}

fn part() -> &'static u16 {
    &PAIRS[1].1
}

fn mixed() -> &'static (bool, u64, f32, i8) {
    &(1 < 2, 7u8 as u64 / 2, 1.5 * 2.0, -(3 - 1))
}

/// A fault in code that never runs is no error, if the function needs only its names promoted.
fn beside_a_fault() -> &'static [u8; 3] {
    if LAST > 2 {
        println!("{}", &(LAST - 3));
    }
    &BYTES
}

/// Nor is it if the operators that have to be promoted are elsewhere.
fn between_operators() -> [&'static [usize]; 2] {
    let first = [LAST - 1].as_slice();
    if LAST > 2 {
        println!("{} {} {}", LAST - 3, 8 / (LAST - 2), BYTES[LAST + 1] + 1);
    }
    [first, &[1 << 2, 8 / LAST]]
}

fn main() {
    println!("{:?}", beside_a_fault());
    println!("{} {:?}", sum(), flags());
    println!("{} {} {:?}", element(), part(), mixed());
    println!("{:?}", chosen(1));
    println!("{:?}", between_operators());
}
