// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Pointers to functions of over 16 parameters.

use crate::{Noisy, sum};
use sizes::{Pointer, call, call_pointer, pointer_to_last};

type Picks = for<'a> fn(u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, &'a str, &'a str) -> &'a str;

static IN_STATIC: Pointer = sum;

const IN_CONSTANT: Pointer = |_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, last| last + 1;

struct Held<F: Fn(u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8) -> u8>(F);

trait Length {
    fn length(&self) -> u8;
}

impl Length for fn(u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, (u8, u8)) -> u8 {
    fn length(&self) -> u8 {
        17
    }
}

impl Length for Pointer {
    fn length(&self) -> u8 {
        18
    }
}

fn ends_in_pair(_a0: u8, _a1: u8, _a2: u8, _a3: u8, _a4: u8, _a5: u8, _a6: u8, _a7: u8, _a8: u8, _a9: u8, _a10: u8, _a11: u8, _a12: u8, _a13: u8, _a14: u8, _a15: u8, pair: (u8, u8)) -> u8 {
    pair.1
}

fn longer<'a>(_a0: u8, _a1: u8, _a2: u8, _a3: u8, _a4: u8, _a5: u8, _a6: u8, _a7: u8, _a8: u8, _a9: u8, _a10: u8, _a11: u8, _a12: u8, _a13: u8, _a14: u8, _a15: u8, left: &'a str, right: &'a str) -> &'a str {
    if left.len() > right.len() { left } else { right }
}

fn generic<T>(_a0: u8, _a1: u8, _a2: u8, _a3: u8, _a4: u8, _a5: u8, _a6: u8, _a7: u8, _a8: u8, _a9: u8, _a10: u8, _a11: u8, _a12: u8, _a13: u8, _a14: u8, _a15: u8, _a16: u8, _a17: u8, _a18: u8, _a19: u8, _a20: u8, _a21: u8, _a22: u8, _a23: u8, _a24: u8, _a25: u8, _a26: u8, _a27: u8, _a28: u8, _a29: u8, _a30: u8, _a31: u8, _a32: u8, last: T) -> T {
    last
}

unsafe fn risky(_a0: u8, _a1: u8, _a2: u8, _a3: u8, _a4: u8, _a5: u8, _a6: u8, _a7: u8, _a8: u8, _a9: u8, _a10: u8, _a11: u8, _a12: u8, _a13: u8, _a14: u8, _a15: u8, last: u8) -> u8 {
    last
}

fn pushes(_a0: u8, _a1: u8, _a2: u8, _a3: u8, _a4: u8, _a5: u8, _a6: u8, _a7: u8, _a8: u8, _a9: u8, _a10: u8, _a11: u8, _a12: u8, _a13: u8, _a14: u8, _a15: u8, list: &mut Vec<usize>, item: usize) {
    list.push(item);
}

fn drops(_a0: u8, _a1: u8, _a2: u8, _a3: u8, _a4: u8, _a5: u8, _a6: u8, _a7: u8, _a8: u8, _a9: u8, _a10: u8, _a11: u8, _a12: u8, _a13: u8, _a14: u8, _x: Noisy, _y: Noisy, _z: Noisy) {}

pub fn all() {
    let pointer: Pointer = sum;
    let object: &dyn Fn(u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8) -> u8 = &pointer;
    let Held(held) = Held(pointer);
    println!("{} {} {}", call(pointer), object(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17), call(held));
    println!("{} {} {}", call_pointer(IN_STATIC), call_pointer(IN_CONSTANT), call(pointer_to_last()));

    let mut either = sum;
    either = if call(either) == 0 { sum } else { pointer_to_last() };
    let list = [sum, either, |_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _| 1];
    println!("{:?} {} {}", list.map(call_pointer), ends_in_pair.length(), sum.length());

    let (pick, text): (Picks, _) = (longer, String::from("long"));
    let (by_pair, of_text, named) = (ends_in_pair, generic::<&str>, risky);
    let made_unsafe: unsafe fn(u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8) -> u8 = sum;
    println!("{} {}", pick(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, &text, "abc"), by_pair(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, (16, 17)));
    println!("{}", of_text(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, &text));
    unsafe { println!("{} {}", named(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16), made_unsafe(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17)) };

    let (push, mut items) = (pushes, vec![5]);
    let lent = &mut items;
    push(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, lent, lent.len());
    let dropping = drops;
    dropping(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, Noisy(1), Noisy(2), Noisy(3));
    println!("{items:?}");
}
