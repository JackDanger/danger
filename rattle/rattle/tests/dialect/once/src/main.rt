// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Calling an `FnOnce`, by value and through a `dyn`. Each value prints its number when it is dropped.

#![dialect(Rust)]

struct Noisy(u8);

impl Drop for Noisy {
    fn drop(&mut self) {
        println!("drop {}", self.0);
    }
}

fn used_up(it: Noisy) -> u8 {
    it.0
}

fn double(x: u8) -> u8 {
    x.wrapping_mul(2)
}

fn direct<F: FnOnce(u8) -> u8>(work: F, stop: bool) -> u8 {
    let _local = Noisy(0);
    work(if stop { return 0 } else { 16 })
}

fn boxed(work: Box<dyn FnOnce(u8) -> u8>) {
    println!("{}", work(16));
}

fn hide<F: FnOnce(&mut u8) + 'static>(work: F) -> Box<dyn FnOnce(&mut u8)> {
    Box::new(work)
}

trait Task: FnOnce(u8) -> u8 {}

impl<F: FnOnce(u8) -> u8> Task for F {}

fn by_value() {
    let (one, two, pointer): (Noisy, Noisy, fn(u8) -> u8) = (Noisy(1), Noisy(2), double);
    println!("{}", direct(move |x| used_up(one) ^ x, false));
    println!("{}", direct(move |x| used_up(two) ^ x, true));
    println!("{}", direct(pointer, false));
}

fn in_boxes() {
    let (three, four, large) = (Noisy(3), Noisy(4), [7u8; 300]);
    boxed(Box::new(move |x| used_up(three) ^ x));
    boxed(Box::new(move |x| large[299] ^ x));
    boxed(Box::new(|x| x));

    let pointer: fn(u8) -> u8 = double;
    boxed(Box::new(pointer));

    let never_called: Box<dyn FnOnce() -> u8> = Box::new(move || used_up(four));
    drop(never_called);
}

fn with_borrows() {
    let (five, mut seen) = (Noisy(5), 0u8);
    hide(move |out| *out = used_up(five))(&mut seen);

    let same: Box<dyn for<'a> FnOnce(&'a u8) -> &'a u8> = Box::new(|x| x);
    println!("{}", same(&seen));
}

fn as_a_supertrait() {
    let six = Noisy(6);
    let task: Box<dyn Task> = Box::new(move |x: u8| used_up(six) ^ x);
    println!("{}", task(16));
}

fn main() {
    by_value();
    in_boxes();
    with_borrows();
    as_a_supertrait();
}
