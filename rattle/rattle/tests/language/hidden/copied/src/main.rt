// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A type that holds a parameter's `Drop` by `Copy` keeps it at an aggregate, in proofs too.

trait Source {}

#[derive(Drop)]
struct Once<T>(T);

impl<T: Drop> Source for Once<T> {}

#[derive(Drop)]
struct Started<S: Source>(S);

fn start<T: Copy>(value: T) -> Started<Once<T>> {
    Started(Once(value))
}

fn finish<T: Copy>(started: Started<Once<T>>) -> T {
    let Started(Once(value)) = started;
    value
}

fn around<T: Copy>(value: T) -> (T, [T; 2]) {
    finish(start((value, [value, value])))
}

fn main() -> u8 {
    let (first, _) = finish(start((3u8, 4u16)));
    let [only] = finish(start([5u8]));
    let (single,) = finish(start((6u8,)));
    let (seventh, _) = around(7u8);
    if first == 3 && only == 5 && single == 6 && seventh == 7 { 0 } else { 1 }
}
