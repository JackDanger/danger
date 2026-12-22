// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A type that holds the `Drop` of a `Copy` aggregate is the same by each route. The interpreter checks that.

trait Source {
    type Item;
}

#[derive(Drop)]
struct Once<T>(T);

impl<T: Drop> Source for Once<T> {
    type Item = T;
}

#[derive(Drop)]
struct Repeat<T>(T);

impl<T: Clone> Source for Repeat<T> {
    type Item = T;
}

#[derive(Drop)]
struct Started<S: Source>(S);

trait Maker {
    type Made: Drop;

    fn make() -> Self::Made;
}

impl Maker for u8 {
    type Made = (u8, u16);

    fn make() -> (u8, u16) {
        (1, 2)
    }
}

fn of_associated_type<M: Maker>() -> Started<Once<M::Made>> {
    Started(Once(M::make()))
}

trait Counted: Clone + Drop {
    fn count(&self) -> u8;
}

impl Counted for [u8; 2] {
    fn count(&self) -> u8 {
        2
    }
}

impl Counted for Option<(u8, u8)> {
    fn count(&self) -> u8 {
        1
    }
}

fn once<T: Counted>(value: T) -> Started<Once<T>> {
    Started(Once(value))
}

fn repeat<T: Counted>(value: T) -> Started<Repeat<T>> {
    Started(Repeat(value))
}

fn returned_array() -> impl Counted {
    [1u8, 2]
}

fn returned_option() -> impl Counted {
    Some((1u8, 2u8))
}

trait Lender {
    fn lend() -> impl Counted;
}

impl Lender for u8 {
    fn lend() -> impl Counted {
        Some((1u8, 2u8))
    }
}

fn lent<L: Lender>() -> impl Counted {
    L::lend()
}

fn returned_twice() -> impl Drop {
    Started(Once(lent::<u8>()))
}

fn start<T: Copy>(value: T) -> Started<Once<T>> {
    Started(Once(value))
}

fn finish<T: Copy>(started: Started<Once<T>>) -> T {
    let Started(Once(value)) = started;
    value
}

fn main() -> u8 {
    let Started(Once((first, _))) = of_associated_type::<u8>();
    let Started(Once(by_supertrait)) = once([1u8, 2]);
    let Started(Repeat(array)) = repeat(returned_array());
    let Started(Once(option)) = once(returned_option());
    returned_twice();

    let counts = by_supertrait.count() + array.count() + option.count();
    let copied = finish(start((3u8, 4u8))).0 + finish(start([5u8]))[0];
    if first == 1 && counts == 5 && copied == 8 { 0 } else { 1 }
}
