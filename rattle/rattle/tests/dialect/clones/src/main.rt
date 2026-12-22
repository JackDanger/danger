// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A `Copy` bound brings the type's own `clone`, and a closure clones what it captures. The status is the
//! first check that fails, or 0.

#![dialect(Rust)]

#[derive(Copy)]
struct Marked(bool);

impl Clone for Marked {
    fn clone(&self) -> Marked {
        Marked(true)
    }
}

fn by_bound<T: Copy>(value: &T) -> T {
    value.clone()
}

fn by_where<T>(value: &Option<T>) -> Option<T>
where
    Option<T>: Copy,
{
    value.clone()
}

trait Plain: Copy {
    fn is_marked(&self) -> bool;
}

impl Plain for Marked {
    fn is_marked(&self) -> bool {
        self.0
    }
}

fn by_supertrait<T: Plain>(value: &T) -> T {
    value.clone()
}

trait Source {
    type Value: Copy;
}

impl Source for u8 {
    type Value = Marked;
}

fn by_associated_type<S: Source>(value: &S::Value) -> S::Value {
    value.clone()
}

struct Holder<T>(T);

impl<T: Copy> Holder<T> {
    fn by_impl(&self) -> T {
        self.0.clone()
    }
}

trait Doubles: Clone {
    fn by_default_method(&self) -> Self {
        self.clone()
    }
}

impl<T: Copy> Doubles for T {}

mod plain {
    #![dialect(Rattle)]

    pub fn by_bound<T: Copy>(value: &T) -> T {
        value.clone()
    }

    pub trait Copies {
        fn copy<T: Copy, U: Drop>(value: &T, other: U) -> T;
    }
}

impl plain::Copies for Marked {
    fn copy<T: Copy, U>(value: &T, _other: U) -> T {
        value.clone()
    }
}

#[derive(Clone)]
struct Derived(bool);

#[derive(Clone, Copy)]
struct Beside<T>(T, Marked);

#[derive(Clone)]
struct Around(Marked);

impl Copy for Around {}

fn by_closure(value: Derived) -> bool {
    let first = move || value;
    first.clone()().0
}

fn by_cycle(range: core::ops::Range<u8>) -> bool {
    (0..2).map(move |it| range.contains(&it)).cycle().nth(3) == Some(true)
}

fn by_field(value: Beside<u8>) -> bool {
    let first = move || value;
    first.clone()().1.0 && [value].clone()[0].1.0
}

fn by_held_closure(value: Marked) -> bool {
    let inner = Some(move || value);
    let outer = move || inner.unwrap()();
    outer.clone()().0
}

fn main() -> u8 {
    let original = Marked(false);
    let results = [
        by_bound(&original).0,
        matches!(by_where(&Some(original)), Some(Marked(true))),
        by_supertrait(&original).is_marked(),
        by_associated_type::<u8>(&original).0,
        original.by_default_method().0,
        Holder(original).by_impl().0,
        <Marked as plain::Copies>::copy(&original, 0u8).0,
        (move || { original }).clone()().0,
        plain::by_bound(&original).0,
        by_closure(Derived(true)),
        by_cycle(1..2),
        by_field(Beside(0, original)),
        [Around(original)].clone()[0].0.0,
        by_held_closure(original),
        [move || original].clone()[0]().0,
    ];
    for index in 0..results.len() {
        if !results[index] {
            return index as u8 + 1;
        }
    }
    0
}
