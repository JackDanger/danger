// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A closure may outlive a type that it has from its function and never uses.

#![dialect(Rust)]

use std::fmt::Display;
use std::thread;

pub fn spawned<S: AsRef<str>>(text: S) {
    let text = text.as_ref().to_string();
    thread::spawn(move || text.chars().filter(|it| *it != ' ').count());
}

pub fn beside_a_used_type<S: AsRef<str>, T: Display + Send + 'static>(text: S, shown: T) {
    let text = text.as_ref().to_string();
    thread::spawn(move || format!("{text}{shown}"));
}

pub fn beside_an_associated_type<I: IntoIterator>(all: I)
where
    I::Item: AsRef<str>,
{
    let all: Vec<_> = all.into_iter().map(|it| it.as_ref().len()).collect();
    thread::spawn(move || all.len());
}

pub fn as_a_pointer<S: AsRef<str>>(_: S) -> fn(u8) -> u8 {
    |it| it
}

fn boxed<'a, F: Fn() -> u8 + 'a>(make: F) -> Box<dyn Fn() -> u8 + 'a> {
    Box::new(make)
}

pub fn for_a_borrow<'a, S>(_: S, number: &'a u8) -> Box<dyn Fn() -> u8 + 'a> {
    boxed(move || *number)
}

/// A future's type has the lifetime of each type around it.
pub async fn beside_futures<S: AsRef<str>>(_: S) -> u8 {
    let make = || async { 1 };
    let future = make();
    (move || future)().await
}

/// It uses `T` only through a bound.
pub fn by_a_result<'a, T: 'a>(make: impl Fn() -> &'a T) {
    (|| {
        make();
    })()
}

fn estimate(items: impl Iterator) -> usize {
    items.size_hint().0
}

pub fn by_a_callee<T>(items: impl Iterator<Item = T>) -> usize {
    (move || estimate(items))()
}

pub trait Store {
    async fn get(&self) -> u8;
}

pub fn beside_a_family(_: &impl Store) {
    thread::spawn(|| 1);
}

/// The unused type's lifetime comes before another's.
pub fn before_a_used_type<S: AsRef<str>, T: AsRef<str>>(_: S, mut text: T) -> usize {
    (|| (&mut text).as_ref().len())()
}

pub fn inside_another<'a, T>(_: &'a T) {
    let inner = || None::<&'a T>;
    (|| {
        inner();
    })();
    thread::scope(|scope| {
        scope.spawn(|| 1);
    })
}

fn boxed_items<'a, I: Iterator + 'a>(items: I) -> Box<dyn Iterator<Item = I::Item> + 'a> {
    Box::new(items)
}

/// Only its signature has `T`.
pub fn in_its_result<'a, T: 'a>() -> Box<dyn Iterator<Item = Option<T>> + 'a> {
    boxed_items((0..3u8).map(|_| None))
}

fn lent<F: Fn() -> u8>(make: &F) -> &F {
    make
}

pub trait Counted: AsRef<str> {
    fn count() -> u8;
}

pub fn by_a_bound_alone<T: Counted>() -> u8 {
    lent(&|| T::count())()
}

pub fn beside_an_allocator<A: std::alloc::Allocator>() -> u8 {
    lent(&|| 1)()
}
