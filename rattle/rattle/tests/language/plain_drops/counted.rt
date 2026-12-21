// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

//! A buffer skips its elements' drops only if they do nothing, however it learned of their `Drop`.

use std::fmt::Debug;
use std::future::Future;
use std::mem::needs_drop;
use std::pin::pin;
use std::task::{Context, Poll, Waker};

#[derive(Debug)]
struct Loud(u8);

impl Drop for Loud {
    fn drop(&mut self) {
        println!("dropped {}", self.0);
    }
}

#[derive(Clone, Copy, Debug)]
struct Point(u8, u16);

#[derive(Debug)]
struct Holder<T>(T);

struct Next<I: Iterator>(I::Item);

struct Nested<I: Iterator>(Holder<I::Item>, Next<I>);

fn first_twice<I: Iterator>(mut items: I) -> usize {
    let mut all = Vec::new();
    while let (Some(first), Some(second)) = (items.next(), items.next()) {
        all.push(Nested::<I>(Holder(first), Next(second)));
    }
    shorten(all)
}

const IS_PLAIN: bool = !needs_drop::<(u8, [Point; 3])>();
const IS_LOUD: bool = needs_drop::<Option<Loud>>();

fn shorten<T>(mut all: Vec<T>) -> usize {
    all.truncate(1);
    println!("shortened {}", needs_drop::<T>());
    all.len()
}

trait Sink {
    fn take<T>(&self, all: Vec<T>) -> usize;

    fn take_both<T, U>(&self, first: Vec<T>, second: Vec<U>) -> usize {
        self.take(first) + self.take(second)
    }
}

struct Shortener;

impl Sink for Shortener {
    fn take<T>(&self, all: Vec<T>) -> usize {
        shorten(all)
    }
}

fn through<S: Sink, T>(sink: &S, all: Vec<T>) -> usize {
    sink.take(all)
}

fn hidden<T: Debug>(value: T) -> impl Debug {
    value
}

fn closures<F: Fn(u8) -> u8>(first: F, second: F) -> usize {
    shorten(vec![first, second])
}

fn make(held: Option<Loud>) -> impl Fn(u8) -> u8 {
    move |x| if held.is_some() { x } else { 0 }
}

async fn later<T>(all: Vec<T>) -> usize {
    shorten(all)
}

fn run<F: Future>(future: F) -> Option<F::Output> {
    match pin!(future).poll(&mut Context::from_waker(Waker::noop())) {
        Poll::Ready(value) => Some(value),
        Poll::Pending => None,
    }
}

/// A program's own function of this name is the only one that it sees.
trait Quiet {
    fn drops_nothing() -> u8;
}

impl Quiet for Loud {
    fn drops_nothing() -> u8 {
        7
    }
}

impl Quiet for u8 {
    fn drops_nothing() -> u8 {
        8
    }
}

fn ask<T: Quiet>(_value: T) -> u8 {
    T::drops_nothing()
}

fn main() {
    println!("{IS_PLAIN} {IS_LOUD}");
    println!("{} {} {}", needs_drop::<u8>(), needs_drop::<&Loud>(), needs_drop::<*mut Loud>());
    println!("{} {} {}", needs_drop::<Point>(), needs_drop::<[u64; 9]>(), needs_drop::<fn(Loud)>());
    println!("{} {} {}", needs_drop::<Loud>(), needs_drop::<String>(), needs_drop::<Box<u8>>());
    println!("{} {} {}", needs_drop::<(u8, Loud)>(), needs_drop::<[Loud; 2]>(), needs_drop::<Holder<Loud>>());
    println!("{} {}", needs_drop::<Box<dyn Debug>>(), needs_drop::<Vec<u8>>());

    println!("{}", shorten(vec![1u8, 2, 3]));
    println!("{}", shorten(vec![Point(1, 2), Point(3, 4)]));
    println!("{}", shorten(vec![Loud(1), Loud(2), Loud(3)]));
    println!("{}", shorten(vec![(0u8, Loud(4)), (0, Loud(5))]));
    println!("{}", shorten(vec![[Loud(6)], [Loud(7)]]));
    println!("{}", shorten(vec![Holder(Loud(8)), Holder(Loud(9))]));
    println!("{}", shorten(vec![Box::new(Loud(10)), Box::new(Loud(11))]));
    let objects: Vec<Box<dyn Debug>> = vec![Box::new(Loud(12)), Box::new(1u8), Box::new(Loud(13))];
    println!("{}", shorten(objects));

    println!("{}", through(&Shortener, vec![Loud(14), Loud(15)]));
    println!("{}", Shortener.take_both(vec![1u16, 2], vec![Loud(16), Loud(17)]));
    println!("{}", shorten(vec![hidden(Loud(18)), hidden(Loud(19))]));
    println!("{}", shorten(vec![hidden(1u8), hidden(2u8)]));
    println!("{}", closures(make(Some(Loud(20))), make(Some(Loud(21)))));
    println!("{:?}", run(later(vec![Loud(22), Loud(23)])));
    println!("{}", shorten(vec![later(vec![Loud(24)]), later(vec![Loud(25)])]));

    println!("{}", first_twice((26..30).map(Loud)));

    let mut text = String::from("plain");
    text.clear();
    println!("{text:?} {} {} {}", ask(1u8), Loud::drops_nothing(), u8::drops_nothing());
}
