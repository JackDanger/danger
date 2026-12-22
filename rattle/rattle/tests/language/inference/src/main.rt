// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Types that only an impl or a bound gives.

#![dialect(Rust)]

use std::ops::{Add, ControlFlow, Index, Mul};
use std::task::Poll;

trait Fill<X> {
    fn fill(&self, value: X) -> u32;
}

struct Slot<X>(Option<X>);

impl<X> Fill<X> for Slot<X> {
    fn fill(&self, _: X) -> u32 {
        1
    }
}

fn fill_with_byte<F: Fill<u8>>(target: F) -> u32 {
    target.fill(0)
}

struct Percent(u8);

impl TryFrom<u8> for Percent {
    type Error = ();

    fn try_from(value: u8) -> Result<Percent, ()> {
        Ok(Percent(value))
    }
}

fn from_the_only_impl() {
    println!("{}", fill_with_byte(Slot(None)));
    println!("{}", Percent::try_from(50).is_ok());

    let (small, _): (Vec<_>, Vec<_>) = (0..5u8).partition(|it| *it < 2);
    let lent: Vec<&_> = small.iter().collect();
    println!("{}", lent.len());
}

/// A `Vec` also takes references to elements, but only if those are `Copy`.
fn from_a_type_that_is_never_copy() {
    let mut words: Vec<String> = Vec::new();
    words.extend(Some(Default::default()));
}

trait Heavy {}

impl Heavy for bool {}

struct Crate<X>(X);

impl<X: Heavy> Fill<i32> for Crate<X> {
    fn fill(&self, _: i32) -> u32 {
        32
    }
}

impl<X> Fill<u8> for Crate<X> {
    fn fill(&self, _: u8) -> u32 {
        8
    }
}

/// The number gets its default only where both impls could hold.
fn from_the_only_impl_that_holds() {
    println!("{} {}", Crate('a').fill(1), Crate(true).fill(1));
}

trait Lend<X> {
    fn lend(&self) -> &X;
}

impl<X> Lend<X> for X {
    fn lend(&self) -> &X {
        self
    }
}

fn from_a_bound<L: Lend<Percent>>(owner: L) {
    println!("{} {}", owner.lend().0, L::lend(&owner).0);
}

fn beside_a_bound<T: From<u8>>(_: T) {
    let unrelated = 300;
    println!("{}", unrelated);
}

#[derive(Clone, Copy)]
struct Meters(i32);

impl Add<&Meters> for Meters {
    type Output = Meters;

    fn add(self, other: &Meters) -> Meters {
        Meters(self.0 + other.0)
    }
}

impl Mul<i32> for Meters {
    type Output = Meters;

    fn mul(self, factor: i32) -> Meters {
        Meters(self.0 * factor)
    }
}

impl Mul<u8> for Meters {
    type Output = ();

    fn mul(self, _: u8) {}
}

impl Index<&[u8]> for Meters {
    type Output = i32;

    fn index(&self, _: &[u8]) -> &i32 {
        &self.0
    }
}

fn say(word: &str) -> usize {
    print!("{} ", word);
    0
}

fn after<X>(word: &str, value: X) -> X {
    say(word);
    value
}

fn operands() {
    let lent = &mut Meters(1);
    println!("{}", (Meters(2) + lent)[&[0, 0]]);

    // Neither product has a type until the numbers get their default.
    let area: Meters = Meters(2) * 3 * 4;
    println!("{}", area.0);

    // The late type of `step` decides which side runs first.
    let mut totals = [0u8];
    let mut by_value = |step| totals[say("place")] += after("value", step);
    by_value(1);
    let mut by_reference = |step| totals[say("place")] += after("value", step);
    by_reference(&2);
    println!("{}", totals[0]);
}

fn next_length(polled: Poll<Option<Result<u8, u8>>>) -> Poll<Result<u8, u32>> {
    match polled? {
        Poll::Ready(item) => Poll::Ready(Ok(item.ok_or(9u16)?)),
        Poll::Pending => Poll::Pending,
    }
}

fn show(polled: Poll<Result<u8, u32>>) {
    match polled {
        Poll::Ready(Ok(length)) => println!("ready {}", length),
        Poll::Ready(Err(error)) => println!("failed {}", error),
        Poll::Pending => println!("pending"),
    }
}

fn doubled(flow: ControlFlow<char, u8>) -> ControlFlow<char, u32> {
    ControlFlow::Continue(flow? as u32 * 2)
}

/// The literal is just above halfway between two `f32`s, but exactly halfway as an `f64`.
fn casts() {
    let in_block = { 1.0000000596046447753907 } as f32;
    let in_branch = if true { 1.0000000596046447753907 } else { 0.0 } as f32;
    let unwritten: f32 = 1.0000000596046447753907 as _;
    println!("{} {} {}", in_block > 1.0, in_branch > 1.0, unwritten > 1.0);
    println!("{}", ({ 3000000000 }) as u32);
}

struct Applied<X, F: Fn(X) -> u32>(F, X);

fn apply<X>(function: impl Fn(X) -> u32, value: X) -> u32 {
    function(value)
}

trait Beside<X> {
    fn beside(&self, _: &X) {}
}

impl Beside<Percent> for Percent {}

/// The impl says that one `&` comes off.
fn coerced_to_the_only_impl(percent: &Percent) {
    percent.beside(&percent);
}

fn lists() {
    let words = vec![String::from("one")];
    println!("{} {}", words == ["one"], vec![vec![1u8]] == [[2]]);
    println!("{}", vec![1u8] == []);

    let (short, long): (&[u8], &[u8]) = (&[2], &[1, 3]);
    println!("{} {}", short.cmp(long).is_gt(), words[0].eq("one"));
}

fn closures_come_last() {
    let Applied(function, value) = Applied(|it| it.count_ones(), 7u8);
    println!("{} {}", function(value), apply(|it| it.count_zeros(), 7u8));
}

fn main() {
    from_the_only_impl();
    from_the_only_impl_that_holds();
    from_a_type_that_is_never_copy();
    from_a_bound(Percent(7));
    beside_a_bound(0u16);
    operands();
    casts();
    lists();
    closures_come_last();
    coerced_to_the_only_impl(&Percent(1));

    show(next_length(Poll::Ready(Some(Ok(1)))));
    show(next_length(Poll::Ready(Some(Err(2)))));
    show(next_length(Poll::Ready(None)));
    show(next_length(Poll::Pending));
    println!("{}", matches!(doubled(ControlFlow::Continue(2)), ControlFlow::Continue(4)));
    println!("{}", matches!(doubled(ControlFlow::Break('x')), ControlFlow::Break('x')));
}
