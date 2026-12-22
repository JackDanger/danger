// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Bounds that a header leaves out, or meets by an impl. The exit status is the first check that fails.

#![dialect(Rust)]

use std::cell::UnsafeCell;
use std::iter::{Peekable, Rev, Take};
use std::ops::{Neg, Range};

type Opposite<T> = <T as Neg>::Output;
type Lookahead<I> = Peekable<Take<I>>;
type Cursor<'a, T> = Peekable<std::slice::Iter<'a, T>>;

fn negated<T: Neg>(value: T) -> Opposite<T> {
    -value
}

struct Countdown {
    numbers: Lookahead<Rev<Range<u8>>>,
}

struct Same<I>(I);

impl<I: Iterator> Iterator for Same<I> {
    type Item = I::Item;

    fn next(&mut self) -> Option<I::Item> {
        self.0.next()
    }
}

fn first<T, I: Iterator<Item = T>>(mut items: Peekable<Same<I>>) -> Option<T> {
    items.next()
}

fn doubled<I: Iterator>(item: &I::Item) -> [I::Item; 2]
where
    <Same<I> as Iterator>::Item: Clone,
{
    [item.clone(), item.clone()]
}

trait Skipping: Iterator {
    fn second(&mut self) -> Option<Self::Item> {
        self.next();
        self.next()
    }

    fn lend<'a>(&self, other: &'a u8) -> &'a u8
    where
        Self: 'a,
    {
        other
    }
}

impl<I: Iterator> Skipping for I {}

trait Plant: Copy {
    type Seed;
    type Packet: Bag<Self>;
}

trait Bag<P: Plant> {
    fn open(self) -> P::Seed;
}

#[derive(Clone, Copy)]
struct Oak;

impl Plant for Oak {
    type Seed = u8;
    type Packet = u8;
}

impl Bag<Oak> for u8 {
    fn open(self) -> u8 {
        self
    }
}

fn sow<P: Plant, B: Bag<P>>(bag: B) -> P::Seed {
    bag.open()
}

fn sow_packet<P: Plant>(packet: P::Packet) -> P::Seed {
    sow::<P, P::Packet>(packet)
}

mod near {
    pub trait Near {
        fn distance(&self) -> usize {
            1
        }
    }

    impl<T> Near for T {}
}

trait Far {
    fn distance(&self) -> usize {
        10
    }
}

impl<T> Far for T {}

trait Measure {
    fn measure<A: near::Near, I: Iterator>(&self, start: A, items: I) -> usize;
}

impl Measure for Oak {
    fn measure<A, I: Iterator>(&self, start: A, items: I) -> usize {
        start.distance() + items.count()
    }
}

struct Signed<T>(T);

impl<T: Neg<Output = T>> Neg for Signed<T> {
    type Output = Self;

    fn neg(self) -> Self {
        Signed(-self.0)
    }
}

fn flipped<T>(value: Signed<T>) -> T
where
    Signed<T>: Neg<Output = Signed<T>>,
{
    (-value).0
}

struct Unread<T>(UnsafeCell<T>);

unsafe impl<T: Send> Sync for Unread<T> {}

struct Holder(Unread<u8>);

fn is_absent<T: Sync>(value: Option<T>) -> bool {
    value.is_none()
}

trait Codec {
    type In;
    type Out;

    fn apply(&self, input: Self::In) -> Self::Out;
}

impl Codec for u8 {
    type In = u8;
    type Out = u8;

    fn apply(&self, input: u8) -> u8 {
        input + *self
    }
}

fn twice<C: Codec<Out = <C as Codec>::In>>(codec: &C, input: C::In) -> C::In {
    codec.apply(codec.apply(input))
}

struct Twice<C>(C);

impl<C: Codec> Codec for Twice<C>
where
    C: Codec<Out = <C as Codec>::In>,
{
    type In = C::In;
    type Out = C::Out;

    fn apply(&self, input: C::In) -> C::Out {
        twice::<C>(&self.0, input)
    }
}

// Each of these meets the bounds on its traits' parameters.

trait Failure<I: Iterator> {}

trait Reader<I: Iterator<Item = u8>, E: Failure<I>> {}

fn reads<I: Iterator<Item = u8>, E: Failure<I>, R: Reader<I, E>>() {}

trait Sink<I: Iterator<Item = T>, T> {}

trait Drain<I: Iterator>: Sink<I, I::Item> {}

trait Weighed {
    fn weight(&self) -> u8;
}

trait Shipped {
    fn cost(&self) -> u8;
}

struct Parcel<'a, I: Iterator>(&'a u8, I);

impl Weighed for Parcel<'_, Range<u8>> {
    fn weight(&self) -> u8 {
        *self.0 + self.1.end
    }
}

/// Its `Self` elides a lifetime, and needs a later bound.
impl<I> Shipped for Parcel<'_, I>
where
    Self: Weighed,
    I: Iterator,
{
    fn cost(&self) -> u8 {
        2 * self.weight()
    }
}

trait Sorted {
    type Ahead;
    type Items;
    type Key;
}

/// Each type names a later one.
impl Sorted for u8 {
    type Ahead = Peekable<Self::Items>;
    type Items = Range<<Self as Sorted>::Key>;
    type Key = u8;
}

fn front(mut ahead: <u8 as Sorted>::Ahead) -> Option<u8> {
    ahead.next()
}

/// The trait says that its iterator has the same `Item`.
fn as_byte<T: IntoIterator<Item = u8>>(item: <T::IntoIter as Iterator>::Item) -> u8 {
    item
}

fn main() -> u8 {
    let mut countdown = Countdown {
        numbers: (0..9u8).rev().take(2).peekable(),
    };

    let checks = [
        negated(3i8) == -3,
        countdown.numbers.next() == Some(8),
        first(Same(4..6u8).peekable()) == Some(4),
        doubled::<Range<u8>>(&2)[1] == 2,
        (4..6u8).second() == Some(5) && *(0..1u8).lend(&7) == 7,
        sow_packet::<Oak>(6) == 6,
        Oak.measure(0u8, 0..3u8) == 13,
        flipped(Signed(2i8)) == -2,
        is_absent::<Holder>(None),
        twice(&Twice(2u8), 1) == 9,
        Parcel(&1, 0..2u8).cost() == 6,
        front((3..5).peekable()) == Some(3),
        as_byte::<Vec<u8>>(4) == 4,
    ];

    for index in 0..checks.len() {
        if !checks[index] {
            return index as u8 + 1;
        }
    }
    0
}
