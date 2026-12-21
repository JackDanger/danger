// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Each way to use a named impl. It aborts if one runs another impl.

use core::cmp::Ordering;
use core::ops::Range;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct Point {
    x: u8,
    y: u8,
}

/// It comes before `LOW` by default, and after it by `ByY`.
const LEFT: Point = Point { x: 1, y: 9 };
const LOW: Point = Point { x: 2, y: 3 };

impl PartialOrd for Point as ByY {
    fn partial_cmp(&self, other: &Point) -> Option<Ordering> {
        Some(Self::cmp(self, other))
    }
}

impl Ord for Point as ByY {
    fn cmp(&self, other: &Point) -> Ordering {
        self.y.cmp(&other.y)
    }
}

impl<T: PartialOrd> PartialOrd for T as Reversed {
    fn partial_cmp(&self, other: &T) -> Option<Ordering> {
        other.partial_cmp(self)
    }
}

impl<T: Ord> Ord for T as Reversed {
    fn cmp(&self, other: &T) -> Ordering {
        other.cmp(self)
    }
}

fn check(holds: bool) {
    if !holds {
        abort();
    }
}

fn is_less<T: Ord + Copy>(a: T, b: T) -> bool {
    a < b
}

fn is_less_in_option<T: Ord + Copy>(a: T, b: T) -> bool {
    is_less(Some(a), Some(b))
}

fn written() {
    check(ByY::cmp(&LEFT, &LOW).is_gt() && <ByY as PartialOrd>::lt(&LOW, &LEFT));
    check(is_less(LEFT, LOW) && is_less::<ByY>(LOW, LEFT));
    check(is_less::<Reversed<Point>>(LOW, LEFT) && is_less::<Reversed<ByY>>(LEFT, LOW));
    check(is_less_in_option(LEFT, LOW) && is_less_in_option::<ByY>(LOW, LEFT));
}

#[derive(Clone, Copy)]
#[keyed_by(Ord)]
struct Least<T: Ord>(Option<T>);

impl<T: Ord + Copy> Least<T> {
    fn offer(&mut self, value: T) {
        if !matches!(self.0, Some(least) if least < value) {
            self.0 = Some(value);
        }
    }
}

/// Only the last line says which order this is.
fn inferred() -> Least<ByY> {
    let mut least = Least(None);
    least.offer(LEFT);
    least.offer(LOW);
    least
}

mod imported {
    use super::{ByY, LEFT, LOW, Least, Point, check, inferred};

    #[derive(Clone, Copy, PartialEq, PartialOrd)]
    struct Wrapper(Point);

    pub fn run() -> Least<Point> {
        check(LOW < LEFT && (LOW, 0u8) < (LEFT, 0u8) && Wrapper(LOW) < Wrapper(LEFT));
        inferred()
    }
}

mod by_glob {
    use super::*;

    pub fn run() {
        check(LEFT < LOW && is_less::<ByY>(LOW, LEFT));
    }
}

trait Widen {
    type Wide: Copy;
    const BITS: u8;

    fn widen(self) -> Self::Wide;
}

impl Widen for u8 as Short {
    type Wide = u16;
    const BITS: u8 = 16;

    fn widen(self) -> u16 {
        self as u16
    }
}

impl Widen for u8 as Long {
    type Wide = u64;
    const BITS: u8 = 64;

    fn widen(self) -> Self::Wide {
        (self as u64) << (Self::BITS - 8)
    }
}

#[derive(Clone, Copy)]
struct Widened<T: Widen>(T::Wide);

fn widened<T: Widen>(value: T) -> Widened<T> {
    Widened(value.widen())
}

/// `u8` has no default, and each name gives `Widened` another layout.
fn layouts() {
    let long: Long::Wide = widened::<Long>(1).0;
    check(long == 1 << 56 && widened::<Short>(1).0 == 1 && Short::BITS == 16);
}

impl IntoIterator for Range<u8> as Halved {
    type Item = u8;
    type IntoIter = Range<u8>;

    fn into_iter(self) -> Range<u8> {
        self.start..self.end / 2
    }
}

/// `for` can't skip this `into_iter`, though the type is an iterator already.
fn steps<T: Iterator + IntoIterator<Item = u8, IntoIter = Range<u8>>>(items: T) -> u8 {
    let mut count = 0u8;
    for _ in items {
        count += 1;
    }
    count
}

struct Once<T>(Option<T>);

impl<T: Drop> Iterator for Once<T> {
    type Item = T;

    fn next(&mut self) -> Option<T> {
        self.0.take()
    }
}

impl IntoIterator for Point {
    type Item = u8;
    type IntoIter = Once<u8>;

    fn into_iter(self) -> Once<u8> {
        Once(Some(self.x))
    }
}

struct Started<I: Iterator>(I);

fn start<T: IntoIterator>(items: T) -> Started<T::IntoIter> {
    Started(items.into_iter())
}

/// The impl that `Point` chose is the one that a search finds, down to its witness of `Drop`.
fn first_of(point: Point) -> Option<u8> {
    let Started(Once(first)): Started<Once<u8>> = start(point);
    first
}

trait Pick<'a> {
    fn pick(point: &'a Point) -> &'a u8;
}

impl<'a> Pick<'a> for u8 as Second {
    fn pick(point: &'a Point) -> &'a u8 {
        &point.y
    }
}

/// Its bound names one of its own lifetimes.
fn picked<'a, T: Pick<'a>>(point: &'a Point) -> &'a u8 {
    T::pick(point)
}

mod arguments {
    use super::check;
    use core::marker::PhantomData;

    trait Measure<R> {
        fn measure(&self) -> R;
    }

    impl Measure<u8> for () {
        fn measure(&self) -> u8 {
            1
        }
    }

    impl Measure<u16> for () as Two {
        fn measure(&self) -> u16 {
            2
        }
    }

    #[derive(Clone, Copy)]
    #[keyed_by(Measure)]
    struct Measured<T: Measure<R>, R>(T, PhantomData<R>);

    impl<T: Measure<R>, R> Measured<T, R> {
        fn get(&self) -> R {
            self.0.measure()
        }
    }

    fn look<T>(_: &T) {}

    /// A cast, a comparison, a match and a borrow leave the impl to the last line.
    fn inferred() -> Measured<Two, u16> {
        let measured = Measured((), PhantomData);
        check(measured.get() as u32 == 2);
        check(measured.get() == 2);
        check(matches!(measured.get(), 2));
        look(&measured.get());
        let kept: (u16, Option<_>) = (measured.get(), Some(measured.get()));
        check(kept == (2, Some(2)));
        measured
    }

    impl Measure<[u8; 2]> for u8 {
        fn measure(&self) -> [u8; 2] {
            [*self, 2]
        }
    }

    impl Measure<&'static (u8, u8)> for u16 {
        fn measure(&self) -> &'static (u8, u8) {
            &(3, 4)
        }
    }

    /// Nor can a coercion to a pointer, or a pattern that has parts.
    fn shaped() {
        let (list, pair) = (Measured(1u8, PhantomData), Measured(1u16, PhantomData));
        let all: &[u8] = &list.get();
        let (first, _) = pair.get();
        check(all.len() == 2 && *first == 3);

        let [head, ..] = &Measured(1u8, PhantomData).get();
        let address: *const (u8, u8) = Measured(1u16, PhantomData).get();
        check(*head == 1 && !address.is_null());

        let boxed: Box<[u8]> = Box::new(Measured(1u8, PhantomData).get());
        check(boxed.len() == 2);
    }

    /// A method call can't wait, so it takes the default.
    pub fn run() {
        shaped();
        let measured = Measured((), PhantomData);
        check(measured.get().leading_zeros() == 7 && inferred().get() == 2);
    }
}

fn main() -> u8 {
    written();
    check(inferred().0 == Some(LOW) && imported::run().0 == Some(LOW));
    by_glob::run();
    arguments::run();
    layouts();
    check(steps(0..4u8) == 4 && steps::<Halved>(0..4) == 2);
    check(first_of(LOW) == Some(LOW.x));
    let point = LOW;
    check(*picked::<Second>(&point) == LOW.y);
    0
}
