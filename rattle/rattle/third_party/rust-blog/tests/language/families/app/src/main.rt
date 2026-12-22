// Modified by Anthropic, 2026-12-14
// See NOTICE for its origin and license.

//! Exits with the number of the first check that fails.

#![dialect(Rust)]

use lending::linear::{Holder, Holders, discard, pass_through};
use lending::{Borrow, Family, Iterable, Lend, Query, Zip};

/// Lends each pair of neighbors, which overlap.
struct Windows<'s, T> {
    slice: &'s mut [T],
    start: usize,
}

impl<'s, T> Lend for Windows<'s, T> {
    type Item<'a> = &'a mut [T] where Self: 'a;

    fn next(&mut self) -> Option<&mut [T]> {
        let start = self.start;
        self.start += 1;
        if start + 2 <= self.slice.len() { Some(&mut self.slice[start..start + 2]) } else { None }
    }
}

/// Lends its own counter.
struct Countdown(u8);

impl Lend for Countdown {
    type Item<'a> = &'a u8;

    fn next(&mut self) -> Option<Self::Item<'_>> {
        if self.0 == 0 {
            return None;
        }
        self.0 -= 1;
        Some(&self.0)
    }
}

fn lends_to_generic_code() -> bool {
    let mut sum = 0;
    lending::for_each(Zip(Countdown(4), Countdown(9)), |(a, b)| sum += *a * *b);
    let windows = Windows { slice: &mut [1u64, 2, 3], start: 0 };
    sum == 44 && lending::count(windows) == 2 && matches!(Countdown(9).nth(2), Some(&6))
}

fn add_up(windows: &mut dyn for<'a> Lend<Item<'a> = &'a mut [u8]>) {
    while let Some(pair) = windows.next() {
        pair[1] += pair[0];
    }
}

fn lends_through_a_dyn() -> bool {
    let mut numbers = [1, 2, 3, 4];
    add_up(&mut Windows { slice: &mut numbers, start: 0 });
    numbers[3] == 10
}

struct Triple([u8; 3]);

impl Iterable for Triple {
    type Item<'a> = &'a u8;
    type Iter<'a> = core::slice::Iter<'a, u8>;

    fn iter(&self) -> Self::Iter<'_> {
        self.0.iter()
    }
}

#[derive(Clone, Copy, PartialEq)]
struct KeyRef<'a>(&'a u8, bool);

impl Query for KeyRef<'_> {
    type At<'a> = KeyRef<'a> where Self: 'a;

    fn shorten<'a>(self) -> Self::At<'a> where Self: 'a {
        self
    }
}

struct Key(Box<u8>, bool);

impl<'q> Borrow<KeyRef<'q>> for Key {
    fn borrow<'a>(&'a self) -> KeyRef<'a> where 'q: 'a {
        KeyRef(&*self.0, self.1)
    }
}

struct Boxes;

impl Family for Boxes {
    type Of<T> = Box<T>;

    fn wrap<T>(&self, value: T) -> Box<T> {
        Box::new(value)
    }

    fn get<'a, T>(&self, wrapped: &'a Box<T>) -> &'a T {
        &**wrapped
    }
}

struct Tagged(u64);

impl Family for Tagged {
    type Of<T> = (u64, T);

    fn wrap<T>(&self, value: T) -> Self::Of<T> {
        (self.0, value)
    }

    fn get<'a, T>(&self, wrapped: &'a Self::Of<T>) -> &'a T {
        &wrapped.1
    }
}

impl lending::Tagging for Boxes {
    type Tag = u8;
    type Of<T> = T;
}

fn families_reach_generic_code() -> bool {
    let (outer, (inner, value)) = lending::wrap_twice(&Tagged(7), true);
    outer + inner == 14 && value && lending::sum(&Boxes, &lending::count_down(&Boxes, 5)) == 15
}

fn families_work_through_a_dyn() -> bool {
    let both: &dyn Family<Of<u8> = (u64, u8), Of<&u16> = (u64, &u16)> = &Tagged(7);
    let (byte, short) = (both.wrap(1u8), both.wrap(&2u16));
    byte.0 == 7 && byte.1 == 1 && *short.1 == 2 && lending::round_trip(&Boxes, 3u32) == 3
}

struct Counted<'a>(&'a mut u8);

impl Drop for Counted<'_> {
    fn drop(&mut self) {
        *self.0 += 1;
    }
}

mod holders {
    #![dialect(Rattle)]

    use super::{Holder, Holders};

    pub struct Held<T>(T);

    impl<T> Holder<T> for Held<T> {
        fn hold(value: T) -> Self {
            Held(value)
        }

        fn release(self) -> T {
            let Held(value) = self;
            value
        }
    }

    impl<T: Drop> Drop for Held<T> {
        fn drop(&mut self);
    }

    pub struct Plain;

    impl Holders for Plain {
        type Linear<T> = Held<T>;
        type Droppable<T: Drop> = Held<T>;
    }
}

fn each_value_drops_once() -> bool {
    let mut drops = 0;
    lending::wrap_twice(&Boxes, Counted(&mut drops));
    discard::<holders::Plain, _>(pass_through::<holders::Plain, _>(Counted(&mut drops)));
    drops == 2
}

fn main() -> u8 {
    let results = [
        lends_to_generic_code(),
        lends_through_a_dyn(),
        matches!(lending::last(&Triple([4, 5, 6])), Some(&6)),
        lending::matches_key(&Key(Box::new(3), true), KeyRef(&3, true)),
        families_reach_generic_code(),
        families_work_through_a_dyn(),
        each_value_drops_once(),
        lending::Tag::<Boxes>(1).is_byte(),
    ];
    for index in 0..results.len() {
        if !results[index] {
            return index as u8 + 1;
        }
    }
    0
}
