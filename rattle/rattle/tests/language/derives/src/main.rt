// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A derived impl has its type's bounds.

#![dialect(Rust)]

use std::cell::Cell;

trait Job {
    fn finish(&self);
}

struct Counts<'a>(&'a Cell<u8>);

impl Job for Counts<'_> {
    fn finish(&self) {
        self.0.set(self.0.get() + 1);
    }
}

struct Guard<J: Job>(J);

impl<J: Job> Drop for Guard<J> {
    fn drop(&mut self) {
        self.0.finish();
    }
}

struct Holder<J: Job>(Guard<J>);

trait Unit {
    type Raw;
}

impl Unit for u8 {
    type Raw = u16;
}

#[derive(Debug)]
struct Reading<U: Unit>(U::Raw, Option<U::Raw>);

struct Unique;

impl Unit for bool {
    type Raw = Unique;
}

// It asks nothing of a projection that is written in full.
#[derive(Clone)]
struct Shared<U: Unit>(std::rc::Rc<<U as Unit>::Raw>);

// Its `Drop` can't assume this bound, since the impl that shows it needs that `Drop`.
trait Visits<T> {}

impl<T> Visits<T> for u8 {}

struct Visited<V: Visits<Visited<V>>>(V);

fn main() {
    let finished = Cell::new(0);
    {
        let _holder = Holder(Guard(Counts(&finished)));
    }
    assert_eq!(finished.get(), 1);

    assert!(format!("{:?}", Reading::<u8>(3, Some(4))).as_str() == "Reading(3, Some(4))");
    assert_eq!(Visited(5u8).0, 5);

    let _copy: Shared<bool> = Shared(std::rc::Rc::new(Unique)).clone();
}
