// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Types with many different parts that nest shallowly.

use core::marker::PhantomData;

pub trait Count {
    fn count() -> u8;
}

impl Count for u8 {
    fn count() -> u8 {
        1
    }
}

#[derive(Drop)]
pub struct Left<T>(T);

#[derive(Drop)]
pub struct Right<T>(T);

#[derive(Drop)]
pub struct Pair<A, B>(A, B);

impl<T: Count> Count for Left<T> {
    fn count() -> u8 {
        T::count()
    }
}

impl<T: Count> Count for Right<T> {
    fn count() -> u8 {
        T::count().wrapping_add(1)
    }
}

impl<A: Count, B: Count> Count for Pair<A, B> {
    fn count() -> u8 {
        A::count().wrapping_add(B::count())
    }
}

/// Each level doubles the leaves, no two of which are alike.
pub type One<T> = Pair<Left<T>, Right<T>>;
pub type Two<T> = Pair<One<Left<T>>, One<Right<T>>>;
pub type Three<T> = Pair<Two<Left<T>>, Two<Right<T>>>;
pub type Four<T> = Pair<Three<Left<T>>, Three<Right<T>>>;
pub type Five<T> = Pair<Four<Left<T>>, Four<Right<T>>>;
pub type Six<T> = Pair<Five<Left<T>>, Five<Right<T>>>;
pub type Seven<T> = Pair<Six<Left<T>>, Six<Right<T>>>;
pub type Eight<T> = Pair<Seven<Left<T>>, Seven<Right<T>>>;
pub type Nine<T> = Pair<Eight<Left<T>>, Eight<Right<T>>>;
pub type Ten<T> = Pair<Nine<Left<T>>, Nine<Right<T>>>;

pub trait Counted {
    fn total(&self) -> u8;
}

#[derive(Drop)]
pub struct Mark<T>(pub PhantomData<T>);

impl<T: Count> Counted for Mark<T> {
    fn total(&self) -> u8 {
        T::count().wrapping_add(9)
    }
}

#[inline(never)]
pub fn through(counted: &dyn Counted) -> u8 {
    counted.total()
}
