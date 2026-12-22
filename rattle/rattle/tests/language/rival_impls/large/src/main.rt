// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Witnesses that are too large to walk as trees, and more impls than are tried one by one.

#![dialect(Rust)]

use std::ops::{Add, Mul};

#[derive(Clone, Copy)]
struct Nest<T>(T);

impl<T: Copy + Add<Output = T> + Mul<Output = T>> Add for Nest<T> {
    type Output = Self;

    fn add(self, other: Self) -> Self {
        Nest(self.0 + other.0)
    }
}

impl<T: Copy + Add<Output = T> + Mul<Output = T>> Mul for Nest<T> {
    type Output = Self;

    fn mul(self, other: Self) -> Self {
        Nest(self.0 * other.0)
    }
}

type Five<T> = Nest<Nest<Nest<Nest<Nest<T>>>>>;

fn wrap<T>(it: T) -> Five<T> {
    Nest(Nest(Nest(Nest(Nest(it)))))
}

fn unwrap<T>(Nest(Nest(Nest(Nest(Nest(it))))): Five<T>) -> T {
    it
}

macro_rules! turn {
    ($it:expr) => {
        $it.map(|x| x + 1).rev().filter(|x| *x > 0).rev().map(|x| x + 1).rev()
    };
}

trait Rank<X> {
    const RANK: u8;
}

macro_rules! ranks {
    ($($ty:ty => $rank:expr),*) => {
        $(impl Rank<$ty> for () { const RANK: u8 = $rank; })*
    };
}

ranks!(u8 => 1, u16 => 2, bool => 3, &u8 => 4, &u16 => 5, Vec<u8> => 6, Vec<u16> => 7, fn() => 8);

impl<T> Rank<Option<T>> for () {
    const RANK: u8 = 9;
}

fn rank<X>(_: X) -> u8
where
    (): Rank<X>,
{
    <() as Rank<X>>::RANK
}

fn among<'a>(items: impl Iterator<Item = &'a u8>) -> impl Fn(&u8) -> bool {
    let all: Vec<u8> = items.copied().collect();
    move |x: &u8| all.contains(x)
}

/// One large witness meets two `for<..>` bounds.
fn count_among(all: &[u8]) -> usize {
    let test = among(all.iter().map(|x| x).rev().map(|x| x).rev().map(|x| x).rev());
    (0..5u8).filter(test).rev().map(|x| x).rev().count()
}

fn main() -> u8 {
    let deep = wrap(wrap(wrap(wrap(3u8))));
    let numbers = vec![1u32, 2];
    let total: u32 = turn!(turn!(turn!(turn!(turn!(numbers.iter().copied()))))).sum();

    let is_right = unwrap(unwrap(unwrap(unwrap(deep * deep + deep)))) == 12
        && total == 23
        && count_among(&[1, 2]) == 2
        && [rank(true), rank(&0u16), rank(vec![0u8]), rank(Some(deep))] == [3, 5, 6, 9];
    !is_right as u8
}
