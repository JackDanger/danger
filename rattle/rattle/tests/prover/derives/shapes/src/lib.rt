// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Derived comparisons need no proofs, and a contract can rely on what they return.

#[derive(PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Version {
    major: u8,
    pub minor: u8,
}

#[derive(PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Nothing;

#[derive(PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Scalars(isize, bool, u16, u128, usize);

#[derive(PartialEq, PartialOrd)]
pub struct Point {
    x: f64,
    y: f32,
    sign: i8,
    mark: char,
}

#[derive(PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Nested<'a, T> {
    version: Version,
    item: T,
    pair: (u8, T),
    borrowed: &'a T,
    maybe: Option<T>,
}

#[derive(PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Bounded<T: Ord>(T);

#[derive(PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Level {
    High = 7,
    Low = 1,
    Middle,
}

#[derive(PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Shape<T> {
    Empty,
    Pair(u8, T),
    Other,
    Named { level: Level, value: isize, is: bool },
}

#[derive(PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Only {
    One(u8, Level),
}

#[derive(PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Interval {
    low: u8,
    high: u8,
    ghost is_ordered: { low ≤ high },
}

#[derive(PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Alone {
    Only,
}

#[derive(PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Wrapped {
    Only(u8, bool),
}
