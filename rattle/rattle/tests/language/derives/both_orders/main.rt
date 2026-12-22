// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A type that derives both orders gets its partial one from the total one, unless it has a type parameter.

#![dialect(Rust)]

use std::cmp::Ordering;

#[derive(PartialEq, PartialOrd)]
struct Score(f64);

impl Eq for Score {}

impl Ord for Score {
    fn cmp(&self, other: &Score) -> Ordering {
        self.0.total_cmp(&other.0)
    }
}

#[derive(PartialEq, Eq, PartialOrd, Ord)]
struct Entry<'a, const N: usize>(Score, &'a u8);

#[derive(PartialEq, Eq, PartialOrd, Ord)]
enum Choice {
    Scored(Score),
    Blank,
}

#[derive(PartialEq, Eq, PartialOrd, Ord)]
struct Generic<T>(T);

#[derive(PartialEq, PartialOrd)]
struct Partial(Score);

fn main() {
    let (one, nan) = (|| Score(1.0), || Score(f64::NAN));
    println!("{}", Entry::<1>(one(), &0) < Entry(nan(), &0));
    println!("{:?}", Choice::Scored(one()).partial_cmp(&Choice::Scored(nan())));
    println!("{:?}", Choice::Blank.partial_cmp(&Choice::Scored(nan())));
    println!("{:?}", Generic(one()).partial_cmp(&Generic(nan())));
    println!("{:?}", Partial(one()).partial_cmp(&Partial(nan())));
}
