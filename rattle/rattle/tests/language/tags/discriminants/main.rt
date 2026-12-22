// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `mem::discriminant`.

use std::cell::Cell;
use std::collections::HashSet;
use std::hint::black_box;
use std::mem::{Discriminant, discriminant};

#[derive(Drop)]
enum Shape {
    Dot,
    Line(u32),
    Named(String),
}

#[derive(Clone, Copy)]
enum Gaps {
    Low = -5,
    Middle = 40,
    High = 1000,
}

#[derive(Drop)]
enum Run {
    Below = -1,
    Level,
    Above,
}

#[derive(Drop)]
enum Niche {
    Flag(bool),
    First,
    Second,
}

#[derive(Drop)]
enum Either<T> {
    Left(T),
    Right(T),
    Neither,
}

#[derive(Drop)]
enum Only {
    One(u64),
}

#[derive(Drop)]
#[repr(u8)]
enum Coded {
    Text(String) = 200,
    Blank = 7,
}

#[derive(Drop)]
enum Lone {
    Four = 4,
}

enum Empty {}

const OF_NONE: Discriminant<Option<u8>> = discriminant(&None);

const IN_CONSTANT: (Discriminant<Gaps>, Discriminant<Run>) = (
    discriminant(&Gaps::Low),
    discriminant(&Run::Level),
);

fn same<T>(a: &Either<T>, b: &Either<T>) -> bool {
    discriminant(a) == discriminant(b)
}

#[unconfined]
fn main() {
    let (line, other) = (black_box(Shape::Line(1)), black_box(Shape::Line(2)));
    let named = black_box(Shape::Named("n".to_string()));
    println!("{}", discriminant(&line) == discriminant(&other));
    println!("{}", discriminant(&line) == discriminant(&named));
    println!("{:?} {:?}", discriminant(&Shape::Dot), discriminant(&named));

    let number = 7u8;
    let (some, none) = (black_box(Some(&number)), black_box(None::<&u8>));
    println!("{}", discriminant(&some) == discriminant(&none));
    println!("{}", discriminant(&some) == discriminant(&Some(&0u8)));
    println!("{}", OF_NONE == discriminant(&black_box(None)));
    println!("{}", OF_NONE == discriminant(&black_box(Some(0u8))));

    let mut seen = HashSet::new();
    for gap in black_box([Gaps::High, Gaps::Low, Gaps::High, Gaps::Middle]) {
        print!("{} ", seen.insert(discriminant(&gap)));
    }
    println!();
    let (low, high) = black_box((Gaps::Low, Gaps::High));
    println!("{:?} {:?}", discriminant(&low), discriminant(&high));
    println!("{:?} {:?}", discriminant(&Coded::Text(String::new())), discriminant(&Lone::Four));
    let (below, above) = black_box((Run::Below, Run::Above));
    println!("{:?} {:?}", discriminant(&below), discriminant(&above));
    println!("{:?}", IN_CONSTANT);

    let niches = black_box([
        Niche::Flag(true),
        Niche::Flag(false),
        Niche::First,
        Niche::Second,
    ]);
    for other in &niches {
        print!("{} ", discriminant(&niches[0]) == discriminant(other));
    }
    println!("{}", discriminant(&niches[2]) == discriminant(&niches[3]));

    println!("{}", same(&Either::Left(1u8), &Either::Left(2u8)));
    println!("{}", same(&Either::Left(true), &Either::Right(true)));
    println!("{}", same(&Either::Neither, &Either::Right([1u64; 9])));
    println!("{}", discriminant(&Only::One(1)) == discriminant(&Only::One(2)));
    println!("{}", discriminant(&Some(Cell::new(1u8))) == discriminant(&None));
    println!("{:?}", None::<&Empty>.map(discriminant));

    let pointer: fn(&Shape) -> Discriminant<Shape> = discriminant;
    println!("{}", pointer(&line) == discriminant(&other));
}
