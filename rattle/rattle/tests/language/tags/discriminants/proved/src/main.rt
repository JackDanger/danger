// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `mem::discriminant` in a program with a verdict.

#![dialect(Rust)]

use core::mem::{Discriminant, discriminant};

enum Either<T> {
    Left(T),
    Right(T),
}

#[repr(i8)]
enum Coded<T> {
    Held(T) = -3,
    Blank = 7,
}

#[derive(Clone, Copy)]
enum Gaps {
    Low = -5,
    High = 1000,
}

enum Run {
    Below = -1,
    Level,
}

fn of_fieldless(gaps: &Gaps, run: &Run) -> (Discriminant<Gaps>, Discriminant<Run>) {
    (discriminant(gaps), discriminant(run))
}

fn of_coded<T>(it: &Coded<T>) -> Discriminant<Coded<T>> {
    discriminant(it)
}

fn same<T>(a: &Either<T>, b: &Either<T>) -> bool {
    discriminant(a) == discriminant(b)
}

fn of_option(it: Option<u8>) -> Discriminant<Option<u8>> {
    discriminant(&it)
}

fn main() -> u8 {
    let is_right = same(&Either::Left(1u8), &Either::Left(2))
        && !same(&Either::Left(1u8), &Either::Right(1))
        && of_option(None) != of_option(Some(0))
        && of_coded(&Coded::Held(1u8)) != of_coded(&Coded::Blank)
        && of_fieldless(&Gaps::Low, &Run::Below) != of_fieldless(&Gaps::High, &Run::Below)
        && of_fieldless(&Gaps::Low, &Run::Below) != of_fieldless(&Gaps::Low, &Run::Level);
    if is_right { 0 } else { 1 }
}
