// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Generic code reads its traits' constants, however an impl holds them.

trait Facts {
    const COUNT: usize;

    const SMALL: u8;

    const WIDE: u128;

    const SIGNED: i16;

    const RATIO: f64;

    const FLAG: bool;

    const LETTER: char;

    const NAME: &'static str;

    const PAIR: (u8, u32);

    const TABLE: [u16; 3];

    const FALLBACK: u32 = 77;
}

struct A;

impl Facts for A {
    const COUNT: usize = 5;

    const SMALL: u8 = 200;

    const WIDE: u128 = 1 << 100;

    const SIGNED: i16 = -3;

    const RATIO: f64 = 1.5;

    const FLAG: bool = true;

    const LETTER: char = 'x';

    const NAME: &'static str = "a";

    const PAIR: (u8, u32) = (1, 2);

    const TABLE: [u16; 3] = [4, 5, 6];
}

trait Zero {
    const ZERO: Self;
}

impl Zero for u32 {
    const ZERO: u32 = 11;
}

impl Zero for f32 {
    const ZERO: f32 = 0.25;
}

trait Len {
    const LEN: usize;
}

struct Buffer<const N: usize>;

impl<const N: usize> Len for Buffer<N> {
    const LEN: usize = N;
}

struct Wrap<T>(T);

impl<T: Len> Len for Wrap<T> {
    const LEN: usize = T::LEN;
}

#[inline(never)]
fn zero<T: Zero>() -> T {
    T::ZERO
}

#[inline(never)]
fn len<T: Len>() -> usize {
    T::LEN
}

#[inline(never)]
fn check<T: Facts>() {
    assert!(T::COUNT == 5 && T::SMALL == 200 && T::WIDE == 1 << 100 && T::SIGNED == -3);
    assert!(T::RATIO == 1.5 && T::FLAG && T::LETTER == 'x' && T::FALLBACK == 77);
    let (pair, table) = (T::PAIR, T::TABLE);
    assert!(T::NAME == "a" && pair.0 == 1 && pair.1 == 2 && table[2] == 6);
}

fn main() {
    check::<A>();
    assert!(zero::<u32>() == 11 && zero::<f32>() == 0.25);
    assert!(len::<Buffer<9>>() == 9 && len::<Wrap<Wrap<Buffer<12>>>>() == 12);
}
