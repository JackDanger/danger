// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Numbers' impls of the operators and the conversions.

#![dialect(Rust)]

use std::fmt::Debug;
use std::ops::{
    Add, AddAssign, BitAnd, BitOr, BitXor, BitXorAssign, Mul, Neg, Not, Shl, ShlAssign, Shr,
};

// ---- A look-up stops at the first trait only if the number meets its bound.

trait Fallback {
    fn by_not(&self) -> bool { false }
    fn by_neg(&self) -> bool { false }
    fn by_shift(&self) -> bool { false }
    fn by_conversion(&self) -> bool { false }
}

impl<X> Fallback for X {}

trait ByNot: Drop {
    fn by_not(self) -> bool { true }
}

trait ByNeg: Drop {
    fn by_neg(self) -> bool { true }
}

trait ByShift: Drop {
    fn by_shift(self) -> bool { true }
}

trait ByConversion: Drop {
    fn by_conversion(self) -> bool { true }
}

impl<X: Not> ByNot for X {}
impl<X: Neg> ByNeg for X {}
impl<X: Shl<i32>> ByShift for X {}
impl<X: TryFrom<i8>> ByConversion for X {}

fn look_ups() {
    println!("{} {} {}", 1u64.by_not(), true.by_not(), Length(1.0).by_not());
    println!("{} {}", 1i8.by_neg(), Length(1.0).by_neg());
    println!("{} {}", 1u8.by_shift(), Length(1.0).by_shift());
    println!("{} {} {}", 1u8.by_conversion(), 1i64.by_conversion(), ().by_conversion());
}

// ---- Generic code

fn majority<T: Copy + BitAnd<Output = T> + BitOr<Output = T> + BitXor<Output = T> + Not<Output = T>>(a: T, b: T, c: T) -> T {
    (a & !(a ^ b)) | (c & (a ^ b))
}

fn scramble<T: Copy + BitXorAssign + ShlAssign<usize> + Shr<u32, Output = T>>(mut value: T) -> T {
    value <<= 1usize;
    value ^= value >> 3u32;
    value
}

fn total<T: Copy + Default + AddAssign>(terms: &[T]) -> T {
    let mut sum = T::default();
    for &term in terms {
        sum += term;
    }
    sum
}

fn generic_code() {
    println!("{} {} {}", majority(12u8, 10, 6), majority(-1i128, 5, 9), majority(true, false, true));
    println!("{} {} {}", scramble(77u8), scramble(-77i64), scramble(u128::MAX));
    println!("{} {} {}", total(&[1u8, 2]), total(&[1i128, -3]), total(&[0.5f64, 0.25]));
    println!("{} {} {}", 1u8.shl(7), 1u128.shl(127usize), (-128i8).shr(7i8));
}

// ---- A program's own impls stand beside them.

#[derive(Clone, Copy, Debug)]
struct Length(f64);

impl Mul<Length> for f64 {
    type Output = Length;

    fn mul(self, other: Length) -> Length {
        Length(self * other.0)
    }
}

impl Add for &Length {
    type Output = Length;

    fn add(self, other: Self) -> Length {
        Length(self.0 + other.0)
    }
}

// ---- Conversions

fn show<T: Debug, E: Debug>(result: Result<T, E>) {
    println!("{:?}", result.ok());
}

fn conversions() {
    show(u8::try_from(-1i32));
    show(u8::try_from(255i32));
    show(i8::try_from(128u8));
    show(usize::try_from(i16::MIN));
    show(u128::try_from(-1i8));
    show(i16::try_from(u128::MAX));
    show(i64::try_from(u32::MAX));
    show(u8::try_from(9u8));
    println!("{}", u16::try_from(3i32) == Ok(3));
    println!("{} {} {} {}", char::from(233u8) == 'é', u32::from('€'), i128::from(-3i8), f64::from(true));
}

fn main() {
    look_ups();
    generic_code();
    println!("{:?}", 2.0 * (&Length(1.0) + &Length(0.5)));
    conversions();
}
