// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Operators, indices and conversions on a program's own types, proved safe with no `proofs/`.
//!
//! Each part gives `true` if its results are right.

#![dialect(Rust)]

use core::ops::{Add, AddAssign, Index, IndexMut, Mul, Neg};

fn main() -> u8 {
    if !arithmetic() {
        return 1;
    }
    if !indices() {
        return 2;
    }
    if !ranges() {
        return 3;
    }
    if !conversions() {
        return 4;
    }
    0
}

// ---- Arithmetic

#[derive(Clone, Copy)]
struct Vector {
    x: i32,
    y: i32,
}

impl Add for &Vector {
    type Output = Vector;

    fn add(self, other: &Vector) -> Vector {
        Vector { x: self.x + other.x, y: self.y + other.y }
    }
}

impl AddAssign<&Vector> for Vector {
    fn add_assign(&mut self, other: &Vector) {
        *self = &*self + other;
    }
}

impl Mul<Vector> for i32 {
    type Output = Vector;

    fn mul(self, vector: Vector) -> Vector {
        Vector { x: self * vector.x, y: self * vector.y }
    }
}

impl Neg for Vector {
    type Output = Vector;

    fn neg(self) -> Vector {
        -1 * self
    }
}

fn arithmetic() -> bool {
    let (a, b) = (Vector { x: 1, y: 2 }, Vector { x: 10, y: 20 });
    let mut sum = &a + &b;
    sum += &a;

    let scaled = 2 * if sum.x > 0 { -sum } else { sum };
    scaled.x == -24 && scaled.y == -48 && finds_the_place_first()
}

/// With a reference on the right, `+=` is a call.
fn finds_the_place_first() -> bool {
    let (mut totals, mut turns) = ([0, 0], 0..2);
    totals[turns.next().unwrap()] += &[10, 20][turns.next().unwrap()];
    totals[0] == 20
}

// ---- Indices

struct Grid {
    cells: [u8; 6],
}

impl Index<(usize, usize)> for Grid {
    type Output = u8;

    fn index(&self, (row, column): (usize, usize)) -> &u8 {
        &self.cells[row * 3 + column]
    }
}

impl IndexMut<(usize, usize)> for Grid {
    fn index_mut(&mut self, (row, column): (usize, usize)) -> &mut u8 {
        &mut self.cells[row * 3 + column]
    }
}

fn indices() -> bool {
    let mut grid = Grid { cells: [0; 6] };
    grid[(1, 2)] = 4;
    grid[(0, 0)] = grid[(1, 2)] * 2;
    grid[(0, 0)] += 1;
    grid[(0, 0)] == 9 && grid.cells[5] == 4
}

// ---- Ranges

fn sum(bytes: &[u8]) -> u8 {
    match bytes.get(1..) {
        Some(rest) => bytes[0] + sum(rest),
        None => 0,
    }
}

fn tail(bytes: &mut [u8]) -> &mut [u8] {
    &mut bytes[1..]
}

fn ranges() -> bool {
    let mut bytes = [1, 2, 4, 8];
    tail(&mut bytes[..2])[0] = 16;
    bytes[2..4][1] = 32;
    sum(&bytes[..]) == 53 && sum(&bytes[..=1]) == 17 && bytes.get(3..2).is_none()
}

// ---- Conversions

struct TooLarge(u8);

enum Failure {
    Empty,
    Digit(u8),
}

impl From<TooLarge> for Failure {
    fn from(error: TooLarge) -> Failure {
        Failure::Digit(error.0)
    }
}

impl From<&Failure> for u8 {
    fn from(failure: &Failure) -> u8 {
        match failure {
            Failure::Empty => 0,
            Failure::Digit(value) => *value,
        }
    }
}

fn digit(value: u8) -> Result<u8, TooLarge> {
    if value < 10 { Ok(value) } else { Err(TooLarge(value)) }
}

fn first_digit(bytes: &[u8]) -> Result<u8, Failure> {
    let first = bytes.get(0).copied().ok_or(Failure::Empty)?;
    Ok(digit(first)?)
}

fn conversions() -> bool {
    let bytes = [12, 3];
    let failure = first_digit(&bytes).unwrap_err();
    let code: u8 = (&failure).into();
    code == 12 && first_digit(&bytes[1..]).unwrap_or(0) == 3 && first_digit(&bytes[2..]).is_err()
}
