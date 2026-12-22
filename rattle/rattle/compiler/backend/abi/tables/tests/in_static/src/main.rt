// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A static may hold a `dyn` or a generic function.

trait Shape {
    fn area(&self) -> u8;
}

struct Square(u8);

struct Pair<T>(T, T);

impl Shape for Square {
    fn area(&self) -> u8 {
        self.0.wrapping_mul(self.0)
    }
}

impl<T: Shape> Shape for Pair<T> {
    fn area(&self) -> u8 {
        self.0.area().wrapping_add(self.1.area())
    }
}

fn size<T>() -> usize {
    core::mem::size_of::<T>()
}

static ONE: Square = Square(2);
static TWO: Pair<Square> = Pair(Square(1), Square(3));
static SHAPES: [&(dyn Shape + Sync); 2] = [&ONE, &TWO];
static COPIES: [&(dyn Shape + Sync); 3] = [&TWO; 3];
static SIZES: [fn() -> usize; 3] = [size::<u8>, size::<u16>, size::<u8>];
static SIZE: fn() -> usize = size::<Pair<i32>>;

fn main() -> u8 {
    if COPIES[0].area() != 10 || COPIES[2].area() != 10 { return 2; }
    let areas = SHAPES[0].area() == 4 && SHAPES[1].area() == 10;
    let sizes = SIZE() == 8 && SIZES[0]() == 1 && SIZES[1]() == 2 && SIZES[2]() == 1;
    if areas && sizes { 0 } else { 1 }
}
