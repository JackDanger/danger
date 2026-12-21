// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Impls, function pointers and `dyn`. It exits with 0, or with the number of the case that failed.

trait Sides: Send {
    fn sides(&self) -> u8;

    fn doubled(&self) -> u8 {
        2 * self.sides()
    }
}

trait Shape: Sides {
    type Unit: Copy;

    fn unit(&self) -> Self::Unit;
}

#[derive(Clone, Copy)]
struct Square<T>(T);

impl<T: Send> Sides for Square<T> {
    fn sides(&self) -> u8 {
        4
    }
}

impl<T: Copy + Send> Shape for Square<T> {
    type Unit = T;

    fn unit(&self) -> T {
        self.0
    }
}

fn twice<T: Copy>(value: T) -> (T, T) {
    (value, value)
}

fn describe<S: Shape>(shape: &S) -> (u8, S::Unit) {
    (shape.doubled(), twice(shape.unit()).1)
}

fn minus(a: u8, b: u8) -> u8 {
    a - b
}

fn seven() -> u8 {
    7
}

fn apply<F: Fn(u8, u8) -> u8 + Drop>(f: F) -> u8 {
    f(9, 2) + f(1, 1)
}

fn once<R, F: FnOnce() -> R>(f: F) -> R {
    f()
}

static PRIMES: (u8, [u16; 3]) = (2, [3, 5, 7]);
static SQUARE: Square<u8> = Square(1);
static SHAPE: &'static (dyn Sides + Sync) = &SQUARE;
static MINUS: fn(u8, u8) -> u8 = minus;

fn main() -> u8 {
    let (sides, unit) = describe(&Square(300u64));
    if sides != 8 || unit != 300 {
        return 1;
    }

    let square = Square(true);
    let object: &dyn Sides = &square;
    if object.doubled() != 8 {
        return 2;
    }

    if apply(minus) != 7 || once(seven) != 7 {
        return 3;
    }
    if PRIMES.1[2] != 7 || SHAPE.sides() != 4 || MINUS(3, 1) != 2 {
        return 4;
    }

    let mut cube = [[[0u8; 2]; 2]; 2];
    cube[1][0][1] = 9;
    if cube[1][0][1] == 9 && cube[1][1][1] == 0 { 0 } else { 5 }
}
