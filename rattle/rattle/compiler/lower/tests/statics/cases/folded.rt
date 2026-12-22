// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Statics that need no run of the interpreter.

pub struct Node {
    next: &'static Node,
    number: u8,
}

pub static ITSELF: Node = Node {
    next: &ITSELF,
    number: 1,
};

pub static FIRST: Node = Node {
    next: &SECOND,
    number: 2,
};

pub static SECOND: Node = Node {
    next: &FIRST,
    number: 3,
};

pub trait Shape {
    fn area(&self) -> u8;
}

impl Shape for Node {
    fn area(&self) -> u8 {
        self.number
    }
}

pub static OBJECT: &(dyn Shape + Sync) = &ITSELF;

fn twice<T: Copy>(value: T) -> (T, T) {
    (value, value)
}

pub static FUNCTION: fn(u8) -> (u8, u8) = twice::<u8>;

extern "C" fn from_c(value: u64) -> u64 {
    value
}

pub static C_FUNCTION: extern "C" fn(u64) -> u64 = from_c;

pub static GRID: [[u16; 2]; 3] = [[7; 2]; 3];

pub static ROWS: &[[u8; 2]] = &[[1, 2], [3, 4]];

pub static NO_ROWS: [[u8; 2]; 0] = [[1; 2]; 0];

pub static WIDE: u128 = 0x1_0000_0000_0000_0002;

pub static LENT: &[u8] = {
    let whole: &mut [u8] = unsafe { &mut *(4096 as *mut [u8; 2]) };
    whole
};

pub struct Loud(u8);

impl Drop for Loud {
    fn drop(&mut self) {}
}

pub static MOVED: Option<Loud> = {
    let loud = Loud(5);
    Some(loud)
};

pub struct Wrapper<T>(T);

pub trait Counted {
    const COUNTS: [u8; 2];
}

impl<T> Counted for Wrapper<T> {
    const COUNTS: [u8; 2] = [1, 2];
}

pub static SUM: u8 = 1 + 2;
