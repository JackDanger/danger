// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Large values that are stored as soon as they are made.

use std::hint::black_box;

#[derive(Clone, Copy)]
struct Halves {
    low: [u8; 48],
    high: [u8; 48],
}

#[derive(Drop)]
enum Shape {
    Empty,
    Wide([u64; 12], u8),
    Mixed { ratio: f64, halves: Halves },
}

#[inline(never)]
fn swap_halves(halves: &mut Halves) {
    *halves = Halves {
        low: halves.high,
        high: halves.low,
    };
}

#[inline(never)]
fn replace(shape: &mut Shape, turn: u32, ratio: f64) {
    match turn {
        0 => *shape = Shape::Wide([5; 12], 9),
        1 => {
            *shape = Shape::Mixed {
                ratio,
                halves: Halves {
                    low: [1; 48],
                    high: [2; 48],
                },
            }
        }
        _ => *shape = Shape::Empty,
    }
}

fn describe(shape: &Shape) -> String {
    match shape {
        Shape::Empty => String::from("empty"),
        Shape::Wide(words, last) => format!("wide {} {} {}", words[0], words[11], last),
        Shape::Mixed { ratio, halves } => {
            format!("mixed {} {} {}", ratio, halves.low[47], halves.high[0])
        }
    }
}

#[inline(never)]
fn from_own_element(row: &mut [u32; 40]) {
    *row = [row[39] + 1; 40];
}

#[inline(never)]
fn of_floats(row: &mut [f64; 20], value: f64) {
    *row = [value; 20];
}

#[inline(never)]
fn of_rows(grid: &mut [Halves; 3], halves: Halves) {
    *grid = [halves; 3];
}

#[inline(never)]
fn used_twice(first: &mut Halves, second: &mut Halves) {
    let both = Halves {
        low: [3; 48],
        high: [4; 48],
    };
    *first = both;
    *second = both;
}

fn main() {
    let mut halves = Halves {
        low: [1; 48],
        high: [2; 48],
    };
    swap_halves(&mut halves);
    println!("{} {}", halves.low[0], halves.high[47]);

    let mut shape = Shape::Empty;
    for turn in 0..3 {
        replace(&mut shape, black_box(turn), 0.5);
        println!("{}", describe(&shape));
    }
    replace(&mut shape, 1, black_box(f64::NAN));
    println!("{}", describe(&shape));

    let mut row = [6u32; 40];
    from_own_element(&mut row);
    from_own_element(&mut row);
    println!("{} {}", row[0], row[39]);

    let mut floats = [0.0f64; 20];
    of_floats(&mut floats, 1.5);
    println!("{} {}", floats[0], floats[19]);
    of_floats(&mut floats, black_box(f64::NAN));
    println!("{} {}", floats[0], floats[19]);

    let mut grid = [halves; 3];
    swap_halves(&mut halves);
    of_rows(&mut grid, halves);
    println!("{} {}", grid[0].low[0], grid[2].high[47]);

    let mut other = halves;
    used_twice(&mut halves, &mut other);
    println!("{} {}", halves.low[0], other.high[47]);
}
