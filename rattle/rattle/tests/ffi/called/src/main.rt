// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! C calls exported functions with structs, floats and narrow integers.

#[derive(Clone, Copy)]
#[repr(C)]
pub struct Point {
    x: f32,
    y: f32,
}

#[derive(Clone, Copy)]
#[repr(C)]
pub struct Mixed {
    weight: f64,
    count: i32,
}

#[derive(Clone, Copy)]
#[repr(C)]
pub struct Pair {
    low: u64,
    high: u64,
}

#[derive(Clone, Copy)]
#[repr(C)]
pub struct Large {
    bytes: [u8; 21],
}

unsafe extern "C" {
    safe fn call_each() -> u8;
}

#[unsafe(no_mangle)]
pub extern "C" fn add_points(a: Point, b: Point) -> Point {
    Point {
        x: a.x + b.x,
        y: a.y + b.y,
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn scale(it: Mixed, by: i32) -> Mixed {
    Mixed {
        weight: it.weight * by as f64,
        count: it.count * by,
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn after_five(a: i32, b: i32, c: i32, d: i32, e: i32, pair: Pair, last: u64) -> u64 {
    (a + b + c + d + e) as u64 + 10 * pair.low + 100 * pair.high + 1000 * last
}

#[unsafe(no_mangle)]
pub extern "C" fn reversed(mut it: Large) -> Large {
    it.bytes.reverse();
    it
}

#[unsafe(no_mangle)]
pub extern "C" fn ninth(
    _: f64,
    _: f64,
    _: f64,
    _: f64,
    _: f64,
    _: f64,
    _: f64,
    h: f32,
    i: f64,
    times: i32,
) -> f64 {
    i * times as f64 + h as f64
}

#[unsafe(no_mangle)]
pub extern "C" fn narrow_sum(a: i8, b: u8, c: i16, d: u16, e: bool) -> i64 {
    a as i64 + b as i64 + c as i64 + d as i64 + e as i64
}

#[unsafe(no_mangle)]
pub extern "C" fn negated(it: i8) -> i8 {
    -it
}

fn main() -> u8 {
    call_each()
}
