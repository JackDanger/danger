// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Values that C passes otherwise than we do, and calls through C's pointers.

use std::ffi::{c_char, c_int};
use std::ops::Range;

#[repr(C)]
#[derive(Clone, Copy)]
struct Point {
    x: f32,
    y: f32,
}

#[repr(C)]
#[derive(Clone, Copy)]
struct Both<A, B>(A, B);

#[repr(C)]
#[derive(Clone, Copy)]
struct Large([u8; 21]);

#[repr(i8)]
#[derive(Clone, Copy)]
enum Sign {
    Minus = -1,
    Plus = 1,
}

type Combine = extern "C" fn(Point, Point) -> Point;

unsafe extern "C" {
    safe fn add_points(a: Point, b: Point) -> Point;
    safe fn scale(it: Both<f64, i32>, by: i32) -> Both<f64, i32>;
    safe fn after_five(_: i32, _: i32, _: i32, _: i32, _: i32, pair: Both<u64, u64>, last: u64) -> u64;
    safe fn reversed(it: Large) -> Large;
    safe fn ninth(_: f64, _: f64, _: f64, _: f64, _: f64, _: f64, _: f64, _: f64, i: f64, times: i32) -> f64;
    safe fn negated(_: i32, _: i32, _: i32, _: i32, _: i32, _: i32, g: i32, wide: i128) -> i128;
    safe fn widened(sign: Sign) -> i64;
    safe fn total(numbers: &[u32]) -> u32;
    safe fn find(is_there: bool) -> Option<Combine>;

    #[link_name = "snprintf"]
    fn format_float(to: &mut [u8], format: *const c_char, value: f64) -> c_int;
}

/// Only a static points to it, and it needs tables of its own.
extern "C" fn first(a: Point, b: Point) -> Point {
    vec![Both(a, b)][0].0
}

static COMBINERS: [Combine; 2] = [add_points, first];

fn twice<T: Copy>(combine: Combine, point: Point, extra: T) -> (Point, T) {
    (combine(point, point), extra)
}

fn sum<I: Iterator>(by: extern "C" fn(&[I::Item]) -> u32, items: &[I::Item]) -> u32 {
    by(items)
}

fn main() {
    let point = Point { x: 1.0, y: 2.0 };
    assert!(add_points(point, point).y == 4.0);

    let Both(weight, count) = scale(Both(1.5, -2), 3);
    assert!(weight == 4.5 && count == -6);

    assert!(after_five(1, 1, 1, 1, 1, Both(2, 3), 4) == 4325);

    let mut bytes = [0; 21];
    bytes[0] = 7;
    assert!(reversed(Large(bytes)).0[20] == 7);

    assert!(ninth(0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 2.5, 2) == 5.0);
    assert!(negated(0, 0, 0, 0, 0, 0, 1, 1 << 100) == 1 - (1 << 100));
    assert!(widened(Sign::Minus) == -1 && widened(Sign::Plus) == 1);
    assert!(total(&[1, 2, 3]) == 6 && sum::<Range<u32>>(total, &[4, 5]) == 9);

    let mut text = [0; 8];
    let length = unsafe { format_float(&mut text, "%.1f\0".as_bytes().as_ptr() as *const c_char, 2.5) };
    assert!(length == 3 && text[0] == b'2' && text[2] == b'5');

    assert!(find(false).is_none());
    assert!(twice(find(true).unwrap(), point, ()).0.x == 2.0);
    assert!(COMBINERS[0](point, point).x == 2.0 && COMBINERS[1](point, point).x == 1.0);
}
