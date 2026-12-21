// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Operators, casts, constructors and switches.

enum Shape {
    Dot,
    Line(u8),
    Box(u8, u8),
}

struct Size {
    width: u8,
    height: u8,
}

fn mean(a: u8, b: u8) -> u8
    ensures { result ≡ (a + b) / 2 }
{
    ((a as u16 + b as u16) >> 1) as u8
}

fn next_index(index: usize, length: usize) -> usize
    ensures { result ≤ length }
{
    let next = if index < length { index + 1 } else { 0 };
    if next != length { next + 1 } else { next }
}

fn predecessor(n: u32) -> u32
    ensures { result ≡ n - 1 }
{
    match n {
        0 | 1 => 0,
        2 => 1,
        _ => n - 1,
    }
}

fn is_negative(n: i32) -> bool {
    if n <= -1 { true } else { !(n >= 0) }
}

fn size(shape: Shape) -> Size
    ensures { result.height ≤ 255 }
{
    match shape {
        Shape::Box(width, height) => Size { width, height },
        _ => Size { width: 0, height: 1 },
    }
}

fn half(a: i32) -> i32 {
    a / 2
}

fn ratio(a: i32, b: i32) -> i32 {
    if b == 3 { a / b } else { 0 }
}

fn twice_negated(n: u8) -> u8
    ensures { result ≡ 0 }
{
    if !(n != 0) {
        return n;
    }
    0
}

fn gap(a: u8, b: u8) -> u8 {
    if (a < b) != true { a - b } else { 0 }
}

fn is_failure(status: isize) -> u8
    ensures { result ≡ 1 → status <ℤ pos 0 }
{
    match status {
        -1 | -2 => 1,
        _ => 0,
    }
}

/// One variant has a struct's name, and the other has the enum's.
enum Extent {
    Size(Size),
    Extent,
}

fn extent(size: Size) -> Extent
    ensures { (it : types.Size-Type) → it ≡ size → result ≡ types.Size it }
{
    Extent::Size(size)
}
