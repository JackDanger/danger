// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `offset_of!`.

use std::mem::offset_of;

#[repr(C)]
struct Inner(u16, u64);

#[repr(C)]
struct Outer {
    first: u8,
    second: u32,
    inner: Inner,
}

#[repr(C)]
struct After<T> {
    byte: u8,
    value: T,
}

#[repr(C)]
struct Lent<'a> {
    byte: u8,
    text: &'a u8,
}

const SECOND: usize = offset_of!(Outer, second);

static BEFORE_INNER: [u8; offset_of!(Outer, inner)] = [1; 8];

fn value_at<T>() -> usize {
    offset_of!(After<T>, value) + offset_of!(After<T>, byte)
}

fn main() {
    println!("{} {}", offset_of!(Outer, first), SECOND);
    println!("{}", BEFORE_INNER.len());
    println!("{} {}", offset_of!(Outer, inner.0), offset_of!(Outer, inner.1,));
    println!("{} {}", value_at::<u16>(), value_at::<Inner>());
    println!("{} {}", offset_of!((u8,), 0), offset_of!(Lent<'static>, text));

    let pair = ((1u8, 2u64), 3u16);
    let start = &raw const pair;
    let field = &raw const pair.0.1;
    println!("{}", field.addr() - start.addr() == offset_of!(((u8, u64), u16), 0.1));
}
