// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Generic code lays a type out as the compiler does, so each reads what the other wrote.

use core::mem::{align_of, size_of};

enum Shape<A, B> {
    Empty,
    One(A),
    Both(u8, A, B),
}

impl<A: Copy, B: Copy> Copy for Shape<A, B> {}

impl<A: Copy, B: Copy> Clone for Shape<A, B> {
    fn clone(&self) -> Self {
        *self
    }
}

fn make<A: Copy, B: Copy>(variant: u8, a: A, b: B) -> Shape<A, B> {
    match variant {
        0 => Shape::Empty,
        1 => Shape::One(a),
        _ => Shape::Both(variant, a, b),
    }
}

fn variant_of<A, B>(shape: &Shape<A, B>) -> u8 {
    match shape {
        Shape::Empty => 0,
        Shape::One(_) => 1,
        Shape::Both(n, _, _) => *n,
    }
}

fn wrap<T: Copy>(depth: u8, value: T) -> Option<Option<T>> {
    match depth {
        0 => None,
        1 => Some(None),
        _ => Some(Some(value)),
    }
}

fn or_else<T: Copy>(option: Option<T>, default: T) -> T {
    match option {
        Some(value) => value,
        None => default,
    }
}

fn nothing<T>() -> Option<T> {
    None
}

fn pair<T>(first: T, second: T) -> [T; 2] {
    [first, second]
}

fn measure<A, B>() -> usize {
    100 * size_of::<Option<Shape<A, B>>>() + align_of::<Option<Shape<A, B>>>()
}

fn tags_in_front() -> bool {
    let has_fields = match make(2, 300u16, 7u64) {
        Shape::Both(n, a, b) => n == 2 && a == 300 && b == 7,
        _ => false,
    };
    let is_empty = match make(0, 1u32, 2u32) {
        Shape::Empty => true,
        _ => false,
    };

    has_fields
        && is_empty
        && variant_of(&Shape::<u16, u64>::One(5)) == 1
        && variant_of(&Shape::Both(9, 1u32, ())) == 9
}

fn tags_in_niches() -> bool {
    let nests = match (wrap(0, true), wrap(1, true), wrap(2, false)) {
        (None, Some(None), Some(Some(false))) => true,
        _ => false,
    };
    let is_null = match nothing::<&u8>() {
        None => true,
        Some(_) => false,
    };
    let (a, b) = (1u8, 2u8);

    nests && is_null && *or_else(Some(&a), &b) == 1 && *or_else(None, &b) == 2
}

pub fn pass() -> bool {
    let size = size_of::<Option<Shape<u16, u64>>>();

    tags_in_front()
        && tags_in_niches()
        && or_else(Some(500u16), 0) == 500
        && or_else(None, 70000u32) == 70000
        && pair(3u16, 4u16)[1] == 4
        && measure::<u16, u64>() == 100 * size + 8
}
