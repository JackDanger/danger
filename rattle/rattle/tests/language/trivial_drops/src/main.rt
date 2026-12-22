// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Generic values that may be lost, though nothing says that their parameters may.

#[derive(Clone, Copy)]
struct Tagged<T> {
    value: T,
    tag: u8,
}

#[derive(Drop)]
struct Buffer<const N: usize>([u8; N]);

fn assumed<T>(tagged: Tagged<T>) -> u8
where
    Tagged<T>: Copy,
{
    tagged.tag
}

fn assumed_of_library<T>(option: Option<T>) -> bool
where
    Option<T>: Copy,
{
    option.is_some()
}

fn by_length<const N: usize>(_buffer: Buffer<N>) -> u8 {
    0
}

fn main() -> u8 {
    if assumed_of_library(Some(1u8)) {
        assumed(Tagged { value: 1u8, tag: 0 }) + by_length(Buffer([1, 2]))
    } else {
        1
    }
}
