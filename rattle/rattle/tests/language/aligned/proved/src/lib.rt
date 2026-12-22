// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Proofs go through an aligned struct's fields as through any other's.
#![total]

#[derive(Clone, Copy)]
#[repr(align(64))]
pub struct Line {
    pub count: u8,
}

#[repr(align(32))]
pub struct Padded<T>(pub T);

static FIRST: Line = Line { count: 1 };

pub fn reset(line: &mut Line)
    ensures { line.new.count ≡ 0 }
{
    line.count = 0;
}

pub fn swap<T>(pair: (Padded<T>, Line)) -> (Line, T)
    ensures { result.0.count ≡ pair.1.count }
{
    let (Padded(value), line) = pair;
    (line, value)
}

pub fn first() -> Option<Line> {
    Some(FIRST)
}
