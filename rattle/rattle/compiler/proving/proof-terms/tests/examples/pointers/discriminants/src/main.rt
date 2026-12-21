// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `mem::discriminant` as a closure and as a pointer.

#![dialect(Rust)]

use std::mem::{Discriminant, discriminant};

enum Shape {
    Dot,
    Line(u8),
}

enum Empty {}

fn main() -> u8 {
    let shapes = [Shape::Dot, Shape::Line(1), Shape::Line(2)];
    let kinds: Vec<Discriminant<Shape>> = shapes.iter().map(discriminant).collect();
    let pointer: fn(&Shape) -> Discriminant<Shape> = discriminant;
    let checks = [
        kinds[0] != kinds[1],
        kinds[1] == pointer(&shapes[2]),
        None::<&Empty>.map(discriminant).is_none(),
    ];
    checks.iter().filter(|it| **it).count() as u8
}
