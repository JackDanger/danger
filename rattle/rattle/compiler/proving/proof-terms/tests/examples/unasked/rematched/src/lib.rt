// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An enum is tested again where its variant is known.

#[derive(Clone, Copy)]
pub enum Shape {
    Dot,
    Line(u8),
    Boxed(Option<u8>, u8),
}

pub fn only_three(it: Option<u8>) -> u8
    ensures { result ≡ 3 }
{
    match it {
        Some(number) if matches!(it, Some(3)) => number,
        _ => 3,
    }
}

/// The guard's other arms can't run, and they lose neither variant.
pub fn inner_width(shape: &Shape) -> u8 {
    match shape {
        Shape::Boxed(Some(width), _) if matches!(shape, Shape::Line(1) | Shape::Boxed(_, 2)) => *width,
        _ => 0,
    }
}

pub fn length(shape: Shape) -> u8 {
    let Shape::Line(outer) = shape else { return 0 };
    match shape {
        Shape::Line(inner) => inner - outer,
        Shape::Boxed(_, height) => height + 255,
        Shape::Dot => 0,
    }
}
