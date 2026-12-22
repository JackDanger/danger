// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

pub trait Shape: Clone {
    fn sides(&self) -> u8
        ensures { result ≤ 8 };

    fn children(&self) -> Vec<Self>;

    fn split_off(&mut self) -> Option<Self>;
}

/// The fact outlasts the clone's scope.
pub fn twin_sides(shape: &dyn Shape) -> u8
    ensures { result ≤ 8 }
{
    let sides = {
        let twin = shape.clone();
        twin.sides()
    };
    sides
}

pub fn child_sides(shape: &dyn Shape) -> u8 {
    let mut total = 0u8;
    for child in shape.children() {
        total = total.wrapping_add(child.sides());
    }
    total
}

/// It leaves two scopes by a `return`, and by a `break`.
pub fn last_piece(shape: &mut dyn Shape, other: &dyn Shape) -> u8
    ensures { result ≤ 8 }
{
    loop {
        let twin = other.clone();
        let Some(piece) = shape.split_off() else {
            break;
        };
        if piece.children().is_empty() {
            return twin.sides();
        }
    }
    0
}

pub trait Maker<T> {
    type Made: Shape;

    fn make(&self, from: T) -> Self::Made;
}

/// The `dyn` doesn't say what it makes.
pub fn made_sides(maker: &dyn Maker<bool>) -> u8
    ensures { result < 9 }
{
    maker.make(true).sides()
}
