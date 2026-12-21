// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A type that is `Copy` by such a field, in a struct that the function has no variable of.

pub trait Curve {
    type Field: Copy;
}

pub struct Point<C: Curve>(C::Field, C::Field);

impl<C: Curve> Clone for Point<C> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<C: Curve> Copy for Point<C> {}

pub enum Shape<C: Curve> {
    Dot(Option<Point<C>>),
    Line([(Point<C>, u8); 2]),
}

impl<C: Curve> Clone for Shape<C> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<C: Curve> Copy for Shape<C> {}

pub fn first<C: Curve>(shapes: &[Shape<C>]) -> Option<Shape<C>> {
    shapes.first().copied()
}

pub fn fill<C: Curve>(to: &mut [Point<C>], from: &[Point<C>]) {
    to.copy_from_slice(from);
}

pub struct Twisted<C>(C);

impl<C: Curve> Curve for Twisted<C> {
    type Field = C::Field;
}

/// It only points to ever larger types.
pub struct Tower<'a, C: Curve>(C::Field, Option<&'a Tower<'a, Twisted<C>>>);

impl<C: Curve> Clone for Tower<'_, C> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<C: Curve> Copy for Tower<'_, C> {}
