// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A trait's methods may mention its own `dyn`.

use std::boxed::Box;

pub trait Cause {
    fn source(&self) -> Option<&(dyn Cause + 'static)>;
}

pub struct Root;

pub struct Wrapped(pub Root);

impl Cause for Root {
    fn source(&self) -> Option<&(dyn Cause + 'static)> {
        None
    }
}

impl Cause for Wrapped {
    fn source(&self) -> Option<&(dyn Cause + 'static)> {
        Some(&self.0)
    }
}

pub fn has_two_sources(cause: &(dyn Cause + Sync)) -> bool {
    match cause.source() {
        Some(inner) => inner.source().is_some(),
        None => false,
    }
}

pub trait Node {
    fn accept(&self, visitor: &mut dyn Visitor);
}

pub trait Visitor {
    fn visit(&mut self, node: &dyn Node, depth: usize);
}

impl Node for u8 {
    fn accept(&self, visitor: &mut dyn Visitor) {
        visitor.visit(self, 0)
    }
}

/// It leads back to itself only as a supertrait.
pub trait Duplicate {
    fn duplicate(&self) -> Box<dyn Shape + Drop>;
}

pub trait Shape: Duplicate {
    fn sides(&self) -> u8;
}

impl Duplicate for u8 {
    fn duplicate(&self) -> Box<dyn Shape + Drop> {
        Box::new(*self)
    }
}

impl Shape for u8 {
    fn sides(&self) -> u8 {
        *self
    }
}

pub fn sides_of_a_copy(shape: &dyn Shape) -> u8 {
    shape.duplicate().duplicate().sides()
}
