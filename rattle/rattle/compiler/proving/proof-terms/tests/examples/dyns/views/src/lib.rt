// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A `dyn` says nothing of a method whose types depend on the impl that it hides, and has its others as usual.

pub struct View<T: Shape>(T::Part);

pub trait Shape {
    type Part;

    fn show(&self, view: &View<Self>);

    fn sides(&self) -> u8;

    fn itself(&self) -> &Self;
}

impl Shape for u8 {
    type Part = bool;

    fn show(&self, _: &View<u8>) {}

    fn sides(&self) -> u8 {
        *self
    }

    fn itself(&self) -> &u8 {
        self
    }
}

pub fn hide(it: &u8) -> &dyn Shape<Part = bool> {
    it
}

pub fn call(shape: &dyn Shape<Part = bool>) -> u8 {
    shape.sides()
}

pub fn open(shape: &dyn Shape<Part = bool>) -> u8 {
    shape.itself().sides()
}

/// The `dyn` is the same type inside another trait, which has a witness of its own.
pub trait Canvas {
    fn draw(&self, shape: &dyn Shape<Part = bool>);
}

pub fn draw_on<C: Canvas>(canvas: &C, it: &u8) {
    canvas.draw(it)
}

pub trait Ranked {
    fn rank(&self) -> u8;
}

#[keyed_by(Ranked)]
pub struct Sorted<T: Ranked>(T, T);

/// A supertrait's witness is hidden too.
pub trait Key: Ranked {
    fn is_in(&self, all: &Sorted<Self>) -> bool;

    fn size(&self) -> u8;
}

pub fn size_of_key(key: &dyn Key) -> u8 {
    key.size()
}

/// The same, in a trait that mentions its own `dyn`.
pub trait Node: Ranked {
    fn is_in(&self, all: &Sorted<Self>) -> bool;

    fn visit(&self, other: &dyn Node);
}

pub fn visit_itself(node: &dyn Node) {
    node.visit(node)
}
