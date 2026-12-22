// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Opens `dyn`s whose types only a later crate knows.

pub trait Shape: Clone + Drop {
    fn sides(&self) -> u64;
    fn children(&self) -> Vec<Self>;
    fn parent(&self) -> Option<Self>;
    fn join(&self, other: &Self) -> Self;
    fn split_off(&mut self, sides: u64) -> Self;
    fn into_sides(self) -> u64;
}

pub fn boxed<'a>(shape: &(dyn Shape + 'a)) -> Box<dyn Shape + 'a> {
    Box::new(shape.clone())
}

pub fn sides_below(shape: &dyn Shape) -> u64 {
    shape.children().iter().fold(0, |sum, child| sum + child.sides())
}

pub fn with_parent(shape: &dyn Shape) -> u64 {
    let Some(parent) = shape.parent() else {
        return 0;
    };
    shape.join(&parent).sides()
}

pub fn halve(shape: &mut dyn Shape) -> u64 {
    shape.split_off(shape.sides() / 2).sides()
}

/// The guard opens a different `dyn` for each alternative.
pub fn first_large<'a>(left: &'a dyn Shape, right: &'a dyn Shape) -> u64 {
    match (left, right) {
        (shape, _) | (_, shape) if shape.clone().sides() > 5 => shape.clone().sides(),
        _ => 0,
    }
}

/// The guard and the arm each open it.
pub fn child_count(shape: Option<&dyn Shape>) -> usize {
    match shape {
        Some(it) if it.children().len() > 0 => it.children().len(),
        _ => 0,
    }
}

/// Nothing releases the copy, which still has to last.
pub fn assert_sides(shape: &dyn Shape, sides: u64) {
    if shape.sides() != sides {
        let copy = shape.clone();
        let again: &dyn Shape = &copy;
        panic!("it has {} sides", again.sides());
    }
}

pub trait Source {
    type Item: Shape;

    fn make(&self) -> Self::Item;
    fn weigh(&self, item: Self::Item) -> u64;
}

pub fn round_trip(source: &dyn Source) -> u64 {
    let item = source.make();
    item.sides() + source.weigh(item)
}
