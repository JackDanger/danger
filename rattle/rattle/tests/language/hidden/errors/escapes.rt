// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// A hidden type is used where another `dyn`, or none, is open.

trait Shape: Clone + Drop {
    fn same(&self, other: &Self) -> bool;
}

fn two_values(first: &dyn Shape, second: &dyn Shape) -> bool {
    first.same(&second.clone())
}

fn reassigned<'a>(mut shape: &'a dyn Shape, other: &'a dyn Shape) -> bool {
    let copy = shape.clone();
    shape = other;
    shape.same(&copy)
}

fn two_passes(shapes: &[&dyn Shape]) {
    let mut copies = Vec::new();
    for &shape in shapes {
        copies.push(shape.clone());
    }
}

fn not_a_variable(shapes: &[&dyn Shape], is_wanted: bool) -> bool {
    let copy = if is_wanted { Some(shapes[0].clone()) } else { None };
    copy.is_some()
}

fn may_change(mut shape: &dyn Shape, is_wanted: bool) {
    let copy;
    if is_wanted {
        copy = shape.clone();
    }
    loop {}
}

fn assigned_in_each_arm<'a>(first: &'a dyn Shape, second: &'a dyn Shape, is_first: bool) {
    let (shape, copy);
    if is_first {
        shape = first;
        copy = shape.clone();
    } else {
        shape = second;
        copy = shape.clone();
    }
}

fn before_it_is_assigned(shapes: &[&dyn Shape]) {
    let mut copies = Vec::new();
    let shape = shapes[0];
    copies.push(shape.clone());
}

fn out_of_a_guard(first: &dyn Shape, second: &dyn Shape) {
    let mut copies = Vec::new();
    match (first, second) {
        (shape, _) | (_, shape) if { copies.push(shape.clone()); false } => {}
        _ => {}
    }
}

fn from_a_closure(first: &dyn Shape, second: &dyn Shape) -> bool {
    let copy = |shape: &dyn Shape| shape.clone();
    copy(first).same(&copy(second))
}

fn into_a_capture(shape: &dyn Shape) {
    let mut kept = None;
    let mut keep = || kept = Some(shape.clone());
    keep();
}

fn behind_impl(shape: &'static dyn Shape) -> impl Drop {
    shape.clone()
}

async fn in_a_future(shape: &dyn Shape) {
    shape.clone();
}

trait Seed {
    async fn grow(&self);
}

async fn without_drop(seed: &(dyn Seed + Drop)) {
    seed.grow().await;
}
