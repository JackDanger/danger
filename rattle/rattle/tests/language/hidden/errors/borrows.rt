// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// A `dyn` that is opened before a branch stays borrowed until the call, and lends to what that gives.

trait Shape: Clone + Drop {}

impl Shape for &u8 {}

fn moved_first(shape: Box<dyn Shape>, is_wanted: bool) {
    let mut copy = None;
    if is_wanted {
        drop(shape);
        copy = Some(shape.clone());
    }
}

fn not_assigned(first: &dyn Shape, is_wanted: bool) {
    let shape;
    if is_wanted {
        shape = first;
    }
    let copy = if is_wanted { Some(shape.clone()) } else { None };
}

fn outlives_a_loan(is_wanted: bool) {
    let copy;
    {
        let byte = 1u8;
        let lent = &byte;
        let shape: &dyn Shape = &lent;
        copy = if is_wanted { Some(shape.clone()) } else { None };
    }
    drop(copy);
}

fn outlives_a_loan_in_a_loop() {
    let mut copies;
    {
        let byte = 1u8;
        let lent = &byte;
        let shape: &dyn Shape = &lent;
        copies = Vec::new();
        for _ in 0..2 {
            copies.push(shape.clone());
        }
    }
    drop(copies);
}

fn opened_again(holder: Box<&dyn Shape>) {
    let shape: &&dyn Shape = &holder;
    let first = (*shape).clone();
    drop(holder);
    let second = (*shape).clone();
}
