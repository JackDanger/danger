// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A closure's `Clone` is derived if a capture's may be written. None of these leaves a goal.

pub fn generic<T: Copy>(value: T) -> T {
    let get = move || value;
    get.clone()()
}

pub fn nested<T: Copy>(value: T, count: u8) -> (T, u8) {
    let inner = move || value;
    let outer = move || (inner(), count);
    outer.clone()()
}

/// The closure's clauses are about its calls, and not its `clone`.
pub fn with_clause<T: Copy>(value: T) -> T {
    let get = move |count: u8| -> T total_if { 0 < count } { value };
    get.clone()(0)
}
