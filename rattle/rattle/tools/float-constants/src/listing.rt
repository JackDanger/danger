// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The form of the output.

/// Names the file of `library/core/src/num/elementary` that has what follows.
pub fn file(name: &str) {
    println!("{name}");
}

pub fn heading(name: &str) {
    println!("  // {name}");
}

/// Numbers that the source may spread over an expression, or negate.
pub fn numbers(name: &str, values: &[f64]) {
    heading(name);
    for value in values {
        println!("    {value:?}");
    }
}

/// The same for `f32`s.
pub fn narrow_numbers(name: &str, values: &[f64]) {
    heading(name);
    for &value in values {
        println!("    {:?}", value as f32);
    }
}

/// A row of a table, as the source has it.
pub fn row(values: &[f64]) {
    println!("    {values:?},");
}
