// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A method that is passed by name is called at a lifetime of the function that names it.

#![dialect(Rust)]

pub fn texts(numbers: &[u8]) -> Vec<String> {
    numbers.iter().map(ToString::to_string).collect()
}

pub fn clones<T: Clone>(items: &[T]) -> Vec<T> {
    items.iter().map(Clone::clone).collect()
}
