// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A type with only the lawful impls, and a function that needs them.

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Tight(pub u8);

pub fn is_less<T: Ord>(one: &T, other: &T) -> bool {
    one < other
}
