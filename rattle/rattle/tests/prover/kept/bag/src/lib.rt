// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A generic type that other crates see only by its model.

use core::marker::Model;

pub struct Bag<T> {
    item: Option<T>,
}

impl<T> Model for Bag<T> {
    ghost Value = { Option T };
    ghost Bag = { λ item. item };
}
