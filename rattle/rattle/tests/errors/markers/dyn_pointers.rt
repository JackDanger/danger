// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The borrow checker takes a `&dyn` to have no drop, so this one could run after its borrow ends.

trait Shape {}

impl<'a> Drop for &'a dyn Shape {
    fn drop(&mut self) {}
}

impl<'a> Clone for &'a dyn Shape {
    fn clone(&self) -> Self {
        *self
    }
}
