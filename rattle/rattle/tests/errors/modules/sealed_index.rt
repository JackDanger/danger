// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// A wrong `span` would lend one element twice, so only core implements the trait.

use core::slice::GetDisjointMutIndex;

#[derive(Clone, Copy)]
struct Twice;

impl<'a, T> GetDisjointMutIndex<'a, T> for Twice {
    type Output = &'a mut [T];

    fn is_in_bounds(&self, len: usize) -> bool {
        true
    }

    fn span(&self, len: usize) -> (usize, usize) {
        (0, len + 1)
    }

    fn narrow(&self, part: &'a mut [T]) -> &'a mut [T] {
        part
    }
}

impl<'a, T> GetDisjointMutIndex<'a, T> for usize as Past {
    type Output = &'a mut [T];

    fn is_in_bounds(&self, len: usize) -> bool {
        true
    }

    fn span<S: Copy>(&self, len: usize, seal: S) -> (usize, usize) {
        (0, len + 1)
    }

    fn narrow(&self, part: &'a mut [T]) -> &'a mut [T] {
        part
    }
}
