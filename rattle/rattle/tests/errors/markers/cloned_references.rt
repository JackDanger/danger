// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A clone of a `&pin const` would otherwise pin whatever this gave.

struct Node(Option<Box<Node>>);

impl<'a> Clone for &'a Node {
    fn clone(&self) -> Self {
        match &self.0 {
            Some(next) => next,
            None => self,
        }
    }
}
