// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A `Box` whose address no contract can see.

use std::marker::Model;

/// Two are the same to a proof if their values are, so one can be written to disk and read back.
#[derive(Drop)]
pub struct Boxed<T> {
    content: Box<T>,
}

impl<T> Model for Boxed<T> {
    ghost Value = { T };

    ghost Boxed = {
        λ content. content
    };
}

impl<T> Boxed<T> {
    pub fn new(value: T) -> Self
        ensures { result ≡ value }
    {
        Boxed {
            content: Box::new(value),
        }
    }

    pub fn get(&self) -> &T
        ensures { result.now ≡ self.now }
    {
        self.content.as_ref()
    }

    pub fn get_mut(&mut self) -> &mut T {
        self.content.as_mut()
    }
}

impl<T: Clone> Clone for Boxed<T> {
    ghost is_clone = { T-Clone.is_clone };

    fn clone(&self) -> Self {
        Boxed {
            content: self.content.clone(),
        }
    }
}

impl<T: PartialEq> PartialEq for Boxed<T> {
    ghost eq = { T-PartialEq.eq };

    ghost laws = { T-PartialEq.laws };

    fn eq(&self, other: &Self) -> bool {
        self.content == other.content
    }
}
