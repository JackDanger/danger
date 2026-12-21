// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A model that hides a wrapper's fields, and still speaks of its parameter's ghost member.

use core::marker::Model;

pub trait Digest {
    ghost message: { Self → ℕ };

    fn add(&mut self, byte: u8)
        ensures { message self.new ≡ message self.old + byte };
}

#[derive(Drop)]
pub struct Wrapper<T> {
    inner: T,
    is_used: bool,
}

/// The value takes that member as an argument.
impl<T> Model for Wrapper<T> {
    ghost Value = { (message : T → ℕ) → ℕ };
    ghost Wrapper = { λ inner is_used. λ message. message inner };
}

impl<T: Digest> Wrapper<T> {
    pub fn new(inner: T) -> Self
        ensures { result T-Digest.message ≡ T-Digest.message inner }
    {
        Wrapper { inner, is_used: false }
    }

    pub fn add(&mut self, byte: u8)
        ensures { self.new T-Digest.message ≡ self.old T-Digest.message + byte }
    {
        self.is_used = true;
        self.inner.add(byte)
    }
}
