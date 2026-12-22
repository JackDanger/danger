// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An inline buffer in safe code.

#![total]

use std::marker::Model;
use std::slot::{self, Slot};

pub struct Stack<T> {
    slots: [Slot<T>; 8],
    len: usize,
    ghost packed: { len ≤ 8 × specs.AreFullIn slots 0 len },
}

impl<T> Model for Stack<T> {
    ghost Value = { List T };
    ghost Stack = { λ slots len. specs.contents (specs.take len slots) };
}

impl<T> Stack<T> {
    pub fn new() -> Stack<T>
        ensures { result ≡ [] }
    {
        Stack {
            slots: slot::empty_array(),
            len: 0,
        }
    }

    pub fn push(&mut self, value: T)
        requires { length self.old < 8 }
        ensures { self.new ≡ self.old ++ [ value ] }
    {
        self.slots[self.len].put(value);
        self.len += 1;
    }

    pub fn pop(&mut self) -> T
        requires { 0 < length self.old }
        ensures { self.old ≡ self.new ++ [ result ] }
    {
        self.len -= 1;
        self.slots[self.len].take()
    }

    pub fn as_slice(&self) -> &[T]
        ensures { result.now ≡ self.now }
    {
        slot::values(&self.slots[..self.len])
    }

    pub fn finish(self)
        requires { self ≡ [] }
    {
        let Stack { slots: _, len: _ } = self;
    }
}
