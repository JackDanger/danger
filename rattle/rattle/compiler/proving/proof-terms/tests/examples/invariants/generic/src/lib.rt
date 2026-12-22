// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Invariants that mention a type parameter's values.

use core::marker::Model;

#[derive(Drop)]
pub struct Cursor<T> {
    items: Vec<T>,
    position: usize,
    ghost inside: { position ≤ length items },
}

impl<T> Cursor<T> {
    pub fn new(items: Vec<T>) -> Self {
        Cursor { items, position: 0 }
    }

    pub fn remaining(&self) -> usize {
        self.items.len() - self.position
    }

    pub fn skip(&mut self) {
        if self.position < self.items.len() {
            self.position += 1;
        }
    }
}

fn skip_twice(cursor: &mut Cursor<&mut u8>) -> usize {
    cursor.skip();
    cursor.skip();
    cursor.items.len() - cursor.position
}

pub struct Ring<const N: usize, T> {
    slots: Vec<Option<T>>,
    ghost is_full: { length slots ≡ N },
}

fn size<const N: usize, T>(ring: &Ring<N, T>) -> usize
    ensures { result ≡ N }
{
    ring.slots.len()
}

pub struct Pending<T> {
    items: Vec<T>,
    ghost has_one: { 0 < length items },
}

impl<T> Model for Pending<T> {
    ghost Value = { List T };
    ghost Pending = { λ items. items };
}

fn last_position<T>(pending: &Pending<T>) -> usize {
    pending.items.len() - 1
}

/// It needs no `is_parametric`, since its name keeps the invariant.
#[derive(Drop)]
pub struct Counted<T> {
    items: std::collections::VecDeque<T>,
    count: usize,
    ghost counts: { length items ≡ count },
}

impl<T> Counted<T> {
    pub fn new() -> Self {
        Counted { items: std::collections::VecDeque::new(), count: 0 }
    }

    pub fn spare(&self) -> usize
        ensures { result ≡ 0 }
    {
        self.count - self.items.len()
    }
}
