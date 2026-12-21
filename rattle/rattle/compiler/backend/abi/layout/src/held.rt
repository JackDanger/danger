// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! How many types one holds, as a new table would count them. So whether a type holds too many doesn't
//! depend on what was laid out before it.

use crate::concrete::{Concrete, Node};
use crate::interner::Interner;
use crate::memo::{Contents, Entry, Memo};
use crate::shape::{Parts, Shape};

#[derive(Drop)]
pub(crate) struct Held {
    /// For each node with an entry, at least its count. A type that is held twice may count twice.
    bounds: Vec<u32>,
    /// For each node, the last request that counted it. The type that was asked for holds them all.
    counted_in: Vec<u64>,
    request: u64,
    counted: u32,
    pending: Vec<Concrete>,
}

impl Held {
    pub(crate) fn new() -> Self {
        Held {
            bounds: Vec::new(),
            counted_in: Vec::new(),
            request: 1,
            counted: 0,
            pending: Vec::new(),
        }
    }

    pub(crate) fn clear(&mut self) {
        self.bounds.clear();
        self.restart();
    }

    /// For the next type that is asked for.
    #[inline]
    pub(crate) fn restart(&mut self) {
        self.request = self.request.wrapping_add(1);
        self.counted = 0;
    }

    /// At least the count of the new entry's type, itself included. If it is `most` or more, the type
    /// that was asked for holds as many.
    #[inline]
    #[partial]
    pub(crate) fn count(&mut self, entry: &Entry, memo: &Memo, nodes: &Interner, most: u32) -> u32 {
        add_held(entry, nodes, &mut self.pending);
        let mut count = 1u32;
        while let Some(ty) = self.pending.pop() {
            // A scalar has no entry.
            if let Some(bound) = self.bounds.get(ty.index as usize) {
                count = count.saturating_add(*bound);
            }
        }
        if count >= most {
            count = self.walk(entry, memo, nodes, most);
        }
        set(&mut self.bounds, entry.ty.index, count, 0);
        count
    }

    /// Goes on with the request's count, and stops once that is past `most`.
    #[cold]
    #[partial]
    fn walk(&mut self, entry: &Entry, memo: &Memo, nodes: &Interner, most: u32) -> u32 {
        self.is_new(entry.ty);
        add_held(entry, nodes, &mut self.pending);
        while let Some(ty) = self.pending.pop() {
            if self.counted <= most
                && let Some(held) = memo.get(ty)
                && self.is_new(ty)
            {
                add_held(held, nodes, &mut self.pending);
            }
        }
        self.counted
    }

    /// Counts it, unless the request has.
    fn is_new(&mut self, ty: Concrete) -> bool {
        if self.counted_in.get(ty.index as usize) == Some(&self.request) {
            return false;
        }
        set(&mut self.counted_in, ty.index, self.request, 0);
        self.counted = self.counted.saturating_add(1);
        true
    }
}

#[inline]
fn add_held(entry: &Entry, nodes: &Interner, out: &mut Vec<Concrete>) {
    match &entry.contents {
        Contents::Array(shape) | Contents::Simd(shape) | Contents::Instance(shape) => {
            add_parts(shape, out)
        }
        Contents::MaybeUninit => {
            if let Some(Node::MaybeUninit(held)) = nodes.try_get(entry.ty.index) {
                out.push(held);
            }
        }
        Contents::Shared(..) => {}
    }
}

#[inline]
fn add_parts(shape: &Shape, out: &mut Vec<Concrete>) {
    match &shape.parts {
        Parts::Elements(elements) => out.push(elements.ty()),
        Parts::Variants(variants) => {
            'variants: for variant in variants.as_slice() {
                'fields: for field in variant.fields.as_slice() {
                    out.push(field.ty);
                }
            }
        }
    }
}

#[inline]
fn set<T: Copy>(all: &mut Vec<T>, index: u32, value: T, none: T) {
    if all.len() <= index as usize {
        all.resize(2 * index as usize + 1, none);
    }
    all[index as usize] = value;
}
