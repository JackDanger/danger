// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

ghost { from Rattle.limits.specs.TheConstants use SMALL_VEC_ITEMS };
ghost { from RattleLemmas.Options use IsSome, option_to_list };
ghost { from RattleLemmas.Tests use ◌==◌ };

use limits::SMALL_VEC_ITEMS;
use std::marker::Model;

/// A vector that allocates only when it is long.
#[derive(Drop)]
pub struct SmallVec<T: Copy> {
    items: Items<T>,
}

#[derive(Drop)]
enum Items<T: Copy> {
    /// An array needs an initial value, so there is none before the first item.
    Empty,
    Inline(Inline<T>),
    /// A list that once grew too long stays here.
    Heap(Vec<T>),
}

impl<T: Copy> Model for SmallVec<T> {
    ghost { from Rattle.base.specs.SmallVec use contents };

    ghost Value = { List T };

    ghost SmallVec = {
        λ items. contents items
    };
}

impl<T: Copy> SmallVec<T> {
    #[inline(always)]
    pub fn new() -> Self
        ensures { result ≡ [] }
    {
        SmallVec {
            items: Items::Empty,
        }
    }

    #[inline]
    pub fn from_slice(items: &[T]) -> Self
        ensures { result ≡ items.now }
    {
        let items = match items.first() {
            None => Items::Empty,
            Some(&first) if items.len() <= SMALL_VEC_ITEMS => {
                Items::Inline(Inline::copy_of(items, first))
            }
            Some(_) => Items::Heap(heap_copy(items)),
        };
        SmallVec { items }
    }

    #[inline]
    pub fn push(&mut self, item: T)
        ensures { self.new ≡ self.old ++ [ item ] }
    {
        match &mut self.items {
            Items::Empty => self.items = Items::Inline(Inline::one(item)),
            Items::Inline(items) if items.len() < SMALL_VEC_ITEMS => items.push(item),
            _ => self.push_to_heap(item),
        }
    }

    #[inline]
    pub fn pop(&mut self) -> Option<T>
        ensures items { self.old ≡ self.new ++ option_to_list result }
        ensures variant { IsSome result ↔ (0 < length self.old) }
    {
        match &mut self.items {
            Items::Empty => None,
            Items::Inline(items) => items.pop(),
            Items::Heap(items) => items.pop(),
        }
    }

    #[inline]
    pub fn truncate(&mut self, len: usize)
        ensures { self.new ≡ take len self.old }
    {
        match &mut self.items {
            Items::Empty => {}
            Items::Inline(items) => items.truncate(len),
            Items::Heap(items) => items.truncate(len),
        }
    }

    pub fn extend_from_slice(&mut self, items: &[T])
        ensures { self.new ≡ self.old ++ items.now }
    {
        for &item in items {
            self.push(item);
        }
    }

    #[inline]
    pub fn as_slice(&self) -> &[T]
        ensures { result.now ≡ self.now }
    {
        match &self.items {
            Items::Empty => &[],
            Items::Inline(items) => items.as_slice(),
            Items::Heap(items) => items.as_slice(),
        }
    }

    #[inline]
    pub fn len(&self) -> usize
        ensures { result ≡ length self.now }
    {
        match &self.items {
            Items::Empty => 0,
            Items::Inline(items) => items.len(),
            Items::Heap(items) => items.len(),
        }
    }

    #[inline]
    pub fn is_empty(&self) -> bool
        ensures { result ≡ (length self.now == 0) }
    {
        self.len() == 0
    }

    #[cold]
    #[inline(never)]
    fn push_to_heap(&mut self, last: T)
        ensures { self.new ≡ self.old ++ [ last ] }
    {
        if let Items::Heap(items) = &mut self.items {
            return items.push(last);
        }
        let mut items = heap_copy(self.as_slice());
        items.push(last);
        self.items = Items::Heap(items);
    }
}

/// It leaves room to grow.
fn heap_copy<T: Copy>(items: &[T]) -> Vec<T>
    ensures { result ≡ items.now }
{
    let mut heap = Vec::with_capacity(4 * SMALL_VEC_ITEMS);
    heap.extend_from_copies(items);
    heap
}

/// The first `len` of the array's items.
#[derive(Drop)]
struct Inline<T: Copy> {
    len: u32,
    items: [T; SMALL_VEC_ITEMS],
    ghost invariant: {
        len ≤ SMALL_VEC_ITEMS × (length items ≡ SMALL_VEC_ITEMS)
    },
}

impl<T: Copy> Model for Inline<T> {
    ghost Value = { List T };

    ghost Inline = {
        λ len items. take len items
    };
}

impl<T: Copy> Inline<T> {
    #[inline]
    fn one(item: T) -> Self
        ensures { result ≡ [ item ] }
    {
        Inline {
            len: 1,
            items: [item; SMALL_VEC_ITEMS],
        }
    }

    #[inline]
    fn copy_of(items: &[T], filler: T) -> Self
        requires { length items.now ≤ SMALL_VEC_ITEMS }
        ensures { result ≡ items.now }
    {
        let mut copy = Inline {
            len: 0,
            items: [filler; SMALL_VEC_ITEMS],
        };
        for &item in items {
            copy.push(item);
        }
        copy
    }

    #[inline]
    fn len(&self) -> usize
        ensures { result ≡ length self.now }
    {
        self.len as usize
    }

    #[inline]
    fn as_slice(&self) -> &[T]
        ensures { result.now ≡ self.now }
    {
        &self.items[..self.len as usize]
    }

    #[inline]
    fn push(&mut self, item: T)
        requires { length self.old < SMALL_VEC_ITEMS }
        ensures { self.new ≡ self.old ++ [ item ] }
    {
        self.items[self.len as usize] = item;
        self.len += 1;
    }

    #[inline]
    fn pop(&mut self) -> Option<T>
        ensures items { self.old ≡ self.new ++ option_to_list result }
        ensures variant { IsSome result ↔ (0 < length self.old) }
    {
        if self.len == 0 {
            return None;
        }
        self.len -= 1;
        Some(self.items[self.len as usize])
    }

    #[inline]
    fn truncate(&mut self, len: usize)
        ensures { self.new ≡ take len self.old }
    {
        if len < self.len as usize {
            self.len = len as u32;
        }
    }
}
