// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A list that is indexed by `u32`. Adding to it aborts if there is no room for another index.

ghost { from RattleLanguage.Options use repeat };
ghost { from RattleLemmas.Options use IfSome, MatchOption };
ghost { from native.List use get_elem? as slice_get, set };

use base::checked;
use mir::Element;
use std::marker::Model;

#[derive(Drop)]
pub struct Table<T> {
    items: Vec<T>,
    ghost invariant: {
        length items < 2 ^ 32
    },
}

impl<T> Model for Table<T> {
    ghost Value = { List T };

    ghost Table = {
        λ items. items
    };
}

/// Some neighboring items of a table.
#[derive(Clone, Copy)]
pub struct Span {
    pub start: u32,
    pub end: u32,
}

impl Span {
    #[inline]
    pub fn len(self) -> u32
        requires { self.start ≤ self.end }
        ensures { result ≡ self.end - self.start }
    {
        self.end - self.start
    }

    #[inline]
    pub fn nth(self, index: u32) -> Option<u32>
        requires { self.start ≤ self.end }
        ensures { IfSome result λ it. (it ≡ self.start + index) × (it < self.end) }
    {
        if index < self.len() {
            Some(self.start + index)
        } else {
            None
        }
    }
}

impl<T: Copy> Table<T> {
    pub fn new() -> Self
        ensures { result ≡ [] }
    {
        Table { items: Vec::new() }
    }

    /// It takes this many items before it grows.
    pub fn with_room(room: u32) -> Self
        ensures { result ≡ [] }
    {
        Table {
            items: Vec::with_capacity(room as usize),
        }
    }

    pub fn filled(len: u32, value: T) -> Self
        ensures { result ≡ repeat len value }
    {
        let mut items = Vec::with_capacity(len as usize);
        for counter in 0..len {
            items.push(value);
        }
        Table { items }
    }

    #[inline]
    pub fn len(&self) -> u32
        ensures { result ≡ length self.now }
    {
        self.items.len() as u32
    }

    #[inline]
    pub fn item(&self, index: u32) -> T
        requires { index < length self.now }
        ensures { slice_get self.now index ≡ Some result }
    {
        self.items[index as usize]
    }

    #[inline]
    pub fn put(&mut self, index: u32, value: T)
        requires { index < length self.old }
        ensures { self.new ≡ set self.old index value }
    {
        self.items[index as usize] = value;
    }

    #[inline]
    pub fn try_get(&self, index: u32) -> Option<T>
        ensures { result ≡ slice_get self.now index }
    {
        self.items.as_slice().get(index as usize).copied()
    }

    /// Returns the item's index.
    #[inline]
    pub fn push(&mut self, value: T) -> u32
        ensures index { result ≡ length self.old }
        ensures items { self.new ≡ self.old ++ [ value ] }
        ensures room { result + 1 < 2 ^ 32 }
    {
        let index = next_index(self.items.len());
        self.items.push(value);
        index
    }

    #[inline]
    pub fn pop(&mut self) -> Option<T>
        ensures {
            MatchOption result
              ((self.old ≡ []) × (self.new ≡ []))
              λ last. self.old ≡ self.new ++ [ last ]
        }
    {
        self.items.pop()
    }

    #[inline]
    pub fn truncate(&mut self, len: u32)
        ensures { self.new ≡ take len self.old }
    {
        self.items.truncate(len as usize);
    }

    /// The index of the item that has this many after it.
    #[inline]
    pub fn from_end(&self, count: u32) -> u32
        requires { count < length self.now }
        ensures { result + count + 1 ≡ length self.now }
    {
        self.len() - count - 1
    }

    /// The items from `start` on.
    #[inline]
    pub fn since(&self, start: u32) -> Span
        requires { start ≤ length self.now }
        ensures { result ≡ record { start = start; end = length self.now } }
    {
        Span {
            start,
            end: self.len(),
        }
    }

    #[inline]
    pub fn as_slice(&self) -> &[T]
        ensures { result.now ≡ self.now }
    {
        self.items.as_slice()
    }
}

impl Table<u32> {
    /// Adds zeros until the table has the index.
    pub fn reach(&mut self, index: u32)
        ensures more { (more : List ℕ) × (self.new ≡ self.old ++ more) }
        ensures reaches { index < length self.new }
    {
        let len = next_index(index as usize) as usize + 1;
        let lacking = len.saturating_sub(self.items.len());
        if lacking > 0 {
            self.items.append(&mut vec![0; lacking]);
        }
    }
}

/// The index of an item that is added to this many. It aborts if that leaves no room to count them.
#[inline]
pub fn next_index(len: usize) -> u32
    requires { len < 2 ^ 63 }
    ensures index { result ≡ len }
    ensures room { len + 1 < 2 ^ 32 }
{
    checked::to_u32(len + 1) - 1
}

/// Like `items[index]`, with a contract that suits lists.
#[inline]
pub fn at<T>(items: &[T], index: usize) -> &T
    requires { index < length items.now }
    ensures { slice_get items.now index ≡ Some result.now }
{
    &items[index]
}

#[inline]
pub fn try_u32(count: usize) -> Option<u32>
    ensures { IfSome result λ it. it ≡ count }
{
    if count <= u32::MAX as usize {
        Some(count as u32)
    } else {
        None
    }
}

/// `Iterator::nth`, with a contract.
pub fn nth<'a, T: Element<'a>>(mut list: mir::List<'a, T>, index: u32) -> Option<T>
    ensures { IfSome result λ item. slice_get list index ≡ Some item }
{
    let mut left = index;
    while let Some(item) = list.next() {
        if left == 0 {
            return Some(item);
        }
        left -= 1;
    }
    None
}
