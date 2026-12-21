// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Short lists, and steps on vectors that are reused.

ghost { from Rattle.recipes.specs.Short use Short };
ghost { from native.List use replicate };

use std::marker::Model;

/// How many items to make room for in a `Few` that spills. The allocator still counts the block as small.
const SPILLED_ROOM: usize = 40;

/// A list that allocates only once it has more than `INLINE` items.
#[derive(Drop)]
pub struct Few<T: Copy, const INLINE: usize> {
    inline: [T; INLINE],
    /// How many of those are in use, which is none once it has spilled.
    count: usize,
    spilled: Vec<T>,
    ghost invariant: {
        count ≤ INLINE
          × (length inline ≡ INLINE)
          × (0 < length spilled → count ≡ 0)
    },
}

impl<T: Copy, const INLINE: usize> Model for Few<T, INLINE> {
    ghost Value = { Short T };

    ghost Few = {
        λ inline count spilled. record { items = take count inline ++ spilled }
    };
}

impl<T: Copy, const INLINE: usize> Few<T, INLINE> {
    /// Nothing reads `filler`.
    #[inline(always)]
    pub fn new(filler: T) -> Self
        ensures items { result.items ≡ [] }
    {
        Few {
            inline: [filler; INLINE],
            count: 0,
            spilled: Vec::new(),
        }
    }

    #[inline(always)]
    pub fn as_slice(&self) -> &[T]
        ensures value { result.now ≡ self.now.items }
    {
        if self.spilled.len() == 0 {
            &self.inline[..self.count]
        } else {
            self.spilled.as_slice()
        }
    }

    #[inline(always)]
    pub fn push(&mut self, item: T)
        ensures items { self.new.items ≡ self.old.items ++ [ item ] }
    {
        let count = self.count;
        if self.spilled.len() > 0 {
            self.spilled.push(item);
        } else if count < INLINE {
            self.inline[count] = item;
            self.count = count + 1;
        } else {
            spill(&mut self.spilled, &self.inline[..count], item);
            self.count = 0;
        }
    }
}

fn spill<T: Copy>(spilled: &mut Vec<T>, inline: &[T], item: T)
    ensures { spilled.new ≡ spilled.old ++ inline.now ++ [ item ] }
{
    make_room(spilled, SPILLED_ROOM);
    spilled.extend_from_copies(inline);
    spilled.push(item);
}

#[inline(always)]
pub fn push_all<T: Copy>(items: &mut Vec<T>, more: &[T])
    ensures { items.new ≡ items.old ++ more.now }
{
    for item in more {
        items.push(*item);
    }
}

/// Replaces the items by `count` of this one.
#[inline]
pub fn fill<T: Copy>(items: &mut Vec<T>, item: T, count: usize)
    ensures { items.new ≡ replicate count item }
{
    items.clear();
    items.resize_with_copies(count, item);
}

/// Does nothing if it has already allocated.
#[inline]
pub fn make_room<T: Drop>(items: &mut Vec<T>, count: usize)
    ensures { items.new ≡ items.old }
{
    if items.capacity() == 0 {
        items.reserve(count);
    }
}

#[inline]
pub fn with_room<T: Drop>(count: usize) -> Vec<T>
    ensures { result ≡ [] }
{
    let mut items = Vec::new();
    items.reserve(count);
    items
}
