// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Runs of consecutive ids.

ghost { from RattleLemmas.Options use IfSome, MatchOption };
ghost { from RattleLemmas.Tests use IsTrue };

use base::Id;
use std::marker::PhantomData;

/// The next position in a table.
#[inline]
pub fn successor(index: u32) -> u32 {
    match index.checked_add(1) {
        Some(next) => next,
        None => base::table_is_full(),
    }
}

pub struct IdRange<K> {
    start: u32,
    end: u32,
    kind: PhantomData<K>,
    ghost is_ordered: { start ≤ end },
}

impl<K> Clone for IdRange<K> {
    ghost { from Rattle.core.specs.Traits.Clone use always };

    ghost is_clone = { λ range clone. clone ≡ range };
    ghost exact = { always };

    #[total]
    fn clone(&self) -> Self {
        *self
    }
}

impl<K> Copy for IdRange<K> {}

impl<K> IdRange<K> {
    ghost { from Rattle.borrowck.specs.Ids.Rows use IsBelow };

    #[inline]
    pub fn new(start: Id<K>, end: Id<K>) -> Self
        requires { start ≤ end }
        ensures start { result.start ≡ start }
        ensures end { result.end ≡ end }
    {
        IdRange {
            start: start.index(),
            end: end.index(),
            kind: PhantomData,
        }
    }

    #[inline]
    pub fn empty() -> Self
        ensures start { result.start ≡ 0 }
        ensures end { result.end ≡ 0 }
    {
        IdRange::new(Id::new(0), Id::new(0))
    }

    #[inline]
    pub fn start(self) -> Id<K>
        ensures { result ≡ self.start }
    {
        Id::new(self.start)
    }

    #[inline]
    pub fn end(self) -> Id<K>
        ensures value { result ≡ self.end }
        ensures ordered { self.start ≤ result }
    {
        Id::new(self.end)
    }

    #[inline]
    pub fn len(self) -> u32
        ensures { result ≡ self.end - self.start }
    {
        self.end - self.start
    }

    #[inline]
    pub fn is_empty(self) -> bool
        ensures { IsTrue result ↔ (self.end ≤ self.start) }
    {
        self.start >= self.end
    }

    /// How far into the range `id` is.
    #[inline]
    pub fn offset_of(self, id: Id<K>) -> Option<u32>
        ensures { IfSome result (λ offset. (self.start + offset ≡ id) × (id < self.end)) }
    {
        let index = id.index();
        if index < self.end {
            index.checked_sub(self.start)
        } else {
            None
        }
    }

    #[inline]
    pub fn at(self, offset: u32) -> Id<K>
        requires { offset < self.end - self.start }
        ensures within { result < self.end }
        ensures value { result ≡ self.start + offset }
    {
        Id::new(self.start + offset)
    }

    #[inline]
    pub fn pop_front(&mut self) -> Option<Id<K>>
        ensures end { self.new.end ≡ self.old.end }
        ensures within { IsBelow result self.old.end }
        ensures start {
            MatchOption result
              ((self.new.start ≡ self.old.start) × (self.old.end ≤ self.old.start))
              (λ id.
                (self.new.start ≡ self.old.start + 1)
                × (self.old.start < self.old.end)
                × (id ≡ self.old.start))
        }
    {
        let first = self.start;
        if first >= self.end {
            return None;
        }
        self.start = first + 1;
        Some(Id::new(first))
    }

    #[inline]
    pub fn split_front(&mut self, count: u32) -> Self
        requires { count ≤ self.old.end - self.old.start }
        ensures end { self.new.end ≡ self.old.end }
        ensures within { result.end ≤ self.old.end }
        ensures rest { self.new.end - self.new.start + count ≡ self.old.end - self.old.start }
        ensures front { (result.start ≡ self.old.start) × (result.end ≡ self.new.start) }
        ensures len { result.end - result.start ≡ count }
    {
        let front = IdRange::new(self.start(), Id::new(self.start + count));
        self.start = front.end;
        front
    }
}
