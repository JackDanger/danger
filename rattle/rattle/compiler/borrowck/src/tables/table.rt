// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A table whose lookups take a proof in place of a bounds check.

ghost { from Rattle.borrowck.specs.Ids.Rows use Each, GainsAtEnd, GainsOnly, Has, HasNone, len };
ghost { from RattleLemmas.Options use IfSome, OnSome };
ghost { from native.List use get_elem? as slice_get, set as slice_set };

use crate::range::IdRange;
use base::Id;
use std::marker::{Model, PhantomData};

pub struct Table<K, V> {
    rows: Vec<V>,
    kind: PhantomData<K>,
    ghost invariant: {
        length rows ≤ 4294967295
    },
}

/// A derive would bound every parameter.
impl<K, V: Drop> Drop for Table<K, V> {
    fn drop(&mut self);
}

impl<K, V> Model for Table<K, V> {
    ghost Value = { List V };

    ghost Table = {
        λ rows kind. rows
    };
}

impl<K, V: Copy> Table<K, V> {
    pub fn new() -> Self
        ensures { HasNone result }
    {
        Table {
            rows: Vec::new(),
            kind: PhantomData,
        }
    }

    #[inline]
    pub fn len(&self) -> u32
        ensures { result ≡ length self.now }
    {
        self.rows.len() as u32
    }

    /// The id that the next row will get.
    #[inline]
    pub fn next_id(&self) -> Id<K>
        ensures { result ≡ length self.now }
    {
        Id::new(self.len())
    }

    /// The rows from `start` on.
    #[inline]
    pub fn since(&self, start: Id<K>) -> IdRange<K>
        requires { start ≤ length self.now }
        ensures start { result.start ≡ start }
        ensures end { result.end ≡ length self.now }
    {
        IdRange::new(start, self.next_id())
    }

    #[inline]
    pub fn get(&self, id: Id<K>) -> V
        requires { id < length self.now }
        ensures row { Has self.now result }
        ensures at { slice_get self.now id ≡ Some result }
    {
        self.rows[id.index() as usize]
    }

    #[inline]
    pub fn find(&self, id: Id<K>) -> Option<V>
        ensures row { IfSome result (Has self.now) }
        ensures at { slice_get self.now id ≡ result }
        ensures within { OnSome result (id < 4294967295) }
    {
        let index = id.index();
        if index < self.len() {
            Some(self.get(Id::new(index)))
        } else {
            None
        }
    }

    #[inline]
    pub fn set(&mut self, id: Id<K>, row: V)
        requires { id < length self.old }
        ensures len { length self.new ≡ length self.old }
        ensures rows { GainsOnly self.old self.new row }
        ensures value { self.new ≡ slice_set self.old id row }
    {
        self.rows[id.index() as usize] = row;
    }

    #[inline]
    pub fn push(&mut self, row: V) -> Id<K>
        ensures id { result ≡ length self.old }
        ensures len { length self.new ≡ length self.old + 1 }
        ensures rows { GainsOnly self.old self.new row }
        ensures value { self.new ≡ self.old ++ [ row ] }
    {
        let index = self.len();
        if index == u32::MAX {
            base::table_is_full();
        }
        self.rows.push(row);
        Id::new(index)
    }

    #[inline]
    pub fn pop(&mut self) -> Option<V>
        ensures row { IfSome result (Has self.old) }
        ensures rows { Each self.new (Has self.old) }
        ensures len { length self.new ≡ length self.old - 1 }
    {
        let len = self.len();
        if len == 0 {
            return None;
        }
        let row = self.get(Id::new(len - 1));
        self.rows.truncate(len as usize - 1);
        Some(row)
    }

    pub fn clear(&mut self)
        ensures { HasNone self.new }
    {
        self.rows.clear();
    }

    /// Adds copies of `row` until there is a row at `index`.
    #[inline]
    pub fn pad_past(&mut self, index: u32, row: V)
        ensures len { index < length self.new }
        ensures rows { GainsOnly self.old self.new row }
        ensures at { GainsAtEnd self.old self.new row }
    {
        while self.len() <= index {
            self.push(row);
        }
    }

    /// Makes the table `len` copies of `row`, in the memory that it has.
    #[inline]
    pub fn refill(&mut self, len: u32, row: V)
        ensures len { length self.new ≡ len }
        ensures rows { Each self.new (λ it. it ≡ row) }
    {
        self.rows.clear();
        self.rows.resize_with_copies(len as usize, row);
    }
}
