// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A hash table that grows through a `&`. A row never moves, so a reference to it stays good.

use crate::terms::expr::count;
use std::cell::{Cell, OnceCell};

/// Each table is twice as long as the one before it, so the last has room for 2^32 rows.
const TABLE_COUNT: usize = 28;

/// What a row is looked up by.
pub(crate) trait Key<T> {
    fn hash(&self) -> u64;

    fn is_of(&self, row: &T) -> bool;
}

type Place<T> = OnceCell<(u64, T)>;

#[derive(Drop)]
struct Table<T> {
    places: Vec<Place<T>>,
    ghost has_places: { 0 < length places },
}

impl<T: Clone + Drop> Table<T> {
    fn with_twice(length: usize) -> Self {
        let mut places = Vec::with_capacity(length.saturating_mul(2));
        places.push(OnceCell::new());
        places.push(OnceCell::new());
        for _ in 1..length {
            places.push(OnceCell::new());
            places.push(OnceCell::new());
        }
        Table { places }
    }

    fn first_position(&self, hash: u64) -> usize
        ensures { result < length self.now.places }
    {
        (hash >> 32) as usize & (self.places.len() - 1)
    }

    fn next_position(&self, position: usize) -> usize
        requires { position < length self.now.places }
        ensures { result < length self.now.places }
    {
        if position < self.places.len() - 1 {
            position + 1
        } else {
            0
        }
    }

    /// The place that has the key's row, or else the empty one where that goes.
    fn place_of<K: Key<T>>(&self, hash: u64, key: &K) -> &Place<T> {
        let mut position = self.first_position(hash);
        while let Some((other, row)) = self.places[position].get()
            && !(*other == hash && key.is_of(row))
        {
            position = self.next_position(position);
        }
        &self.places[position]
    }

    fn add_new(&self, hash: u64, row: &T) {
        let mut position = self.first_position(hash);
        while self.places[position].get().is_some() {
            position = self.next_position(position);
        }
        let copy = (hash, row.clone());
        self.places[position].get_or_insert(copy);
    }

    fn doubled(&self) -> Self {
        let longer = Table::with_twice(self.places.len());
        for place in &self.places {
            if let Some((hash, row)) = place.get() {
                longer.add_new(*hash, row);
            }
        }
        longer
    }
}

/// An empty place of the latest table. Nothing else may be added before it is filled.
pub(crate) struct Vacancy<'a, T> {
    hash: u64,
    place: &'a Place<T>,
}

/// A derive would bound every parameter.
impl<'a, T> Drop for Vacancy<'a, T> {
    fn drop(&mut self);
}

#[derive(Clone, Copy)]
struct TableNumber {
    number: usize,
    ghost is_listed: { number < 28 },
}

/// The latest table has every row. The earlier ones stay for the references into them.
#[derive(Drop)]
pub(crate) struct Rows<T> {
    tables: [OnceCell<Table<T>>; TABLE_COUNT],
    latest: Cell<TableNumber>,
    len: Cell<u32>,
    first_capacity: usize,
}

impl<T: Clone + Drop> Rows<T> {
    pub(crate) fn new() -> Self {
        Rows::with_capacity(32)
    }

    /// It is a power of two.
    pub(crate) fn with_capacity(first_capacity: usize) -> Self {
        Rows {
            first_capacity,
            tables: std::array::from_fn(|_| OnceCell::new()),
            latest: Cell::new(TableNumber { number: 0 }),
            len: Cell::new(0),
        }
    }

    pub(crate) fn len(&self) -> u32 {
        self.len.get()
    }

    pub(crate) fn find<K: Key<T>>(&self, key: &K) -> Option<&T> {
        Some(&self.table().place_of(key.hash(), key).get()?.1)
    }

    /// Gives the key's row, which is `row` unless it had one.
    pub(crate) fn add<K: Key<T>>(&self, key: &K, row: T) -> &T {
        let hash = key.hash();
        let place = self.table_with_room().place_of(hash, key);
        if place.get().is_none() {
            self.len.set(count(self.len() as usize + 1));
        }
        &place.get_or_insert((hash, row)).1
    }

    /// The key's row, or else the empty place where it goes.
    pub(crate) fn vacancy<K: Key<T>>(&self, key: &K) -> Result<&T, Vacancy<'_, T>> {
        let hash = key.hash();
        let place = self.table_with_room().place_of(hash, key);
        match place.get() {
            Some((_, row)) => Ok(row),
            None => Err(Vacancy { hash, place }),
        }
    }

    pub(crate) fn fill<'a>(&'a self, vacancy: Vacancy<'a, T>, row: T) -> &'a T {
        let Vacancy { hash, place } = vacancy;
        self.len.set(count(self.len() as usize + 1));
        &place.get_or_insert((hash, row)).1
    }

    fn table(&self) -> &Table<T> {
        let first = self.first_capacity;
        let latest = &self.tables[self.latest.get().number];
        match latest.get() {
            Some(table) => table,
            None => latest.get_or_insert(Table::with_twice(first)),
        }
    }

    /// It is at most half full.
    fn table_with_room(&self) -> &Table<T> {
        let (table, number) = (self.table(), self.latest.get().number);
        if (self.len() as usize) < table.places.len() / 2 {
            return table;
        }
        if number + 1 == TABLE_COUNT {
            base::table_is_full();
        }
        let longer = table.doubled();
        self.latest.set(TableNumber { number: number + 1 });
        self.tables[number + 1].get_or_insert(longer)
    }
}

/// Adds a number to a hash. The factor is 2^64 over the golden ratio.
pub(crate) fn mix(hash: u64, number: u64) -> u64 {
    (hash ^ number).wrapping_mul(0x9e3779b97f4a7c15)
}
