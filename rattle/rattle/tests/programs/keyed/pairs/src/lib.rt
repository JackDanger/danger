// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Types whose ghost fields cite a bound's members.

use core::hash::Hash;
use core::marker::Model;

pub trait Key {
    ghost key_of: { Self → ℕ };

    fn key(&self) -> u8
        ensures { result ≡ key_of self.now };
}

impl Key for u8 {
    ghost key_of = { λ it. it };

    fn key(&self) -> u8 {
        *self
    }
}

pub impl Key for u8 as Descending {
    ghost key_of = { λ it. 255 - it };

    fn key(&self) -> u8 {
        255 - *self
    }
}

#[derive(Drop)]
#[keyed_by(Key)]
pub struct Pair<K: Key, V> {
    pub low: K,
    pub high: K,
    pub note: V,
    pub ghost sorted: { K-Key.key_of low ≤ K-Key.key_of high },
}

impl<K: Key, V> Pair<K, V> {
    pub fn new(a: K, b: K, note: V) -> Self {
        if a.key() <= b.key() {
            Pair { low: a, high: b, note }
        } else {
            Pair { low: b, high: a, note }
        }
    }

    pub fn is_sorted(&self) -> bool
        ensures { result ≡ true }
    {
        self.low.key() <= self.high.key()
    }

    pub fn raise(&mut self, high: K)
    where
        K: Drop,
    {
        if self.high.key() <= high.key() {
            self.high = high;
        }
    }
}

/// Other crates see neither its fields nor its invariant.
#[derive(Drop)]
#[keyed_by(Key)]
pub struct Cached<K: Key> {
    value: K,
    key: u8,
    ghost is_current: { key ≡ K-Key.key_of value },
}

impl<K: Key> Model for Cached<K> {
    ghost Value = { K };
    ghost Cached = { λ value key. value };
}

impl<K: Key> Cached<K> {
    pub fn new(value: K) -> Self
        ensures { result ≡ value }
    {
        let key = value.key();
        Cached { value, key }
    }

    pub fn key(&self) -> u8
        ensures { result ≡ K-Key.key_of self.now }
    {
        self.key
    }
}

#[derive(Drop)]
#[keyed_by(Key)]
pub enum Small<K: Key> {
    Unknown,
    Known { value: K, ghost small: { K-Key.key_of value < 10 } },
}

impl<K: Key> Small<K> {
    pub fn key(&self) -> u8
        ensures { result < 10 }
    {
        match self {
            Small::Unknown => 0,
            Small::Known { value } => value.key(),
        }
    }
}

// ---- A supertrait's members

#[keyed_by(Ord)]
pub struct Twins<T: Ord> {
    one: T,
    other: T,
    ghost same: { T-PartialEq.eq one other ≡ true },
}

impl<T: Ord> Twins<T> {
    pub fn are_equal(&self) -> bool
        ensures { result ≡ true }
    {
        self.one == self.other
    }
}

#[keyed_by(Ord)]
pub struct Lent<'a, T: Ord> {
    twins: &'a mut Twins<T>,
}

impl<'a, T: Ord> Lent<'a, T> {
    pub fn are_equal(&self) -> bool {
        self.twins.are_equal()
    }
}

#[derive(Drop)]
#[keyed_by(Eq, Hash)]
pub struct Distinct<K: Eq + Hash> {
    one: K,
    other: K,
    ghost differ: { K-PartialEq.eq one other ≡ false },
}

impl<K: Eq + Hash + Drop> Distinct<K> {
    pub fn new(one: K, other: K) -> Option<Self> {
        if one == other { None } else { Some(Distinct { one, other }) }
    }
}

// ---- A bound with an associated type

pub trait Build {
    type State: Key + Drop;

    ghost start: { ℕ };

    fn build(&self) -> Self::State
        ensures { Self-State-Key.key_of result ≡ start };
}

#[derive(Drop)]
#[keyed_by(Build)]
pub struct Seeded<B: Build> {
    builder: B,
    seed: u8,
    ghost is_start: { seed ≡ B-Build.start },
}

impl<B: Build> Seeded<B> {
    pub fn new(builder: B) -> Self {
        let seed = builder.build().key();
        Seeded { builder, seed }
    }

    pub fn begin(&mut self) -> Begun<'_, B> {
        let state = self.builder.build();
        Begun { seeded: self, state }
    }
}

#[derive(Drop)]
#[keyed_by(Build)]
pub struct Begun<'a, B: Build> {
    seeded: &'a mut Seeded<B>,
    state: B::State,
    ghost is_fresh: { B-State-Key.key_of state ≡ B-Build.start },
}

impl<'a, B: Build> Begun<'a, B> {
    pub fn agrees(&self) -> bool
        ensures { result ≡ true }
    {
        self.state.key() == self.seeded.seed
    }
}
