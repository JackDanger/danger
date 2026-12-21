// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Containers for what a case changes, so that leaving the case costs no more than it added.
//!
//! Each change is noted as it is made, so work may be broken off anywhere and still be undone.

use antt_values::{Map, Set};
use std::hash::Hash;

/// Where each part of the state stood.
pub type Marks = Vec<u64>;

pub trait Undo {
    fn mark(&self, to: &mut Marks);
    /// Goes back to its marks, which it takes from the front.
    fn back(&mut self, from: &mut &[u64]);
}

fn next(from: &mut &[u64]) -> u64 {
    let (first, rest) = from.split_first().expect("a mark");
    *from = rest;
    *first
}

/// Declares a struct whose fields are all undone.
macro_rules! undone {
    ($(#[$doc:meta])* pub struct $name:ident { $($(#[$of:meta])* $vis:vis $field:ident: $ty:ty,)* }) => {
        $(#[$doc])*
        #[derive(Default)]
        pub struct $name { $($(#[$of])* $vis $field: $ty,)* }
        impl $crate::grind::trail::Undo for $name {
            fn mark(&self, _to: &mut $crate::grind::trail::Marks) { $(self.$field.mark(_to);)* }
            fn back(&mut self, _from: &mut &[u64]) { $(self.$field.back(_from);)* }
        }
    };
}
pub(crate) use undone;

/// What the table has for the key; else what the block gives, which the table keeps.
macro_rules! kept {
    ($table:expr, $key:expr, $make:expr) => {
        match $table.get(&$key) {
            Some(known) => Clone::clone(known),
            None => {
                let it = $make;
                $table.insert($key, Clone::clone(&it));
                it
            }
        }
    };
}
pub(crate) use kept;

/// The struct with the given fields, and the default for those that are named after the braces.
macro_rules! and_defaults {
    ($name:ident { $($given:tt)* } $($field:ident)*) => {
        $name { $($given)* $($field: Default::default(),)* }
    };
}
pub(crate) use and_defaults;

/// A number: a count, or how far a list has been gone through.
#[derive(Default, Clone, Copy)]
pub struct Number(pub u64);

impl Number {
    pub fn at(self) -> usize {
        self.0 as usize
    }
}

impl Undo for Number {
    fn mark(&self, to: &mut Marks) {
        to.push(self.0);
    }
    fn back(&mut self, from: &mut &[u64]) {
        self.0 = next(from);
    }
}

impl<T: Undo, const N: usize> Undo for [T; N] {
    fn mark(&self, to: &mut Marks) {
        self.iter().for_each(|it| it.mark(to));
    }
    fn back(&mut self, from: &mut &[u64]) {
        self.iter_mut().for_each(|it| it.back(from));
    }
}

#[derive(Default, Clone, Copy)]
pub struct Flag(pub bool);

impl Undo for Flag {
    fn mark(&self, to: &mut Marks) {
        to.push(self.0.into());
    }
    fn back(&mut self, from: &mut &[u64]) {
        self.0 = next(from) != 0;
    }
}

/// A list that only grows.
pub struct Stack<T>(Vec<T>);

impl<T> Default for Stack<T> {
    fn default() -> Self {
        Stack(Vec::new())
    }
}

impl<T> Stack<T> {
    pub fn push(&mut self, it: T) {
        self.0.push(it);
    }
}

impl<T: Clone> Stack<T> {
    /// A copy, for a loop under which the list may grow.
    pub fn so_far(&self) -> Vec<T> {
        self.0.clone()
    }
}

impl<T> std::ops::Deref for Stack<T> {
    type Target = [T];
    fn deref(&self) -> &[T] {
        &self.0
    }
}

impl<T> Undo for Stack<T> {
    fn mark(&self, to: &mut Marks) {
        to.push(self.0.len() as u64);
    }
    fn back(&mut self, from: &mut &[u64]) {
        self.0.truncate(next(from) as usize);
    }
}

/// One value of any type, with those that it has replaced.
#[derive(Default)]
pub struct Now<T>(T, Vec<T>);

impl<T> Now<T> {
    pub fn get(&self) -> &T {
        &self.0
    }
    pub fn set(&mut self, to: T) {
        self.1.push(std::mem::replace(&mut self.0, to));
    }
}

impl<T> Undo for Now<T> {
    fn mark(&self, to: &mut Marks) {
        to.push(self.1.len() as u64);
    }
    fn back(&mut self, from: &mut &[u64]) {
        if let Some(first) = self.1.drain(next(from) as usize..).next() {
            self.0 = first;
        }
    }
}

/// A set that only grows.
pub struct Once<K>(Set<K>, Vec<K>);

impl<K> Default for Once<K> {
    fn default() -> Self {
        Once(Set::default(), Vec::new())
    }
}

impl<K: Eq + Hash + Clone> Once<K> {
    /// Whether it is new.
    pub fn insert(&mut self, k: K) -> bool {
        let new = self.0.insert(k.clone());
        if new {
            self.1.push(k);
        }
        new
    }
    pub fn contains(&self, k: &K) -> bool {
        self.0.contains(k)
    }
    /// In the order in which they came.
    pub fn all(&self) -> &[K] {
        &self.1
    }
}

impl<K: Eq + Hash> Undo for Once<K> {
    fn mark(&self, to: &mut Marks) {
        to.push(self.1.len() as u64);
    }
    fn back(&mut self, from: &mut &[u64]) {
        for k in self.1.drain(next(from) as usize..) {
            self.0.remove(&k);
        }
    }
}

pub struct Table<K, V>(Map<K, V>, Vec<(K, Option<V>)>);

impl<K, V> Default for Table<K, V> {
    fn default() -> Self {
        Table(Map::default(), Vec::new())
    }
}

impl<K: Eq + Hash + Clone, V> Table<K, V> {
    /// How many changes lead to it.
    pub fn changes(&self) -> usize {
        self.1.len()
    }
    pub fn get(&self, k: &K) -> Option<&V> {
        self.0.get(k)
    }
    pub fn insert(&mut self, k: K, v: V) {
        let old = self.0.insert(k.clone(), v);
        self.1.push((k, old));
    }
}

impl<K: Eq + Hash, V> Undo for Table<K, V> {
    fn mark(&self, to: &mut Marks) {
        to.push(self.1.len() as u64);
    }
    fn back(&mut self, from: &mut &[u64]) {
        for (k, old) in self.1.drain(next(from) as usize..).rev() {
            match old {
                Some(old) => _ = self.0.insert(k, old),
                None => _ = self.0.remove(&k),
            }
        }
    }
}

/// A value for each number from 0 up; the default until it is set.
#[derive(Default)]
pub struct Row<T>(Vec<T>, Vec<(u32, T)>);

impl<T: Copy + Default> Row<T> {
    pub fn get(&self, k: u32) -> T {
        self.0.get(k as usize).copied().unwrap_or_default()
    }
    pub fn set(&mut self, k: u32, to: T) {
        if self.0.len() <= k as usize {
            self.0.resize(k as usize + 1, T::default());
        }
        (self.1).push((k, std::mem::replace(&mut self.0[k as usize], to)));
    }
}

impl<T> Undo for Row<T> {
    fn mark(&self, to: &mut Marks) {
        to.push(self.1.len() as u64);
    }
    fn back(&mut self, from: &mut &[u64]) {
        for (k, old) in self.1.drain(next(from) as usize..).rev() {
            self.0[k as usize] = old;
        }
    }
}

/// A list that only grows, for each key.
pub struct Lists<K, T>(Map<K, Vec<T>>, Vec<K>);

impl<K, T> Default for Lists<K, T> {
    fn default() -> Self {
        Lists(Map::default(), Vec::new())
    }
}

impl<K: Eq + Hash + Clone, T> Lists<K, T> {
    pub fn get(&self, k: &K) -> &[T] {
        self.0.get(k).map_or(&[], |it| it)
    }
    pub fn push(&mut self, k: K, it: T) {
        self.0.entry(k.clone()).or_default().push(it);
        self.1.push(k);
    }
}

impl<K: Eq + Hash, T> Undo for Lists<K, T> {
    fn mark(&self, to: &mut Marks) {
        to.push(self.1.len() as u64);
    }
    fn back(&mut self, from: &mut &[u64]) {
        for k in self.1.drain(next(from) as usize..) {
            self.0.get_mut(&k).and_then(Vec::pop);
        }
    }
}
