// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A written `Clone` promises nothing unless it says so, and a derive needs no proof, whatever its fields are.

use std::collections::HashMap;
use std::marker::PhantomData;
use std::sync::Arc;

// ---- Written

/// Its clone isn't equal.
pub struct Memo {
    pub key: u8,
    pub hits: u32,
}

impl Clone for Memo {
    fn clone(&self) -> Memo {
        Memo { key: self.key, hits: 0 }
    }
}

pub struct Id<T>(u32, PhantomData<T>);

impl<T> Copy for Id<T> {}

impl<T> Clone for Id<T> {
    fn clone(&self) -> Self {
        *self
    }
}

pub struct Cursor<'a>(&'a Link);

impl Clone for Cursor<'_> {
    fn clone(&self) -> Self {
        Cursor(self.0)
    }
}

// ---- Derived

#[derive(Clone, Copy)]
pub struct Handle(Id<u8>, u8);

#[derive(Clone, Copy)]
pub struct Tagged<T>(Id<T>);

#[derive(Clone)]
pub struct Empty;

#[derive(Clone)]
pub enum Void {}

#[derive(Clone)]
pub enum Single {
    Only(Memo, u8),
}

#[derive(Clone)]
pub struct Mixed<'a, T: Clone, const N: usize> {
    memo: Memo,
    pub name: String,
    text: &'a str,
    pub items: Vec<(T, Memo)>,
    unit: (),
    shared: Arc<Memo>,
    sized: [T; N],
    step: fn(u8) -> u8,
}

#[derive(Clone)]
pub struct Arrays([u8; 4], [[Handle; 2]; 2], Vec<[Option<u8>; 2]>, [Tagged<u8>; 2], [Id<u8>; 2], [Empty; 2]);

#[derive(Clone)]
pub enum Token<T> {
    End,
    Word(String),
    Cached { memo: Memo, value: T },
}

// ---- Arrays

pub trait Light {}

impl Light for u8 {}

#[derive(Clone)]
pub struct Weighed<T>(T);

impl<T: Light + Copy> Copy for Weighed<T> {}

/// Only the first array is `Copy`.
#[derive(Clone)]
pub struct Scales([Weighed<u8>; 2], [Weighed<u16>; 2]);

// ---- Recursive

#[derive(Clone)]
pub struct Link {
    memo: Memo,
    next: Option<Box<Link>>,
}

#[derive(Clone)]
pub enum Json {
    Text(String),
    Items(Vec<Json>),
    Fields(Vec<(String, Json)>),
    Both(Box<(Json, Json)>),
    Shared(Arc<Json>),
}

#[derive(Clone)]
pub struct Trie {
    count: u32,
    children: HashMap<u8, Trie>,
}

#[derive(Clone)]
pub struct Tree<T>(T, Forest<T>);

#[derive(Clone)]
pub struct Forest<T>(Vec<Tree<T>>);
