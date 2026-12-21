// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Derives on types that recur through a `Box`, a `Vec`, an `Option` or a pair.

#[derive(Clone, Drop, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Node {
    pub value: u32,
    pub children: Vec<Node>,
}

#[derive(Clone, Drop, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Link<T> {
    item: T,
    next: Option<Box<Link<T>>>,
}

#[derive(Clone, Drop, PartialEq, PartialOrd)]
pub enum Json {
    Null,
    Number(f64),
    Text(String),
    Array(Vec<Json>),
    Object(Vec<(String, Json)>),
    Tagged { tag: u8, inner: Box<Json> },
}

#[derive(Clone, Drop, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Expr<T> {
    Leaf(T),
    Negate(Box<Expr<T>>),
    Add(Box<Expr<T>>, i8, Box<Expr<T>>),
}

/// Other crates can't see that this recurs.
#[derive(Drop, PartialEq)]
pub struct Folder {
    pub size: u32,
    inside: (u8, Vec<Folder>),
}

pub fn empty_folder() -> Folder {
    Folder {
        size: 0,
        inside: (0, Vec::new()),
    }
}
