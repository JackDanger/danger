// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Total recursion over generic recursive types, whose sizes have to be shown to read no last value.

#![total]

use core::marker::Model;

#[derive(Drop)]
pub enum Chain<T> {
    End,
    Link(T, Box<Chain<T>>),
}

pub fn last<'a, T>(otherwise: &'a T, chain: &'a Chain<T>) -> &'a T {
    match chain {
        Chain::End => otherwise,
        Chain::Link(first, rest) => last(first, rest),
    }
}

pub fn end_of<T>(chain: &mut Chain<T>) -> &mut Chain<T> {
    match chain {
        Chain::End => chain,
        Chain::Link(_, rest) => end_of(rest),
    }
}

/// Its size isn't that of its first chain, so it has a lemma of its own.
pub fn along_second<T>(first: &Chain<T>, second: &Chain<T>) {
    if let Chain::Link(_, rest) = second {
        along_second(first, rest);
    }
}

pub fn walk<T>(mut chain: &Chain<T>) {
    'links: while let Chain::Link(_, rest) = chain {
        chain = rest;
    }
}

/// Its fields are private, so other crates don't see how it is read.
pub struct Tree<T> {
    value: T,
    children: Vec<Tree<T>>,
}

impl<T> Model for Tree<T> {
    ghost Value = { specs.Summary T };
    ghost Tree = { λ value children. specs.above value children };
    ghost any = { specs.nothing };
}

pub fn leftmost<T>(tree: &Tree<T>) -> &T {
    let Some((first, _)) = tree.children.as_slice().split_first() else { return &tree.value };
    leftmost(first)
}
