// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A type that only mentions itself doesn't recur.

pub mod claims;
pub mod drops;
mod modeled;

use core::marker::PhantomData;
use core::ptr::NonNull;

#[derive(Clone, Drop, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Id<T> {
    index: u32,
    of: PhantomData<T>,
}

#[derive(Clone, Drop, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Node {
    pub value: u8,
    pub parent: Id<Node>,
    pub marker: PhantomData<Node>,
}

pub fn value_of(node: &Node) -> u8
    ensures { result ≡ node.now.value }
{
    node.value
}

pub struct Link {
    pub value: u8,
    pub next: Option<NonNull<Link>>,
}

pub fn clear(link: &mut Link)
    ensures { link.new.value ≡ 0 }
{
    link.value = 0;
}

/// This one does, through an array.
#[derive(Clone, Drop, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Trie {
    pub ids: Vec<Id<Trie>>,
    pub children: [Option<Box<Trie>>; 2],
}
