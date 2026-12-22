// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The definitions of one item that lie together.

ghost { from Rattle.object.specs.Directory use AreAlike, IsGroup, item_of, kind_of, kinds_of };
ghost { from Rattle.object.specs.Object use symbol_of };
ghost { from RattleLemmas.Lists use flat_map };
ghost { from RattleLemmas.Tests use IsTrue, neqb };
ghost { from native.List use get_elem? as slice_get };

use crate::{Definition, Symbol};
use base::ItemId;

/// A set of the variants of `Symbol`.
#[derive(Clone, Copy)]
pub struct Kinds {
    pub(crate) bits: u32,
}

impl Kinds {
    #[inline]
    pub fn from_bits(bits: u32) -> Self {
        Kinds { bits }
    }

    #[inline]
    pub fn of(symbol: Symbol) -> Self
        ensures { result.bits ≡ kind_of symbol }
    {
        let bits = match symbol {
            Symbol::Function(_) => 1,
            Symbol::Static(_) => 2,
            Symbol::ThreadLocal(_) => 4,
            Symbol::Runtime(_) => 8,
            Symbol::Marker(_) => 16,
            Symbol::Recipe(_) => 32,
            Symbol::Thunk(_) => 64,
            Symbol::Descriptors(_) => 128,
            Symbol::Shortcut(_) => 256,
        };
        Kinds { bits }
    }

    #[inline]
    pub fn with(self, other: Self) -> Self
        ensures { result.bits ≡ bit_or self.bits other.bits }
    {
        Kinds {
            bits: self.bits | other.bits,
        }
    }

    #[inline]
    pub fn meets(self, other: Self) -> bool
        ensures { result ≡ neqb (bit_and self.bits other.bits) 0 }
    {
        self.bits & other.bits != 0
    }
}

impl Symbol {
    /// A routine or a marker belongs to no item.
    #[inline]
    pub fn item(self) -> Option<ItemId>
        ensures { result ≡ item_of self }
    {
        match self {
            Symbol::Function(id)
            | Symbol::Static(id)
            | Symbol::ThreadLocal(id)
            | Symbol::Recipe(id)
            | Symbol::Thunk(id)
            | Symbol::Descriptors(id)
            | Symbol::Shortcut(id) => Some(id),
            Symbol::Runtime(_) | Symbol::Marker(_) => None,
        }
    }
}

/// They have one name and interface, and no kind of symbol twice.
#[derive(Clone, Copy)]
pub struct Group<'a> {
    item: Option<ItemId>,
    kinds: Kinds,
    first: &'a Definition,
    definitions: &'a [Definition],
    ghost is_group: { IsGroup first.now definitions.now },
    ghost has_item: { item ≡ item_of (symbol_of first.now) },
    ghost has_kinds: { kinds.bits ≡ kinds_of definitions.now },
}

impl<'a> Group<'a> {
    /// The longest that the list starts with.
    fn at_start(definitions: &'a [Definition]) -> (Self, &'a [Definition])
        requires { 0 < length definitions.now }
        ensures whole { result.0.definitions.now ++ result.1.now ≡ definitions.now }
        ensures shorter { length result.1.now < length definitions.now }
    {
        let first = &definitions[0];
        let (len, kinds) = measure_first(first, definitions);
        let (own, rest) = definitions.split_at(len);
        let group = Group {
            item: first.symbol().item(),
            kinds,
            first,
            definitions: own,
        };
        (group, rest)
    }

    #[inline]
    pub fn item(&self) -> Option<ItemId>
        ensures { result ≡ item_of (symbol_of self.now.first.now) }
    {
        self.item
    }

    #[inline]
    pub fn kinds(&self) -> Kinds
        ensures { result.bits ≡ kinds_of self.now.definitions.now }
    {
        self.kinds
    }

    #[inline]
    pub(crate) fn first(&self) -> &'a Definition
        ensures value { result.now ≡ self.now.first.now }
        ensures group { IsGroup result.now self.now.definitions.now }
    {
        self.first
    }

    #[inline]
    pub fn definitions(&self) -> &'a [Definition]
        ensures { result.now ≡ self.now.definitions.now }
    {
        self.definitions
    }
}

pub fn groups(definitions: &[Definition]) -> Vec<Group<'_>>
    ensures { flat_map (λ group. group.definitions.now) result ≡ definitions.now }
{
    let (mut groups, mut rest) = (Vec::new(), definitions);
    while !rest.is_empty() {
        let (group, after) = Group::at_start(rest);
        groups.push(group);
        rest = after;
    }
    groups
}

fn measure_first(first: &Definition, definitions: &[Definition]) -> (usize, Kinds)
    requires { slice_get definitions.now 0 ≡ Some first.now }
    ensures len { (0 < result.0) × (result.0 ≤ length definitions.now) }
    ensures group { IsGroup first.now (take result.0 definitions.now) }
    ensures kinds { result.1.bits ≡ kinds_of (take result.0 definitions.now) }
{
    let mut kinds = Kinds::of(first.symbol());
    for index in 1..definitions.len() {
        let next = &definitions[index];
        let kind = Kinds::of(next.symbol());
        if kinds.meets(kind) || !are_alike(first, next) {
            return (index, kinds);
        }
        kinds = kinds.with(kind);
    }
    (definitions.len(), kinds)
}

#[inline]
fn are_alike(first: &Definition, next: &Definition) -> bool
    ensures { IsTrue result → AreAlike first.now next.now }
{
    first.symbol().item() == next.symbol().item()
        && first.declaration().has_details_of(next.declaration())
}
