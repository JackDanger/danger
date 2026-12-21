// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Types, stored flat.

ghost { from Rattle.types.specs.Formats.Table use format as format_of_Table };
ghost { from Rattle.types.specs.Formats.TableEntry use format as format_of_Entry };
ghost { from Rattle.types.specs.Formats.TableTy use format as format_of_Ty };
ghost { from Rattle.types.specs.Layout.Storage use IsInside, Table, are_valid, node_of };
ghost { from Rattle.types.specs.Table use ChildrenComeFirst };
ghost { from RattleLemmas.Quantifiers use All };
ghost { from std.List use map };

mod binder;
pub mod copies;
pub mod parts;

ghost { from Rattle.types.specs.Closure.Closed use Knows };
ghost { from Rattle.types.specs.Internal.Levels use are_intact };
ghost { from Rattle.types.specs.Known use AddsNode, IsCopiedWith, Mentions, MentionsWith };
ghost { from Rattle.types.specs.Ranges use count, head_needs, slots_needed };
ghost {
  from Rattle.types.specs.Layout.Storage use IsInside, are_below, are_valid, is_valid, nodes
};
ghost { from Rattle.types.specs.Table use Has, node_at };
ghost { from RattleLemmas.Quantifiers use All };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from native.List use get_elem? as slice_get };

use crate::{Head, Level, LevelArguments, Lifetime, List};
use encoding::{DecodeError, DecodeErrorKind, Decoder, Encode, Encoder, compact};
use std::marker::Model;

/// An index into a [`Table`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Ty {
    index: u32,
}

impl Ty {
    pub fn from_index(index: u32) -> Self
        ensures { result.index ≡ index }
    {
        Ty { index }
    }

    pub fn index(self) -> u32
        ensures { result ≡ self.index }
    {
        self.index
    }
}

impl Encode for Ty {
    ghost { from Rattle.encoding.specs.Format use ◌>>=◌ };

    ghost format = { format_of_Ty };

    #[total]
    fn encode(&self, out: &mut Encoder) {
        compact::encode(self.index, out);
    }

    #[total]
    fn decode(input: &mut Decoder<'_>) -> Result<Self, DecodeError> {
        Ok(Ty {
            index: compact::decode(input)?,
        })
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct Entry {
    head: Head,
    children_start: u32,
    children_end: u32,
    lifetimes_start: u32,
    lifetimes_end: u32,
}

impl Encode for Entry {
    ghost { from Rattle.encoding.specs.Format use ◌>>=◌ };

    ghost format = { format_of_Entry };

    #[total]
    fn encode(&self, out: &mut Encoder) {
        self.head.encode(out);
        compact::encode(self.children_start, out);
        compact::encode(self.children_end, out);
        compact::encode(self.lifetimes_start, out);
        compact::encode(self.lifetimes_end, out);
    }

    #[total]
    fn decode(input: &mut Decoder<'_>) -> Result<Self, DecodeError> {
        Ok(Entry {
            head: Head::decode(input)?,
            children_start: compact::decode(input)?,
            children_end: compact::decode(input)?,
            lifetimes_start: compact::decode(input)?,
            lifetimes_end: compact::decode(input)?,
        })
    }
}

/// A list of types. Each is a head, its lifetimes, its levels, and its children, which are earlier types.
#[derive(Drop, PartialEq)]
pub struct Table {
    entries: List<Entry>,
    children: List<Ty>,
    lifetimes: List<Lifetime>,
    levels: LevelArguments,
    ghost invariant: {
        ChildrenComeFirst (map (node_of children lifetimes) entries)
          × All (IsInside children lifetimes) entries
    },
}

impl Model for Table {
    ghost Value = { Table };

    ghost Table = {
        λ entries children lifetimes levels. record {
          entries = entries;
          children = children;
          lifetimes = lifetimes;
          levels = levels;
        }
    };

    ghost facts = { λ it. ChildrenComeFirst (map (node_of it.children it.lifetimes) it.entries) };
}

impl Table {
    pub fn new() -> Self
        ensures nodes { nodes result ≡ [] }
        ensures known { (items : _) → Knows items result }
        ensures slots { slots_needed result ≡ 0 }
    {
        Table::with_capacity(0)
    }

    pub(crate) fn with_capacity(capacity: usize) -> Self
        ensures { nodes result ≡ [] }
    {
        let entries = List::with_capacity(capacity);
        let children = List::with_capacity(capacity);
        Table {
            entries,
            children,
            lifetimes: List::new(),
            levels: LevelArguments::new(),
        }
    }

    #[total]
    pub fn len(&self) -> u32
        ensures { result ≡ length self.now.entries }
    {
        self.entries.len()
    }

    #[inline]
    #[total]
    pub fn has(&self, ty: Ty) -> bool
        ensures { IsTrue result ↔ Has self.now ty }
    {
        ty.index < self.len()
    }

    pub(crate) fn has_intact_levels(&self) -> bool
        ensures { result ≡ are_intact self.now.levels }
    {
        self.levels.is_intact()
    }

    /// Whether it is as a finished item's would be, in what decoding doesn't test.
    pub(crate) fn is_intact(&self) -> bool {
        self.levels.is_intact() && !self.has_transient_head()
    }

    /// Whether it has a head that exists only until a body is elaborated.
    fn has_transient_head(&self) -> bool {
        self.entries.as_slice().iter().any(|it| {
            matches!(
                it.head,
                Head::Closure(_)
                    | Head::ImplName(_)
                    | Head::AsyncBlock(_)
                    | Head::Unknown(_)
                    | Head::Uncomputed(..)
                    | Head::Error
            )
        })
    }

    /// It takes a proof in place of a bounds check, as the other readers of one type do.
    #[inline]
    pub fn head_at(&self, ty: Ty) -> Head
        requires { Has self.now ty }
        ensures value { result ≡ (node_at self.now ty).head }
        ensures mentioned { Mentions self.now result }
    {
        self.entry(ty).head
    }

    #[inline]
    pub fn children_at(&self, ty: Ty) -> &[Ty]
        requires { Has self.now ty }
        ensures has { All (Has self.now) result.now }
        ensures value { result.now ≡ (node_at self.now ty).children }
        ensures earlier { All (λ child. child.index < ty.index) result.now }
        ensures few { length result.now ≤ 4294967295 }
    {
        let it = self.entry(ty);
        &self.children.as_slice()[it.children_start as usize..it.children_end as usize]
    }

    /// The head of a type that is being copied with at least as many children.
    #[inline]
    pub fn head_for(&self, ty: Ty, children: &[Ty]) -> Head
        requires has { Has self.now ty }
        requires enough { IsCopiedWith self.now ty (length children.now) }
        ensures value { result ≡ (node_at self.now ty).head }
        ensures mentioned { MentionsWith self.now result (length children.now) }
    {
        self.head_at(ty)
    }

    #[inline]
    pub fn lifetimes_at(&self, ty: Ty) -> &[Lifetime]
        requires { Has self.now ty }
        ensures value { result.now ≡ (node_at self.now ty).lifetimes }
        ensures few { length result.now ≤ 4294967295 }
        ensures small { ty.index ≤ 4294967295 }
    {
        let it = self.entry(ty);
        &self.lifetimes.as_slice()[it.lifetimes_start as usize..it.lifetimes_end as usize]
    }

    /// An argument for each further level of the item that the head names, or the one level of a
    /// function pointer. There may be none. In a header each is then the logic's, apart from in
    /// [`Impl::witnesses`](crate::Impl::witnesses). There and in a body, each is then to be inferred,
    /// as a `None` is.
    #[inline]
    pub fn levels(&self, ty: Ty) -> &[Option<Level>] {
        self.levels.of(ty.index)
    }

    /// Whether any of its types has levels.
    #[inline]
    pub fn has_levels(&self) -> bool {
        !self.levels.is_empty()
    }

    /// Whether none of its levels is `None`.
    pub fn knows_its_levels(&self) -> bool {
        self.levels.are_known()
    }

    #[inline]
    fn entry(&self, ty: Ty) -> &Entry
        requires { Has self.now ty }
        ensures found { slice_get self.now.entries ty.index ≡ Some result.now }
        ensures inside { IsInside self.now.children self.now.lifetimes result.now }
    {
        &self.entries.as_slice()[ty.index as usize]
    }

    /// Most callers know both lengths, so it is inlined.
    #[inline(always)]
    pub(crate) fn push(&mut self, head: Head, lifetimes: &[Lifetime], children: &[Ty]) -> Ty
        requires { All (Has self.old) children.now }
        ensures index { result.index ≡ length self.old.entries }
        ensures nodes {
            nodes self.new
            ≡ nodes self.old
              ++ [ record { head = head; lifetimes = lifetimes.now; children = children.now } ]
        }
        ensures count { count self.new ≡ count self.old + 1 }
        ensures known { AddsNode self.old self.new head (length children.now) }
        ensures slots { slots_needed self.new ≡ max (slots_needed self.old) (head_needs head) }
    {
        let index = self.len();
        let new_children = append(&mut self.children, children);
        let new_lifetimes = append(&mut self.lifetimes, lifetimes);
        self.entries.push(Entry {
            head,
            children_start: new_children.0,
            children_end: new_children.1,
            lifetimes_start: new_lifetimes.0,
            lifetimes_end: new_lifetimes.1,
        });
        Ty { index }
    }

    /// The same, with levels.
    #[inline(always)]
    pub(crate) fn push_with_levels(
        &mut self,
        head: Head,
        lifetimes: &[Lifetime],
        levels: &[Option<Level>],
        children: &[Ty],
    ) -> Ty
        requires { All (Has self.old) children.now }
        ensures index { result.index ≡ length self.old.entries }
        ensures nodes {
            nodes self.new
            ≡ nodes self.old
              ++ [ record { head = head; lifetimes = lifetimes.now; children = children.now } ]
        }
        ensures count { count self.new ≡ count self.old + 1 }
        ensures known { AddsNode self.old self.new head (length children.now) }
        ensures slots { slots_needed self.new ≡ max (slots_needed self.old) (head_needs head) }
    {
        self.levels.add(self.len(), levels);
        self.push(head, lifetimes, children)
    }

    /// A copy in which each type keeps its index.
    pub(crate) fn with_head_replaced(&self, old: Head, new: Head) -> Table {
        let mut copy = Table::with_capacity(self.len() as usize);
        for index in 0..self.len() {
            let ty = Ty::from_index(index);
            let head = self.head_at(ty);
            copy.push_with_levels(
                if head == old { new } else { head },
                self.lifetimes_at(ty),
                self.levels(ty),
                self.children_at(ty),
            );
        }
        copy
    }

    /// Keeps the first `len` types. The others' children take up room until `clear`.
    pub(crate) fn truncate(&mut self, len: u32)
        ensures nodes { nodes self.new ≡ take len (nodes self.old) }
        ensures count { len ≤ count self.old → count self.new ≡ len }
        ensures slots { slots_needed self.new ≤ slots_needed self.old }
    {
        self.entries.truncate(len);
        self.levels.truncate(len);
    }

    #[inline(always)]
    pub(crate) fn clear(&mut self)
        ensures nodes { nodes self.new ≡ [] }
        ensures slots { slots_needed self.new ≡ 0 }
    {
        self.entries.clear();
        self.children.clear();
        self.lifetimes.clear();
        self.levels.truncate(0);
    }
}

impl Clone for Table {
    ghost { from Rattle.core.specs.Traits.Clone use always };

    ghost is_clone = { λ table clone. clone ≡ table };
    ghost exact = { always };

    #[total]
    fn clone(&self) -> Self {
        let entries = self.entries.clone();
        let children = self.children.clone();
        let lifetimes = self.lifetimes.clone();
        let levels = self.levels.clone();
        Table {
            entries,
            children,
            lifetimes,
            levels,
        }
    }
}

impl Encode for Table {
    ghost { from Rattle.encoding.specs.Format use ◌>>=◌ };

    ghost format = { format_of_Table };

    #[total]
    fn encode(&self, out: &mut Encoder) {
        self.entries.encode(out);
        self.children.encode(out);
        self.lifetimes.encode(out);
        self.levels.encode(out);
    }

    #[total]
    fn decode(input: &mut Decoder<'_>) -> Result<Self, DecodeError> {
        let entries: List<Entry> = List::decode(input)?;
        let children: List<Ty> = List::decode(input)?;
        let lifetimes: List<Lifetime> = List::decode(input)?;
        let levels = LevelArguments::decode(input)?;

        if !are_valid(&entries, children.as_slice(), lifetimes.as_slice()) {
            return Err(input.error(DecodeErrorKind::InvalidValue));
        }
        Ok(Table {
            entries,
            children,
            lifetimes,
            levels,
        })
    }
}

#[total]
fn are_valid(entries: &List<Entry>, children: &[Ty], lifetimes: &[Lifetime]) -> bool
    ensures { result ≡ are_valid children.now lifetimes.now 0 entries.now }
{
    let all = entries.as_slice();
    for index in 0..entries.len() {
        if !is_valid(index, &all[index as usize], children, lifetimes) {
            return false;
        }
    }
    true
}

#[total]
fn is_valid(index: u32, entry: &Entry, children: &[Ty], lifetimes: &[Lifetime]) -> bool
    ensures { result ≡ is_valid children.now lifetimes.now index entry.now }
{
    let (start, end) = (entry.children_start as usize, entry.children_end as usize);
    start <= end
        && end <= children.len()
        && entry.lifetimes_start <= entry.lifetimes_end
        && entry.lifetimes_end as usize <= lifetimes.len()
        && are_below(index, &children[start..end])
}

#[inline(always)]
#[total]
fn are_below(limit: u32, types: &[Ty]) -> bool
    ensures { result ≡ are_below limit types.now }
{
    for ty in types {
        if ty.index >= limit {
            return false;
        }
    }
    true
}

/// Gives where the items start and end. These lists are short, so a loop beats a call of `memcpy`.
#[inline(always)]
fn append<T: Copy>(list: &mut List<T>, items: &[T]) -> (u32, u32)
    ensures items { list.new ≡ list.old ++ items.now }
    ensures range { result ≡ (length list.old, length list.new) }
{
    let start = list.len();
    for &item in items {
        list.push(item);
    }
    (start, list.len())
}
