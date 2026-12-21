// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Building a table in which equal types have one entry.

ghost { from Rattle.types.specs.Closure.Closed use KeepsTraits, NamesATrait, sort_at };
ghost { from Rattle.types.specs.Ranges use Grows, HasAll, KeepsNodes, count };
ghost { from Rattle.types.specs.Table use Has, node_at };
ghost { from Rattle.types.types use closed-Sort as Sort };
ghost { from RattleLemmas.Tests use IsTrue };

use crate::item::has_types;
use crate::{Head, Level, Lifetime, Sort, Table, Ty};
use std::collections::HashMap;
use walk::{Postorder, Step};

/// Most tables are small, so their first entries are found without a map, which would allocate.
const IN_SLOTS: u32 = 128;

#[derive(Drop)]
pub struct Interner {
    table: Table,
    /// Each is 0, or one more than an entry's index. An entry is in the first free one from its hash on.
    slots: [u8; 256],
    /// The others, each at the first free key from its hash on.
    others: HashMap<u32, Ty>,
}

impl Interner {
    /// Entry `i` is `Parameter(i)`, for each of the first `parameter_count`.
    pub fn new(parameter_count: u32) -> Self {
        Interner::with_capacity(parameter_count, 0)
    }

    pub fn with_capacity(parameter_count: u32, entries: usize) -> Self {
        let mut interner = Interner {
            table: Table::with_capacity(entries),
            slots: [0; 256],
            others: HashMap::new(),
        };
        interner.restart(parameter_count);
        interner
    }

    /// Like `new`, but keeps the memory.
    pub fn restart(&mut self, parameter_count: u32) {
        self.table.clear();
        self.slots = [0; 256];
        if !self.others.is_empty() {
            self.others.clear();
        }
        for index in 0..parameter_count {
            self.add(Head::Parameter(index), &[], &[]);
        }
    }

    pub fn try_add(&mut self, head: Head, lifetimes: &[Lifetime], children: &[Ty]) -> Option<Ty>
        ensures { Grows self.old.table self.new.table }
    {
        if !has_types(&self.table, children) {
            return None;
        }
        Some(self.add(head, lifetimes, children))
    }

    /// Appends the entries of `from` that this table is too short to have, up to `last`.
    pub(crate) fn copy_through(&mut self, from: &Table, last: Ty)
        requires { Has from.now last }
        ensures { Grows self.old.table self.new.table × Has self.new.table last }
    {
        while self.table.len() <= last.index() {
            let ty = Ty::from_index(self.table.len());
            self.append(
                from.head_at(ty),
                from.lifetimes_at(ty),
                from.levels(ty),
                from.children_at(ty),
            );
        }
    }

    /// It gets an entry even if it has one, since a table that wasn't interned may repeat a type.
    fn append(
        &mut self,
        head: Head,
        lifetimes: &[Lifetime],
        levels: &[Option<Level>],
        children: &[Ty],
    )
        requires { HasAll self.old.table children.now }
        ensures { count self.old.table < count self.new.table }
    {
        let count = self.table.len();
        self.add_with_levels(head, lifetimes, levels, children);
        if self.table.len() == count {
            self.table
                .push_with_levels(head, lifetimes, levels, children);
        }
    }

    pub(crate) fn copy(&mut self, from: &Table, ty: Ty) -> Ty
        requires { Has from.now ty }
        ensures grows { Grows self.old.table self.new.table }
        ensures has { Has self.new.table result }
    {
        let mut walk = Postorder::new(ty);
        loop {
            match walk.step() {
                Step::Enter(part) => walk.open(part, from.children_at(part)),
                Step::Leave(part) => {
                    let copy = self.add_with_levels(
                        from.head_at(part),
                        from.lifetimes_at(part),
                        from.levels(part),
                        walk.results(),
                    );
                    walk.finish(copy);
                }
                Step::Done => return walk.result(),
            }
        }
    }

    pub fn add(&mut self, head: Head, lifetimes: &[Lifetime], children: &[Ty]) -> Ty
        requires { HasAll self.old.table children.now }
        ensures keeps { Grows self.old.table self.new.table }
        ensures has { Has self.new.table result }
        ensures nodes { KeepsNodes self.old.table self.new.table }
        ensures head { (node_at self.new.table result).head ≡ head }
        ensures traits { KeepsTraits self.old.table self.new.table }
    {
        self.add_with_levels(head, lifetimes, &[], children)
    }

    #[inline(always)]
    pub fn try_add_with_levels(
        &mut self,
        head: Head,
        lifetimes: &[Lifetime],
        levels: &[Option<Level>],
        children: &[Ty],
    ) -> Option<Ty>
        ensures { Grows self.old.table self.new.table }
    {
        if !has_types(&self.table, children) {
            return None;
        }
        Some(self.add_with_levels(head, lifetimes, levels, children))
    }

    pub fn add_with_levels(
        &mut self,
        head: Head,
        lifetimes: &[Lifetime],
        levels: &[Option<Level>],
        children: &[Ty],
    ) -> Ty
        requires { HasAll self.old.table children.now }
        ensures keeps { Grows self.old.table self.new.table }
        ensures has { Has self.new.table result }
        ensures nodes { KeepsNodes self.old.table self.new.table }
        ensures head { (node_at self.new.table result).head ≡ head }
        ensures traits { KeepsTraits self.old.table self.new.table }
    {
        self.find_or_append(head, lifetimes, levels, children)
    }

    #[inline]
    fn find_or_append(
        &mut self,
        head: Head,
        lifetimes: &[Lifetime],
        levels: &[Option<Level>],
        children: &[Ty],
    ) -> Ty
        requires { HasAll self.old.table children.now }
        ensures keeps { Grows self.old.table self.new.table }
        ensures has { Has self.new.table result }
        ensures nodes { KeepsNodes self.old.table self.new.table }
        ensures head { (node_at self.new.table result).head ≡ head }
    {
        let key = summary(head, children);
        let mut slot = (key / 0x100_0000) as u8;
        while let Some(index) = self.slots[slot as usize].checked_sub(1) {
            let ty = Ty::from_index(index as u32);
            if self.is(ty, head, lifetimes, children) && self.table.levels(ty) == levels {
                return ty;
            }
            slot = slot.wrapping_add(1);
        }

        let count = self.table.len();
        if count >= IN_SLOTS {
            return self.intern_by_map(key, head, lifetimes, levels, children);
        }
        self.slots[slot as usize] = count as u8 + 1;
        self.push_node(head, lifetimes, levels, children)
    }

    #[inline(never)]
    fn intern_by_map(
        &mut self,
        mut key: u32,
        head: Head,
        lifetimes: &[Lifetime],
        levels: &[Option<Level>],
        children: &[Ty],
    ) -> Ty
        requires { HasAll self.old.table children.now }
        ensures keeps { Grows self.old.table self.new.table }
        ensures has { Has self.new.table result }
        ensures nodes { KeepsNodes self.old.table self.new.table }
        ensures head { (node_at self.new.table result).head ≡ head }
    {
        while let Some(&ty) = self.others.get(&key) {
            if self.is(ty, head, lifetimes, children) && self.table.levels(ty) == levels {
                return ty;
            }
            key = key.wrapping_add(1);
        }

        let ty = self.push_node(head, lifetimes, levels, children);
        self.others.insert(key, ty);
        ty
    }

    #[inline(always)]
    fn push_node(
        &mut self,
        head: Head,
        lifetimes: &[Lifetime],
        levels: &[Option<Level>],
        children: &[Ty],
    ) -> Ty
        requires { HasAll self.old.table children.now }
        ensures keeps { Grows self.old.table self.new.table × Has self.new.table result }
        ensures nodes { KeepsNodes self.old.table self.new.table }
        ensures head { (node_at self.new.table result).head ≡ head }
    {
        self.table
            .push_with_levels(head, lifetimes, levels, children)
    }

    fn is(&self, ty: Ty, head: Head, lifetimes: &[Lifetime], children: &[Ty]) -> bool
        ensures {
            IsTrue result → Has self.now.table ty × ((node_at self.now.table ty).head ≡ head)
        }
    {
        self.table.has(ty)
            && self.table.head_at(ty).is(head)
            && self.table.children_at(ty) == children
            && self.table.lifetimes_at(ty) == lifetimes
    }

    pub fn add_bound(
        &mut self,
        trait_id: base::ItemId,
        binds: u32,
        lifetimes: &[Lifetime],
        levels: &[Option<Level>],
        children: &[Ty],
    ) -> Ty
        requires { HasAll self.old.table children.now }
        ensures keeps { Grows self.old.table self.new.table }
        ensures traits { KeepsTraits self.old.table self.new.table }
        ensures has { Has self.new.table result }
        ensures names {
            (items : _)
            → sort_at items trait_id ≡ Some Sort.Trait
            → NamesATrait items self.new.table (Some result)
        }
    {
        self.add_with_levels(
            Head::Bound {
                trait_id,
                binds,
                has_self: true,
            },
            lifetimes,
            levels,
            children,
        )
    }

    pub fn table(&self) -> &Table
        ensures { result.now ≡ self.now.table }
    {
        &self.table
    }

    /// Gives the table, and takes another's memory. Only `restart` may come next.
    pub fn exchange(&mut self, spare: Table) -> Table {
        std::mem::replace(&mut self.table, spare)
    }

    pub fn finish(self) -> Table
        ensures { result ≡ self.table }
    {
        self.table
    }
}

fn summary(head: Head, children: &[Ty]) -> u32 {
    let mut summary = head.fingerprint().wrapping_mul(0x9e37_79b1);
    for child in children {
        summary = summary
            .wrapping_add(child.index())
            .wrapping_mul(0x9e37_79b1);
    }
    summary
}
