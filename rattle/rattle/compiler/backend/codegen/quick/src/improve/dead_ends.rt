// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Drops the branches to `Unreachable`.

ghost { from Rattle.flat.specs.Deciding use IsReady };
ghost { from Rattle.flat.specs.Internal.Existing use IsIndexed };
ghost { from Rattle.flat.specs.Passes.Pruning use IsDeadEnd };
ghost { from Rattle.flat.specs.Pruning use AreInside, OnlyDrops };
ghost { from Rattle.flat.specs.View use program_of };
ghost { from RattleLemmas.Tests use IsTrue };

use crate::builder::Builder;
use crate::table::Table;
use flat_ir::*;

/// What a walk from the end of the function has found.
#[derive(Drop)]
pub struct DeadEnds {
    /// Where the labels are at which no run may arrive.
    places: Table<u32>,
    branches: Table<u32>,
}

impl DeadEnds {
    pub fn new() -> DeadEnds {
        DeadEnds {
            places: Table::new(),
            branches: Table::new(),
        }
    }

    pub fn begin(&mut self, b: &Builder)
        ensures { AreInside b.now self.new }
    {
        self.places.fill(b.targets.len(), NONE);
        self.branches.clear();
    }

    /// `Unreachable` comes next.
    pub fn note_end(&mut self, b: &Builder, position: u32)
        requires { IsIndexed b.now × AreInside b.now self.old × (position < length b.now.ops) }
        ensures { AreInside b.now self.new }
    {
        let op = b.at(position);
        if op.kind == Kind::Label {
            self.places.put(op.c, position);
        }
    }

    #[inline(always)]
    pub fn note_branch(&mut self, _b: &Builder, label: Label, position: u32)
        requires {
            AreInside _b.now self.old
            × ((label < length _b.now.targets) × (position < length _b.now.ops))
        }
        ensures { AreInside _b.now self.new }
    {
        if self.places.item(label) != NONE {
            self.branches.push(position);
        }
    }

    pub fn drop_branches<level l>(&self, b: &mut Builder)
    where
        l >= 1,
        logic l
        requires { IsReady b.old × AreInside b.old self.now }
        ensures { OnlyDrops b.old b.new }
    {
        for index in 0..self.branches.len() {
            self.drop_branch(b, self.branches.item(index));
        }
    }

    fn drop_branch<level l>(&self, b: &mut Builder, position: u32)
    where
        l >= 1,
        logic l
        requires {
            IsReady b.old
            × ((length self.now.places ≡ length b.old.targets) × (position < length b.old.ops))
        }
        ensures { OnlyDrops b.old b.new }
    {
        if is_dead_end(b, &self.places, position) {
            b.ops.put(position, NOTHING);
        }
    }
}

#[inline(always)]
fn is_dead_end(b: &Builder, places: &Table<u32>, position: u32) -> bool
    requires {
        IsIndexed b.now × (length places.now ≡ length b.now.targets) × (position < length b.now.ops)
    }
    ensures { IsTrue result → IsDeadEnd (program_of b.now) position }
{
    let op = b.at(position);
    if op.kind != Kind::Branch {
        return false;
    }
    let to = places.item(op.c);
    if to <= position || to >= b.position() - 1 {
        return false;
    }
    let label = b.op(to);
    label.kind == Kind::Label && label.c == op.c && b.op(to + 1).kind == Kind::Unreachable
}
