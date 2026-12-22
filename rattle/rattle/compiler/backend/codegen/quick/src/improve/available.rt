// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Whether each operand is made on every way to the operation that reads it.

ghost { from Rattle.flat.specs.Deciding use IsReady };
ghost {
  from Rattle.flat.specs.Passes.Reaching use
    AreBlocks, AreMet, Dominates, HasEntered, HasPassed, IsNext, JumpsOnlyTo
};
ghost { from Rattle.flat.specs.View use program_of };
ghost { from Rattle.flat_ir.specs.Program use is_label, op_at };
ghost { from Rattle.flat_rules.specs.Knowing use AreAvailable, IsAvailable, MayRead };
ghost { from RattleLemmas.Tests use IsTrue };

use crate::builder::Builder;
use crate::improve::decide::third;
use crate::improve::prune::falls_through;
use crate::table::Table;
use flat_ir::*;
use limits::MAX_STEPS_UP;

/// The operations from a label on, which a run passes one after another.
#[derive(Clone, Copy)]
struct Block {
    start: u32,
    /// Every way to the start passes this position.
    above: u32,
}

/// It also stands for the positions that no run reaches.
const FIRST: Block = Block { start: 0, above: 0 };

#[derive(Drop)]
pub struct Ways {
    /// By position.
    blocks: Table<Block>,
    /// For each label, a position that each jump to it so far has passed, or `NONE`.
    meets: Table<u32>,
}

impl Ways {
    pub fn new() -> Ways {
        Ways {
            blocks: Table::new(),
            meets: Table::new(),
        }
    }

    pub fn are_available(&mut self, b: &Builder) -> bool
        requires { IsReady b.now }
        ensures { IsTrue result → AreAvailable (program_of b.now) }
    {
        self.blocks.clear();
        self.meets.fill(b.targets.len(), NONE);
        let mut next = (FIRST, true);
        for position in 0..b.position() {
            self.blocks.push(next.0);
            if !self.may_read(b, position) {
                return false;
            }
            next = self.pass(b, position, next);
        }
        true
    }

    #[inline(always)]
    fn may_read(&self, b: &Builder, position: u32) -> bool
        requires ready { IsReady b.now × (position < length b.now.ops) }
        requires blocks {
            AreBlocks (program_of b.now) self.now.blocks × (position < length self.now.blocks)
        }
        ensures {
            IsTrue result → MayRead (program_of b.now) (op_at (program_of b.now) position) position
        }
    {
        let op = b.at(position);
        self.has(b, op.a, position)
            && self.has(b, op.b, position)
            && self.has(b, third(op), position)
    }

    #[inline(always)]
    fn has(&self, _b: &Builder, value: Value, position: u32) -> bool
        requires {
            AreBlocks (program_of _b.now) self.now.blocks × (position < length self.now.blocks)
        }
        ensures { IsTrue result → IsAvailable (program_of _b.now) value position }
    {
        if value == ANY {
            return true;
        }
        let mut at = position;
        'up: for _ in 0..MAX_STEPS_UP {
            let block = self.blocks.item(at);
            if value >= at {
                return false;
            } else if block.start <= value + 1 {
                return true;
            }
            at = block.above;
        }
        false
    }

    /// The next position's block, and whether a run may fall into it.
    #[inline(always)]
    fn pass(&mut self, b: &Builder, position: u32, here: (Block, bool)) -> (Block, bool)
        requires ready { IsReady b.now × (position < length b.now.ops) }
        requires entered { HasEntered b.now self.old here position }
        ensures { HasPassed b.now self.old self.new result position }
    {
        let op = b.at(position);
        if op.kind == Kind::Label {
            return self.land(b, op.c, position, here);
        }
        self.note_jump(b, position, here);
        if falls_through(op) {
            here
        } else {
            (FIRST, false)
        }
    }

    #[inline(always)]
    fn note_jump(&mut self, b: &Builder, position: u32, _here: (Block, bool))
        requires ready { IsReady b.now × (position < length b.now.ops) }
        requires entered { HasEntered b.now self.old _here position }
        ensures met { AreMet (program_of b.now) self.new.meets (position + 1) }
        ensures keeps {
            (self.new.blocks ≡ self.old.blocks) × (length self.new.meets ≡ length self.old.meets)
        }
    {
        let op = b.at(position);
        if matches!(op.kind, Kind::Jump | Kind::Branch) {
            self.aim(b, op.c, position);
        }
    }

    fn aim(&mut self, b: &Builder, label: Label, from: u32)
        requires ready { IsReady b.now × (from < length b.now.ops) }
        requires blocks {
            AreBlocks (program_of b.now) self.old.blocks × (length self.old.blocks ≡ from + 1)
        }
        requires met {
            AreMet (program_of b.now) self.old.meets from × (label < length self.old.meets)
        }
        requires jumps { JumpsOnlyTo (program_of b.now) from label }
        ensures met { AreMet (program_of b.now) self.new.meets (from + 1) }
        ensures keeps {
            (self.new.blocks ≡ self.old.blocks) × (length self.new.meets ≡ length self.old.meets)
        }
    {
        let earlier = self.meets.item(label);
        let met = if earlier == NONE {
            from
        } else {
            self.meet(b, earlier, from)
        };
        self.meets.put(label, met);
    }

    fn land(&self, b: &Builder, label: Label, position: u32, here: (Block, bool)) -> (Block, bool)
        requires ready { IsReady b.now × (position < length b.now.ops) }
        requires entered { HasEntered b.now self.now here position }
        requires label {
            (is_label label (op_at (program_of b.now) position) ≡ true)
            × (label < length self.now.meets)
        }
        ensures { IsNext (program_of b.now) result (position + 1) }
    {
        let (jumps, start) = (self.meets.item(label), position + 1);
        if jumps == NONE && !here.1 {
            return (FIRST, false);
        }
        let above = if jumps == NONE {
            position
        } else if here.1 {
            self.meet(b, jumps, position)
        } else {
            jumps
        };
        (Block { start, above }, true)
    }

    /// A position that every way to either passes. It is the first one if a later one is far back.
    fn meet(&self, _b: &Builder, first: u32, second: u32) -> u32
        requires {
            AreBlocks (program_of _b.now) self.now.blocks
            × (first < length self.now.blocks)
            × (second < length self.now.blocks)
        }
        ensures inside { result < length self.now.blocks }
        ensures first { Dominates (program_of _b.now) result first }
        ensures second { Dominates (program_of _b.now) result second }
    {
        let (mut one, mut other) = (first, second);
        'up: for _ in 0..MAX_STEPS_UP {
            let (this, that) = (self.blocks.item(one), self.blocks.item(other));
            if this.start > that.start {
                one = this.above;
            } else if this.start < that.start {
                other = that.above;
            } else if one <= other {
                return one;
            } else {
                return other;
            }
        }
        0
    }
}
