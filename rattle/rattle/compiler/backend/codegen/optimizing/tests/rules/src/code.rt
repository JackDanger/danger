// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What O3 made of one function: its blocks once registers are allocated, and what was assembled.

use wide_low::{Inst, Term};
use x64::{Cond, Op};
use x64_asm::Item;

#[derive(Drop)]
pub struct Block {
    pub lines: Vec<Inst<Op>>,
    pub end: Term<Cond>,
    pub is_in_loop: bool,
    /// By allocation's guess.
    pub is_rare: bool,
}

#[derive(Drop)]
pub struct Code {
    /// The entry comes first.
    pub blocks: Vec<Block>,
    /// In order. A spill slot is a place in memory by now.
    pub assembled: Vec<Item>,
    pub frame: u32,
    pub size: usize,
}

impl Block {
    pub fn ops(&self, is_wanted: fn(Op) -> bool) -> usize {
        let is_one = |line: &&Inst<Op>| matches!(**line, Inst::Op { op } if is_wanted(op));
        self.lines.iter().filter(is_one).count()
    }

    pub fn calls(&self) -> bool {
        self.lines.iter().any(|it| matches!(it, Inst::Call { .. }))
    }

    pub fn branches(&self) -> bool {
        matches!(self.end, Term::Jcc { .. } | Term::JccEither { .. })
    }
}

impl Code {
    pub fn of(function: &wide_x64_low::Func, last: &x64_asm::Code, size: usize) -> Code {
        let mut blocks = Vec::new();
        for block in &function.blocks[..function.nblocks] {
            let (first, len) = (block.insts.first as usize, block.insts.len as usize);
            let mut lines = function.insts[first..first + len].to_vec();
            lines.retain(|it| !matches!(it, Inst::Nop));
            blocks.push(Block {
                lines,
                end: block.term,
                is_in_loop: block.depth >= 2,
                is_rare: block.depth % 2 == 0,
            });
        }
        Code {
            blocks,
            assembled: last.items[..last.nitems].to_vec(),
            frame: last.frame,
            size,
        }
    }

    pub fn ops(&self, is_wanted: fn(Op) -> bool) -> usize {
        self.blocks.iter().map(|it| it.ops(is_wanted)).sum()
    }

    pub fn ops_in_loops(&self, is_wanted: fn(Op) -> bool) -> usize {
        let inside = self.blocks.iter().filter(|it| it.is_in_loop);
        inside.map(|it| it.ops(is_wanted)).sum()
    }

    pub fn blocks_that(&self, hold: fn(&Block) -> bool) -> usize {
        self.blocks.iter().filter(|it| hold(it)).count()
    }

    pub fn moves_in_loops(&self) -> usize {
        let inside = self.blocks.iter().filter(|it| it.is_in_loop);
        let lines = inside.flat_map(|it| &it.lines);
        lines.filter(|it| matches!(it, Inst::Move { .. })).count()
    }

    pub fn instructions(&self, is_wanted: fn(x64::Inst) -> bool) -> usize {
        let is_one = |item: &&Item| matches!(**item, Item::Inst { inst } if is_wanted(inst));
        self.assembled.iter().filter(is_one).count()
    }

    pub fn assembled_ops(&self, is_wanted: fn(Op) -> bool) -> usize {
        let is_one = |item: &&Item| match **item {
            Item::Inst {
                inst: x64::Inst::Op { op, .. },
            } => is_wanted(op),
            _ => false,
        };
        self.assembled.iter().filter(is_one).count()
    }

    /// How often an instruction of the first kind stands just before one of the second.
    pub fn pairs(&self, first: fn(x64::Inst) -> bool, second: fn(x64::Inst) -> bool) -> usize {
        let is_one = |two: &&[Item]| match **two {
            [Item::Inst { inst: a }, Item::Inst { inst: b }] => first(a) && second(b),
            _ => false,
        };
        self.assembled.windows(2).filter(is_one).count()
    }

    /// For a rule that fails.
    pub fn outline(&self) -> String {
        format!(
            "{} bytes, a frame of {}, {} blocks, {} branches, {} operations, {} of them and {} moves in loops",
            self.size,
            self.frame,
            self.blocks.len(),
            self.blocks_that(Block::branches),
            self.ops(|_| true),
            self.ops_in_loops(|_| true),
            self.moves_in_loops(),
        )
    }
}
