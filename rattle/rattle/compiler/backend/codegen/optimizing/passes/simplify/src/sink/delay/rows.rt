// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What rows and blocks name, as places in the tables.

ghost { from Rattle.mid.specs.Edges use edge_count };
ghost { from Rattle.mid.specs.Grown use block_row };
ghost { from Rattle.mid.specs.TheConstants use BLOCKS, REGS };
ghost { from Rattle.mid_func.specs.Filled use Room as Room_ };
ghost { from Rattle.simplify.specs.Kept use Good };
ghost { from Rattle.simplify.specs.Checks.Sinking use AreRegisters };
ghost { from Rattle.simplify.specs.View use Analyzed };
ghost { from RattleLemmas.Options use IfSome };

use crate::analyses::Analyses;
use crate::edit;
use crate::edit::Written;
use mid::Func;
use mid_func::regs::{Regs, edge, edges, reads, term_reads, writes};

pub fn read_by_row(f: &Func, row: usize, list: &mut Regs)
    requires { Good f.now × (row < f.now.ninsts) × Room_ list.old }
    ensures { AreRegisters list.new }
{
    reads(f, &f.insts[row], list);
}

pub fn written_by_row(f: &Func, row: usize, list: &mut Regs)
    requires { Good f.now × (row < f.now.ninsts) × Room_ list.old }
    ensures { AreRegisters list.new }
{
    writes(f, &f.insts[row], list);
}

pub fn read_by_end(f: &Func, b: usize, list: &mut Regs)
    requires { Good f.now × (b < f.now.nblocks) × Room_ list.old }
    ensures { AreRegisters list.new }
{
    term_reads(f, &f.blocks[b].term, list);
}

/// The register that the row writes, unless it is a call or writes none.
pub fn written(f: &Func, row: usize) -> Option<usize>
    requires { Good f.now × (row < f.now.ninsts) }
    ensures { IfSome result λ r. r < REGS }
{
    match edit::written_by(&f.insts[row]) {
        Written::One { dst } => Some(dst.id as usize),
        Written::None | Written::Many { .. } => None,
    }
}

pub fn exits(f: &Func, b: usize) -> u32
    requires { Good f.now × (b < f.now.nblocks) }
    ensures { result ≡ edge_count (block_row f.now b).term }
{
    edges(&f.blocks[b].term)
}

pub fn target(f: &Func, b: usize, nth: u32) -> usize
    requires { Good f.now × (b < f.now.nblocks) × (nth < edge_count (block_row f.now b).term) }
    ensures { result < BLOCKS }
{
    edge(f, &f.blocks[b].term, nth).id as usize
}

pub fn block_in_order(f: &Func, a: &Analyses, i: usize) -> usize
    requires { Good f.now × Analyzed a.now f.now × (i < a.now.graph.norder) }
    ensures { result < f.now.nblocks }
{
    a.graph.order[i].id as usize
}
