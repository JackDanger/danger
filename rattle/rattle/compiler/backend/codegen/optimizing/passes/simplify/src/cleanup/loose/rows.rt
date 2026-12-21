// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The rows of a function, and the registers that they read.

ghost { from Rattle.mid.specs.Graph use end_of, line_of };
ghost { from Rattle.mid.specs.Grown use Sized, block_row };
ghost { from Rattle.mid.specs.Shape use Below, InstWords, end_regs, line_reads };
ghost { from Rattle.mid.specs.TheConstants use REGS };
ghost { from Rattle.mid_func.specs.Filled use Fills, Room };
ghost { from Rattle.mid_func.specs.Fits use InstFits };
ghost { from Rattle.simplify.specs.Bounds.Marks use row_at, with_row };
ghost { from Rattle.simplify.specs.Kept use Good };

use mid::{Func, Inst, Term};
use mid_func::regs::{Regs, reads, term_reads};

pub fn line(f: &Func, row: usize) -> Inst
    requires { Good f.now × (row < f.now.ninsts) }
    ensures { (result ≡ row_at f.now row) × InstFits f.now result × InstWords result }
{
    f.insts[row]
}

pub fn set_line(f: &mut Func, row: usize, line: Inst)
    requires { Sized f.old × (row < length f.old.insts) }
    ensures { (f.new ≡ with_row f.old row line) × Sized f.new }
{
    f.insts[row] = line;
}

pub fn end(f: &Func, b: usize) -> Term
    requires { Good f.now × (b < f.now.nblocks) }
    ensures { (result ≡ (block_row f.now b).term) × Below REGS (end_regs (end_of f.now result)) }
{
    f.blocks[b].term
}

pub fn list_line(f: &Func, line: Inst, list: &mut Regs)
    requires { Sized f.now × InstFits f.now line × Room list.old }
    ensures { Fills list.new (line_reads (line_of f.now line)) }
{
    reads(f, &line, list);
}

pub fn list_end(f: &Func, b: usize, list: &mut Regs)
    requires { Good f.now × (b < f.now.nblocks) × Room list.old }
    ensures { Fills list.new (end_regs (end_of f.now (block_row f.now b).term)) }
{
    term_reads(f, &f.blocks[b].term, list);
}
