// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Building a function of Mid. A block is named first and filled later, once. A push to a full
//! table drops the row and marks the function `full`.

ghost { from Rattle.ids.specs.Rows use rows };
ghost {
  from Rattle.mid.specs.Grown use
    CasesStay, Cleared, Ended, HasBegun, IsOpen, Labels, Reached, RowsGrew, RowsStay, Sized,
    block_row, case_row, closed, fresh_row, labeled, opened, operand_row, push_row, result_row
};
ghost { from Rattle.mid.specs.Shape use Within };
ghost { from Rattle.mid.specs.TheConstants use BLOCKS, INSTS, LISTS, REGS };
ghost { from Rattle.mid_func.specs.Copied use Pushed_cases };
ghost { from native.List use set };

use ids::{Case, Class, Label, Run};
use mid::{BLOCKS, Block, Func, INSTS, Inst, LISTS, Operand, REGS, Reg, Term};
use support::run::EMPTY;

pub fn clear(f: &mut Func)
    requires { Sized f.old }
    ensures { Cleared f.new }
{
    f.nblocks = 0;
    f.ninsts = 0;
    f.noperands = 0;
    f.nresults = 0;
    f.ncases = 0;
    f.nregs = 0;
    f.params = EMPTY;
    f.area = 0;
    f.full = false;
}

pub fn fresh(f: &mut Func, class: Class) -> Reg
    requires { Sized f.old }
    ensures {
        Reached f.old f.new result
        × (f.new.full ≡ false → (f.new ≡ fresh_row f.old class) × (result.id ≡ f.old.nregs))
        × (f.old.nregs < REGS → f.new.nregs ≡ f.old.nregs + 1)
        × (f.new.insts ≡ f.old.insts)
        × (f.new.ninsts ≡ f.old.ninsts)
        × (f.old.nregs < REGS → result.id ≡ f.old.nregs)
        × (f.new.noperands ≡ f.old.noperands)
        × (f.new.nresults ≡ f.old.nresults)
        × RowsStay f.old f.new
        × (f.new.params ≡ f.old.params)
        × (f.old.nregs < REGS → f.new ≡ fresh_row f.old class)
    }
{
    if f.nregs == REGS {
        f.full = true;
        return Reg { id: 0 };
    }
    f.classes[f.nregs] = class;
    f.nregs += 1;
    Reg {
        id: (f.nregs - 1) as u32,
    }
}

/// A new block, empty and stuck until it is filled.
pub fn label(f: &mut Func) -> Label
    requires { Sized f.old }
    ensures {
        Sized f.new
        × (result.id < BLOCKS)
        × (f.new.full ≡ false → (f.new ≡ labeled f.old) × (result.id ≡ f.old.nblocks))
        × (f.new.nregs ≡ f.old.nregs)
        × (f.new.area ≡ f.old.area)
        × (f.old.nblocks < BLOCKS → f.new.nblocks ≡ f.old.nblocks + 1)
        × Labels f.old f.new
        × (f.new.ninsts ≡ f.old.ninsts)
        × (f.new.params ≡ f.old.params)
        × (f.new.nresults ≡ f.old.nresults)
        × (f.old.nblocks < BLOCKS → f.new.full ≡ f.old.full)
    }
{
    if f.nblocks == BLOCKS {
        f.full = true;
        return Label { id: 0 };
    }
    f.blocks[f.nblocks] = Block {
        insts: EMPTY,
        term: Term::Stuck,
    };
    f.nblocks += 1;
    Label {
        id: (f.nblocks - 1) as u32,
    }
}

/// What is pushed from here on, until `end`, is the block's.
pub fn start(f: &mut Func, block: Label)
    requires { Sized f.old × (block.id < BLOCKS) }
    ensures { Sized f.new × (f.new ≡ opened f.old block.id) × IsOpen f.new block.id }
{
    f.blocks[block.id as usize].insts.first = f.ninsts as u32;
}

pub fn push(f: &mut Func, inst: Inst)
    requires { Sized f.old }
    ensures {
        Sized f.new
        × (f.new.full ≡ false → (f.new ≡ push_row f.old inst) × (f.old.ninsts < INSTS))
        × (f.new.nregs ≡ f.old.nregs)
        × (f.new.area ≡ f.old.area)
        × (((f.new.insts ≡ f.old.insts) × (f.new.ninsts ≡ f.old.ninsts))
            ⊎ ((f.new.insts ≡ set f.old.insts f.old.ninsts inst)
                × (f.new.ninsts ≡ f.old.ninsts + 1)))
        × RowsStay f.old f.new
        × (f.old.ninsts < INSTS → f.new ≡ push_row f.old inst)
        × (f.new.noperands ≡ f.old.noperands)
        × (f.new.nresults ≡ f.old.nresults)
        × (f.new.params ≡ f.old.params)
        × RowsGrew f.old f.new
    }
{
    if f.ninsts == INSTS {
        f.full = true;
        return;
    }
    f.insts[f.ninsts] = inst;
    f.ninsts += 1;
}

pub fn end(f: &mut Func, block: Label, term: Term)
    requires { Sized f.old × (block.id < BLOCKS) × HasBegun f.old block.id }
    ensures {
        Sized f.new
        × (f.new.full ≡ false → f.new ≡ closed f.old block.id term)
        × (f.new.full ≡ false → f.old.full ≡ false)
        × (f.new.nregs ≡ f.old.nregs)
        × (f.new.area ≡ f.old.area)
        × Ended f.old f.new block.id term
        × (f.old.full ≡ false
            → (block_row f.old block.id).insts.first ≤ f.old.ninsts
            → f.new ≡ closed f.old block.id term)
        × (f.new.params ≡ f.old.params)
    }
{
    if f.full {
        return;
    }
    let row = &mut f.blocks[block.id as usize];
    row.insts.len = f.ninsts as u32 - row.insts.first;
    row.term = term;
}

pub fn push_operand(f: &mut Func, operand: Operand)
    requires { Sized f.old }
    ensures {
        Sized f.new
        × (f.new.full ≡ false → f.new ≡ operand_row f.old operand)
        × (f.new.nregs ≡ f.old.nregs)
        × (f.new.area ≡ f.old.area)
        × (f.old.noperands ≤ f.new.noperands)
        × (f.new.noperands ≤ f.old.noperands + 1)
        × RowsStay f.old f.new
        × (f.new.params ≡ f.old.params)
        × (f.new.ninsts ≡ f.old.ninsts)
        × (f.new.insts ≡ f.old.insts)
        × (f.new.nresults ≡ f.old.nresults)
    }
{
    if f.noperands == LISTS {
        f.full = true;
        return;
    }
    f.operands[f.noperands] = operand;
    f.noperands += 1;
}

pub fn push_result(f: &mut Func, reg: Reg)
    requires { Sized f.old }
    ensures {
        Sized f.new
        × (f.new.full ≡ false → f.new ≡ result_row f.old reg)
        × (f.new.nregs ≡ f.old.nregs)
        × (f.new.area ≡ f.old.area)
        × (f.old.nresults ≤ f.new.nresults)
        × (f.new.nresults ≤ f.old.nresults + 1)
        × RowsStay f.old f.new
        × (f.new.ninsts ≡ f.old.ninsts)
        × (f.new.insts ≡ f.old.insts)
        × (f.new.noperands ≡ f.old.noperands)
        × (f.new.params ≡ f.old.params)
    }
{
    if f.nresults == LISTS {
        f.full = true;
        return;
    }
    f.results[f.nresults] = reg;
    f.nresults += 1;
}

pub fn push_case(f: &mut Func, case: Case)
    requires { Sized f.old }
    ensures {
        Sized f.new
        × (f.new.full ≡ false → f.new ≡ case_row f.old case)
        × CasesStay f.old f.new
        × (f.new.nregs ≡ f.old.nregs)
        × (f.new.area ≡ f.old.area)
        × (f.old.ncases < LISTS → f.new ≡ case_row f.old case)
        × RowsStay f.old f.new
        × (f.new.params ≡ f.old.params)
        × (f.new.ninsts ≡ f.old.ninsts)
        × (f.new.insts ≡ f.old.insts)
        × (f.new.nresults ≡ f.old.nresults)
        × (f.new.noperands ≡ f.old.noperands)
    }
{
    if f.ncases == LISTS {
        f.full = true;
        return;
    }
    f.cases[f.ncases] = case;
    f.ncases += 1;
}

/// Writes a run of `f`'s cases after `out`'s, and returns where they now are.
pub fn copy_cases(f: &Func, out: &mut Func, run: Run) -> Run
    requires { Sized f.now × Within run f.now.ncases × Sized out.old }
    ensures { Pushed_cases out.old out.new result (rows f.now.cases run) }
{
    let first = out.ncases;
    for k in 0..run.len {
        push_case(out, f.cases[(run.first + k) as usize]);
    }
    support::run::from(first, out.ncases)
}
