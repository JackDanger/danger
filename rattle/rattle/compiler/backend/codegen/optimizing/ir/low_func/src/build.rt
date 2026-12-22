// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Building a function of Low, block by block.
//! A table that has no room drops the row and marks the function `full`, which the pass looks at
//! once, when it ends.

ghost {
  from Rattle.wide_low.specs.Grown use Appended, Cased, Cleared, IsOpen, Opened, Sealed, Sized
};
ghost { from Rattle.wide_low.specs.TheConstants use BLOCKS };
ghost { from Rattle.wide_low.types use Inst };

use crate::target::{FuncOf, Machine};
use ids::{Case, FnId, Label};
use machine::{Reg, Vreg};
use wide_low::{CASES, Func, INSTS, Inst, Term};

/// Makes `f` a function of `nblocks` blocks, none of them filled.
pub fn clear<M: Machine>(f: &mut FuncOf<M>, id: FnId, nblocks: usize)
    requires { Sized f.old × (nblocks ≤ BLOCKS) }
    ensures { Sized f.new × Cleared M-Machine.target.first f.new id nblocks }
{
    empty(f, M::first_virtual(), id, nblocks);
}

/// As `clear`, where virtual registers start at `first`.
pub fn empty<O, C>(f: &mut Func<O, C>, first: u32, id: FnId, nblocks: usize)
    requires { Sized f.old × (nblocks ≤ BLOCKS) }
    ensures { Sized f.new × Cleared first f.new id nblocks }
{
    f.id = id;
    f.nblocks = nblocks;
    f.ninsts = 0;
    f.ncases = 0;
    f.nregs = first;
    f.nxmms = first;
    f.outgoing = 0;
    f.area = 0;
    f.full = false;
}

/// No file has more registers than this.
const MAX_REGS: u32 = 0x0100_0000;

pub fn fresh<O, C>(f: &mut Func<O, C>) -> Reg
    requires { Sized f.old }
    ensures {
        Sized f.new
        × (f.new.full ≡ false
            → Appended f.old f.new [] × (result.n ≡ f.old.nregs) × (f.new.nregs ≡ f.old.nregs + 1))
        × (f.new.id ≡ f.old.id)
        × (f.old.ncases ≤ f.new.ncases)
        × (f.old.ninsts ≤ f.new.ninsts)
        × (f.new.blocks ≡ f.old.blocks)
    }
{
    if f.nregs >= MAX_REGS {
        f.full = true;
        return Reg { n: MAX_REGS };
    }
    f.nregs += 1;
    Reg { n: f.nregs - 1 }
}

pub fn fresh_xmm<O, C>(f: &mut Func<O, C>) -> Vreg
    requires { Sized f.old }
    ensures {
        Sized f.new
        × (f.new.full ≡ false
            → Appended f.old f.new [] × (result.n ≡ f.old.nxmms) × (f.new.nxmms ≡ f.old.nxmms + 1))
        × (f.new.id ≡ f.old.id)
        × (f.old.ncases ≤ f.new.ncases)
        × (f.old.ninsts ≤ f.new.ninsts)
        × (f.new.blocks ≡ f.old.blocks)
    }
{
    if f.nxmms >= MAX_REGS {
        f.full = true;
        return Vreg { n: MAX_REGS };
    }
    f.nxmms += 1;
    Vreg { n: f.nxmms - 1 }
}

/// What is pushed from here on, until `end`, is the block's.
pub fn start<O, C>(f: &mut Func<O, C>, block: Label)
    requires { Sized f.old × (block.id < BLOCKS) }
    ensures { Sized f.new × Opened f.old f.new block.id × IsOpen f.new block.id }
{
    f.blocks[block.id as usize].insts.first = f.ninsts as u32;
}

pub fn push<O: Copy, C>(f: &mut Func<O, C>, inst: Inst<O>)
    requires { Sized f.old }
    ensures {
        Sized f.new
        × (f.new.full ≡ false → Appended f.old f.new (inst ∷ []))
        × (f.new.id ≡ f.old.id)
        × (f.old.ncases ≤ f.new.ncases)
        × (f.old.ninsts ≤ f.new.ninsts)
        × (f.new.blocks ≡ f.old.blocks)
    }
{
    if f.ninsts == INSTS {
        f.full = true;
        return;
    }
    f.insts[f.ninsts] = inst;
    f.ninsts += 1;
}

pub fn push_op<O: Copy, C>(f: &mut Func<O, C>, op: O)
    requires { Sized f.old }
    ensures {
        Sized f.new
        × (f.new.full ≡ false → Appended f.old f.new (Inst.Op op ∷ []))
        × (f.new.id ≡ f.old.id)
        × (f.old.ncases ≤ f.new.ncases)
        × (f.old.ninsts ≤ f.new.ninsts)
        × (f.new.blocks ≡ f.old.blocks)
    }
{
    push(f, Inst::Op { op });
}

pub fn end<O, C: Copy>(f: &mut Func<O, C>, block: Label, term: Term<C>, depth: u8)
    requires { Sized f.old × (block.id < BLOCKS) × IsOpen f.old block.id }
    ensures {
        Sized f.new
        × (f.new.full ≡ false → Sealed f.old f.new block.id term)
        × (f.new.id ≡ f.old.id)
    }
{
    let rows = f.ninsts as u32;
    let row = &mut f.blocks[block.id as usize];
    row.insts.len = rows - row.insts.first;
    row.term = term;
    row.depth = depth;
}

pub fn push_case<O, C>(f: &mut Func<O, C>, case: Case)
    requires { Sized f.old }
    ensures {
        Sized f.new
        × (f.new.full ≡ false → Cased f.old f.new case)
        × (f.new.id ≡ f.old.id)
        × (f.old.ncases ≤ f.new.ncases)
        × (f.old.ninsts ≤ f.new.ninsts)
        × (f.new.blocks ≡ f.old.blocks)
    }
{
    if f.ncases == CASES {
        f.full = true;
        return;
    }
    f.cases[f.ncases] = case;
    f.ncases += 1;
}
