// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Writes each block whole, with the tails to which it jumps, and checks where its end goes.

ghost { from Rattle.alloc_theory.specs.Merged use Lands, Merged };
ghost { from Rattle.ids.specs.Rows use rows };
ghost {
  from Rattle.tails.specs.Apart use
    AllGo, Begun, Followed, Goes, Landing, Named, Skipping, Written, going
};
ghost { from Rattle.wide_low.specs.Graph use graph };
ghost { from Rattle.wide_low.specs.Grown use Appended, Grew, Sized };
ghost { from Rattle.wide_low.specs.TheConstants use INSTS };

use crate::{Told, Ways};
use ids::{Label, Run};
use low_func::target::{FuncOf, Machine};
use low_func::{build, rows};
use support::run;
use wide_low::{BLOCKS, Func, Term};

/// The end, with these ways where it is a jump or a branch.
pub fn going<C: Copy>(term: Term<C>, ways: Ways) -> Term<C>
    ensures { result ≡ going term ways }
{
    match term {
        Term::Jmp { .. } => Term::Jmp { to: ways.yes },
        Term::Jcc { cond, .. } => Term::Jcc {
            cond,
            yes: ways.yes,
            no: ways.no,
        },
        Term::JccEither { .. } | Term::Table { .. } | Term::Ret | Term::Trap => term,
    }
}

fn copy_rows<O: Copy, C>(f: &Func<O, C>, insts: Run, out: &mut Func<O, C>)
    requires { Sized out.old × (insts.first + insts.len ≤ INSTS) }
    ensures {
        Sized out.new
        × (out.new.full ≡ false → Appended out.old out.new (rows f.now.insts insts))
        × Grew out.old out.new
    }
{
    for row in insts.first..insts.first + insts.len {
        build::push(out, *rows::inst(f, row as usize));
    }
}

/// Copies the rows of the block and of those to which it jumps. Returns the last of them.
fn follow<M: Machine>(f: &FuncOf<M>, block: Label, hops: u32, out: &mut FuncOf<M>) -> Option<Label>
    requires { Sized f.now × Sized out.old × (block.id < f.now.nblocks) }
    ensures {
        Sized out.new
        × Followed M-Machine.target f.now block.id out.old out.new result
        × Grew out.old out.new
    }
{
    let mut at = block;
    let mut left = hops;
    loop {
        let row = rows::block(f, at.id as usize);
        if !run::within(row.insts, wide_low::INSTS) {
            return None;
        }
        copy_rows(f, row.insts, out);
        if left == 0 {
            return Some(at);
        }
        match row.term {
            Term::Jmp { to } if (to.id as usize) < f.nblocks => at = to,
            _ => return None,
        }
        left -= 1;
    }
}

/// Whether the first block of `f` comes to the second, past blocks that only jump.
fn goes_on<M: Machine>(f: &FuncOf<M>, from: Label, to: Label) -> bool
    requires { Sized f.now }
    ensures { result ≡ true → Skipping M-Machine.target f.now from.id to.id }
{
    let mut at = from;
    let mut left = f.nblocks;
    while at.id != to.id {
        if left == 0 || at.id as usize >= f.nblocks {
            return false;
        }
        let row = rows::block(f, at.id as usize);
        match row.term {
            Term::Jmp { to: next } if row.insts.len == 0 => at = next,
            _ => return false,
        }
        left -= 1;
    }
    true
}

/// Whether a jump of `whole` to the first block comes to the second, past blocks that only jump in
/// `whole` and then in `f`. It goes ahead in `f` only of a block that does something in `whole`.
fn lands<M: Machine>(f: &FuncOf<M>, whole: &FuncOf<M>, from: Label, to: Label) -> bool
    requires { Sized f.now × Sized whole.now }
    ensures { result ≡ true → Landing M-Machine.target f.now whole.now from.id to.id }
{
    let mut at = from;
    let mut left = BLOCKS;
    while at.id != to.id {
        if at.id as usize >= whole.nblocks {
            return false;
        }
        let row = rows::block(whole, at.id as usize);
        if row.insts.len > 0 {
            return run::within(row.insts, wide_low::INSTS) && goes_on::<M>(f, at, to);
        }
        match row.term {
            Term::Jmp { to: next } => at = next,
            Term::Jcc { .. }
            | Term::JccEither { .. }
            | Term::Table { .. }
            | Term::Ret
            | Term::Trap => return goes_on::<M>(f, at, to),
        }
        if left == 0 {
            return false;
        }
        left -= 1;
    }
    true
}

/// The same, where the second is a block of `f`.
fn arrives<M: Machine>(f: &FuncOf<M>, whole: &FuncOf<M>, from: Label, to: Label) -> bool
    requires { Sized f.now × Sized whole.now }
    ensures {
        result ≡ true
        → f.now.full ≡ false
        → whole.now.full ≡ false
        → Lands (graph M-Machine.target whole.now) (graph M-Machine.target f.now) from.id to.id
    }
{
    if to.id as usize >= f.nblocks {
        return false;
    }
    lands::<M>(f, whole, from, to)
}

/// Whether the ways come to where the end goes.
fn goes<M: Machine>(f: &FuncOf<M>, whole: &FuncOf<M>, ways: Ways, term: Term<M::Cond>) -> bool
    requires { Sized f.now × Sized whole.now }
    ensures { result ≡ true → Goes M-Machine.target f.now whole.now ways term }
{
    match term {
        Term::Jmp { to } => arrives::<M>(f, whole, ways.yes, to),
        Term::Jcc { yes, no, .. } => {
            if !arrives::<M>(f, whole, ways.yes, yes) {
                return false;
            }
            arrives::<M>(f, whole, ways.no, no)
        }
        Term::Table { cases, .. } => run::within(cases, f.ncases),
        Term::JccEither { .. } => true,
        Term::Ret => true,
        Term::Trap => true,
    }
}

fn begin<M: Machine>(f: &FuncOf<M>, nblocks: usize, out: &mut FuncOf<M>)
    requires { Sized f.now × Sized out.old × (nblocks ≤ f.now.nblocks) }
    ensures { Sized out.new × (out.new.full ≡ false → Begun f.now nblocks out.new) }
{
    build::clear::<M>(out, f.id, nblocks);
    out.outgoing = f.outgoing;
    out.area = f.area;
    out.nregs = f.nregs;
    out.nxmms = f.nxmms;
    for k in 0..f.ncases {
        build::push_case(out, f.cases[k]);
    }
}

/// Writes the blocks, and notes in `last` whose end each has.
fn write_blocks<M: Machine>(
    f: &FuncOf<M>,
    told: &Told,
    last: &mut [Label; BLOCKS],
    out: &mut FuncOf<M>,
) -> bool
    requires {
        Sized f.now
        × Sized out.old
        × (told.now.nblocks ≤ f.now.nblocks)
        × (out.old.full ≡ false → Begun f.now told.now.nblocks out.old)
    }
    ensures {
        Sized out.new
        × (result ≡ true
            → Named f.now last.new told.now.nblocks
              × Written M-Machine.target f.now told.now last.new out.new told.now.nblocks)
    }
{
    for b in 0..told.nblocks {
        let block = Label { id: b as u32 };
        build::start(out, block);
        let Some(end) = follow::<M>(f, block, told.hops[b], out) else {
            return false;
        };
        last[b] = end;
        let term = rows::block(f, end.id as usize).term;
        build::end(out, block, going(term, told.ways[b]), 0);
    }
    true
}

fn all_go<M: Machine>(f: &FuncOf<M>, told: &Told, last: &[Label; BLOCKS], whole: &FuncOf<M>) -> bool
    requires {
        Sized f.now
        × Sized whole.now
        × (told.now.nblocks ≤ f.now.nblocks)
        × Named f.now last.now told.now.nblocks
    }
    ensures { result ≡ true → AllGo M-Machine.target f.now told.now last.now whole.now told.now.nblocks }
{
    for b in 0..told.nblocks {
        let term = rows::block(f, last[b].id as usize).term;
        if !goes::<M>(f, whole, told.ways[b], term) {
            return false;
        }
    }
    true
}

/// Returns whether `out` is `f` with each of its first blocks whole.
pub fn write<M: Machine>(
    f: &FuncOf<M>,
    told: &Told,
    last: &mut [Label; BLOCKS],
    out: &mut FuncOf<M>,
) -> bool
    requires { Sized f.now × Sized out.old }
    ensures {
        Sized out.new × (result ≡ true → Merged (graph M-Machine.target out.new) (graph M-Machine.target f.now))
    }
{
    if f.full {
        return false;
    }
    if told.nblocks > f.nblocks {
        return false;
    }
    begin::<M>(f, told.nblocks, out);
    if !write_blocks::<M>(f, told, last, out) {
        return false;
    }
    if out.full {
        return false;
    }
    all_go::<M>(f, told, last, out)
}
