// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Whether the sets that `live` found are closed: what makes them safe to rely on.

ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.mid.specs.Shape use Shaped };
ghost { from Rattle.mid.types use Func };
ghost {
  from Rattle.mid_flow.specs.Checked use
    Cold, EntryHolds, ExitHolds, Indexed, LiveReady, Numbers, Reached, Readable, RegsIn, Rooms,
    TablesSized, Written, is_last
};
ghost { from Rattle.mid_flow.specs.Closed use Closed };
ghost { from Rattle.mid_flow.specs.Sets use LiveSized, RowIn };
ghost { from Rattle.mid_flow.specs.TheConstants use live_check-SET_WORDS as SET_WORDS };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::graph::Graph;
use crate::live::{Live, WORDS};
use ids::Label;
use mid::{Func, REGS};
use mid_func::regs::{Regs, edge, edges, reads, term_reads, writes};
use support::bitset;

pub const SET_WORDS: usize = REGS / 64 + 1;

/// The block that wrote a register last. It tells whether the block in hand has written it, with
/// no table to clear between blocks.
#[derive(Clone, Copy)]
pub enum LastWrite {
    Never,
    In { block: Label },
}

impl LastWrite {
    pub fn is_in(self, b: Label) -> bool
        ensures { result ≡ is_last self b.id }
    {
        match self {
            LastWrite::Never => false,
            LastWrite::In { block } => block.id == b.id,
        }
    }
}

#[derive(Drop)]
pub struct Tables {
    pub last_write: [LastWrite; REGS],
    /// What is live at the exit of the current block, and has not been written in it so far.
    pub passing: [u64; SET_WORDS],
    pub regs: Regs,
}

/// Checks that block 0 is reached and that, for each reached block,
/// 1. its successors are reached,
/// 2. what is live at a successor's entry is live at its exit,
/// 3. what it reads before writing, or passes through from its exit, is live at its entry.
pub fn holds(l: &Live, g: &Graph, f: &Func, t: &mut Tables) -> bool
    requires { Sized f.now × Shaped f.now × TablesSized t.old × LiveSized l.now }
    ensures {
        TablesSized t.new × (T result → Closed l.now g.now f.now × LiveReady l.now g.now f.now)
    }
{
    if !g.reached[0] || !are_numbered(l, f) || !have_room(l, g, f) {
        return false;
    }
    for r in 0..f.nregs {
        t.last_write[r] = LastWrite::Never;
    }
    for b in 0..f.nblocks {
        let block = Label { id: b as u32 };
        if g.reached[b] && !(exit_holds(l, g, f, block) && entry_holds(l, g, f, block, t)) {
            return false;
        }
    }
    true
}

/// Each register that crosses has a number of its own, for which the sets have a bit.
fn are_numbered(l: &Live, f: &Func) -> bool
    requires { Sized f.now }
    ensures { T result → Numbers l.now f.now }
{
    if l.count > REGS || l.stride != bitset::words_for(l.count) {
        return false;
    }
    for r in 0..f.nregs {
        if l.crosses[r] {
            let number = l.number[r] as usize;
            if number >= l.count || l.numbered[number].id as usize != r {
                return false;
            }
        }
    }
    true
}

fn have_room(l: &Live, g: &Graph, f: &Func) -> bool
    requires { Sized f.now × Numbers l.now f.now }
    ensures { T result → Rooms l.now g.now f.now }
{
    for b in 0..f.nblocks {
        if g.reached[b] && !l.coarse && (g.rank[b] as usize + 1) * l.stride > WORDS {
            return false;
        }
    }
    true
}

fn exit_holds(l: &Live, g: &Graph, f: &Func, block: Label) -> bool
    requires {
        Sized f.now
        × Shaped f.now
        × LiveSized l.now
        × Rooms l.now g.now f.now
        × Reached l.now g.now f.now block.id
    }
    ensures { T result → ExitHolds l.now g.now f.now block.id }
{
    let term = &f.blocks[block.id as usize].term;
    for k in 0..edges(term) {
        let to = edge(f, term, k);
        if !g.reached[to.id as usize]
            || !bitset::is_subset(l.entry_set(g, to), l.exit_set(g, block))
        {
            return false;
        }
    }
    true
}

fn entry_holds(l: &Live, g: &Graph, f: &Func, block: Label, t: &mut Tables) -> bool
    requires {
        Sized f.now
        × Shaped f.now
        × LiveSized l.now
        × Numbers l.now f.now
        × Rooms l.now g.now f.now
        × Reached l.now g.now f.now block.id
        × TablesSized t.old
        × Cold t.old.last_write f.now block.id
    }
    ensures {
        TablesSized t.new
        × (T result
            → EntryHolds l.now g.now f.now block.id × Cold t.new.last_write f.now (block.id + 1))
    }
{
    let passing = &mut t.passing[..];
    bitset::copy(&mut passing[0..l.stride], l.exit_set(g, block));
    let insts = f.blocks[block.id as usize].insts;
    for k in 0..insts.len {
        let inst = &f.insts[(insts.first + k) as usize];
        reads(f, inst, &mut t.regs);
        if !are_readable(l, g, block, t) {
            return false;
        }
        writes(f, inst, &mut t.regs);
        note_written(l, block, t);
    }
    term_reads(f, &f.blocks[block.id as usize].term, &mut t.regs);
    if !are_readable(l, g, block, t) {
        return false;
    }
    let passing = &t.passing[..];
    bitset::is_subset(&passing[0..l.stride], l.entry_set(g, block))
}

/// Whether each of `t.regs` was written earlier in the block or is live at its entry.
fn are_readable(l: &Live, g: &Graph, block: Label, t: &Tables) -> bool
    requires {
        LiveSized l.now × RowIn l.now g.now block.id × TablesSized t.now × Indexed l.now t.now.regs
    }
    ensures { T result → Readable l.now g.now block.id t.now }
{
    for k in 0..t.regs.len {
        let reg = t.regs.regs[k];
        if !t.last_write[reg.id as usize].is_in(block) && !l.at_entry(g, block, reg) {
            return false;
        }
    }
    true
}

fn note_written(l: &Live, block: Label, t: &mut Tables)
    requires { TablesSized t.old × Indexed l.now t.old.regs × (l.now.stride ≤ SET_WORDS) }
    ensures {
        TablesSized t.new
        × ((f : Func)
            → Numbers l.now f
            → RegsIn t.old.regs f
            → Written l.now f block.id t.old t.new)
    }
{
    for k in 0..t.regs.len {
        let r = t.regs.regs[k].id as usize;
        t.last_write[r] = LastWrite::In { block };
        if l.crosses[r] {
            bitset::remove(&mut t.passing, l.number[r]);
        }
    }
}
