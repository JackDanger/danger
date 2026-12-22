// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Builds SSA form, after Cytron et al., pruned by liveness. Mid has no phi instruction, so a phi
//! is a register of its own: each predecessor ends by moving its input to the phi register, and
//! the block starts by moving the phi register to the phi's result. Every other register is
//! written once, in a block that dominates its reads. `check_rename` checks the result.

pub mod check;
mod dominated;
mod rename;
pub mod roles;
mod steady;
pub mod trivial;

ghost { from Rattle.equation_func.specs.Views use StateOk };
ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.mid.specs.TheConstants use BLOCKS, REGS };
ghost { from Rattle.mid.types use Func };
ghost { from Rattle.mid_flow.specs.Entries use EntriesFound };
ghost { from Rattle.mid_flow.specs.Sets use LiveSized };
ghost { from Rattle.simplify.specs.Kept use Good };
ghost { from Rattle.simplify.specs.Bounds.Ssa use Lists, by_id, link_in };
ghost { from Rattle.simplify.specs.View use Analyzed };

use crate::analyses::Analyses;
use crate::edit;
use crate::link::Link;
use crate::ssa::roles::{PHIS, Roles};
use equation_func::Tables as Equations;
use ids::{ENTRY, Label};
use mid::{BLOCKS, Func, REGS, Reg};
use mid_flow::live::Live;
use mid_func::build;
use rename::Renamer;

const ROWS: usize = mid::INSTS;

/// A row of a list of blocks.
#[derive(Clone, Copy)]
pub struct Listed {
    pub next: Link,
    pub block: Label,
}

/// A row of a block's list of phis. `old` is the register that it merges.
#[derive(Clone, Copy)]
pub struct Phi {
    pub next: Link,
    pub old: Reg,
    pub reg: Reg,
}

#[derive(Clone, Copy)]
pub struct Undo {
    pub old: Reg,
    pub was: Reg,
}

/// The last register or block that marked a block.
#[derive(Clone, Copy)]
pub enum Mark {
    None,
    By { id: u32 },
}

#[derive(Drop)]
pub struct Tables {
    pub listed: [Listed; ROWS],
    pub nlisted: usize,
    /// Lists of blocks: the dominance frontier of each block, and the writers of each register
    /// that crosses from block to block, by its number.
    pub frontier: [Link; BLOCKS],
    pub writers: [Link; REGS],
    pub phis: [Phi; PHIS],
    pub nphis: usize,
    pub phis_of: [Link; BLOCKS],
    /// Marked by the register that has a phi here, and by the one that has queued the block.
    pub has_phi: [Mark; BLOCKS],
    pub queued: [Mark; BLOCKS],
    pub queue: [Label; BLOCKS],
    /// Marked by the predecessor that has written this block's phi inputs.
    pub fed: [Mark; BLOCKS],
    /// The current name of each old register, and what restores the earlier names.
    pub names: [Reg; REGS],
    pub log: [Undo; ROWS],
    pub nlog: usize,
    /// The length of the log after the ancestor at each depth of the dominator tree.
    pub log_at_depth: [usize; BLOCKS],
    pub full: bool,
    pub steady: steady::Marks,
}

impl Tables {
    /// Returns the list with the block at its front.
    fn with_block(&mut self, list: Link, block: Label) -> Link
        requires {
            (nb : ℕ) × (nr : ℕ) × (nw : ℕ) × Lists self.old nb nr nw
            × link_in list self.old.nlisted
            × (block.id < nb)
        }
        ensures {
            (nb nr nw : ℕ)
            → Lists self.old nb nr nw
            → link_in list self.old.nlisted
            → block.id < nb
            → Lists self.new nb nr nw × link_in result self.new.nlisted
        }
    {
        if let Link::Row { row } = list {
            if self.listed[row as usize].block.id == block.id {
                return list;
            }
        }
        if self.nlisted == ROWS {
            self.full = true;
            return list;
        }
        self.listed[self.nlisted] = Listed { next: list, block };
        self.nlisted += 1;
        Link::Row {
            row: (self.nlisted - 1) as u32,
        }
    }

    /// Only the name of a register that crosses from block to block is restored. A block that reads
    /// any other register writes it first, or it would cross.
    fn set_name(&mut self, old: Reg, new: Reg, crosses: bool)
        requires {
            (nb : ℕ) × (nr : ℕ) × (nw : ℕ) × Lists self.old nb nr nw × (nr ≤ REGS) × (old.id < nr)
        }
        ensures {
            ((nb nr nw : ℕ) → Lists self.old nb nr nw → old.id < nr → Lists self.new nb nr nw)
            × (self.new.nphis ≡ self.old.nphis)
        }
    {
        if self.nlog >= ROWS {
            self.full = true;
            return;
        }
        if crosses {
            let was = self.names[old.id as usize];
            self.log[self.nlog] = Undo { old, was };
            self.nlog += 1;
        }
        self.names[old.id as usize] = new;
    }
}

/// Writes `f` in SSA form to `out`, and to `eq` the names of the live registers at each block's
/// start, once for all blocks where a register keeps one name. Returns false if a table had no
/// room. The graph is unchanged.
pub fn build<'a>(
    f: &'a Func,
    out: &'a mut Func,
    a: &mut Analyses,
    t: &'a mut Tables,
    roles: &'a mut Roles,
    eq: &mut Equations,
) -> bool
    requires {
        Good f.now
        × Sized out.old
        × Analyzed a.old f.now
        × LiveSized a.old.live
        × StateOk eq.old.state
        × (length roles.old.of ≡ REGS)
        × (length t.old.queued ≡ BLOCKS)
        × (length t.old.queue ≡ BLOCKS)
    }
    ensures {
        Sized out.new
        × StateOk eq.new.state
        × Analyzed a.new f.now
        × LiveSized a.new.live
        × (length roles.new.of ≡ REGS)
        × (length t.new.queued ≡ BLOCKS)
        × (length t.new.queue ≡ BLOCKS)
    }
{
    dominated::fill_entries(&mut a.live, &a.graph, &a.dom, f);
    if a.live.entries.full || a.graph.npreds(ENTRY) > 0 {
        return false;
    }
    reset(f, t);
    find_frontiers(a, t);
    find_writers(a, t);
    build::clear(out);
    out.area = f.area;
    edit::name_blocks(f, out);
    let mut r = Renamer {
        f,
        out,
        analyses: a,
        t,
        roles,
    };
    for n in 0..r.analyses.live.count {
        let old = r.analyses.live.numbered[n];
        let had = r.t.nphis;
        r.place_phis(old, n);
        r.t.steady.is_alone[n] = r.t.nphis == had;
    }
    check_rename::begin(eq, f.nblocks);
    for i in 0..r.analyses.graph.norder {
        let b = r.analyses.dom.preorder[i];
        let made = r.out.nregs;
        r.enter_block(b);
        let start = r.propose_entry(eq, b, made);
        r.rename_block(b);
        steady::propose(&r.analyses.live, r.t, eq, start);
    }
    !r.t.full && !r.out.full
}

fn reset(f: &Func, t: &mut Tables)
    requires { Sized f.now × (length t.old.queued ≡ BLOCKS) × (length t.old.queue ≡ BLOCKS) }
    ensures { Lists t.new f.now.nblocks f.now.nregs 0 }
{
    t.nlisted = 0;
    t.nphis = 0;
    t.nlog = 0;
    t.full = false;
    for b in 0..f.nblocks {
        t.frontier[b] = Link::End;
        t.phis_of[b] = Link::End;
        t.has_phi[b] = Mark::None;
        t.queued[b] = Mark::None;
        t.fed[b] = Mark::None;
    }
}

impl Mark {
    /// Sets the mark, and returns whether it was not set by `id` before.
    fn set_mark(&mut self, id: u32) -> bool
        ensures { (by_id self.new id ≡ true) × (result ≡ not (by_id self.old id)) }
    {
        if let Mark::By { id: last } = *self {
            if last == id {
                return false;
            }
        }
        *self = Mark::By { id };
        true
    }
}

/// The climb from a predecessor towards `idom[b]` also stops at the entry: `Dom::settle` may stop
/// early, and leave a tree in which the climb would not meet `idom[b]`. It stops too where an
/// earlier climb for `b` has been.
fn find_frontiers(a: &Analyses, t: &mut Tables)
    requires {
        (f : Func) × Analyzed a.now f × Lists t.old f.nblocks f.nregs 0 × (f.nblocks ≤ BLOCKS)
    }
    ensures {
        (f : Func)
        → Analyzed a.now f
        → Lists t.old f.nblocks f.nregs 0
        → f.nblocks ≤ BLOCKS
        → Lists t.new f.nblocks f.nregs 0
    }
{
    for i in 1..a.graph.norder {
        let b = a.graph.order[i];
        for k in 0..a.graph.npreds(b) {
            let mut runner = a.graph.pred(b, k);
            let mut is_new = true;
            while runner.id != a.dom.idom[b.id as usize].id && runner.id != ENTRY.id && is_new {
                let (list, listed) = (t.frontier[runner.id as usize], t.nlisted);
                t.frontier[runner.id as usize] = t.with_block(list, b);
                is_new = t.nlisted != listed;
                runner = a.dom.idom[runner.id as usize];
            }
        }
    }
}

fn note_writer(t: &mut Tables, number: usize, block: Label)
    requires {
        (nb : ℕ) × (nr : ℕ) × (nw : ℕ) × Lists t.old nb nr nw
        × (nw ≤ REGS)
        × (number < nw)
        × (block.id < nb)
    }
    ensures {
        (nb nr nw : ℕ) → Lists t.old nb nr nw → number < nw → block.id < nb → Lists t.new nb nr nw
    }
{
    let list = t.writers[number];
    t.writers[number] = t.with_block(list, block);
}

/// Notes the block as a writer of each register whose number is `first` above a bit of the word.
fn note_writers(live: &Live, t: &mut Tables, block: Label, first: usize, word: u64)
    requires {
        (nb : ℕ) × (nr : ℕ) × Lists t.old nb nr live.now.count
        × (live.now.count ≤ REGS)
        × (block.id < nb)
        × (first ≤ 2 ^ 32)
    }
    ensures {
        (nb nr : ℕ)
        → Lists t.old nb nr live.now.count
        → block.id < nb
        → Lists t.new nb nr live.now.count
    }
{
    let mut left = word;
    while left != 0 {
        let x = first + u64::trailing_zeros(left) as usize;
        left &= left - 1;
        if x < live.count {
            note_writer(t, x, block);
        }
    }
}

/// Notes the blocks that write the registers of one word of numbers. It skips the entry block,
/// whose frontier is empty.
fn note_word(a: &Analyses, t: &mut Tables, word: usize)
    requires {
        (f : Func) × Analyzed a.now f
        × EntriesFound a.now.live a.now.graph f
        × Lists t.old f.nblocks f.nregs a.now.live.count
        × (word < a.now.live.stride)
    }
    ensures {
        (f : Func)
        → Analyzed a.now f
        → Lists t.old f.nblocks f.nregs a.now.live.count
        → Lists t.new f.nblocks f.nregs a.now.live.count
    }
{
    let mut link = a.live.entries.first_use(word);
    while link != 0 {
        let it = a.live.entries.use_at(link);
        if it.rank > 0 {
            let block = a.graph.order[it.rank as usize];
            note_writers(&a.live, t, block, word * 64, it.writes);
        }
        link = it.next;
    }
}

fn find_writers(a: &Analyses, t: &mut Tables)
    requires {
        (f : Func) × Good f
        × Analyzed a.now f
        × EntriesFound a.now.live a.now.graph f
        × Lists t.old f.nblocks f.nregs 0
    }
    ensures {
        (f : Func)
        → Good f
        → Analyzed a.now f
        → EntriesFound a.now.live a.now.graph f
        → Lists t.old f.nblocks f.nregs 0
        → Lists t.new f.nblocks f.nregs a.now.live.count
    }
{
    for n in 0..a.live.count {
        t.writers[n] = Link::End;
    }
    for word in 0..a.live.stride {
        note_word(a, t, word);
    }
}
