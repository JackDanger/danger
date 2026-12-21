//===- BranchFolding.cpp - Fold machine code branch instructions ----------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
// Modified by Anthropic, 2026-12-14

//! The search for common tails. It rewrites the table of blocks, and adds each new tail's rows
//! after all others.

ghost { from Rattle.wide_low.specs.Grown use Sized };
ghost { from Rattle.wide_low.specs.TheConstants use BLOCKS };

use crate::apart::going;
use crate::{Told, Ways, alike};
use equation_func::locs::same;
use ids::{Label, Run};
use low_func::target::FuncOf;
use low_func::{build, rows};
use low_pairs::Paired;
use support::run;
use wide_low::{BLOCKS, Block, Func, INSTS, Inst, Term};

const BUCKETS: usize = 4096;

/// How many blocks of its bucket a block is held against.
const MAX_TRIED: u32 = 24;

/// A round can leave blocks with more lines in common, and `thread` after it can leave others that
/// end alike.
const MAX_ROUNDS: u32 = 12;

/// How many empty blocks a jump is taken past.
const MAX_PASSED: u32 = 16;

/// From this depth on a block lies in a loop and is not rare.
const LOOP_DEPTH: u8 = 3;

/// The fewest lines of a tail, outside loops and in them. Layout may copy a short one back. Two
/// blocks that are equal whole need only the first in loops too, since neither is cut in two.
const MIN_LINES: u32 = 1;

const MIN_LOOP_LINES: u32 = 4;

/// Lists of the blocks whose ends fall in one bucket.
#[derive(Drop)]
pub struct Lists {
    pub first: [Option<Label>; BUCKETS],
    pub next: [Option<Label>; BLOCKS],
    /// How many rows of each block were not idle before the search, and whether it ended in a jump.
    pub rows: [u32; BLOCKS],
    pub jumped: [bool; BLOCKS],
}

impl Lists {
    fn add(&mut self, bucket: usize, block: Label) {
        self.next[block.id as usize % BLOCKS] = self.first[bucket % BUCKETS];
        self.first[bucket % BUCKETS] = Some(block);
    }
}

fn block_at<O, C: Copy>(f: &Func<O, C>, b: Label) -> Block<C> {
    *rows::block(f, b.id as usize % BLOCKS)
}

fn line_at<O: Copy, C>(f: &Func<O, C>, insts: Run, nth: u32) -> Inst<O> {
    *rows::inst(f, (insts.first as usize + nth as usize) % INSTS)
}

/// Whether the check of allocation passes the row by.
fn is_idle<O: Copy>(inst: Inst<O>) -> bool {
    match inst {
        Inst::Nop => true,
        Inst::Move { dst, src } => same(dst, src),
        _ => false,
    }
}

/// How many rows are left of the first `len`, without the idle ones at their end.
fn trimmed<O: Copy, C>(f: &Func<O, C>, insts: Run, len: u32) -> u32
    ensures { result ≤ len }
{
    let mut left = len;
    while left > 0 && is_idle(line_at(f, insts, left - 1)) {
        left -= 1;
    }
    left
}

/// How many rows are not idle.
fn count_rows<O: Copy, C>(f: &Func<O, C>, insts: Run) -> u32 {
    let mut count: u32 = 0;
    for k in 0..insts.len {
        if !is_idle(line_at(f, insts, k)) {
            count = count.saturating_add(1);
        }
    }
    count
}

fn ways_of<C>(term: &Term<C>) -> Ways {
    match *term {
        Term::Jmp { to } => Ways { yes: to, no: to },
        Term::Jcc { yes, no, .. } => Ways { yes, no },
        Term::JccEither { .. } | Term::Table { .. } | Term::Ret | Term::Trap => Ways {
            yes: ids::ENTRY,
            no: ids::ENTRY,
        },
    }
}

/// Notes each block's rows and ways, and drops the rows of a block that has only idle ones.
fn survey<O: Copy, C: Copy>(f: &mut Func<O, C>, lists: &mut Lists, told: &mut Told)
    requires { Sized f.old }
    ensures { Sized f.new }
{
    told.nblocks = f.nblocks;
    for b in 0..f.nblocks {
        let block = f.blocks[b];
        lists.rows[b] = count_rows(f, block.insts);
        lists.jumped[b] = matches!(block.term, Term::Jmp { .. });
        told.ways[b] = ways_of(&block.term);
        if lists.rows[b] == 0 {
            f.blocks[b].insts.len = 0;
        }
    }
}

/// Where a jump to the block lands, past blocks that only jump.
fn landing<O, C: Copy>(f: &Func<O, C>, to: Label) -> Label {
    let mut at = to;
    for counter in 0..MAX_PASSED {
        let block = block_at(f, at);
        match block.term {
            Term::Jmp { to } if block.insts.len == 0 => at = to,
            _ => return at,
        }
    }
    at
}

fn thread<O, C: Copy>(f: &mut Func<O, C>)
    requires { Sized f.old }
    ensures { Sized f.new }
{
    for b in 0..f.nblocks {
        let ways = ways_of(&f.blocks[b].term);
        let yes = landing(f, ways.yes);
        let no = landing(f, ways.no);
        f.blocks[b].term = going(f.blocks[b].term, Ways { yes, no });
    }
}

/// The bucket of an end that may be shared, and the lines for which the end itself counts: a return
/// also gives back the frame.
#[derive(Clone, Copy)]
struct Kind {
    bucket: usize,
    lines: u32,
}

fn kind_of<C>(term: &Term<C>) -> Option<Kind> {
    match *term {
        Term::Ret => Some(Kind {
            bucket: 0,
            lines: 2,
        }),
        Term::Trap => Some(Kind {
            bucket: 1,
            lines: 0,
        }),
        Term::Jmp { to } => Some(Kind {
            bucket: to.id as usize * 3 + 2,
            lines: 0,
        }),
        Term::Jcc { yes, no, .. } => Some(Kind {
            bucket: yes.id as usize * 7 + no.id as usize * 131,
            lines: 1,
        }),
        Term::JccEither { .. } | Term::Table { .. } => None,
    }
}

/// The lines of code, which a havoc is not, that two blocks have in common, and the rows that each
/// keeps before them.
#[derive(Clone, Copy)]
struct Common {
    with: Label,
    lines: u32,
    own: u32,
    other: u32,
}

fn code_in<O: Copy>(line: Inst<O>) -> u32 {
    match line {
        Inst::Havoc { .. } => 0,
        _ => 1,
    }
}

fn in_common<M: Paired>(f: &FuncOf<M>, own: Run, with: Label) -> Common {
    let other = block_at(f, with).insts;
    let mut c = Common {
        with,
        lines: 0,
        own: trimmed(f, own, own.len),
        other: trimmed(f, other, other.len),
    };
    while c.own > 0 && c.other > 0 {
        let line = line_at(f, own, c.own - 1);
        if !alike::lines::<M>(line, line_at(f, other, c.other - 1)) {
            return c;
        }
        c.lines = c.lines.saturating_add(code_in(line));
        c.own = trimmed(f, own, c.own - 1);
        c.other = trimmed(f, other, c.other - 1);
    }
    c
}

fn ends_in_call<O: Copy, C>(f: &Func<O, C>, insts: Run, len: u32) -> bool {
    len > 0 && matches!(line_at(f, insts, len - 1), Inst::Call { .. })
}

/// Whether the tail would part a return from the call before it, which layout makes a jump.
fn parts_call<O: Copy, C: Copy>(f: &Func<O, C>, block: &Block<C>, c: Common) -> bool {
    matches!(block.term, Term::Ret)
        && c.lines == 0
        && (ends_in_call(f, block.insts, c.own)
            || ends_in_call(f, block_at(f, c.with).insts, c.other))
}

/// The listed block with which this one has the most lines in common.
fn best<M: Paired>(
    f: &FuncOf<M>,
    lists: &Lists,
    block: &Block<M::Cond>,
    bucket: usize,
) -> Option<Common> {
    let mut found: Option<Common> = None;
    let mut link = lists.first[bucket % BUCKETS];
    for counter in 0..MAX_TRIED {
        let Some(with) = link else {
            return found;
        };
        link = lists.next[with.id as usize % BLOCKS];
        if !alike::ends::<M>(block.term, block_at(f, with).term) {
            continue;
        }
        let c = in_common::<M>(f, block.insts, with);
        let is_more = match found {
            Some(most) => c.lines > most.lines,
            None => true,
        };
        if is_more && !parts_call(f, block, c) {
            found = Some(c);
        }
    }
    found
}

fn pays<O, C: Copy>(f: &Func<O, C>, block: &Block<C>, kind: Kind, c: Common) -> bool {
    let in_loop = block.depth >= LOOP_DEPTH || block_at(f, c.with).depth >= LOOP_DEPTH;
    // Equal branches with no line before them stay apart: each is predicted by its own comparison.
    let are_whole = c.own == 0 && c.other == 0 && c.lines > 0;
    let least = if in_loop && !are_whole {
        MIN_LOOP_LINES
    } else {
        MIN_LINES
    };
    c.lines.saturating_add(kind.lines) >= least
}

/// Cuts the block after `len` rows, and makes it jump.
fn cut<O, C: Copy>(f: &mut Func<O, C>, b: Label, len: u32, to: Label)
    requires { Sized f.old }
    ensures { Sized f.new }
{
    let block = &mut f.blocks[b.id as usize % BLOCKS];
    block.insts.len = len;
    block.term = Term::Jmp { to };
}

/// Whether the table of rows has room for those of the run from the `from`th on.
fn has_room<O, C>(f: &Func<O, C>, insts: Run, from: u32) -> bool {
    f.ninsts
        .saturating_add(insts.len.saturating_sub(from) as usize)
        <= INSTS
}

/// Copies the rows from the `from`th on after all others, so that the blocks' rows stay in order.
fn moved<O: Copy, C>(f: &mut Func<O, C>, insts: Run, from: u32) -> Run
    requires { Sized f.old }
    ensures { Sized f.new }
{
    let first = f.ninsts;
    for k in from..insts.len {
        let line = line_at(f, insts, k);
        build::push(f, line);
    }
    run::from(first, f.ninsts)
}

/// The block that is the common tail: the other block itself, or a new one for its last rows. The
/// entry is laid first, so it is no tail.
fn tail_of<O: Copy, C: Copy>(
    f: &mut Func<O, C>,
    lists: &mut Lists,
    bucket: usize,
    c: Common,
    depth: u8,
) -> Label
    requires { Sized f.old × (f.old.nblocks < BLOCKS) }
    ensures { Sized f.new }
{
    if c.other == 0 && c.with.id != ids::ENTRY.id {
        return c.with;
    }
    let other = block_at(f, c.with);
    let at = f.nblocks;
    let tail = Label { id: at as u32 };
    let insts = moved(f, other.insts, c.other);
    f.blocks[at] = Block {
        insts,
        term: other.term,
        depth: depth.max(other.depth),
    };
    f.nblocks = at + 1;
    cut(f, c.with, c.other, tail);
    lists.add(bucket, tail);
    tail
}

/// Makes the block jump to a tail, or lists it. Returns whether it jumps.
fn share_block<M: Paired>(f: &mut FuncOf<M>, lists: &mut Lists, b: Label) -> bool
    requires { Sized f.old }
    ensures { Sized f.new }
{
    let block = block_at(f, b);
    let Some(kind) = kind_of(&block.term) else {
        return false;
    };
    if let Some(c) = best::<M>(f, lists, &block, kind.bucket) {
        let other = block_at(f, c.with).insts;
        if pays(f, &block, kind, c) && f.nblocks < BLOCKS && has_room(f, other, c.other) {
            let tail = tail_of(f, lists, kind.bucket, c, block.depth);
            cut(f, b, c.own, tail);
            return true;
        }
    }
    lists.add(kind.bucket, b);
    false
}

fn round<M: Paired>(f: &mut FuncOf<M>, lists: &mut Lists) -> bool
    requires { Sized f.old }
    ensures { Sized f.new }
{
    for bucket in 0..BUCKETS {
        lists.first[bucket] = None;
    }
    let mut any = false;
    for b in 0..f.nblocks {
        any |= share_block::<M>(f, lists, Label { id: b as u32 });
    }
    any
}

/// How many jumps lead from the block to its old end. That comes after `rows` rows, and is a jump
/// only if the block `jumped`.
fn hops<O: Copy, C: Copy>(f: &Func<O, C>, b: Label, rows: u32, jumped: bool) -> u32 {
    let mut at = b;
    let mut left = rows;
    for count in 0..BLOCKS as u32 {
        let block = block_at(f, at);
        left = left.saturating_sub(count_rows(f, block.insts));
        match block.term {
            Term::Jmp { to } if left > 0 || !jumped => at = to,
            _ => return count,
        }
    }
    0
}

pub fn share<M: Paired>(f: &mut FuncOf<M>, lists: &mut Lists, told: &mut Told)
    requires { Sized f.old }
    ensures { Sized f.new }
{
    let nblocks = f.nblocks;
    survey(f, lists, told);
    thread(f);
    for counter in 0..MAX_ROUNDS {
        if !round::<M>(f, lists) {
            break;
        }
        thread(f);
    }
    for b in 0..nblocks {
        let block = Label { id: b as u32 };
        told.hops[b] = hops(f, block, lists.rows[b], lists.jumped[b]);
    }
}
