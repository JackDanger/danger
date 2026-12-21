// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A look at a function, before anything is done to it, for a loop that `hold` may take. What makes
//! a copy possible changes the function, and that costs where no copy follows.

ghost { from Rattle.mid.specs.Grown use Sized };

use crate::ranges::access;
use crate::turn::{ROWS, written};
use ids::Label;
use mid::{Addr, Base, Func, Index, Inst, Reg, Term};

/// The most blocks of a loop that `may_hold` follows.
const MAX_CHAIN: usize = 64;

/// Whether the block is one that no turn goes on from, as a failed bounds check is.
fn is_dead_end(f: &Func, b: Label) -> bool
    requires { Sized f.now }
{
    if b.id as usize >= f.nblocks {
        return false;
    }
    if let Term::Stuck = f.blocks[b.id as usize].term {
        true
    } else {
        false
    }
}

/// The block that follows, if there is one way on.
fn next_of(f: &Func, b: Label) -> Option<Label>
    requires { Sized f.now }
{
    if b.id as usize >= f.nblocks {
        return None;
    }
    match f.blocks[b.id as usize].term {
        Term::Jump { to } => Some(to),
        Term::Branch { yes, no, .. } => {
            if is_dead_end(f, yes) {
                Some(no)
            } else if is_dead_end(f, no) {
                Some(yes)
            } else {
                None
            }
        }
        _ => None,
    }
}

/// Whether the block ends by going back to `head`.
fn goes_back(f: &Func, b: Label, head: Label) -> bool
    requires { Sized f.now }
{
    if b.id as usize >= f.nblocks {
        return false;
    }
    if let Term::Branch { yes, no, .. } = f.blocks[b.id as usize].term {
        return yes.id == head.id || no.id == head.id;
    }
    false
}

/// How many blocks lead from `head` back to it, each to the next. `tidy` may make such a chain one
/// block, and so a turn. 0 if there is no chain.
fn chain_of(f: &Func, head: Label) -> usize
    requires { Sized f.now }
{
    let mut b = head;
    for n in 0..MAX_CHAIN {
        if goes_back(f, b, head) {
            return n + 1;
        }
        match next_of(f, b) {
            Some(to) => b = to,
            None => return 0,
        }
    }
    0
}

/// The line at the row of the block, if it has one.
fn line_at(f: &Func, b: Label, row: usize) -> Option<Inst>
    requires { Sized f.now }
{
    if b.id as usize >= f.nblocks {
        return None;
    }
    let lines = f.blocks[b.id as usize].insts;
    if row >= lines.len as usize {
        return None;
    }
    let at = lines.first as usize + row;
    if at >= f.ninsts {
        return None;
    }
    Some(f.insts[at])
}

/// How many lines the block has.
fn lines_in(f: &Func, b: Label) -> usize
    requires { Sized f.now }
{
    if b.id as usize >= f.nblocks {
        return 0;
    }
    f.blocks[b.id as usize].insts.len as usize
}

/// Whether the lines of the `n` blocks from `head` fit in a turn.
fn chain_fits(f: &Func, head: Label, n: usize) -> bool
    requires { Sized f.now }
{
    let (mut b, mut room) = (head, ROWS);
    for counter in 0..n {
        let lines = lines_in(f, b);
        if lines > room {
            return false;
        }
        room -= lines;
        b = match next_of(f, b) {
            Some(to) => to,
            None => return true,
        };
    }
    true
}

/// Whether a line of the `n` blocks from `head` writes the register.
fn chain_writes(f: &Func, head: Label, n: usize, r: Reg) -> bool
    requires { Sized f.now }
{
    let mut b = head;
    for counter in 0..n {
        for row in 0..lines_in(f, b) {
            if let Some(inst) = line_at(f, b, row) {
                if let Some(d) = written(inst) {
                    if d.id == r.id {
                        return true;
                    }
                }
            }
        }
        b = match next_of(f, b) {
            Some(to) => to,
            None => return false,
        };
    }
    false
}

/// Whether the address looks to stay in place over the turns of the chain.
fn stays(f: &Func, head: Label, n: usize, a: Addr) -> bool
    requires { Sized f.now }
{
    if let Index::Scaled { reg, .. } = a.index {
        if chain_writes(f, head, n, reg) {
            return false;
        }
    }
    match a.base {
        Base::Reg { reg } => !chain_writes(f, head, n, reg),
        _ => true,
    }
}

/// Whether the chain looks to have a cell that is worth a register: it stores, and two of its
/// accesses stay in place, at least one of them a load.
fn chain_may_hold(f: &Func, head: Label, n: usize) -> bool
    requires { Sized f.now }
{
    let (mut b, mut stores, mut fixed, mut read, mut worth) = (head, false, false, false, false);
    for counter in 0..n {
        for row in 0..lines_in(f, b) {
            if let Some(inst) = line_at(f, b, row) {
                if let Some(a) = access(inst) {
                    stores |= a.stores;
                    if stays(f, head, n, a.addr) {
                        read |= !a.stores;
                        worth |= read && (a.stores || fixed);
                        fixed = true;
                    }
                    if stores && worth {
                        return true;
                    }
                }
            }
        }
        if let Some(to) = next_of(f, b) {
            b = to;
        }
    }
    false
}

/// Whether some loop looks to have a cell that a copy would hold.
pub fn may_hold(f: &Func) -> bool
    requires { Sized f.now }
{
    for b in 0..f.nblocks {
        let head = Label { id: b as u32 };
        let n = chain_of(f, head);
        if n != 0 && chain_fits(f, head, n) && chain_may_hold(f, head, n) {
            return true;
        }
    }
    false
}

/// Whether the block, a loop of its own, stores at a place that stays and at one that moves, and
/// loads from none that stays.
fn stores_in_place(f: &Func, head: Label) -> bool
    requires { Sized f.now }
{
    let (mut stay, mut step) = (false, false);
    for row in 0..lines_in(f, head) {
        if let Some(inst) = line_at(f, head, row) {
            if let Some(a) = access(inst) {
                let is_fixed = stays(f, head, 1, a.addr);
                if is_fixed && !a.stores {
                    return false;
                }
                stay |= is_fixed;
                step |= a.stores && !is_fixed;
            }
        }
    }
    stay && step
}

/// Whether some loop may be wide once a store leaves it, as that of a vector's length does.
pub fn may_sink(f: &Func) -> bool
    requires { Sized f.now }
{
    for b in 0..f.nblocks {
        let head = Label { id: b as u32 };
        if goes_back(f, head, head) && chain_fits(f, head, 1) && stores_in_place(f, head) {
            return true;
        }
    }
    false
}

/// The most bytes of a copy that lanes may take as words.
const MAX_COPIED: u32 = 16;

fn copies_words(f: &Func, head: Label) -> bool
    requires { Sized f.now }
{
    for row in 0..lines_in(f, head) {
        if let Some(Inst::Copy { len, .. }) = line_at(f, head, row) {
            return len <= MAX_COPIED;
        }
    }
    false
}

/// Whether some loop of one block may be wide once its short copy is loads and stores.
pub fn may_part(f: &Func) -> bool
    requires { Sized f.now }
{
    for b in 0..f.nblocks {
        let head = Label { id: b as u32 };
        if goes_back(f, head, head) && copies_words(f, head) {
            return true;
        }
    }
    false
}
