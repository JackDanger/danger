// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A loop that hands each old value on to another phi register reads that register first. The
//! allocator can then keep the value in it from the start of the turn.

ghost { from Rattle.mid.specs.Grown use RowsGrew, Sized };
ghost { from Rattle.mid.specs.Shape use Within as Within_ };
ghost { from Rattle.simplify.specs.Kept use Good };

use crate::blocks::row_in;
use crate::edit;
use crate::sink::packs::Tables;
use ids::{Class, Label, Run};
use mid::{BLOCKS, Func, Inst, Operand, REGS, Reg};
use mid_flow::graph::Graph;
use mid_func::build;

/// The most moves that are ordered.
const MOST: u32 = 16;

fn moved(inst: Inst) -> Option<(Reg, Reg)> {
    match inst {
        Inst::Move {
            dst,
            src: Operand::Reg { reg },
        } => Some((dst, reg)),
        _ => None,
    }
}

/// Whether both are moves, and may change places.
fn are_apart(first: Inst, second: Inst) -> bool {
    let (Some((a, from)), Some((b, source))) = (moved(first), moved(second)) else {
        return false;
    };
    a.id != b.id && a.id != source.id && b.id != from.id
}

/// Selection takes the moves to the halves of a register side by side.
fn is_whole(f: &Func, inst: Inst) -> bool {
    moved(inst).is_some_and(|(dst, _)| {
        matches!(f.classes[dst.id as usize % REGS], Class::Int | Class::Float)
    })
}

/// How many moves that are apart from each other start the rows.
fn first_moves(f: &Func, insts: Run) -> u32 {
    for k in 0..insts.len.min(MOST) {
        let own = row_in(f, insts, k);
        if !is_whole(f, own) || !(0..k).all(|at| are_apart(row_in(f, insts, at), own)) {
            return k;
        }
    }
    insts.len.min(MOST)
}

/// Whether the last rows move what `first` writes to what `second` reads.
fn hands_on(f: &Func, insts: Run, first: Inst, second: Inst) -> bool {
    let (Some((copy, _)), Some((_, phi))) = (moved(first), moved(second)) else {
        return false;
    };
    for back in 1..insts.len.min(2 * MOST) + 1 {
        match row_in(f, insts, insts.len.saturating_sub(back)) {
            Inst::Move { dst, src } if dst.id == phi.id => {
                return matches!(src, Operand::Reg { reg } if reg.id == copy.id);
            }
            Inst::Move { .. } => {}
            _ => return false,
        }
    }
    false
}

fn has(moves: u32, k: u32) -> bool {
    moves >> (k % 32) & 1 == 1
}

/// The copies that start a block, and the rows of a block that leads there.
#[derive(Clone, Copy)]
struct Turn {
    copies: Run,
    end: Run,
}

impl Turn {
    /// The first of the copies that are left for which none of the others has to come first.
    fn next(self, f: &Func, left: u32) -> u32 {
        for k in 0..self.copies.len {
            let own = row_in(f, self.copies, k);
            let waits = |at: u32| {
                at != k && has(left, at) && hands_on(f, self.end, own, row_in(f, self.copies, at))
            };
            if has(left, k) && !(0..self.copies.len).any(waits) {
                return k;
            }
        }
        left.trailing_zeros()
    }

    fn is_in_order(self, f: &Func) -> bool {
        (0..self.copies.len).all(|k| self.next(f, !0 << (k % 32)) == k)
    }
}

/// How many ways into a block are looked at.
const MAX_WAYS: u32 = 4;

/// The copies of the block, if a way into it wants them in another order.
fn out_of_order(f: &Func, graph: &Graph, b: usize) -> Option<Turn> {
    let (insts, ways) = (f.blocks[b % BLOCKS].insts, graph.preds[b % BLOCKS]);
    let (first, len) = (insts.first, first_moves(f, insts).min(MOST));
    for nth in 0..ways.len.min(MAX_WAYS) {
        let from = graph.sources.get(ways.first.saturating_add(nth) as usize)?;
        let turn = Turn {
            copies: Run { first, len },
            end: f.blocks[from.id as usize % BLOCKS].insts,
        };
        if !turn.is_in_order(f) {
            return Some(turn);
        }
    }
    None
}

pub fn some_out_of_order(f: &Func, graph: &Graph) -> bool {
    (0..f.nblocks).any(|b| out_of_order(f, graph, b).is_some())
}

impl Tables {
    fn order_copies(&mut self, f: &Func, out: &mut Func, insts: Run, turn: Turn)
        requires { Good f.now × Sized out.old × Within_ insts f.now.ninsts }
        ensures { Sized out.new × RowsGrew out.old out.new }
    {
        let (len, mut left) = (turn.copies.len.min(insts.len), u32::MAX);
        for _copy in 0..len {
            let nth = turn.next(f, left);
            self.write_one(out, f, insts.first.saturating_add(nth));
            left &= !(1 << (nth % 32));
        }
        let rest = Run {
            first: insts.first + len,
            len: insts.len - len,
        };
        self.copy_rows(f, out, rest);
    }
}

/// Writes the result to `spare`.
pub fn order(f: &Func, spare: &mut Func, graph: &Graph, t: &mut Tables)
    requires { Good f.now × Sized spare.old }
    ensures { Sized spare.new }
{
    edit::begin(f, spare);
    edit::name_blocks(f, spare);
    for b in 0..f.nblocks {
        let (label, insts) = (Label { id: b as u32 }, f.blocks[b].insts);
        build::start(spare, label);
        match out_of_order(f, graph, b) {
            Some(turn) => t.order_copies(f, spare, insts, turn),
            None => t.copy_rows(f, spare, insts),
        }
        let term = edit::copy_term(f, spare, f.blocks[b].term);
        build::end(spare, label, term);
    }
}
