// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A word that is copied beside its neighbor is loaded again for the copy alone, though a register
//! holds it. `mates` moves two words as one only if no other line reads them. Else the copy stores
//! them apart, and a later load of all 16 bytes waits for both stores.

ghost { from Rattle.mid.specs.TheConstants use INSTS };
ghost { from Rattle.simplify.specs.Walk.Told use WalkOk };

use crate::link::Link;
use crate::walk::memory::key_of;
use crate::walk::memory::stores::{row_of, words_below};
use crate::walk::state::Walk;
use crate::walk::tables::values::def;
use ids::Class;
use machine::Width;
use mid::{Addr, Base, Func, INSTS, Index, Inst, Operand, REGS, Reg, Test};
use mid_func::lanes;
use mid_func::operand::{reg, same, same_addr, same_start};

/// How many rows are read for the stores. They may lie in a later block, after a choice of address.
const MAX_AHEAD: usize = 128;

/// The registers that hold the two words by now.
#[derive(Clone, Copy)]
struct Pair {
    low: Reg,
    high: Reg,
}

fn line(f: &Func, row: usize) -> Inst {
    if row < f.ninsts {
        f.insts[row % INSTS]
    } else {
        Inst::Nop
    }
}

fn loaded(f: &Func, row: u32) -> Option<Reg> {
    match line(f, row as usize) {
        Inst::Load {
            w: Width::W64,
            dst,
            ..
        } => Some(dst),
        _ => None,
    }
}

/// Whether the two lines store the words side by side.
fn store_both(first: Inst, second: Inst, p: Pair) -> bool {
    let (
        Inst::Store {
            w: Width::W64,
            addr,
            src,
        },
        Inst::Store {
            w: Width::W64,
            addr: above,
            src: high,
        },
    ) = (first, second)
    else {
        return false;
    };
    same(src, reg(p.low))
        && same(high, reg(p.high))
        && same_start(addr, above)
        && addr.disp as i64 + 8 == above.disp as i64
}

fn is_in_test(test: Test, r: Reg) -> bool {
    match test {
        Test::Int { lhs, rhs, .. } => same(lhs, reg(r)) || same(rhs, reg(r)),
        Test::Float { .. } => false,
    }
}

fn is_in_address(addr: Addr, r: Reg) -> bool {
    let is_base = match addr.base {
        Base::Reg { reg } => reg.id == r.id,
        Base::Area => false,
    };
    match addr.index {
        Index::Scaled { reg, .. } => is_base || reg.id == r.id,
        Index::None => is_base,
    }
}

/// Whether the line reads the register as an integer or an address. Calls are not looked into.
fn reads(inst: Inst, r: Reg) -> bool {
    match inst {
        Inst::Bin { lhs, rhs, .. } | Inst::Div { lhs, rhs, .. } | Inst::Lanes { lhs, rhs, .. } => {
            same(lhs, reg(r)) || same(rhs, reg(r))
        }
        Inst::Un { src, .. }
        | Inst::Zext { src, .. }
        | Inst::Sext { src, .. }
        | Inst::AssumeFits { src, .. }
        | Inst::AssumeIs { src, .. }
        | Inst::IntToFloat { src, .. } => src.id == r.id,
        Inst::Set { test, .. } => is_in_test(test, r),
        Inst::Select { test, yes, no, .. } => {
            is_in_test(test, r) || same(yes, reg(r)) || same(no, reg(r))
        }
        Inst::Lea { addr, .. } | Inst::Load { addr, .. } => is_in_address(addr, r),
        Inst::Store { addr, src, .. } => is_in_address(addr, r) || same(src, reg(r)),
        Inst::Copy { dst, src, .. } => is_in_address(dst, r) || is_in_address(src, r),
        Inst::Bulk {
            dst: a,
            src: b,
            len: c,
            ..
        }
        | Inst::Three { a, b, c, .. } => a.id == r.id || b.id == r.id || c.id == r.id,
        Inst::Move { src, .. } => same(src, reg(r)),
        Inst::Nop
        | Inst::FloatBin { .. }
        | Inst::FloatNeg { .. }
        | Inst::FloatToInt { .. }
        | Inst::FloatToFloat { .. }
        | Inst::Call { .. }
        | Inst::Havoc { .. }
        | Inst::Address { .. }
        | Inst::Block { .. } => false,
    }
}

/// Whether the rows up to the next call store the words side by side, and else only move them.
fn are_only_copied(f: &Func, from: u32, first: Pair) -> bool {
    let mut p = first;
    let mut stored = false;
    let mut before = Inst::Nop;
    for row in from as usize..f.ninsts.min(from as usize + MAX_AHEAD) {
        let inst = line(f, row);
        match inst {
            Inst::Call { .. } => return stored,
            Inst::Move { dst, src } if same(src, reg(p.low)) => p.low = dst,
            Inst::Move { dst, src } if same(src, reg(p.high)) => p.high = dst,
            _ if store_both(inst, line(f, row + 1), p) => stored = true,
            _ if store_both(before, inst, p) => {}
            _ if reads(inst, p.low) || reads(inst, p.high) => return false,
            _ => {}
        }
        before = inst;
    }
    stored
}

/// Whether the row and the next one load two words that `mates` may pair and that are only
/// copied. Pairs are counted from the first of a run of neighboring loads.
fn is_pair(f: &Func, lower: u32) -> bool
    requires { lower < INSTS }
{
    let (Some(low), Some(high)) = (loaded(f, lower), loaded(f, lower + 1)) else {
        return false;
    };
    words_below(f, lower + 1) % 2 == 1 && are_only_copied(f, lower + 2, Pair { low, high })
}

/// The first row of the pair in which the row is the high word, or else the low one.
fn lower_row(row: u32, is_high: bool) -> u32
    ensures { result ≤ row }
{
    if is_high { row.saturating_sub(1) } else { row }
}

/// Whether a load left the word that the table holds, and not as this half of another copy.
fn was_loaded_alone(w: &Walk, at: Addr, is_high: bool) -> bool
    requires { WalkOk w.now }
{
    let key = key_of(w.version.nth, Class::Int, Width::W64, at);
    let Some(Operand::Reg { reg: found }) = w.t.table.find(&w.analyses.dom, &key, w.block) else {
        return false;
    };
    let v = &w.t.values;
    let Link::Row { row } = v.writer[found.id as usize % REGS] else {
        return false;
    };
    let Inst::Load { addr, .. } = def(w.out, v, reg(found)) else {
        return false;
    };
    same_addr(addr, at) && (row as usize) < INSTS && !is_pair(w.out, lower_row(row, is_high))
}

/// Whether the load is to be made again, so that the copy has the word to itself.
pub fn is_parted(w: &Walk, dst: Reg, width: Width, at: Addr) -> bool
    requires { WalkOk w.now }
{
    if width != Width::W64 || lanes::is_empty(&w.t.lanes) {
        return false;
    }
    let Some(own) = row_of(w, dst) else {
        return false;
    };
    let is_high = words_below(w.f, own) % 2 == 1;
    was_loaded_alone(w, at, is_high) && is_pair(w.f, lower_row(own, is_high))
}
