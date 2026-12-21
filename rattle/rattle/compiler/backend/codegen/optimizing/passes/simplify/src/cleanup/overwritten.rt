// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Drops a store whose bytes later stores of the block write again before anything can read them.

ghost { from Rattle.machine.specs.Sizes use width };
ghost { from Rattle.mid_flow.specs.Same use SameEdges };
ghost { from Rattle.simplify.specs.Filling use Fills };
ghost { from Rattle.simplify.specs.Kept use Good, Kept as Kept_ };
ghost { from Rattle.simplify.specs.Bounds.Marks use row_at };
ghost { from Rattle.simplify.specs.Merging use Alone, Overwritten, RowOf, WrittenAgain };
ghost { from Rattle.simplify_theory.specs.Dropped use Leaves, Ways };
ghost { from Rattle.simplify_theory.specs.Uses use OfReg, base, index };
ghost { from RattleLemmas.Tests use Passes as T };
ghost { from RattleLemmas.Widths use bytes };

use crate::cleanup::blank::{Tables, are_alone};
use crate::edit;
use crate::edit::Written;
use crate::walk::memory::carrying::are_apart;
use machine::Width;
use mid::{Addr, Base, Func, Index, Inst, Reg};
use mid_func::operand::same_start;
use support::word;

/// How many rows after a store are looked at. It bounds the work for each store.
const MAX_AHEAD: usize = 1024;

fn in_base(part: Base, r: Reg) -> bool
    ensures { result ≡ false → OfReg (λ q. ¬ (q ≡ r.id)) (base part) }
{
    match part {
        Base::Reg { reg } => reg.id == r.id,
        Base::Area => false,
    }
}

fn in_index(part: Index, r: Reg) -> bool
    ensures { result ≡ false → OfReg (λ q. ¬ (q ≡ r.id)) (index part) }
{
    match part {
        Index::Scaled { reg, .. } => reg.id == r.id,
        Index::None => false,
    }
}

/// Whether the register that the instruction writes, if any, is no part of `addr`.
pub fn leaves(inst: Inst, addr: Addr) -> bool
    ensures { T result → Leaves addr inst }
{
    match edit::written_by(&inst) {
        Written::One { dst } => {
            if in_base(addr.base, dst) {
                return false;
            }
            !in_index(addr.index, dst)
        }
        Written::None => true,
        Written::Many { .. } => false,
    }
}

/// Whether the instruction reads none of the `w` bytes at `addr`.
fn spares(inst: Inst, w: Width, addr: Addr) -> bool
    ensures { T result → Ways w addr inst }
{
    match inst {
        Inst::Load {
            w: read,
            addr: at,
            ..
        } => are_apart(w, addr, read, at),
        Inst::Store { .. } => true,
        Inst::Copy { .. } | Inst::Bulk { .. } | Inst::Call { .. } => false,
        _ => true,
    }
}

/// The bytes among the eight from `addr` on that the instruction stores to, as a set.
fn written_again(inst: Inst, addr: Addr) -> u32
    ensures { WrittenAgain inst addr result }
{
    let Inst::Store { w, addr: at, .. } = inst else {
        return 0;
    };
    let past = at.disp as i64 - addr.disp as i64 + 8;
    if !same_start(addr, at) || past <= 0 || past >= 16 {
        return 0;
    }
    bytes_of(w) << past >> 8 & 0xff
}

/// The first bytes of a word, as a set.
fn bytes_of(w: Width) -> u32
    ensures { result ≡ 2 ^ bytes (width w) - 1 }
{
    (1 << word::bytes(w)) - 1
}

fn is_overwritten(f: &Func, row: usize, end: usize, w: Width, addr: Addr) -> bool
    requires { Good f.now × (row < end) × (end ≤ f.now.ninsts) }
    ensures { T result → Overwritten f.now row end w addr }
{
    let mut next = row + 1;
    let mut left = bytes_of(w);
    while next < end && next <= row + MAX_AHEAD {
        left &= !written_again(f.insts[next], addr);
        if left == 0 {
            return true;
        }
        if !spares(f.insts[next], w, addr) {
            return false;
        }
        if !leaves(f.insts[next], addr) {
            return false;
        }
        next += 1;
    }
    false
}

fn drop_at(f: &mut Func, b: usize, row: usize, inst: Inst)
    requires {
        Good f.old
        × (b < f.old.nblocks)
        × RowOf f.old b row
        × (inst ≡ row_at f.old row)
        × Alone f.old b
    }
    ensures { Fills f.old f.new }
{
    let Inst::Store { w, addr, .. } = inst else {
        return;
    };
    let insts = f.blocks[b].insts;
    let end = insts.first as usize + insts.len as usize;
    if !is_overwritten(f, row, end, w, addr) {
        return;
    }
    f.insts[row] = Inst::Nop;
}

fn sweep_block(f: &mut Func, b: usize)
    requires { Good f.old × (b < f.old.nblocks) × Alone f.old b }
    ensures { Fills f.old f.new }
{
    let insts = f.blocks[b].insts;
    for row in insts.first as usize..insts.first as usize + insts.len as usize {
        let inst = f.insts[row];
        drop_at(f, b, row, inst);
    }
}

fn has_overwritten(f: &Func, b: usize) -> bool
    requires { Good f.now × (b < f.now.nblocks) }
{
    let insts = f.blocks[b].insts;
    let end = insts.first as usize + insts.len as usize;
    for row in insts.first as usize..end {
        if let Inst::Store { w, addr, .. } = f.insts[row] {
            if is_overwritten(f, row, end, w, addr) {
                return true;
            }
        }
    }
    false
}

pub fn sweep(f: &mut Func, t: &mut Tables)
    requires { Good f.old }
    ensures { Kept_ f.old f.new × SameEdges f.old f.new }
{
    let mut first = 0;
    while first < f.nblocks && !has_overwritten(f, first) {
        first += 1;
    }
    if first == f.nblocks || !are_alone(f, t) {
        return;
    }
    for b in first..f.nblocks {
        sweep_block(f, b);
    }
}
