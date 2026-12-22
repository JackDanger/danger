// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A load of bytes that lie inside a wider word which a register holds. A shift and a mask take
//! them from the register, where a load might wait for the store of the word.

ghost { from Rattle.machine.specs.Sizes use width as width_of };
ghost { from Rattle.simplify.specs.Rules.Addressing use AddrPremise };
ghost { from Rattle.simplify.specs.Rules.Inside use AroundIs, Aside, Surrounds };
ghost { from Rattle.simplify.specs.Variants use a_inst_load };
ghost { from Rattle.simplify.specs.Walk.Told use Live, Valued, WalkOk, inst_word, no_reg, out_of };
ghost { from Rattle.simplify.types use walk-state-Dest as Dest };
ghost { from RattleLemmas.Widths use bytes };

use crate::link::Link;
use crate::walk::arith;
use crate::walk::bytes::fields;
use crate::walk::memory::address::{Step, offset_addr};
use crate::walk::memory::stores::words_below;
use crate::walk::memory::{depth_of_home, key_of};
use crate::walk::state::{Dest, Stage, Walk};
use crate::walk::tables::values::def;
use ids::Class;
use machine::{Size, Width};
use mid::{Addr, Base, BinOp, Index, Inst, Operand, REGS};
use mid_func::operand::imm;
use support::word;

/// The word, which starts `by` bytes below the load.
#[derive(Clone, Copy)]
pub struct Around {
    word: Operand,
    by: u32,
}

/// Whether the word was loaded beside a neighbor. `mates` moves two such words as one vector,
/// unless a line reads one alone. A shift here is such a line, and a later load of the vector would
/// wait for two stores.
fn has_mate(w: &Walk, word: Operand) -> bool
    requires { WalkOk w.now }
{
    let Operand::Reg { reg: held } = word else {
        return false;
    };
    let v = &w.t.values;
    let Link::Row { row } = v.writer[held.id as usize % REGS] else {
        return false;
    };
    let next = row.saturating_add(1);
    words_below(w.out, row) > 0 || ((next as usize) < w.out.ninsts && words_below(w.out, next) > 0)
}

/// Whether a block above, as deep in loops, loaded the word. A load here would keep the branch
/// between them from being flattened.
fn is_from_above(w: &Walk, word: Operand) -> bool
    requires { WalkOk w.now × Live (out_of w.now) word }
{
    let Operand::Reg { reg: held } = word else {
        return false;
    };
    let (loops, v) = (&w.analyses.loops, &w.t.values);
    let around = loops.depth[w.block.id as usize];
    v.home[held.id as usize].id != w.block.id
        && around > 0
        && depth_of_home(loops, v, held) == around
}

/// No step looks for loops over a fixed place of the frame, and the word's store may die.
fn in_frame(at: Addr) -> bool {
    matches!((at.base, at.index), (Base::Area, Index::None))
}

fn around_at(w: &Walk, width: Width, at: Addr, wide: Width, by: u32) -> Option<Around>
    requires { WalkOk w.now × (by + bytes (width_of width) ≤ bytes (width_of wide)) }
    ensures { AroundIs w.now width at result }
{
    let Step::To { addr } = offset_addr(at.base, at.index, at.disp, word::neg(by as u64)) else {
        return None;
    };
    let key = key_of(w.version.nth, Class::Int, wide, addr);
    let word = w.t.table.find(&w.analyses.dom, &key, w.block)?;
    if has_mate(w, word) || (w.stage != Stage::Last && !is_from_above(w, word) && !in_frame(at)) {
        return None;
    }
    Some(Around { word, by })
}

fn around_in(w: &Walk, width: Width, at: Addr, wide: Width) -> Option<Around>
    requires { WalkOk w.now }
    ensures { AroundIs w.now width at result }
{
    let len = word::bytes(width);
    let all = word::bytes(wide);
    if all <= len {
        return None;
    }
    for by in 0..all - len + 1 {
        if let Some(found) = around_at(w, width, at, wide, by) {
            return Some(found);
        }
    }
    None
}

/// The narrowest such word, unless a row holds the load itself. An earlier walk leaves most loads
/// for the steps that look for loops.
pub fn find(w: &Walk, width: Width, at: Addr) -> Option<Around>
    requires { WalkOk w.now }
    ensures { AroundIs w.now width at result }
{
    let key = key_of(w.version.nth, Class::Int, width, at);
    if let Some(_) = w.t.table.find(&w.analyses.dom, &key, w.block) {
        return None;
    }
    if let Some(found) = around_in(w, width, at, Width::W16) {
        return Some(found);
    }
    if let Some(found) = around_in(w, width, at, Width::W32) {
        return Some(found);
    }
    around_in(w, width, at, Width::W64)
}

/// Whether the bytes lie in a word that an `Or` put together, so that a part may be at hand.
pub fn is_packed(w: &Walk, width: Width, at: Addr) -> bool
    requires { WalkOk w.now }
{
    let Some(around) = find(w, width, at) else {
        return false;
    };
    matches!(
        def(w.out, &w.t.values, around.word),
        Inst::Bin { op: BinOp::Or, .. }
    )
}

pub fn take(w: &mut Walk, width: Width, at: Addr, a: Around) -> Operand
    requires { WalkOk w.old × Surrounds w.old width at a.word a.by }
    ensures {
        Valued w.old w.new Dest.Fresh
          (AddrPremise at)
          (inst_word (a_inst_load width no_reg at))
          result
    }
{
    let count = imm(8 * a.by as u64);
    let moved = arith::bin(w, Dest::Fresh, BinOp::Shr, Size::S64, a.word, count);
    let mask = imm(word::mask(width));
    let part = arith::bin(w, Dest::Fresh, BinOp::And, Size::S64, moved, mask);
    fields::field(w, Dest::Fresh, part)
}

/// A store to the low half of a word of the frame ends the word's row, so the high half first gets
/// a row of its own. Its line is dead code where no load follows.
pub fn keep_high_half(w: &mut Walk, width: Width, at: Addr)
    requires { WalkOk w.old }
    ensures { Aside w.old w.new }
{
    if w.stage != Stage::Last || width != Width::W32 {
        return;
    }
    let (Base::Area, Index::None) = (at.base, at.index) else {
        return;
    };
    let Step::To { addr: above } = offset_addr(Base::Area, Index::None, at.disp, 4) else {
        return;
    };
    let own = key_of(w.version.nth, Class::Int, Width::W32, above);
    if w.t.table.find(&w.analyses.dom, &own, w.block).is_some() {
        return;
    }
    let whole = key_of(w.version.nth, Class::Int, Width::W64, at);
    if let Some(word) = w.t.table.find(&w.analyses.dom, &whole, w.block) {
        let high = arith::bin(w, Dest::Fresh, BinOp::Shr, Size::S64, word, imm(32));
        w.remember(own, high);
    }
}
