// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Where a byte that a test reads comes from: a number, a place in memory, or a register.

ghost {
  from Rattle.simplify.specs.Rules.Flagging use
    Bytewise, HeldAt, LiesAt, LoadedFrom, NumberIs, SameAs, SameByte, StepOf
};
ghost { from Rattle.simplify.specs.Rules.Gathering use Standing };
ghost { from Rattle.simplify.specs.Walk.Told use WalkOk, out_of };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::walk::bytes::{Byte, origin};
use crate::walk::lanes::picks;
use crate::walk::lanes::picks::is_spread;
use crate::walk::state::Walk;
use crate::walk::tables::values::{class, def};
use ids::Class;
use machine::Width;
use mid::{Addr, BinOp, Inst, LaneOp, Operand};
use mid_func::operand::{reg, same, same_start};
use support::word;

/// The lowest byte of the word that was spread over the lanes.
fn unspread(w: &Walk, byte: Byte) -> Byte
    requires { WalkOk w.now × Standing (out_of w.now) byte }
    ensures { SameAs w.now byte result }
{
    match def(w.out, &w.t.values, byte.word) {
        Inst::Lanes {
            op: LaneOp::Vector { op: by },
            w: Width::W8,
            rhs,
            ..
        } if is_spread(by) => Byte { word: rhs, nth: 0 },
        _ => byte,
    }
}

/// The same byte before a move to a register of the class.
pub fn unmoved(w: &Walk, byte: Byte, to: Class) -> Byte
    requires { WalkOk w.now × Standing (out_of w.now) byte }
    ensures { SameAs w.now byte result }
{
    let Operand::Reg { reg: held } = byte.word else {
        return byte;
    };
    Byte {
        word: reg(picks::before_move(w, held, to)),
        nth: byte.nth,
    }
}

pub fn source(w: &Walk, byte: Byte) -> Byte
    requires { WalkOk w.now × Standing (out_of w.now) byte }
    ensures { SameAs w.now byte result }
{
    let word = unmoved(w, unspread(w, byte), Class::Float);
    unmoved(w, origin(w.out, &w.t.values, word), Class::Int)
}

/// The number that the byte holds, if it is known.
pub fn number(w: &Walk, byte: Byte) -> Option<u64>
    requires { WalkOk w.now × Standing (out_of w.now) byte }
    ensures { NumberIs w.now byte result }
{
    let k = w.t.values.known_of(byte.word);
    if k.is_exact() {
        Some((k.lo >> (8 * byte.nth)) & 0xff)
    } else {
        None
    }
}

/// Whether memory holds the byte's word at `addr`, as far as `width` goes and the byte with it.
fn is_held(w: &Walk, byte: Byte, width: Width, addr: Addr) -> bool
    requires { WalkOk w.now × Standing (out_of w.now) byte }
    ensures { T result → HeldAt w.now byte width addr }
{
    let Operand::Reg { reg: held } = byte.word else {
        return false;
    };
    match picks::loaded(w, class(w.out, held), width, addr) {
        Some(now) if same(now, byte.word) => byte.nth < word::bytes(width),
        _ => false,
    }
}

/// The address of the load that gave the byte's word, if memory still holds that word there.
pub fn loaded_from(w: &Walk, byte: Byte) -> Option<Addr>
    requires { WalkOk w.now × Standing (out_of w.now) byte }
    ensures { LoadedFrom w.now byte result }
{
    let Inst::Load { w: width, addr, .. } = def(w.out, &w.t.values, byte.word) else {
        return None;
    };
    if is_held(w, byte, width, addr) {
        Some(addr)
    } else {
        None
    }
}

/// Whether memory holds the byte `past` bytes above `start`.
pub fn lies_at(w: &Walk, byte: Byte, start: Addr, past: u32) -> bool
    requires { WalkOk w.now × Standing (out_of w.now) byte }
    ensures { T result → LiesAt w.now byte start past }
{
    let Some(addr) = loaded_from(w, byte) else {
        return false;
    };
    if !same_start(addr, start) {
        return false;
    }
    addr.disp as i64 + byte.nth as i64 == start.disp as i64 + past as i64
}

/// Where the word of `lane` would begin, if that byte is the loaded one. `lies_at` decides.
fn start_for(w: &Walk, loaded: Byte, lane: Byte) -> Option<Addr>
    requires { WalkOk w.now × Standing (out_of w.now) loaded × Standing (out_of w.now) lane }
{
    let addr = loaded_from(w, loaded)?;
    let disp = addr
        .disp
        .wrapping_add(loaded.nth as i32)
        .wrapping_sub(lane.nth as i32);
    Some(Addr { disp, ..addr })
}

/// Whether `loaded` lies where memory holds `lane`.
fn share_place(w: &Walk, loaded: Byte, lane: Byte) -> bool
    requires { WalkOk w.now × Standing (out_of w.now) loaded × Standing (out_of w.now) lane }
    ensures { T result → SameByte w.now loaded lane }
{
    let Some(start) = start_for(w, loaded, lane) else {
        return false;
    };
    if !lies_at(w, loaded, start, lane.nth) {
        return false;
    }
    if is_held(w, lane, Width::W64, start) {
        return true;
    }
    is_held(w, lane, Width::W32, start)
}

/// Whether the two bytes come from one place.
fn same_source(w: &Walk, read: Byte, lane: Byte) -> bool
    requires { WalkOk w.now × Standing (out_of w.now) read × Standing (out_of w.now) lane }
    ensures { T result → SameByte w.now read lane }
{
    let x = source(w, read);
    let y = source(w, lane);
    if same(x.word, y.word) && x.nth == y.nth {
        return true;
    }
    if let Some(n) = number(w, x) {
        return match number(w, y) {
            Some(m) => n == m,
            None => false,
        };
    }
    share_place(w, x, unmoved(w, lane, Class::Float))
}

/// An operation of a byte with a number.
#[derive(Clone, Copy)]
pub struct Step {
    pub op: BinOp,
    pub of: Byte,
    pub by: u64,
}

/// Whether the lowest byte of the result depends on those of the operands alone.
fn is_bytewise(op: BinOp) -> bool
    ensures { T result → Bytewise op }
{
    match op {
        BinOp::Add => true,
        BinOp::And => true,
        BinOp::Or => true,
        BinOp::Xor => true,
        _ => false,
    }
}

/// The operation that gave the byte.
pub fn step_of(w: &Walk, byte: Byte) -> Option<Step>
    requires { WalkOk w.now × Standing (out_of w.now) byte }
    ensures { StepOf w.now byte result }
{
    match def(w.out, &w.t.values, byte.word) {
        Inst::Bin {
            op,
            lhs,
            rhs: Operand::Imm { bits },
            ..
        } if byte.nth == 0 && is_bytewise(op) => {
            let of = Byte { word: lhs, nth: 0 };
            let by = bits & 255;
            Some(Step { op, of, by })
        }
        Inst::Lanes {
            op: LaneOp::Each { op: each },
            w: Width::W8,
            lhs,
            rhs,
            ..
        } => {
            let nth = byte.nth;
            let by = number(w, source(w, Byte { word: rhs, nth }))?;
            let of = Byte { word: lhs, nth };
            Some(Step { op: each, of, by })
        }
        _ => None,
    }
}

/// Whether the byte that a test read and the lane hold one number.
pub fn same_byte(w: &Walk, read: Byte, lane: Byte) -> bool
    requires { WalkOk w.now × Standing (out_of w.now) read × Standing (out_of w.now) lane }
    ensures { T result → SameByte w.now read lane }
{
    if same_source(w, read, lane) {
        return true;
    }
    let Some(x) = step_of(w, source(w, read)) else {
        return false;
    };
    let Some(y) = step_of(w, source(w, lane)) else {
        return false;
    };
    if x.op != y.op || x.by != y.by {
        return false;
    }
    same_source(w, x.of, y.of)
}
