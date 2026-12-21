// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Mid's words in vector registers: one in the low half, or two side by side.

ghost { from Rattle.machine.types use Width };
ghost { from Rattle.mid.types use Inst as MidInst };
ghost { from Rattle.select_base.specs.Views use OperandOk, ReadOk, RegOk };
ghost { from Rattle.select_base.specs.Words use Beside, HasAll, InUse, Lowered, Virtual, bits_of };
ghost { from Rattle.selected.specs.Steps use word_of };
ghost { from Rattle.x64.specs.Packed use whole_val };
ghost { from Rattle.x64.types use vector-PackedOp as PackedOp, vector-Whole as Whole };
ghost { from Rattle.x64_select.specs.At use LineSelected, Ready as Ready_ };
ghost {
  from Rattle.x64_select.specs.Words use
    Fills, One, Prep, Spread, SpreadIn, SpreadWidth, Two, VirtualIfSome, spread_order
};
ghost { from Rattle.x64_select_theory.specs.Chip use chip };
ghost { from Rattle.x64_select_theory.specs.Lemmas.Rules.Lanes use shuffle };
ghost { from RattleLemmas.Options use IfSome };

use crate::cx;
use crate::cx::Cx;
use crate::operand::from_memory;
use ids::Class;
use machine::{Vreg, Width};
use mid::{Operand, Reg};
use refusal::Refusal;
use select_base::cx::class;
use select_base::words::one;
use wide_low::Loc;
use x64::{Lane, LaneOp, Long, Op, PackedOp, Whole, Xm};
use x64_support::{has_whole, is_unary};

/// Orders of `pshufd`: the low word twice, and the high word twice.
const LOW_TWICE: u8 = 0x44;

const HIGH_TWICE: u8 = 0xEE;

/// A new register with the lanes of 32 bits of `src` in that order.
pub fn shuffled(cx: &mut Cx, src: Vreg, order: u8) -> Vreg
    requires { Ready_ cx.old }
    ensures made { Fills cx.old cx.new result (λ w. shuffle order (bits_of src w)) }
    ensures is_virtual { Virtual chip cx.new result }
{
    let dst = cx.fresh_xmm();
    cx.op(Op::Pshufd { dst, src, order });
    dst
}

/// A new register whose low word is the high word of `src`.
pub fn high_word(cx: &mut Cx, src: Vreg) -> Vreg
    requires { Ready_ cx.old }
    ensures { Lowered chip cx.old cx.new result src }
{
    shuffled(cx, src, HIGH_TWICE)
}

/// A new register with what the instruction makes of `first` and `src`.
pub fn apply(cx: &mut Cx, by: Whole, first: Vreg, src: Vreg) -> Vreg
    requires { Ready_ cx.old }
    ensures made {
        Prep cx.old cx.new (λ u w w'.
          InUse src w → HasAll result (whole_val by (bits_of first w) (bits_of src w)) w')
    }
    ensures is_virtual { Virtual chip cx.new result }
{
    let dst = cx.fresh_xmm();
    if !has_whole(by) {
        cx.refuse(Refusal::Internal);
    }
    let first = if is_unary(by) {
        cx.havoc(Loc::Xmm { xmm: dst });
        dst
    } else {
        first
    };
    let src = Xm::Xmm { xmm: src };
    cx.op(Op::Vector {
        by,
        dst,
        first,
        src,
    });
    dst
}

/// A new register with the low words of both.
pub fn side_by_side(cx: &mut Cx, low: Vreg, high: Vreg) -> Vreg
    requires { Ready_ cx.old }
    ensures made { Beside chip cx.old cx.new result low high }
    ensures is_virtual { Virtual chip cx.new result }
{
    let by = Whole::Lanes {
        op: LaneOp::UnpackLow,
        w: Width::W64,
    };
    apply(cx, by, low, high)
}

/// A new register with the low word of `src` twice.
pub fn low_twice(cx: &mut Cx, src: Vreg) -> Vreg
    requires { Ready_ cx.old }
    ensures made { Beside chip cx.old cx.new result src src }
    ensures is_virtual { Virtual chip cx.new result }
{
    shuffled(cx, src, LOW_TWICE)
}

/// A new register with the operand, which is a number or in a general register, in the low half.
pub fn moved_in(cx: &mut Cx, word: Operand) -> Vreg
    requires { Ready_ cx.old × OperandOk cx.old word }
    ensures { One cx.old cx.new result (λ u. word_of u word) }
{
    let dst = cx.fresh_xmm();
    cx::materialize_xmm(cx, dst, word);
    dst
}

/// A register whose low word is the operand, which has no mate.
fn unshared(cx: &mut Cx, word: Operand) -> Vreg
    requires { Ready_ cx.old × OperandOk cx.old word }
    ensures { One cx.old cx.new result (λ u. word_of u word) }
{
    if let Operand::Reg { reg } = word {
        if class(cx.f, reg) == Class::Float {
            return cx.use_xmm(reg);
        }
    }
    moved_in(cx, word)
}

fn xor_whole() -> Whole
    ensures { result ≡ Whole.Packed PackedOp.Xorps }
{
    Whole::Packed {
        op: PackedOp::Xorps,
    }
}

/// A new register with the low `w` bits of the word, which is in memory, in each lane.
pub fn broadcast(cx: &mut Cx, w: Width, word: Operand) -> Option<Vreg>
    requires { Ready_ cx.old × OperandOk cx.old word }
    ensures made { SpreadIn cx.old cx.new w word result }
    ensures is_virtual { VirtualIfSome cx.new result }
{
    let at = cx.at;
    if let Some(addr) = from_memory(cx, w, word, at, at) {
        let mem = cx::mem(cx, addr);
        let dst = cx.fresh_xmm();
        let src = Lane::Mem { mem };
        cx.op(Op::Long {
            op: Long::Broadcast { w, dst, src },
        });
        return Some(dst);
    }
    None
}

/// The order of `pshufd` that repeats the low lane, if there is one.
pub fn repeating(w: Width) -> Option<u8>
    ensures { IfSome result λ order. SpreadWidth w × (order ≡ spread_order w) }
{
    match w {
        Width::W8 | Width::W16 => None,
        Width::W32 => Some(0),
        Width::W64 => Some(LOW_TWICE),
    }
}

/// A new register with the low `w` bits of the word in each lane, by a line that `double` widens.
pub fn spread(cx: &mut Cx, w: Width, order: u8, word: Operand) -> Vreg
    requires { Ready_ cx.old × OperandOk cx.old word × SpreadWidth w × (order ≡ spread_order w) }
    ensures { Spread cx.old cx.new result w word }
{
    if let Some(all) = broadcast(cx, w, word) {
        return all;
    }
    let src = one(cx, word);
    shuffled(cx, src, order)
}

/// A new register with the operand in both halves. A register xored with itself is 0 in both.
pub fn moved_in_twice(cx: &mut Cx, word: Operand) -> Vreg
    requires { Ready_ cx.old × OperandOk cx.old word }
    ensures made { Two cx.old cx.new result (λ u. word_of u word) (λ u. word_of u word) }
    ensures is_virtual { Virtual chip cx.new result }
{
    if let Some(both) = broadcast(cx, Width::W64, word) {
        return both;
    }
    moved_by_parts(cx, word)
}

fn zeros(cx: &mut Cx) -> Vreg
    requires { Ready_ cx.old }
    ensures made { Two cx.old cx.new result (λ u. 0) (λ u. 0) }
    ensures is_virtual { Virtual chip cx.new result }
{
    let any = cx.fresh_xmm();
    cx.havoc(Loc::Xmm { xmm: any });
    apply(cx, xor_whole(), any, any)
}

/// The same by a shuffle, after a move where the operand is outside a vector register.
fn moved_by_parts(cx: &mut Cx, word: Operand) -> Vreg
    requires { Ready_ cx.old × OperandOk cx.old word }
    ensures made { Two cx.old cx.new result (λ u. word_of u word) (λ u. word_of u word) }
    ensures is_virtual { Virtual chip cx.new result }
{
    if let Operand::Imm { bits: 0 } = word {
        return zeros(cx);
    }
    let first = unshared(cx, word);
    low_twice(cx, first)
}

/// Moves one word of a shared vector register to a register of its own.
pub fn move_out(cx: &mut Cx, to: Reg, word: Operand)
    requires { Ready_ cx.old × RegOk cx.old to × OperandOk cx.old word }
    ensures { LineSelected cx.old cx.new (MidInst.Move to word) }
{
    let src = one(cx, word);
    cx::move_result_xmm(cx, to, src);
}

/// A word in a vector register has 64 bits already, so cutting it to them is a move.
pub fn move_whole(cx: &mut Cx, to: Reg, reg: Reg)
    requires { Ready_ cx.old × RegOk cx.old to × ReadOk cx.old reg }
    ensures { LineSelected cx.old cx.new (MidInst.Zext Width.W64 to reg) }
{
    let src = one(cx, Operand::Reg { reg });
    cx::move_result_xmm(cx, to, src);
}
