// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The processor's rules, as the walk asks for them.

ghost { from Rattle.wide_x64_low.specs.Low use x64 };
ghost { from Rattle.x64_select_theory.specs.Chip use chip as at };
ghost { from RattleLemmas.Proofs.Tests use le_of_numerals as lit__ };

use crate::cx::Cx;
use crate::ints::{carry, wide};
use crate::vectors::{blend, blocks, lanes, ways, words};
use crate::{calls, choose, memory};
use ids::{At, Label, Run, Signatures};
use low_func::target::Machine;
use machine::{Size, Vreg, Width};
use mid::{Addr, BlockOp, Both, DivOp, Inst, LaneOp, Operand, Reg, Test};
use select_base::chip::{Chip, Forms, Halves, Joins, Selects};
use select_base::joints::{Picking, Sides};
use wide_x64_low::Term;
use x64_machine::X64;

pub struct Rules;

impl Forms for Rules {
    type Op = x64::Op;

    type Cond = x64::Cond;
}

impl Chip for Rules {
    ghost target = { x64 };

    ghost chip = { at };

    ghost few = { lit__ tt };

    fn first_virtual() -> u32 {
        X64::first_virtual()
    }

    fn kept() -> &'static [u32] {
        X64::kept()
    }

    fn are_distinct(sigs: &Signatures, ats: Run, words: u32) -> bool {
        calls::are_distinct(sigs, ats, words)
    }
}

impl Halves for Rules {
    fn moved_in(cx: &mut Cx, word: Operand) -> Vreg {
        words::moved_in(cx, word)
    }

    fn moved_in_twice(cx: &mut Cx, word: Operand) -> Vreg {
        words::moved_in_twice(cx, word)
    }

    fn high_word(cx: &mut Cx, src: Vreg) -> Vreg {
        words::high_word(cx, src)
    }

    fn low_twice(cx: &mut Cx, src: Vreg) -> Vreg {
        words::low_twice(cx, src)
    }

    fn side_by_side(cx: &mut Cx, low: Vreg, high: Vreg) -> Vreg {
        words::side_by_side(cx, low, high)
    }
}

impl Joins for Rules {
    fn has_way(op: LaneOp, w: Width) -> bool {
        ways::has_way(op, w)
    }

    fn product(cx: &mut Cx, signed: bool, low: Reg, high: Reg, of: Sides) {
        wide::product(cx, signed, low, high, of);
    }

    fn carried(cx: &mut Cx, less: bool, sum: Reg, carry: Reg, a: Reg, b: Reg, c: Reg) {
        carry::sum_and_carry(cx, less, sum, carry, a, b, c);
    }

    fn load_both(cx: &mut Cx, low: Reg, high: Reg, addr: Addr) {
        memory::load_both(cx, low, high, addr);
    }

    fn store_both(cx: &mut Cx, addr: Addr, low: Reg, high: Reg) {
        memory::store_both(cx, addr, low, high);
    }

    fn together(cx: &mut Cx, op: LaneOp, w: Width, low: Sides, high: Sides) -> Vreg {
        blend::together(cx, op, w, low, high)
    }

    fn moved(cx: &mut Cx, low: Operand, high: Operand) -> Vreg {
        lanes::across(cx, low, high)
    }

    fn picked(cx: &mut Cx, low: Picking, high: Picking) -> Vreg {
        if !low.of.same(high.of) {
            return lanes::picked_apart(cx, low, high);
        }
        lanes::picked(cx, low.of, low.lanes, high.lanes)
    }

    fn block(cx: &mut Cx, op: BlockOp, a: Both, b: Both, c: Both) -> Vreg {
        blocks::block(cx, op, a, b, c)
    }
}

impl Selects for Rules {
    fn value(cx: &mut Cx, inst: &Inst) {
        crate::value(cx, inst);
    }

    fn store(cx: &mut Cx, w: Width, addr: Addr, from: Operand) {
        memory::store(cx, w, addr, from);
    }

    fn prefetch(cx: &mut Cx, addr: Addr) {
        memory::prefetch(cx, addr);
    }

    fn copy(cx: &mut Cx, dst: Addr, src: Addr, len: u32, apart: bool) {
        memory::copy(cx, dst, src, len, apart);
    }

    fn div(cx: &mut Cx, op: DivOp, s: Size, to: Reg, lhs: Operand, rhs: Operand) {
        wide::div(cx, op, s, to, lhs, rhs);
    }

    fn branch(cx: &mut Cx, test: Test, yes: Label, no: Label) -> Term {
        choose::branch(cx, test, yes, no)
    }

    fn send(cx: &mut Cx, at: At, word: Operand) {
        calls::send(cx, at, word);
    }

    fn receive(cx: &mut Cx, at: At, to: Reg) {
        calls::receive(cx, at, to);
    }
}
