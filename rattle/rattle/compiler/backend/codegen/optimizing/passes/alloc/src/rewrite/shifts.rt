// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The moves of a bundle that is split, between its register and its slot.

ghost { from Rattle.register_alloc.specs.Ranges use InBlock, Stepped };

use crate::order::Link;
use crate::rewrite::RewriteCx;
use crate::splits::{SHIFTS, When};
use crate::vregs;
use crate::vregs::VReg;
use ids::Label;
use low_func::target::Machine;

/// Keeps the slot current after a write, where the bundle's split asks for that.
pub fn write_through<M: Machine>(cx: &mut RewriteCx<M, M::Op, M::Cond>, b: VReg)
    requires { InBlock cx.old × (b.id < cx.old.vregs.now.count) }
    ensures { Stepped cx.old cx.new }
{
    let split = cx.splitter.splits.of(b);
    if split.writes_through && !cx.vregs.is_constant(b) && cx.splitter.holds(b, cx.block) {
        let home = cx.home(b);
        cx.push_move(home, vregs::register(split.bit));
    }
}

fn shift_one<M: Machine>(cx: &mut RewriteCx<M, M::Op, M::Cond>, b: VReg, when: When)
    requires { InBlock cx.old × (b.id < cx.old.vregs.now.count) }
    ensures { Stepped cx.old cx.new }
{
    let bit = cx.splitter.splits.of(b).bit % 64;
    let home = cx.home(b);
    match when {
        When::StoreAtStart | When::StoreAtEnd => cx.push_move(home, vregs::register(bit)),
        When::LoadAtStart | When::LoadAtEnd => {
            cx.load(cx.vregs.constant(b), vregs::register(bit), home);
            cx.cache.regs &= !(1 << bit);
        }
    }
}

pub fn shift_all<M: Machine>(cx: &mut RewriteCx<M, M::Op, M::Cond>, block: Label, when: When)
    requires { InBlock cx.old }
    ensures { Stepped cx.old cx.new }
{
    let mut at = cx.splitter.splits.first_shift(block);
    let mut left = SHIFTS;
    while let Link::To { row } = at {
        if left == 0 {
            return;
        }
        left -= 1;
        let shift = cx.splitter.splits.shift_at(row);
        at = shift.next;
        let is_unneeded = when.stores() && cx.vregs.is_constant(shift.bundle);
        if shift.when == when && shift.bundle.id < cx.vregs.count && !is_unneeded {
            shift_one(cx, shift.bundle, when);
        }
    }
}
