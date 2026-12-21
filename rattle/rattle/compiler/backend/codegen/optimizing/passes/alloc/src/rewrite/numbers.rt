// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A constant that has no register is set where it is read, and not where it is made.

ghost { from Rattle.register_alloc.specs.Ranges use InBlock, Stepped };
ghost { from Rattle.register_alloc.specs.TheConstants use order-POINTS as POINTS };

use crate::operands::Operand;
use crate::rewrite::{RewriteCx, is_register};
use crate::vregs::Kind;
use low_func::target::Machine;
use wide_low::Loc;

/// Whether the operation only sets a constant that has no register here.
pub fn is_idle<M: Machine>(cx: &mut RewriteCx<M, M::Op, M::Cond>, op: M::Op) -> bool
    requires { InBlock cx.old }
    ensures { Stepped cx.old cx.new }
{
    let Some(constant) = M::constant(op) else {
        return false;
    };
    let Kind::Virtual { vreg } = cx.vregs.bundle_of(Loc::Gpr { reg: constant.dst }) else {
        return false;
    };
    if !cx.vregs.is_constant(vreg) {
        return false;
    }
    let at = cx.assigned(vreg);
    !is_register(cx.vregs, at)
}

/// Where a move finds what it copies. For a constant that may be a slot that holds nothing, so the
/// caller goes through `load`, which sets it.
pub fn place_copied<M: Machine>(cx: &mut RewriteCx<M, M::Op, M::Cond>, o: Operand) -> Loc
    requires {
        InBlock cx.old
        × (o.bundle.id < cx.old.vregs.now.count)
        × (cx.old.point + 2 ≤ POINTS)
    }
    ensures { Stepped cx.old cx.new }
{
    if o.folds && cx.vregs.is_constant(o.bundle) {
        cx.assigned(o.bundle)
    } else {
        cx.place_operand(o)
    }
}
