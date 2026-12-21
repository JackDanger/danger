// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A choice between two addresses with one index is that index past a choice of bases.

ghost { from Rattle.mid.types use Base, Index };
ghost { from Rattle.simplify.specs.Walk.Conditions use LiveTest };
ghost { from Rattle.simplify.specs.Walk.Told use Live, WalkOk, out_of };
ghost { from Rattle.simplify.specs.Walk.Told.Blends use Blended };

use crate::walk::deciding::picked::pick;
use crate::walk::memory::address;
use crate::walk::state::{Dest, Walk, in_reg};
use crate::walk::tables::values::def;
use machine::Scale;
use mid::{Addr, Base, Index, Inst, Operand, Reg, Test};
use mid_func::operand::{reg, same_addr};

fn item(base: Reg, at: Reg, scale: Scale, disp: i32) -> Addr
    ensures { result ≡ record { base = Base.Reg base; index = Index.Scaled at scale; disp = disp } }
{
    Addr {
        base: Base::Reg { reg: base },
        index: Index::Scaled { reg: at, scale },
        disp,
    }
}

pub fn rebased(w: &mut Walk, dst: Reg, test: Test, yes: Operand, no: Operand) -> Option<Operand>
    requires {
        WalkOk w.old
        × (dst.id < (out_of w.old).nregs)
        × LiveTest (out_of w.old) test
        × Live (out_of w.old) yes
        × Live (out_of w.old) no
    }
    ensures { Blended w.old w.new dst test yes no result }
{
    let Inst::Lea { addr: one, .. } = def(w.out, &w.t.values, yes) else {
        return None;
    };
    let Inst::Lea { addr: other, .. } = def(w.out, &w.t.values, no) else {
        return None;
    };
    let Base::Reg { reg: first } = one.base else {
        return None;
    };
    let Base::Reg { reg: second } = other.base else {
        return None;
    };
    let Index::Scaled { reg: at, scale } = one.index else {
        return None;
    };
    if !same_addr(item(first, at, scale, one.disp), one) {
        return None;
    }
    if !same_addr(item(second, at, scale, one.disp), other) {
        return None;
    }
    let picked = pick(w, test, reg(first), reg(second));
    let base = in_reg(w, Dest::Fresh, picked);
    let moved = item(base, at, scale, one.disp);
    Some(address::lea(w, Dest::Reg { reg: dst }, moved))
}
