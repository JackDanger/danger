// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the walk tells `expand` of a length in a register.

ghost { from Rattle.mid.specs.TheConstants use REGS };
ghost { from Rattle.simplify.specs.Walk.Storing use Narrowed, Raised, reg_at };

use crate::walk::tables::values::Values;
use mid::{Addr, Base, Index, Lengths, REGS, Reg, Work};
use mid_func::operand::reg;

/// The bytes that the register points at.
pub fn at_reg(r: Reg) -> Addr
    ensures { result ≡ reg_at r }
{
    Addr {
        base: Base::Reg { reg: r },
        index: Index::None,
        disp: 0,
    }
}

/// Lowers the most bytes of a copy that goes up or down to the most that `len` is known to hold.
pub fn narrowed(v: &Values, len: Reg, within: Lengths) -> Lengths
    requires { len.id < REGS }
    ensures { Narrowed v.now len within result }
{
    let known = v.known_of(reg(len)).hi;
    if known >= within.most || !matches!(within.work, Work::Up | Work::Down) {
        return within;
    }
    Lengths {
        work: within.work,
        least: within.least,
        most: known,
    }
}

/// Raises the fewest bytes to the least that `len` is known to hold.
pub fn raised(v: &Values, len: Reg, within: Lengths) -> Lengths
    requires { len.id < REGS }
    ensures { Raised v.now len within result }
{
    let known = v.known_of(reg(len)).lo;
    if known <= within.least as u64 || known > u32::MAX as u64 {
        return within;
    }
    Lengths {
        work: within.work,
        least: known as u32,
        most: within.most,
    }
}
