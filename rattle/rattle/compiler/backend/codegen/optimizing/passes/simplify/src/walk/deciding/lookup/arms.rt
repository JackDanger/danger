// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The search: reads what each arm of a chain gives a phi, and what that picks.

ghost { from Rattle.simplify.specs.Kept use Good };
ghost { from Rattle.simplify.specs.Walk.Lookup use ArmsIn, LookKept, LookOk };
ghost { from Rattle.simplify.specs.Walk.Told use Live };

use crate::blocks::input_from;
use crate::ssa::roles::{Role, Roles};
use crate::walk::deciding::lookup::chain::{Chain, KEYS, successor};
use crate::walk::deciding::lookup::{Pass, Tables};
use ids::Label;
use machine::Size;
use mid::{BinOp, Func, Inst, Operand, Reg};
use mid_func::operand::{reg, same};
use support::word;

/// What the block moves to `to`.
pub fn moved_to(f: &Func, b: Label, to: Reg) -> Operand
    requires { Good f.now × (b.id < f.now.nblocks) × (to.id < f.now.nregs) }
    ensures { Live f.now result }
{
    match input_from(f, b, to) {
        Some(input) => input,
        None => reg(to),
    }
}

/// What the block gives the phi, past one copy of a value.
fn input_in(f: &Func, roles: &Roles, b: Label, phi: Reg) -> Operand
    requires { Good f.now × (b.id < f.now.nblocks) × (phi.id < f.now.nregs) }
    ensures { Live f.now result }
{
    let input = moved_to(f, b, phi);
    let Operand::Reg { reg: copy } = input else {
        return input;
    };
    let first = moved_to(f, b, copy);
    match first {
        Operand::Reg { reg } if roles.is_phi(reg) => input,
        _ => first,
    }
}

/// Marks the phi for a hint, where this pass writes.
fn note(look: &mut Tables, nth: u32, pass: Pass)
    requires { LookOk look.old }
    ensures { LookKept look.old look.new }
{
    let Pass::Write = pass else {
        return;
    };
    look.mark(nth);
}

/// What the block `at` gives, where `next`, to which it jumps, gives `later`.
fn passed_on(
    f: &Func,
    roles: &Roles,
    look: &mut Tables,
    at: Label,
    next: Label,
    later: Operand,
    pass: Pass,
) -> Operand
    requires {
        Good f.now
        × (at.id < f.now.nblocks)
        × (next.id < f.now.nblocks)
        × Live f.now later
        × LookOk look.old
    }
    ensures { Live f.now result × LookKept look.old look.new }
{
    let Operand::Reg { reg: result } = later else {
        return later;
    };
    if let Operand::Reg { reg: inner } = moved_to(f, next, result) {
        if let Role::Phi { nth, .. } = roles.of[inner.id as usize] {
            note(look, nth, pass);
            return input_in(f, roles, at, inner);
        }
    }
    later
}

/// What the arm gives `phi` of the chain's merge, through the phis on the way.
fn given(
    f: &Func,
    roles: &Roles,
    look: &mut Tables,
    c: &Chain,
    arm: Label,
    phi: Reg,
    pass: Pass,
) -> Operand
    requires { Good f.now × (arm.id < f.now.nblocks) × (phi.id < f.now.nregs) × LookOk look.old }
    ensures { Live f.now result × LookKept look.old look.new }
{
    let mut way = [arm; KEYS];
    let mut jumps = 0;
    let mut at = arm;
    while jumps < KEYS && successor(f, at).id != c.merge.id {
        way[jumps] = at;
        jumps += 1;
        at = successor(f, at);
    }
    let mut input = input_in(f, roles, at, phi);
    while jumps > 0 {
        jumps -= 1;
        input = passed_on(f, roles, look, way[jumps], at, input, pass);
        at = way[jumps];
    }
    input
}

/// The `Bin` or `Zext` that writes the operand in the block, or else `Nop`.
fn def_in(f: &Func, b: Label, operand: Operand) -> Inst
    requires { Good f.now × (b.id < f.now.nblocks) }
{
    let insts = f.blocks[b.id as usize].insts;
    for k in insts.first..insts.first + insts.len {
        let inst = f.insts[k as usize];
        match inst {
            Inst::Bin { dst, .. } | Inst::Zext { dst, .. } if same(reg(dst), operand) => {
                return inst;
            }
            _ => {}
        }
    }
    Inst::Nop
}

/// An operand as the bits of another that a mask keeps.
#[derive(Drop)]
pub struct Masked {
    pub whole: Operand,
    pub mask: u64,
}

fn masked_in(f: &Func, b: Label, operand: Operand) -> Masked
    requires { Good f.now × (b.id < f.now.nblocks) }
{
    match def_in(f, b, operand) {
        Inst::Bin {
            op: BinOp::And,
            lhs,
            rhs: Operand::Imm { bits },
            ..
        } => Masked {
            whole: lhs,
            mask: bits,
        },
        Inst::Zext { from, src, .. } => Masked {
            whole: reg(src),
            mask: word::mask(from),
        },
        _ => Masked {
            whole: operand,
            mask: u64::MAX,
        },
    }
}

/// What the arms do with the constants that they pick.
#[derive(Clone, Copy)]
pub enum Shared {
    Nothing,
    /// Each shifts `lhs` and keeps the bits of `mask`.
    Shift { op: BinOp, lhs: Reg, mask: u64 },
}

fn shift_in(f: &Func, arm: Label, input: Operand) -> Shared
    requires { Good f.now × (arm.id < f.now.nblocks) }
{
    let m = masked_in(f, arm, input);
    match def_in(f, arm, m.whole) {
        Inst::Bin {
            op,
            s: Size::S64,
            lhs: Operand::Reg { reg: lhs },
            rhs: Operand::Imm { .. },
            ..
        } if op == BinOp::Shl || op == BinOp::Shr => Shared::Shift {
            op,
            lhs,
            mask: m.mask,
        },
        _ => Shared::Nothing,
    }
}

pub fn shared_by(f: &Func, roles: &Roles, look: &mut Tables, c: &Chain, phi: Reg) -> Shared
    requires { Good f.now × (phi.id < f.now.nregs) × LookOk look.old × ArmsIn f.now look.old c.now }
    ensures { LookKept look.old look.new }
{
    for i in 0..c.len {
        let arm = look.arms[i];
        let input = given(f, roles, look, c, arm, phi, Pass::Try);
        let found = shift_in(f, arm, input);
        if let Shared::Shift { .. } = found {
            return found;
        }
    }
    Shared::Nothing
}

/// The number that the arm picks.
fn picked_by(f: &Func, arm: Label, input: Operand, shared: Shared) -> Option<u64>
    requires { Good f.now × (arm.id < f.now.nblocks) }
{
    let Shared::Shift { op, lhs, .. } = shared else {
        return match input {
            Operand::Imm { bits } => Some(bits),
            Operand::Reg { .. } => None,
        };
    };
    let whole = masked_in(f, arm, input).whole;
    if same(whole, reg(lhs)) {
        return Some(0);
    }
    match def_in(f, arm, whole) {
        Inst::Bin {
            op: other,
            lhs: from,
            rhs: Operand::Imm { bits },
            ..
        } if other == op && same(from, reg(lhs)) => Some(bits),
        _ => None,
    }
}

/// Fills the table of values, and returns whether each key picks a constant.
pub fn fill_values(
    f: &Func,
    roles: &Roles,
    look: &mut Tables,
    c: &Chain,
    phi: Reg,
    shared: Shared,
    pass: Pass,
) -> bool
    requires { Good f.now × (phi.id < f.now.nregs) × LookOk look.old × ArmsIn f.now look.old c.now }
    ensures { LookKept look.old look.new }
{
    for i in 0..c.len {
        let arm = look.arms[i];
        let input = given(f, roles, look, c, arm, phi, pass);
        match picked_by(f, arm, input, shared) {
            None => return false,
            Some(bits) => look.values[i] = bits,
        }
    }
    true
}
