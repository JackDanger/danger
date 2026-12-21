// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Lines of a diamond's arms that cost nothing once it is flattened.

ghost { from Rattle.mid.specs.Shape use Within as Within_ };
ghost { from Rattle.simplify.specs.Kept use Good };

use crate::ssa::roles::Roles;
use ids::Run;
use mid::{Addr, FloatOp, Func, Inst, LaneOp, Operand};
use mid_func::operand::{imm, reg, same, same_addr, same_test};

/// What each arm's last line wrote, where the two lines compute the same.
#[derive(Clone, Copy)]
struct Twins {
    one: Operand,
    other: Operand,
}

impl Twins {
    fn read_alike(self, a: Operand, b: Operand) -> bool {
        same(a, b) || (same(a, self.one) && same(b, self.other))
    }

    /// What the two lines write, if they compute the same.
    fn after(self, first: Inst, second: Inst) -> Option<Twins> {
        match (first, second) {
            (
                Inst::Bin {
                    op,
                    s,
                    dst,
                    lhs,
                    rhs,
                },
                Inst::Bin {
                    op: own,
                    s: size,
                    dst: to,
                    lhs: x,
                    rhs: y,
                },
            ) if op == own && s == size && self.read_alike(lhs, x) && self.read_alike(rhs, y) => {
                Some(Twins {
                    one: reg(dst),
                    other: reg(to),
                })
            }
            (
                Inst::Zext { from, dst, src },
                Inst::Zext {
                    from: own,
                    dst: to,
                    src: x,
                },
            ) if from == own && self.read_alike(reg(src), reg(x)) => Some(Twins {
                one: reg(dst),
                other: reg(to),
            }),
            (
                Inst::Select { test, dst, yes, no },
                Inst::Select {
                    test: own,
                    dst: to,
                    yes: x,
                    no: y,
                },
            ) if same_test(test, own) && same(yes, x) && same(no, y) => Some(Twins {
                one: reg(dst),
                other: reg(to),
            }),
            _ => None,
        }
    }
}

/// How many lines both arms start with, as the shift in a step of a CRC. The walk keeps one of
/// each.
pub fn shared_lines(f: &Func, yes: Run, no: Run) -> u32
    requires { Good f.now × Within_ yes f.now.ninsts × Within_ no f.now.ninsts }
    ensures { result ≤ yes.len }
{
    let mut twins = Twins {
        one: imm(0),
        other: imm(0),
    };
    for k in 0..yes.len.min(no.len) {
        let first = f.insts[(yes.first + k) as usize];
        match twins.after(first, f.insts[(no.first + k) as usize]) {
            Some(next) => twins = next,
            None => return k,
        }
    }
    yes.len.min(no.len)
}

fn has_address(f: &Func, insts: Run, at: Addr) -> bool
    requires { Good f.now × Within_ insts f.now.ninsts }
{
    for k in 0..insts.len {
        if let Inst::Lea { addr, .. } = f.insts[(insts.first + k) as usize] {
            if same_addr(addr, at) {
                return true;
            }
        }
    }
    false
}

/// How many addresses both arms compute. The walk keeps one of each.
pub fn shared_addresses(f: &Func, yes: Run, no: Run) -> u32
    requires { Good f.now × Within_ yes f.now.ninsts × Within_ no f.now.ninsts }
{
    let mut count: u32 = 0;
    for k in 0..yes.len {
        if let Inst::Lea { addr, .. } = f.insts[(yes.first + k) as usize] {
            count = count.saturating_add(has_address(f, no, addr) as u32);
        }
    }
    count
}

/// How many lines set a number or change a value's class, as `abs` of a float does. In a loop the
/// numbers move out, and the last walk leaves the float in its register where the machine can.
pub fn moves(f: &Func, roles: &Roles, insts: Run) -> u32
    requires { Good f.now × Within_ insts f.now.ninsts }
    ensures { result ≤ insts.len }
{
    let mut count = 0;
    for k in 0..insts.len {
        if let Inst::Move { dst, .. } = f.insts[(insts.first + k) as usize] {
            count += !roles.is_phi(dst) as u32;
        }
    }
    count
}

/// Whether a line divides floats, or takes a root or rounds.
pub fn has_slow_float(f: &Func, insts: Run) -> bool
    requires { Good f.now × Within_ insts f.now.ninsts }
{
    for k in 0..insts.len {
        let line = f.insts[(insts.first + k) as usize];
        if let Inst::FloatBin { op, .. }
        | Inst::Lanes {
            op: LaneOp::Float { op },
            ..
        } = line
        {
            match op {
                FloatOp::Div | FloatOp::Of { .. } => return true,
                FloatOp::Add | FloatOp::Sub | FloatOp::Mul => {}
            }
        }
    }
    false
}
