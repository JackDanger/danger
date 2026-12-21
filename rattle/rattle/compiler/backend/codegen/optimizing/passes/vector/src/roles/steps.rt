// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A guess at what each turn adds to a register.

ghost { from Rattle.vector.specs.View use InTable };

use crate::turn::Turn;
use mid::{Addr, Base, BinOp, Func, Index, Inst, Operand, Reg};
use mid_func::operand::reg;
use support::word;

/// A register that is carried, and the number that is added to it to give another's next value.
#[derive(Clone, Copy)]
struct Trail {
    phi: Reg,
    by: u64,
}

/// Follows additions of a number back from `phi`, over at most four rows, to a row that takes a
/// register from the turn before.
fn link(f: &Func, t: &Turn, phi: Reg) -> Option<Trail>
    requires { InTable f.now t.now }
{
    let mut now = reg(phi);
    let mut by = 0;
    for counter in 0u32..4 {
        let Operand::Reg { reg: at } = t.origin(f, now) else {
            return None;
        };
        let row = t.writer(f, at)?;
        if let Some(from) = t.carried(f, row) {
            return Some(Trail { phi: from, by });
        }
        match t.row(f, row) {
            Inst::Bin {
                op: BinOp::Add,
                lhs,
                rhs: Operand::Imm { bits },
                ..
            } => {
                now = lhs;
                by = word::add(by, bits);
            }
            Inst::Lea {
                addr: Addr {
                    base: Base::Reg { reg: from },
                    index: Index::None,
                    disp,
                },
                ..
            } => {
                now = reg(from);
                by = word::add(by, word::unsigned(disp as i64));
            }
            _ => return None,
        }
    }
    None
}

/// What each turn seems to add to `phi`, which may take its next value from another that steps.
pub fn guess_step(f: &Func, t: &Turn, phi: Reg) -> Option<u64>
    requires { InTable f.now t.now }
{
    let first = link(f, t, phi)?;
    let second = link(f, t, first.phi)?;
    if second.phi.id == first.phi.id {
        Some(second.by)
    } else {
        None
    }
}
