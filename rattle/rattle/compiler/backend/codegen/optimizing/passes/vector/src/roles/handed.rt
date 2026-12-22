// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Values that a turn makes anew and hands to the next.

ghost { from Rattle.vector.specs.Turns.Roles use Wf };
ghost { from Rattle.vector.specs.View use Found, len_of };

use crate::roles::Roles;
use crate::turn::{ROWS, Turn};
use machine::Width;
use mid::{Func, Inst, Operand, Reg};
use mid_func::operand::reg;
use mid_func::regs;
use mid_func::regs::Regs;
use support::word;

/// Whether the row reads a register that a marked row writes.
fn reads_marked(f: &Func, t: &Turn, row: usize, marked: &[bool; ROWS]) -> bool
    requires { Found f.now t.now × (row < len_of f.now t.now) }
{
    let mut list = Regs::new();
    regs::reads(f, &t.row(f, row), &mut list);
    for k in 0..list.len {
        if let Some(from) = t.writer(f, list.regs[k]) {
            if marked[from] {
                return true;
            }
        }
    }
    false
}

/// What goes to `phi`, if the turn makes it with no use of what `held` took from `phi`.
pub fn handed_on(f: &Func, t: &Turn, held: Reg, phi: Reg) -> Option<Reg>
    requires { Found f.now t.now }
{
    let Operand::Reg { reg: next } = t.origin(f, reg(phi)) else {
        return None;
    };
    let mut uses = [false; ROWS];
    uses[t.writer(f, held)?] = true;
    for row in 0..t.len() {
        if t.carried(f, row).is_none() {
            uses[row] = reads_marked(f, t, row, &uses);
        }
    }
    if uses[t.writer(f, next)?] {
        None
    } else {
        Some(next)
    }
}

/// How many rows that take a value from the turn before are followed back.
const MAX_HANDS: u32 = 4;

/// The width that holds what the row of `tip` gives, whatever it reads.
pub fn own_width(f: &Func, t: &Turn, r: &Roles, tip: Reg) -> Width
    requires { Found f.now t.now × Wf r.now }
{
    let mut now = tip;
    for counter in 0..MAX_HANDS {
        let Some(row) = t.writer(f, now) else {
            return Width::W64;
        };
        match t.row(f, row) {
            Inst::Load { w, .. } | Inst::Zext { from: w, .. } => return w,
            Inst::Bin { s, .. } | Inst::Un { s, .. } | Inst::Sext { to: s, .. } => {
                return word::width_of(s);
            }
            _ => {}
        }
        let Some(phi) = t.carried(f, row) else {
            return Width::W64;
        };
        let Some(nth) = r.latest(phi) else {
            return Width::W64;
        };
        now = r.sums[nth].tip;
    }
    Width::W64
}
