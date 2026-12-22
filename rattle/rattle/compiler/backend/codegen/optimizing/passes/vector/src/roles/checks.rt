// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The tests that the roles of a turn fit together.

ghost {
  from Rattle.vector.specs.Turns.Roles use
    Checked, Closes, RowCloses, RowStands, StartsStand, SumsIn, Wf
};
ghost { from Rattle.vector.specs.View use InTable, len_of };

use crate::roles::{Fold, Role, Roles};
use crate::turn::Turn;
use mid::{Func, Operand};
use mid_func::operand::{reg, same};

impl Roles {
    /// Whether each sum's last value is what goes to the next turn.
    pub(super) fn sums_close(&self, f: &Func, t: &Turn) -> bool
        requires { InTable f.now t.now × Wf self.now }
    {
        for nth in 0..self.nsums {
            let sum = self.sums[nth];
            let Role::Sum { of, .. } = self.role(f, t, reg(sum.phi)) else {
                return false;
            };
            if let Fold::Unseen = sum.fold {
                return false;
            }
            if of.id != sum.tip.id {
                return false;
            }
        }
        true
    }

    /// Whether each sum's phi is a register of the function.
    pub(super) fn sums_fit(&self, f: &Func) -> bool
        requires { Wf self.now }
        ensures { result ≡ true → SumsIn f.now self.now }
    {
        for nth in 0..self.nsums {
            if self.sums[nth].phi.id as usize >= f.nregs {
                return false;
            }
        }
        true
    }

    /// Whether no row writes a register that a start stands in.
    pub(super) fn starts_stand(&self, f: &Func, t: &Turn) -> bool
        requires { InTable f.now t.now × Wf self.now }
        ensures { result ≡ true → StartsStand f.now t.now self.now }
    {
        for row in 0..t.len() {
            if !self.start_stands(f, t, row) {
                return false;
            }
        }
        true
    }

    fn start_stands(&self, f: &Func, t: &Turn, row: usize) -> bool
        requires { InTable f.now t.now × Wf self.now × (row < len_of f.now t.now) }
        ensures { result ≡ true → RowStands f.now t.now self.now row }
    {
        if let Role::Paced { start, per, .. } = self.of[row] {
            let (None, None) = (t.writer(f, start), t.writer(f, per)) else {
                return false;
            };
            return true;
        }
        let Role::Step { start, .. } = self.of[row] else {
            return true;
        };
        let Operand::Reg { reg: r } = start else {
            return true;
        };
        if t.writer(f, r).is_some() {
            return false;
        }
        true
    }

    /// A role whose sum was never given out is no role.
    pub(super) fn checked(&self, role: Role) -> Role
        ensures { Checked self.now role result }
    {
        if let Role::Sum { nth, .. } = role {
            if nth >= self.nsums {
                return Role::Other;
            }
        }
        role
    }

    /// Whether each register that was taken to step gets a next value that steps alike.
    pub(super) fn steps_close(&self, f: &Func, t: &Turn) -> bool
        requires { InTable f.now t.now × Wf self.now }
        ensures { result ≡ true → Closes f.now t.now self.now }
    {
        for row in 0..t.len() {
            if !self.step_closes(f, t, row) {
                return false;
            }
        }
        true
    }

    /// Whether the register that the row takes, if it steps, gets a next value that steps alike.
    fn step_closes(&self, f: &Func, t: &Turn, row: usize) -> bool
        requires { InTable f.now t.now × Wf self.now × (row < len_of f.now t.now) }
        ensures { result ≡ true → RowCloses f.now t.now self.now row }
    {
        let Some(phi) = t.carried(f, row) else {
            return true;
        };
        if let Role::Paced { per, .. } = self.of[row] {
            let Role::Paced {
                phi: again,
                per: next,
                ahead: true,
                ..
            } = self.role(f, t, reg(phi))
            else {
                return false;
            };
            return same(reg(again), reg(phi)) && same(reg(next), reg(per));
        }
        let Role::Step { by, .. } = self.of[row] else {
            return true;
        };
        let Role::Step { by: next, .. } = self.role(f, t, reg(phi)) else {
            return false;
        };
        next == by
    }
}
