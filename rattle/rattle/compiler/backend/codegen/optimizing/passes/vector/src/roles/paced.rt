// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A word to which each turn adds a register that the loop keeps.

ghost { from Rattle.lower_build.specs.Emits use Whole };
ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.vector.specs.Turns.Paced use KeptBy, PaceOf };
ghost { from Rattle.vector.specs.Turns.Roles use KeptTo, Marked, StartUnder, UnderAll, Wf, Yields };
ghost { from Rattle.vector.specs.View use Found, InTable, len_of };
ghost { from Rattle.vector_theory.specs.Guards use Gives };
ghost { from RattleLemmas.Options use IfSome };

use crate::roles::{Role, Roles};
use crate::turn::{Turn, written};
use expand::emit::{bin, into_new};
use machine::Size;
use mid::{BinOp, Func, Inst, Operand, Reg};
use mid_func::operand::{reg, same};

#[derive(Clone, Copy)]
pub enum Pace {
    None,
    /// The row takes `phi` from the turn before.
    Starts { held: Reg, phi: Reg, per: Reg },
    /// The row adds `per`.
    Moves { phi: Reg, start: Reg, per: Reg },
    /// Another operation on such a word.
    Reads { lhs: Operand, rhs: Operand },
}

/// The register that seems to be added to `held` to give the next value of `phi`.
fn guess(f: &Func, t: &Turn, held: Reg, phi: Reg) -> Option<Reg>
    requires { Found f.now t.now }
    ensures { IfSome result (KeptBy f.now t.now) }
{
    let Operand::Reg { reg: next } = t.origin(f, reg(phi)) else {
        return None;
    };
    let row = t.writer(f, next)?;
    let Inst::Bin {
        op: BinOp::Add,
        s: Size::S64,
        lhs: Operand::Reg { reg: a },
        rhs: Operand::Reg { reg: b },
        ..
    } = t.row(f, row)
    else {
        return None;
    };
    let taken = t.origin(f, reg(held));
    if let None = t.writer(f, b) {
        if same(t.origin(f, reg(a)), taken) {
            return Some(b);
        }
    }
    if let None = t.writer(f, a) {
        if same(t.origin(f, reg(b)), taken) {
            return Some(a);
        }
    }
    None
}

impl Roles {
    fn pace_of_sum(&self, f: &Func, t: &Turn, row: usize) -> Pace
        requires { Found f.now t.now × Wf self.now × (row < len_of f.now t.now) }
        ensures { PaceOf f.now t.now self.now row result }
    {
        let Inst::Bin {
            op,
            s,
            lhs,
            rhs,
            ..
        } = t.row(f, row)
        else {
            return Pace::None;
        };
        let adds = op == BinOp::Add && s == Size::S64;
        if let Role::Paced {
            phi,
            start,
            per,
            ahead,
        } = self.role(f, t, lhs)
        {
            if adds && !ahead && same(rhs, reg(per)) {
                return Pace::Moves { phi, start, per };
            }
            return Pace::Reads { lhs, rhs };
        }
        if let Role::Paced {
            phi,
            start,
            per,
            ahead: false,
        } = self.role(f, t, rhs)
        {
            if adds && same(lhs, reg(per)) {
                return Pace::Moves { phi, start, per };
            }
        }
        Pace::None
    }

    fn pace(&self, f: &Func, t: &Turn, row: usize) -> Pace
        requires { Found f.now t.now × Wf self.now × (row < len_of f.now t.now) }
        ensures { PaceOf f.now t.now self.now row result }
    {
        let Some(phi) = t.carried(f, row) else {
            return self.pace_of_sum(f, t, row);
        };
        let Some(held) = written(t.row(f, row)) else {
            return Pace::None;
        };
        match guess(f, t, held, phi) {
            Some(per) => Pace::Starts { held, phi, per },
            None => Pace::None,
        }
    }

    pub(super) fn role_of(&mut self, f: &Func, t: &Turn, out: &mut Func, row: usize) -> Role
        requires {
            Found f.now t.now
            × Sized out.old
            × Wf self.old
            × (row < len_of f.now t.now)
            × (Whole out.old → UnderAll f.now self.old row out.old.nregs)
            × (Whole out.old → KeptTo f.now t.now self.old out.old.nregs)
        }
        ensures {
            Sized out.new
            × Gives out.old out.new (Yields f.now t.now self.old self.new out.old.nregs row result)
            × Marked f.now t.now self.old self.new row result
            × (Whole out.new → StartUnder out.new.nregs result)
        }
    {
        match self.pace(f, t, row) {
            Pace::None => self.row(f, t, out, row),
            Pace::Starts { phi, per, .. } => Role::Paced {
                phi,
                start: into_new(out, reg(phi)),
                per,
                ahead: false,
            },
            Pace::Moves { phi, start, per } => Role::Paced {
                phi,
                start: bin(out, BinOp::Add, Size::S64, start, reg(per)),
                per,
                ahead: true,
            },
            Pace::Reads { lhs, rhs } => self.lane_of(f, t, lhs, rhs),
        }
    }
}
