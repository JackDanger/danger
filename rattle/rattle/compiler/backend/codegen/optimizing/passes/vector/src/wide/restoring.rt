// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The registers that the old loop and the code after it read, as the last turn leaves them.

ghost { from Rattle.lower_build.specs.Emits use Whole };
ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.mid.types use Reg-Type as Reg };
ghost { from Rattle.mid.types use BinOp as Op };
ghost { from Rattle.vector.specs.Turns.Moment use Set };
ghost { from Rattle.vector.specs.Readers use Inner, Noted };
ghost { from Rattle.vector.specs.Turns.Roles use StartUnder, SumsFew, Wf };
ghost { from Rattle.vector.specs.Sizes use TablesSized };
ghost { from Rattle.vector.specs.Sums use SumsOk, nsums_of, tip_of };
ghost { from Rattle.vector.specs.View use Found, InTable, len_of, row_at, written_by };
ghost {
  from Rattle.vector.specs.Wide use Gets, IsTotal, Restorable, Restores, SumBelow, Totaled, word
};
ghost { from Rattle.vector_theory.specs.Guards use GivesFrom };

use crate::Tables;
use crate::body::Body;
use crate::roles::{Role, Roles, SUMS};
use crate::sums::{Held, folding};
use crate::turn::{Turn, written};
use expand::emit::{bin, bin_to};
use machine::Size;
use mid::{BinOp, Func, Inst, Reg};
use mid_func::build;
use mid_func::operand::{imm, reg, same};

/// Whether every register that is read after the loop can be given its value with no turn run.
pub fn may_leave(f: &Func, t: &Turn, tables: &Tables, holds: bool) -> bool
    requires {
        Found f.now t.now
        × TablesSized tables.now
        × Noted f.now tables.now
        × SumsFew f.now t.now tables.now.plan.roles
    }
{
    if holds {
        return true;
    }
    for row in 0..t.len() {
        if is_far(f, t, tables, row) && !tables.plan.roles.is_restored(f, t, row) {
            return false;
        }
    }
    true
}

/// Whether what the row writes is read after the turn.
fn is_far(f: &Func, t: &Turn, tables: &Tables, row: usize) -> bool
    requires {
        Found f.now t.now
        × TablesSized tables.now
        × Noted f.now tables.now
        × (row < len_of f.now t.now)
    }
    ensures {
        result ≡ false
        → (d : Reg) → written_by (row_at f.now t.now row) ≡ Option.some d
        → Inner f.now t.now d.id
    }
{
    match written(t.row(f, row)) {
        Some(dst) => !tables.is_inner(f, t, dst),
        None => false,
    }
}

/// The value of each sum after the wide loop.
pub fn totals(b: &mut Body, held: &Held) -> [Reg; SUMS]
    requires { Set b.old × SumsOk b.old held.now }
    ensures { Totaled b.old b.new held.now (nsums_of b.old) (tip_of result) }
{
    let mut totals = [b.done; SUMS];
    for nth in 0..b.p.roles.nsums {
        totals[nth] = folding::total(b, held, nth);
    }
    totals
}

/// Each sum's last value in a turn, and the register that holds it after the wide loop.
#[derive(Drop)]
pub struct Final {
    pub tips: [Reg; SUMS],
    pub totals: [Reg; SUMS],
}

/// Gives the register the sum's total, which is right if it holds the sum's tip.
fn restore_tip(f: &Func, t: &Turn, out: &mut Func, nth: usize, dst: Reg, s: &Final) -> bool
    requires { InTable f.now t.now × Sized out.old × (nth < 8) }
    ensures {
        Sized out.new
        × GivesFrom 0 out.old out.new (λ area ρ ρ'.
          ((x : ℕ) → x < out.old.nregs → x ≢ dst.id → ρ' x ≡ ρ x)
          × (result ≡ true → IsTotal f.now t.now s.now nth dst ρ (ρ' dst.id)))
    }
{
    let src = reg(s.totals[nth]);
    build::push(out, Inst::Move { dst, src });
    same(t.origin(f, reg(dst)), reg(s.tips[nth]))
}

fn restore_paced(out: &mut Func, dst: Reg, start: Reg, per: Reg, last: Reg)
    requires { Sized out.old × (Whole out.old → start.id < out.old.nregs) }
    ensures {
        Sized out.new
        × GivesFrom 0 out.old out.new (λ area ρ ρ'.
          ((x : ℕ) → x < out.old.nregs → x ≢ dst.id → ρ' x ≡ ρ x)
          × (ρ' dst.id ≡ word Op.Add (word Op.Mul (ρ last.id) (ρ per.id)) (ρ start.id)))
    }
{
    let moved = bin(out, BinOp::Mul, Size::S64, last, reg(per));
    bin_to(out, BinOp::Add, Size::S64, dst, moved, reg(start));
}

/// Gives the row's register what the turn `last` left in it, if the row has a rule.
fn restore_row(
    f: &Func,
    t: &Turn,
    roles: &Roles,
    out: &mut Func,
    role: Role,
    dst: Reg,
    s: &Final,
    last: Reg,
) -> bool
    requires {
        InTable f.now t.now
        × Sized out.old
        × SumBelow role 8
        × (Whole out.old → StartUnder out.old.nregs role)
        × Wf roles.now
    }
    ensures {
        Sized out.new
        × GivesFrom 0 out.old out.new (λ area ρ ρ'.
          ((x : ℕ) → x < out.old.nregs → x ≢ dst.id → ρ' x ≡ ρ x)
          × (result ≡ true → Gets f.now t.now s.now roles.now.nsums (ρ last.id) role dst ρ (ρ' dst.id)))
    }
{
    match role {
        Role::Step { start, by: 0 } => build::push(out, Inst::Move { dst, src: start }),
        Role::Step { start, by } => {
            let moved = bin(out, BinOp::Mul, Size::S64, last, imm(by));
            bin_to(out, BinOp::Add, Size::S64, dst, moved, start);
        }
        Role::Sum { nth, .. } => return restore_tip(f, t, out, nth, dst, s),
        Role::Lane => {
            let Some(nth) = roles.handing(dst) else {
                return false;
            };
            return restore_tip(f, t, out, nth, dst, s);
        }
        Role::Other => return false,
        Role::Paced { start, per, .. } => {
            restore_paced(out, dst, start, per, last);
            return true;
        }
    }
    true
}

/// Gives each register that is read later what the last of `turns` turns left in it.
pub fn restore(f: &Func, t: &Turn, tables: &Tables, out: &mut Func, s: &Final, turns: Reg) -> bool
    requires {
        Found f.now t.now
        × TablesSized tables.now
        × Noted f.now tables.now
        × SumsFew f.now t.now tables.now.plan.roles
        × Sized out.old
        × (Whole out.old → Restorable f.now t.now tables.now.plan.roles s.now out.old.nregs)
    }
    ensures {
        Sized out.new
        × Restores f.now t.now tables.now.plan.roles s.now turns result out.old out.new
    }
{
    let last = bin(out, BinOp::Add, Size::S64, turns, imm(u64::MAX));
    let mut ok = true;
    for row in 0..t.len() {
        if let Some(dst) = written(t.row(f, row)) {
            if is_far(f, t, tables, row) {
                ok &= restore_row(
                    f,
                    t,
                    &tables.plan.roles,
                    out,
                    tables.plan.roles.of[row],
                    dst,
                    s,
                    last,
                );
            }
        }
    }
    ok
}
