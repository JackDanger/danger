// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The rows that load from a place that stays: what each reads is loaded before the tests.

ghost { from Rattle.lower_build.specs.Emits use Whole };
ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.mid.types use Reg-Type as Reg };
ghost {
  from Rattle.simplify_theory.specs.Uses use
    All, OfReg, base as base_operand, index as index_operand, of_addr
};
ghost { from Rattle.vector.specs.Turns.Roles use KeptTo, Loaded, Stuck, Wf, held_at };
ghost { from Rattle.vector.specs.View use Found, InTable, rows_of };
ghost { from Rattle.vector_theory.specs.Guards use Tries };
ghost { from Rattle.vector_theory.specs.Turns use Unwritten };

use crate::roles::Roles;
use crate::turn::{ROWS, Turn};
use mid::{Addr, Base, Func, Index, Inst, Reg};
use mid_func::build;

/// Whether no row writes the register.
fn reg_stays(f: &Func, t: &Turn, r: Reg) -> bool
    requires { InTable f.now t.now }
    ensures {
        (result ≡ true → Unwritten (rows_of f.now t.now) r.id)
        × (Unwritten (rows_of f.now t.now) r.id → result ≡ true)
    }
{
    match t.writer(f, r) {
        Some(_) => false,
        None => true,
    }
}

fn base_stays(f: &Func, t: &Turn, base: Base) -> bool
    requires { InTable f.now t.now }
    ensures {
        (result ≡ true → OfReg (Unwritten (rows_of f.now t.now)) (base_operand base))
        × (OfReg (Unwritten (rows_of f.now t.now)) (base_operand base) → result ≡ true)
    }
{
    match base {
        Base::Reg { reg } => reg_stays(f, t, reg),
        Base::Area => true,
    }
}

fn index_stays(f: &Func, t: &Turn, index: Index) -> bool
    requires { InTable f.now t.now }
    ensures {
        (result ≡ true → OfReg (Unwritten (rows_of f.now t.now)) (index_operand index))
        × (OfReg (Unwritten (rows_of f.now t.now)) (index_operand index) → result ≡ true)
    }
{
    match index {
        Index::Scaled { reg, .. } => reg_stays(f, t, reg),
        Index::None => true,
    }
}

/// Whether no row writes what the address reads.
pub fn stays(f: &Func, t: &Turn, addr: Addr) -> bool
    requires { InTable f.now t.now }
    ensures {
        (result ≡ true → All (OfReg (Unwritten (rows_of f.now t.now))) (of_addr addr []))
        × (All (OfReg (Unwritten (rows_of f.now t.now))) (of_addr addr []) → result ≡ true)
    }
{
    base_stays(f, t, addr.base) && index_stays(f, t, addr.index)
}

fn clear_held(r: &mut Roles)
    requires { Wf r.old }
    ensures { Wf r.new × ((u : ℕ) (h : Reg) → held_at r.new u ≡ Option.some h → ⊥) }
{
    for row in 0..ROWS {
        r.held[row] = None;
    }
}

/// Loads what each row reads from a place that stays, an address that no row moves. The source's
/// first turn reads the same bytes, so an early load is stuck only where that turn is. With `holds`
/// no row is kept: a copy that holds cells loads them itself.
pub fn keep_loads(r: &mut Roles, f: &Func, t: &Turn, out: &mut Func, holds: bool)
    requires {
        Found f.now t.now × Sized out.old × Wf r.old × (Whole out.old → f.now.nregs ≤ out.old.nregs)
    }
    ensures {
        Sized out.new
        × Wf r.new
        × (Whole out.new → KeptTo f.now t.now r.new out.new.nregs)
        × Tries out.old out.new (Stuck f.now t.now r.new) (Loaded f.now t.now r.new)
        × (holds ≡ true → (u : ℕ) (h : Reg) → held_at r.new u ≡ Option.some h → ⊥)
    }
{
    clear_held(r);
    if holds {
        return;
    }
    let row_end = t.len();
    for row in 0..row_end {
        if let Inst::Load { w, dst, addr } = t.row(f, row) {
            if stays(f, t, addr) {
                let held = build::fresh(out, f.classes[dst.id as usize]);
                build::push(out, Inst::Load { w, dst: held, addr });
                r.held[row] = Some(held);
            }
        }
    }
    let _kept = row_end; // The loop's invariant reads this.
}
