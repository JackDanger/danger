// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An operation on one word as a line, and a word held below a number.

ghost { from Rattle.mid.types use Operand };
ghost { from Rattle.simplify.specs.Walk.Conditions use at_most };
ghost {
  from Rattle.simplify.specs.Walk.Told use Aimed, Holding, Live, Valued, WalkOk, out_of, word_of
};
ghost { from Rattle.simplify.types use walk-state-Dest as Dest };
ghost { from Rattle.walk_rules.specs.Lemmas.Arms.Kit use Un as Un_ };

use crate::values::known;
use crate::walk::deciding::picked;
use crate::walk::state::{Dest, Walk};
use crate::walk::tables::value_table::Expr;
use machine::{Size, Width};
use mid::{Cond, Operand, Reg, Test, UnOp};
use mid_func::operand::{imm, reg};

/// The operation as one line.
pub fn un(w: &mut Walk, dest: Dest, op: UnOp, s: Size, src: Reg) -> Operand
    requires { WalkOk w.old × Aimed (out_of w.old) dest × Live (out_of w.old) (Operand.Reg src) }
    ensures {
        Valued w.old w.new dest
          (Holding (Operand.Reg src))
          (word_of (Un_ s op (Operand.Reg src)))
          result
    }
{
    let k = known::un(op, s, w.t.values.known_of(reg(src)));
    w.value(dest, Expr::Un { op, s, src }, k)
}

/// The operand where its low 32 bits are below `n`, and else `n`.
pub fn at_most(w: &mut Walk, a: Operand, n: u64) -> Operand
    requires { WalkOk w.old × Live (out_of w.old) a × (n < 2 ^ 32) }
    ensures { Valued w.old w.new Dest.Fresh (Holding a) (word_of (at_most a n)) result }
{
    let below = Test::Int {
        cond: Cond::Ult,
        w: Width::W32,
        lhs: a,
        rhs: imm(n),
    };
    picked::choose(w, below, a, imm(n))
}
