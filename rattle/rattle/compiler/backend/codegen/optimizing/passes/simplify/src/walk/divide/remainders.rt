// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a quotient leaves, written as `whole - whole / by * by`.

ghost { from Rattle.simplify.specs.Rules.Near use TakenFrom };
ghost {
  from Rattle.simplify.specs.Walk.Told use
    Aimed, Both as Both_, Live, Valued, WalkOk, out_of, word_of
};
ghost { from Rattle.walk_rules.specs.Lemmas.Arms.Kit use On };

use crate::values::known;
use crate::walk::deciding::matches;
use crate::walk::state::{Dest, Walk};
use crate::walk::tables::value_table::Key;
use crate::walk::tables::values::def;
use machine::Size;
use mid::{BinOp, DivOp, Inst, Operand};
use mid_func::operand::{imm, same};

/// The number, if `product` is that many times the quotient of `whole` by it.
fn divisor(w: &Walk, s: Size, whole: Operand, product: Operand) -> Option<u64>
    requires { WalkOk w.now × Live (out_of w.now) product }
    ensures { TakenFrom w.now s whole product result }
{
    let Inst::Bin {
        op: BinOp::Mul,
        s: size,
        lhs,
        rhs: Operand::Imm { bits },
        ..
    } = def(w.out, &w.t.values, product)
    else {
        return None;
    };
    if size != s || bits == 0 {
        return None;
    }
    let key = Key::Divided {
        op: DivOp::Div,
        s,
        lhs: whole,
        rhs: imm(bits),
    };
    let quotient = w.t.table.find(&w.analyses.dom, &key, w.block)?;
    if same(quotient, lhs) {
        Some(bits)
    } else {
        None
    }
}

/// The operation, which stays below the divisor where it takes such a product away.
pub fn bounded(w: &mut Walk, dest: Dest, op: BinOp, s: Size, a: Operand, b: Operand) -> Operand
    requires {
        WalkOk w.old × Aimed (out_of w.old) dest × Live (out_of w.old) a × Live (out_of w.old) b
    }
    ensures { Valued w.old w.new dest (Both_ a b) (word_of (On s op a b)) result }
{
    if op != BinOp::Sub {
        return matches::of_tests(w, dest, op, s, a, b);
    }
    let Some(by) = divisor(w, s, a, b) else {
        return matches::of_tests(w, dest, op, s, a, b);
    };
    let rest = matches::of_tests(w, dest, op, s, a, b);
    w.narrow(rest, known::range(0, by - 1));
    rest
}
