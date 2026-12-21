// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Divisions that stay lines, and the rows that later ones share.

ghost { from Rattle.mid.types use Inst };
ghost { from Rattle.simplify.specs.Walk.Known use Ordered, k_of };
ghost { from Rattle.simplify.specs.Walk.Reading use DivEmitted, DivKnown };
ghost {
  from Rattle.simplify.specs.Walk.Told use
    Aimed, Both as Both_, Live, Valued, WalkOk, inst_word, no_reg, out_of
};

use crate::values::known::Known;
use crate::walk::arith::bin;
use crate::walk::divide::quotient_for;
use crate::walk::state::{Dest, Walk, held};
use crate::walk::tables::value_table::Key;
use machine::Size;
use mid::{BinOp, DivOp, Inst, Operand};

/// Writes the division as an instruction.
pub fn emit(
    w: &mut Walk,
    dest: Dest,
    op: DivOp,
    s: Size,
    a: Operand,
    b: Operand,
    k: Known,
) -> Operand
    requires {
        WalkOk w.old
        × Aimed (out_of w.old) dest
        × Live (out_of w.old) a
        × Live (out_of w.old) b
        × Ordered (k_of k)
    }
    ensures { DivEmitted w.old w.new dest op s a b k result }
{
    let dst = w.target(dest);
    let inst = Inst::Div {
        op,
        s,
        dst,
        lhs: a,
        rhs: b,
    };
    w.define(inst, dst, k)
}

/// The value of a row for the division by a number, or the instruction and a new row.
pub fn by_number(
    w: &mut Walk,
    dest: Dest,
    op: DivOp,
    s: Size,
    a: Operand,
    b: Operand,
    k: Known,
) -> Operand
    requires {
        WalkOk w.old
        × Aimed (out_of w.old) dest
        × Live (out_of w.old) a
        × Live (out_of w.old) b
        × Ordered (k_of k)
        × DivKnown w.old op s a b k
    }
    ensures { Valued w.old w.new dest (Both_ a b) (inst_word (Inst.Div op s no_reg a b)) result }
{
    let key = Key::Divided {
        op,
        s,
        lhs: a,
        rhs: b,
    };
    if let Some(value) = w.t.table.find(&w.analyses.dom, &key, w.block) {
        return value;
    }
    let value = emit(w, dest, op, s, a, b, k);
    w.remember(key, value);
    value
}

/// The value of a row for the division, a remainder from the row of its quotient, or the
/// instruction and a new row.
pub fn numbered(
    w: &mut Walk,
    dest: Dest,
    op: DivOp,
    s: Size,
    a: Operand,
    b: Operand,
    k: Known,
) -> Operand
    requires {
        WalkOk w.old
        × Aimed (out_of w.old) dest
        × Live (out_of w.old) a
        × Live (out_of w.old) b
        × Ordered (k_of k)
        × DivKnown w.old op s a b k
    }
    ensures { Valued w.old w.new dest (Both_ a b) (inst_word (Inst.Div op s no_reg a b)) result }
{
    let key = Key::Divided {
        op,
        s,
        lhs: a,
        rhs: b,
    };
    if let Some(value) = w.t.table.find(&w.analyses.dom, &key, w.block) {
        return value;
    }
    if let Some(by) = quotient_for(op) {
        let quotient_key = Key::Divided {
            op: by,
            s,
            lhs: a,
            rhs: b,
        };
        if let Some(q) = w.t.table.find(&w.analyses.dom, &quotient_key, w.block) {
            let whole = bin(w, Dest::Fresh, BinOp::Mul, s, q, b);
            return bin(w, dest, BinOp::Sub, s, a, whole);
        }
    }
    let rhs = held(w, b);
    let value = emit(w, dest, op, s, a, rhs, k);
    w.remember(key, value);
    value
}
