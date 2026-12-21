// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The lines that the function before or the function after runs by itself.

ghost { from Rattle.wide_low.types use Inst as Inst__ };
ghost { from Rattle.x64.types use Op-Type as Op__ };
ghost {
  from Rattle.x64_double.specs.Check use AddsLine, Did, Drops, WalkOk, Zeroing, plan_of, view_of
};
ghost { from Rattle.x64_double.specs.Terms use TermsOk, table_of };
ghost { from Rattle.x64_double_theory.specs.Doubled.Alone use Adopts };
ghost { from Rattle.x64_double_theory.specs.Doubled.Lines use word_at };
ghost { from Rattle.x64_double_theory.specs.Table use Pure };

use crate::check::Tables;
use crate::names;
use crate::names::{Terms, UNKNOWN, ZERO};
use crate::walk::{folded, lanes, long};
use machine::Vreg;
use wide_low::Loc;
use wide_x64_low::Inst;
use x64::{Long, Op, PackedOp, Whole, Xm};
use x64_halves::{Halves, Name, Seat, Value};

pub fn is_zeroing(by: Whole, first: Vreg, src: Vreg) -> bool
    ensures { Zeroing result by first src }
{
    match by {
        Whole::Packed {
            op: PackedOp::Xorps,
        } => first.n == src.n,
        _ => false,
    }
}

pub fn word(of: Halves, nth: u8) -> Name
    ensures { result ≡ word_at of nth }
{
    match nth & 3 {
        0 => of.low.low,
        1 => of.low.high,
        2 => of.high.low,
        _ => of.high.high,
    }
}

/// What an operation on registers alone makes of `a` and `b`, its sources.
pub fn pure(terms: &mut Terms, op: Op, a: Value, b: Value) -> Value
    requires { TermsOk terms.old }
    ensures { TermsOk terms.new × Pure (table_of terms.old) op a b result (table_of terms.new) }
{
    match op {
        Op::Vector { by, first, src, .. } => match src {
            Xm::Xmm { xmm } => if is_zeroing(by, first, xmm) {
                ZERO
            } else {
                terms.whole(by, a, b)
            },
            Xm::Mem { .. } => UNKNOWN,
        },
        Op::ShiftLanes { op, w, count, .. } => terms.shift(op, w, count, a),
        Op::Pshufd { order, .. } => terms.shuffle(order, a),
        _ => UNKNOWN,
    }
}

/// Takes a line of the function before, if it may run alone.
pub fn drops(tables: &mut Tables, inst: Inst) -> bool
    requires { WalkOk tables.old }
    ensures { Drops tables.old tables.new inst result }
{
    match inst {
        Inst::Nop => true,
        Inst::Move { dst, src } => match dst {
            Loc::Xmm { xmm: d } => match src {
                Loc::Xmm { xmm: s } => {
                    let value = tables.before_of(s);
                    tables.set_before(d, value);
                    true
                }
                _ => false,
            },
            _ => false,
        },
        Inst::Op { op } => drops_op(tables, op),
        _ => false,
    }
}

fn drops_op(tables: &mut Tables, op: Op) -> bool
    requires { WalkOk tables.old }
    ensures { Drops tables.old tables.new (Inst__.Op op) result }
{
    match op {
        Op::Long { op } => drops_long(tables, op),
        Op::VecLoad { dst, src } => {
            let value = tables.terms.note_load(src);
            tables.set_before(dst, value);
            true
        }
        Op::Vector {
            dst,
            first,
            src,
            ..
        } => match src {
            Xm::Xmm { xmm } => {
                let a = tables.before_of(first);
                let b = tables.before_of(xmm);
                let value = pure(&mut tables.terms, op, a, b);
                tables.set_before(dst, value);
                true
            }
            Xm::Mem { .. } => false,
        },
        Op::ShiftLanes { dst, src, .. } => {
            let a = tables.before_of(src);
            let value = pure(&mut tables.terms, op, a, UNKNOWN);
            tables.set_before(dst, value);
            true
        }
        Op::Pshufd { dst, src, .. } => {
            let a = tables.before_of(src);
            let value = pure(&mut tables.terms, op, a, UNKNOWN);
            tables.set_before(dst, value);
            true
        }
        Op::MixLanes { f, dst, first, src } => match src {
            Xm::Xmm { xmm } => {
                let a = tables.before_of(first);
                let b = tables.before_of(xmm);
                let c = tables.before_of(dst);
                let value = tables.terms.fused(f, a, b, c);
                tables.set_before(dst, value);
                true
            }
            Xm::Mem { .. } => false,
        },
        _ => false,
    }
}

/// The lines on 256 bits that selection writes: an insert above a register, and a lane repeated.
fn drops_long(tables: &mut Tables, op: Long) -> bool
    requires { WalkOk tables.old }
    ensures { Drops tables.old tables.new (Inst__.Op (Op__.Long op)) result }
{
    match op {
        Long::Insert {
            dst,
            first,
            src,
            high,
        } => {
            if !high {
                return false;
            }
            let low = tables.before_of(first);
            let high = tables.before_of(src);
            tables.set_both_before(dst, low, high);
            true
        }
        Long::Broadcast { w, dst, src } => match lanes::broadcast_of(tables, true, w, src) {
            Some(v) => {
                tables.set_before(dst, v);
                true
            }
            None => false,
        },
        _ => false,
    }
}

/// Takes a line of the function after, if it may run alone.
pub fn adds(tables: &mut Tables, inst: Inst) -> bool
    requires { WalkOk tables.old }
    ensures { AddsLine tables.old tables.new inst result }
{
    match inst {
        Inst::Nop => true,
        Inst::Havoc { dst } => match dst {
            Loc::Xmm { xmm } => {
                let value = tables.terms.given();
                tables.set_after(xmm, value, UNKNOWN);
                true
            }
            _ => false,
        },
        Inst::Move { dst, src } => match dst {
            Loc::Xmm { xmm: d } => match src {
                Loc::Xmm { xmm: s } => {
                    let value = tables.after_of(s);
                    tables.set_after(d, value.low, value.high);
                    true
                }
                _ => false,
            },
            _ => false,
        },
        Inst::Op { op } => adds_op(tables, op),
        _ => false,
    }
}

fn adds_op(tables: &mut Tables, op: Op) -> bool
    requires { WalkOk tables.old }
    ensures { AddsLine tables.old tables.new (Inst__.Op op) result }
{
    match op {
        Op::Long { op } => long::adds_long(tables, op),
        Op::VecLoad { dst, src } => match tables.terms.loaded(src) {
            Some(value) => {
                tables.set_after(dst, value, UNKNOWN);
                true
            }
            None => false,
        },
        Op::Vector {
            by,
            dst,
            first,
            src,
        } => match src {
            Xm::Xmm { xmm } => {
                let a = tables.after_of(first).low;
                let b = tables.after_of(xmm).low;
                let value = pure(&mut tables.terms, op, a, b);
                tables.set_after(dst, value, UNKNOWN);
                true
            }
            Xm::Mem { mem } => folded::vector(tables, by, dst, first, mem),
        },
        Op::ShiftLanes { dst, src, .. } => {
            let a = tables.after_of(src).low;
            let value = pure(&mut tables.terms, op, a, UNKNOWN);
            tables.set_after(dst, value, UNKNOWN);
            true
        }
        Op::Pshufd { dst, src, .. } => {
            let a = tables.after_of(src).low;
            let value = pure(&mut tables.terms, op, a, UNKNOWN);
            tables.set_after(dst, value, UNKNOWN);
            true
        }
        Op::MixLanes { f, dst, first, src } => match src {
            Xm::Xmm { xmm } => {
                let a = tables.after_of(first).low;
                let b = tables.after_of(xmm).low;
                let c = tables.after_of(dst).low;
                let value = tables.terms.fused(f, a, b, c);
                tables.set_after(dst, value, UNKNOWN);
                true
            }
            Xm::Mem { .. } => false,
        },
        _ => false,
    }
}

/// A havoc of the function before takes what stands in the register's seat.
pub fn adopt(tables: &mut Tables, x: Vreg)
    requires { WalkOk tables.old }
    ensures {
        Did tables.old tables.new (
          (x.n < tables.old.nold)
          × Adopts (plan_of tables.old) (view_of tables.old) x.n (view_of tables.new))
    }
{
    if x.n >= tables.nold {
        tables.bad = true;
        return;
    }
    let there = tables.seated(x);
    // `same` is false of an unknown value, so this asks whether `there` is known.
    if names::same(there, there) {
        return tables.set_before(x, there);
    }
    let value = tables.terms.given();
    tables.set_before(x, value);
    match tables.seats.of[x.n as usize] {
        Seat::High { low } => {
            let old = tables.after_of(Vreg { n: low });
            tables.set_after(Vreg { n: low }, old.low, value);
        }
        _ => {
            let old = tables.after_of(x);
            tables.set_after(x, value, old.high);
        }
    }
}
