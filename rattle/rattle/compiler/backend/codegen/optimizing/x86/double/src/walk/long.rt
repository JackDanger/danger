// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The lines on both halves that the function after runs by itself.

ghost { from Rattle.wide_low.types use Inst as Inst__ };
ghost { from Rattle.x64.types use Op-Type as Op__ };
ghost {
  from Rattle.x64_double.specs.Check use
    AddsLine, Did, Eached, Extended, LongFound, WalkOk, Widened, plan_of, view_of
};

use crate::check::Tables;
use crate::names::UNKNOWN;
use crate::next_half;
use crate::walk::alone::{pure, word};
use crate::walk::{folded, lanes};
use machine::{Vreg, Width};
use x64::{Long, Mem, Op, Whole, Xm};
use x64_halves::{Halves, Name, Value};

/// The 256 bits at the address, if the function before has read both halves.
pub fn loaded_long(tables: &Tables, at: Mem) -> Option<Halves>
    requires { WalkOk tables.now }
    ensures { LongFound (view_of tables.now).table at result }
{
    match next_half(at) {
        Some(upper) => match tables.terms.loaded(at) {
            Some(low) => match tables.terms.loaded(upper) {
                Some(high) => Some(Halves { low, high }),
                None => None,
            },
            None => None,
        },
        None => None,
    }
}

/// The operation on 128 bits, on each half.
fn on_each(tables: &mut Tables, op: Op, dst: Vreg, a: Vreg, b: Vreg)
    requires { WalkOk tables.old }
    ensures {
        Did tables.old tables.new
          (Eached (plan_of tables.old) (view_of tables.old) op dst.n a.n b.n (view_of tables.new))
    }
{
    let a = tables.after_of(a);
    let b = tables.after_of(b);
    let low = pure(&mut tables.terms, op, a.low, b.low);
    let high = pure(&mut tables.terms, op, a.high, b.high);
    tables.set_after(dst, low, high);
}

/// The lanes of `of` at twice the width.
pub fn widen(tables: &mut Tables, from: Width, dst: Vreg, of: Value)
    requires { WalkOk tables.old }
    ensures {
        Did tables.old tables.new
          (Widened (plan_of tables.old) (view_of tables.old) from dst.n of (view_of tables.new))
    }
{
    let low = tables.terms.zip(from, of.low, Name::Zero);
    let high = tables.terms.zip(from, of.high, Name::Zero);
    tables.set_after(dst, low, high);
}

/// What the widening `by` makes of each word of `of`.
pub fn extend(tables: &mut Tables, by: Whole, dst: Vreg, of: Value)
    requires { WalkOk tables.old }
    ensures {
        Did tables.old tables.new
          (Extended (plan_of tables.old) (view_of tables.old) by dst.n of (view_of tables.new))
    }
{
    let low = tables.terms.extend(by, of.low);
    let high = tables.terms.extend(by, of.high);
    tables.set_after(dst, low, high);
}

pub fn adds_long(tables: &mut Tables, op: Long) -> bool
    requires { WalkOk tables.old }
    ensures { AddsLine tables.old tables.new (Inst__.Op (Op__.Long op)) result }
{
    match op {
        Long::Vector {
            by,
            dst,
            first,
            src,
        } => match src {
            Xm::Xmm { xmm } => {
                on_each(
                    tables,
                    Op::Vector {
                        by,
                        dst,
                        first,
                        src,
                    },
                    dst,
                    first,
                    xmm,
                );
                true
            }
            Xm::Mem { mem } => folded::long_vector(tables, by, dst, first, mem),
        },
        Long::Shift {
            op,
            w,
            dst,
            src,
            count,
        } => {
            on_each(
                tables,
                Op::ShiftLanes {
                    op,
                    w,
                    dst,
                    src,
                    count,
                },
                dst,
                src,
                src,
            );
            true
        }
        Long::Pshufd { dst, src, order } => {
            on_each(tables, Op::Pshufd { dst, src, order }, dst, src, src);
            true
        }
        Long::Load { dst, src } => match loaded_long(tables, src) {
            Some(both) => {
                tables.set_after(dst, both.low, both.high);
                true
            }
            None => false,
        },
        Long::Insert {
            dst,
            first,
            src,
            high,
        } => {
            let old = tables.after_of(first);
            let new = tables.after_of(src).low;
            if high {
                tables.set_after(dst, old.low, new);
            } else {
                tables.set_after(dst, new, old.high);
            }
            true
        }
        Long::Extract { dst, src } => {
            let high = tables.after_of(src).high;
            tables.set_after(dst, high, UNKNOWN);
            true
        }
        Long::Vpermq { dst, src, order } => {
            let of = tables.after_of(src);
            let low = Value {
                low: word(of, order),
                high: word(of, order >> 2),
            };
            let high = Value {
                low: word(of, order >> 4),
                high: word(of, order >> 6),
            };
            tables.set_after(dst, low, high);
            true
        }
        Long::WidenFloats { ints, dst, src } => match src {
            Xm::Xmm { xmm } => {
                let of = tables.after_of(xmm).low;
                let op = x64_support::to_doubles(ints);
                extend(tables, Whole::Packed { op }, dst, of);
                true
            }
            Xm::Mem { .. } => false,
        },
        Long::Widen {
            signed,
            from,
            dst,
            src,
        } => match src {
            Xm::Xmm { xmm } => {
                let of = tables.after_of(xmm).low;
                if signed {
                    let op = x64::LaneOp::Extend;
                    extend(tables, Whole::Lanes { op, w: from }, dst, of);
                } else {
                    widen(tables, from, dst, of);
                }
                true
            }
            Xm::Mem { mem } => folded::long_widen(tables, signed, from, dst, mem),
        },
        Long::Broadcast { w, dst, src } => match lanes::broadcast_of(tables, false, w, src) {
            Some(v) => {
                tables.set_after(dst, v, v);
                true
            }
            None => false,
        },
        Long::Grow {
            signed,
            from,
            to,
            dst,
            src,
        } => {
            let of = tables.after_of(src).low;
            match lanes::grows(&mut tables.terms, signed, from, to, of.low) {
                Some(both) => {
                    tables.set_after(dst, both.low, both.high);
                    true
                }
                None => false,
            }
        }
        Long::Mix { f, dst, first, src } => match src {
            Xm::Xmm { xmm } => {
                let a = tables.after_of(first);
                let b = tables.after_of(xmm);
                let c = tables.after_of(dst);
                let low = tables.terms.fused(f, a.low, b.low, c.low);
                let high = tables.terms.fused(f, a.high, b.high, c.high);
                tables.set_after(dst, low, high);
                true
            }
            Xm::Mem { mem } => folded::long_fma(tables, f, dst, first, mem),
        },
        _ => false,
    }
}
