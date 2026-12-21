// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The lines of the function after that read memory which the function before has loaded.

ghost { from Rattle.wide_low.types use Inst as Inst__ };
ghost { from Rattle.x64.types use Op-Type as Op__, Xm as Xm__, vector-Long as Long__ };
ghost { from Rattle.x64_double.specs.Check use AddsLine, WalkOk };

use crate::check::Tables;
use crate::names::UNKNOWN;
use crate::walk::long::{extend, loaded_long, widen};
use machine::{Vreg, Width};
use x64::{LaneOp, Mem, Mix, Whole};

pub fn vector(tables: &mut Tables, by: Whole, dst: Vreg, first: Vreg, mem: Mem) -> bool
    requires { WalkOk tables.old }
    ensures {
        AddsLine tables.old tables.new (Inst__.Op (Op__.Vector by dst first (Xm__.Mem mem))) result
    }
{
    let Some(b) = tables.terms.loaded(mem) else {
        return false;
    };
    let a = tables.after_of(first).low;
    let value = tables.terms.whole(by, a, b);
    tables.set_after(dst, value, UNKNOWN);
    true
}

pub fn long_vector(tables: &mut Tables, by: Whole, dst: Vreg, first: Vreg, mem: Mem) -> bool
    requires { WalkOk tables.old }
    ensures {
        AddsLine tables.old tables.new
          (Inst__.Op (Op__.Long (Long__.Vector by dst first (Xm__.Mem mem))))
          result
    }
{
    let Some(b) = loaded_long(tables, mem) else {
        return false;
    };
    let a = tables.after_of(first);
    let low = tables.terms.whole(by, a.low, b.low);
    let high = tables.terms.whole(by, a.high, b.high);
    tables.set_after(dst, low, high);
    true
}

pub fn long_fma(tables: &mut Tables, f: Mix, dst: Vreg, first: Vreg, mem: Mem) -> bool
    requires { WalkOk tables.old }
    ensures {
        AddsLine tables.old tables.new
          (Inst__.Op (Op__.Long (Long__.Mix f dst first (Xm__.Mem mem))))
          result
    }
{
    let Some(b) = loaded_long(tables, mem) else {
        return false;
    };
    let a = tables.after_of(first);
    let c = tables.after_of(dst);
    let low = tables.terms.fused(f, a.low, b.low, c.low);
    let high = tables.terms.fused(f, a.high, b.high, c.high);
    tables.set_after(dst, low, high);
    true
}

pub fn long_widen(tables: &mut Tables, signed: bool, from: Width, dst: Vreg, mem: Mem) -> bool
    requires { WalkOk tables.old }
    ensures {
        AddsLine tables.old tables.new
          (Inst__.Op (Op__.Long (Long__.Widen signed from dst (Xm__.Mem mem))))
          result
    }
{
    let Some(of) = tables.terms.loaded(mem) else {
        return false;
    };
    if signed {
        let op = LaneOp::Extend;
        extend(tables, Whole::Lanes { op, w: from }, dst, of);
    } else {
        widen(tables, from, dst, of);
    }
    true
}
