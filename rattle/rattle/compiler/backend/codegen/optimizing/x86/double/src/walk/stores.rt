// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Constants that both functions write, and stores of two halves.

ghost { from Rattle.x64_double.specs.Check use SameConst, StoredBy, StoresOk, WalkOk, view_of };

use crate::check::Tables;
use crate::{follows, names};
use machine::{Reg, Vreg};
use wide_x64_low::Inst;
use x64::{Long, Mem, Op};

/// A constant and the register that it goes to.
#[derive(Clone, Copy)]
pub struct Constant {
    pub reg: Reg,
    pub bits: u64,
}

pub fn same_const(first: Inst, second: Inst) -> Option<Constant>
    ensures { SameConst first second result }
{
    let Inst::Op {
        op: Op::Const { dst, value },
    } = first
    else {
        return None;
    };
    let Inst::Op {
        op: Op::Const {
            dst: dst2,
            value: value2,
        },
    } = second
    else {
        return None;
    };
    if dst.n == dst2.n && value == value2 {
        Some(Constant {
            reg: dst,
            bits: value,
        })
    } else {
        None
    }
}

/// Whether the two stores are the halves of the store of `both`.
fn stored(
    tables: &Tables,
    at: Mem,
    upper: Mem,
    src: Vreg,
    src2: Vreg,
    whole: Mem,
    both: Vreg,
) -> bool
    requires { WalkOk tables.now }
    ensures { StoredBy (view_of tables.now) at upper src src2 whole both result }
{
    let a = tables.before_of(src);
    let b = tables.before_of(src2);
    let pair = tables.after_of(both);
    if !x64_support::same_mem(at, whole) {
        return false;
    }
    if !follows(at, upper) {
        return false;
    }
    if !names::same(a, pair.low) {
        return false;
    }
    names::same(b, pair.high)
}

/// Whether the two stores of the function before are the one of the function after.
pub fn stores(tables: &Tables, first: Inst, second: Inst, after: Inst) -> bool
    requires { WalkOk tables.now }
    ensures { StoresOk (view_of tables.now) first second after result }
{
    let Inst::Op {
        op: Op::VecStore { dst, src },
    } = first
    else {
        return false;
    };
    let Inst::Op {
        op: Op::VecStore {
            dst: upper,
            src: src2,
        },
    } = second
    else {
        return false;
    };
    let Inst::Op {
        op: Op::Long {
            op: Long::Store { dst: at, src: both },
        },
    } = after
    else {
        return false;
    };
    stored(tables, dst, upper, src, src2, at, both)
}
