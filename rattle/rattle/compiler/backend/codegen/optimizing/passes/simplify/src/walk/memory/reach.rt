// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which bytes an access may touch, by what is known of its index.

ghost { from Rattle.simplify.specs.Walk.Storing use InOrder, Reaches, StayApart };
ghost { from Rattle.simplify.specs.Walk.Table use IsIndexed };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::walk::memory::address::factor;
use crate::walk::tables::values::Values;
use machine::Width;
use mid::{Addr, Index};
use mid_func::operand::{reg, same_base};
use support::word;

/// Distances from the base plus the displacement: the first byte, and the one past the last.
#[derive(Clone, Copy)]
struct Reach {
    from: u64,
    to: u64,
}

/// Below this both distances stay under 2^32.
const INDEX_LIMIT: u64 = u32::MAX as u64 / 8;

fn reach_of(v: &Values, w: Width, index: Index) -> Option<Reach>
    requires { IsIndexed index }
    ensures { Reaches v.now w index result }
{
    let bytes = word::bytes(w) as u64;
    let Index::Scaled { reg: index, scale } = index else {
        return Some(Reach { from: 0, to: bytes });
    };
    let known = v.known_of(reg(index));
    if known.lo > known.hi || known.hi >= INDEX_LIMIT {
        return None;
    }
    Some(Reach {
        from: known.lo * factor(scale),
        to: known.hi * factor(scale) + bytes,
    })
}

fn in_order(disp: i32, to: u64, next: i32, from: u64) -> bool
    requires { (to < 2 ^ 32) × (from < 2 ^ 32) }
    ensures { T result → InOrder disp to next from }
{
    disp as i64 + to as i64 <= next as i64 + from as i64
}

/// Whether two accesses from one base surely share no byte, as a field and an item of the array
/// beside it.
pub fn stay_apart(v: &Values, w: Width, a: Addr, x: Width, b: Addr) -> bool
    requires { IsIndexed a.index × IsIndexed b.index }
    ensures { T result → StayApart v.now w a x b }
{
    if !same_base(a.base, b.base) {
        return false;
    }
    let Some(one) = reach_of(v, w, a.index) else {
        return false;
    };
    let Some(other) = reach_of(v, x, b.index) else {
        return false;
    };
    in_order(a.disp, one.to, b.disp, other.from) || in_order(b.disp, other.to, a.disp, one.from)
}
