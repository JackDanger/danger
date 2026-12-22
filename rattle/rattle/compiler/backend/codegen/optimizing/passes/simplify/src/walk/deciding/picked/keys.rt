// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An order of two keys: where the first keys differ their order decides, and else a flag does.
//! That is one test, `low < high + flag`, where the sum does not wrap.

ghost {
  from Rattle.simplify.specs.Rules.Ways use KeysHas, KeysLive, KeysOf, OrderedBy, ordered_word
};
ghost { from Rattle.simplify.specs.Walk.Conditions use LiveTest };
ghost {
  from Rattle.simplify.specs.Walk.Told use Aimed, Live, Valued, WalkOk, out_of, values_of, word_of
};

use crate::values::known;
use crate::walk::arith;
use crate::walk::state::{Dest, Stage, Walk};
use crate::walk::tables::values::def;
use machine::{Size, Width};
use mid::{BinOp, Cond, Inst, Operand, Test};
use mid_func::operand::same_pair;

/// The select gives 1 where the low `w` bits of `low` are below those of `high`, `tie` where they
/// are equal, and else 0.
#[derive(Clone, Copy)]
pub struct Keys {
    w: Width,
    low: Operand,
    high: Operand,
    tie: Operand,
}

/// The keys that the flag `apart` orders, if they are `a` and `b` at this width.
fn keys_of(
    w: &Walk,
    width: Width,
    a: Operand,
    b: Operand,
    apart: Operand,
    tie: Operand,
) -> Option<Keys>
    requires { WalkOk w.now × Live (out_of w.now) apart }
    ensures { KeysOf (out_of w.now) (values_of w.now) width a b apart tie result }
{
    let Inst::Set {
        test: Test::Int {
            cond,
            w: compared,
            lhs,
            rhs,
        },
        ..
    } = def(w.out, &w.t.values, apart)
    else {
        return None;
    };
    if compared != width || !same_pair(lhs, rhs, a, b) {
        return None;
    }
    let (low, high) = match cond {
        Cond::Ult | Cond::Ule => (lhs, rhs),
        Cond::Ugt | Cond::Uge => (rhs, lhs),
        _ => return None,
    };
    Some(Keys {
        w: width,
        low,
        high,
        tie,
    })
}

/// The keys of such a select. Only the last walk asks, since earlier rules read the select.
pub fn ordered_by(w: &Walk, test: Test, yes: Operand, no: Operand) -> Option<Keys>
    requires {
        WalkOk w.now
        × LiveTest (out_of w.now) test
        × Live (out_of w.now) yes
        × Live (out_of w.now) no
    }
    ensures { OrderedBy (out_of w.now) (values_of w.now) test yes no result }
{
    let Test::Int {
        cond,
        w: width,
        lhs,
        rhs,
    } = test
    else {
        return None;
    };
    let (apart, tie) = match cond {
        Cond::Ne => (yes, no),
        Cond::Eq => (no, yes),
        _ => return None,
    };
    if w.stage != Stage::Last || w.t.values.known_of(tie).hi != 1 {
        return None;
    }
    let keys = keys_of(w, width, lhs, rhs, apart, tie)?;
    let most = known::low(width, w.t.values.known_of(keys.high)).hi;
    if most == u64::MAX { None } else { Some(keys) }
}

pub fn below(w: &mut Walk, dest: Dest, keys: Keys) -> Operand
    requires { WalkOk w.old × Aimed (out_of w.old) dest × KeysLive (out_of w.old) keys }
    ensures { Valued w.old w.new dest (KeysHas keys) (word_of (ordered_word keys)) result }
{
    let lhs = arith::zext(w, Dest::Fresh, keys.w, keys.low);
    let high = arith::zext(w, Dest::Fresh, keys.w, keys.high);
    let rhs = arith::bin(w, Dest::Fresh, BinOp::Add, Size::S64, high, keys.tie);
    let test = Test::Int {
        cond: Cond::Ult,
        w: Width::W64,
        lhs,
        rhs,
    };
    arith::set(w, dest, test)
}
