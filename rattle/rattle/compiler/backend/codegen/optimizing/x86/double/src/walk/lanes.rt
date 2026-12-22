// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a walk makes of lines that repeat a lane or widen by several steps.

ghost {
  from Rattle.x64_double.specs.Check use GrowsIs, LaneIs, MiddleOf, SpreadBy, SpreadIs, WalkOk
};
ghost { from Rattle.x64_double.specs.Terms use TermsOk, table_of };
ghost { from Rattle.x64_double_theory.specs.Doubled.Lines use GrowStep };

use crate::check::Tables;
use crate::names;
use crate::names::{LOW_TWICE, Terms};
use machine::Width;
use x64::{Lane, LaneOp, Mem, Whole};
use x64_halves::{Halves, Name, Value};

/// The low lane of what a register holds, in each lane of a half.
fn from_lane(terms: &mut Terms, w: Width, a: Value) -> Option<Value>
    requires { TermsOk terms.old }
    ensures { TermsOk terms.new × LaneIs terms.old terms.new a w result }
{
    match w {
        Width::W32 => Some(terms.shuffle(0, a)),
        Width::W64 => {
            if let Name::Repeat { bits } = a.low {
                return Some(names::twice(bits));
            }
            Some(terms.shuffle(LOW_TWICE, a))
        }
        _ => Some(terms.whole(Whole::Spread { w }, a, a)),
    }
}

/// The row of the lane in memory. With `first` the row may be new.
fn from_row(first: bool, terms: &mut Terms, w: Width, src: Mem) -> Option<Value>
    requires { TermsOk terms.old }
    ensures { TermsOk terms.new × SpreadIs terms.old terms.new first w src result }
{
    if let Some(value) = terms.broadcast(w, src) {
        return Some(value);
    }
    if first {
        Some(terms.note_broadcast(w, src))
    } else {
        None
    }
}

/// One step of a widening of a name.
fn step(terms: &mut Terms, signed: bool, from: Width, a: Name) -> Value
    requires { TermsOk terms.old }
    ensures {
        TermsOk terms.new × GrowStep (table_of terms.old) signed from a result (table_of terms.new)
    }
{
    if signed {
        let op = LaneOp::Extend;
        terms.extend(Whole::Lanes { op, w: from }, a)
    } else {
        terms.zip(from, a, Name::Zero)
    }
}

/// The width between two of a widening by four.
fn middle_of(from: Width, to: Width) -> Option<Width>
    ensures { MiddleOf from to result }
{
    match from {
        Width::W8 => match to {
            Width::W32 => Some(Width::W16),
            _ => None,
        },
        Width::W16 => match to {
            Width::W64 => Some(Width::W32),
            _ => None,
        },
        _ => None,
    }
}

/// Both halves of a widening of several steps, by the steps.
pub fn grows(terms: &mut Terms, signed: bool, from: Width, to: Width, a: Name) -> Option<Halves>
    requires { TermsOk terms.old }
    ensures { TermsOk terms.new × GrowsIs terms.old terms.new signed from to a result }
{
    let Some(middle) = middle_of(from, to) else {
        return None;
    };
    let p = step(terms, signed, from, a);
    let low = step(terms, signed, middle, p.low);
    let high = step(terms, signed, middle, p.high);
    Some(Halves { low, high })
}

/// What a line that repeats a lane makes, if the walk has a name for it. `first` says that the
/// line is of the function before.
pub fn broadcast_of(tables: &mut Tables, first: bool, w: Width, src: Lane) -> Option<Value>
    requires { WalkOk tables.old }
    ensures { SpreadBy tables.old tables.new first w src result }
{
    match src {
        Lane::Mem { mem } => from_row(first, &mut tables.terms, w, mem),
        Lane::Xmm { xmm } => {
            let a = if first {
                tables.before_of(xmm)
            } else {
                tables.after_of(xmm).low
            };
            from_lane(&mut tables.terms, w, a)
        }
    }
}
