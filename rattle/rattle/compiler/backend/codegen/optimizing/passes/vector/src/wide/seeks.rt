// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A short search, as `contains` makes of a few values.

ghost { from Rattle.vector.specs.View use InTable };

use crate::Plan;
use crate::roles::Fold;
use crate::turn::Turn;
use mid::{BinOp, Func, Inst};
use support::word;

/// Whether the turn loads one value, tests it and stores nothing.
fn tests_one(f: &Func, t: &Turn) -> bool
    requires { InTable f.now t.now }
{
    let mut loads = 0u32;
    let mut tests = false;
    for row in 0..t.len() {
        match t.row(f, row) {
            Inst::Store { .. } => return false,
            Inst::Load { .. } => loads = loads.saturating_add(1),
            Inst::Set { .. } => tests = true,
            _ => {}
        }
    }
    loads == 1 && tests
}

/// Whether the loop asks if any value passes a test, and this many values fill one word.
pub fn fills_word(f: &Func, t: &Turn, p: &Plan, turns: u32) -> bool
    requires { InTable f.now t.now × (turns ≤ 64) }
{
    let w = p.widths.widest;
    if w != p.widths.narrowest || turns * word::bytes(w) != 8 || p.roles.nsums != 1 {
        return false;
    }
    match p.roles.sums[0].fold {
        Fold::By { op: BinOp::Or, .. } => tests_one(f, t),
        _ => false,
    }
}
