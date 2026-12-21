// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Gathers what leads out of tests that stand behind one another.

ghost { from Rattle.simplify.specs.Bounds.Lent use Fresh, Ready as Ready_, Stepped };

use crate::Scratch;
use crate::branches::merges;
use crate::steps::keep::keep_if_reshaped;
use crate::steps::start_copy;
use mid::Func;

/// Every other round finds nearly all. The rounds between look for spans alone.
pub fn gather_by_round(f: &mut Func, spare: &mut Func, s: &mut Scratch, rounds: u32)
    requires { Ready_ f.old spare.old s.old × Fresh f.old s.old }
    ensures { Stepped f.old f.new spare.new s.new × Fresh f.new s.new }
{
    if s.stopped {
        return;
    }
    if !merges::finds_pair(f, &s.analyses.graph, rounds % 2 == 0) {
        return;
    }
    start_copy(f, spare, s);
    if !merges::gather(f, spare, &mut s.origins, &s.analyses.graph) {
        return;
    }
    keep_if_reshaped(f, spare, s);
    s.analyses.update(f);
}
