// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The step that joins the blocks of failed checks.

ghost { from Rattle.equation_func.specs.Views use StateOk };
ghost { from Rattle.simplify.specs.Bounds.Lent use Ready as Ready_, Stepped };

use crate::branches::ends;
use crate::branches::ends::write;
use crate::steps::keep::{is_whole, keep_if_reshaped, note_check};
use crate::steps::start_copy;
use crate::{Check, Scratch, edit};
use equation_func::Tables as Equations;
use mid::Func;

fn step_back(f: &mut Func, spare: &mut Func, s: &mut Scratch)
    requires { Ready_ f.old spare.old s.old }
    ensures { Stepped f.old f.new spare.new s.new }
{
    start_copy(f, spare, s);
    write::step_back(spare, &mut s.origins, &mut s.ends);
    keep_if_reshaped(f, spare, s);
}

fn move_numbers(f: &mut Func, spare: &mut Func, s: &mut Scratch, eq: &mut Equations)
    requires { Ready_ f.old spare.old s.old × StateOk eq.old.state }
    ensures { Stepped f.old f.new spare.new s.new × StateOk eq.new.state }
{
    if !write::move_numbers(f, spare, &mut s.ends, eq) {
        return;
    }
    if !is_whole(spare, s) {
        return;
    }
    if note_check(s, Check::Rename, check_rename::holds(f, spare, eq)) {
        edit::replace_with(f, spare);
    }
}

/// Leaves blocks that are not reached, for the tidying that follows.
pub fn join_ends(f: &mut Func, spare: &mut Func, s: &mut Scratch, eq: &mut Equations)
    requires { Ready_ f.old spare.old s.old × StateOk eq.old.state }
    ensures { Stepped f.old f.new spare.new s.new × StateOk eq.new.state }
{
    if s.stopped {
        return;
    }
    if !ends::search(f, &mut s.ends) {
        return;
    }
    step_back(f, spare, s);
    move_numbers(f, spare, s, eq);
    ends::join(f, &s.ends);
}
