// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The stage that holds the cells of loops in registers.

ghost { from Rattle.equation_func.specs.Views use StateOk };
ghost { from Rattle.simplify.specs.Bounds.Lent use Fresh, Ready as Ready_, SavedSized, Stepped };
ghost { from Rattle.simplify.specs.View use Analyzed };
ghost { from RattleLemmas.Results use IfOk };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::Scratch;
use crate::stages::widening::{fuse_loops, settle_loops};
use crate::steps::keep::Stopped;
use crate::steps::maps::note_maps;
use crate::steps::moving::copy_last_turns;
use crate::steps::numbering::number_values;
use crate::steps::rebuilding::{build_with_preheaders, walk_with_preheaders};
use crate::steps::reshaping::rotate_loops;
use crate::steps::vectors::{Saved, hold_cells, part_in_loops};
use crate::walk::state::Stage;
use equation_func::Tables as Equations;
use mid::Func;

/// Brings a function with a loop that `hold` may take back to SSA form, for `hold_cells` to read.
fn settle_unrolled(
    f: &mut Func,
    spare: &mut Func,
    s: &mut Scratch,
    eq: &mut Equations,
) -> Result<(), Stopped>
    requires { Ready_ f.old spare.old s.old × StateOk eq.old.state × Analyzed s.old.analyses f.old }
    ensures {
        Stepped f.old f.new spare.new s.new
        × StateOk eq.new.state
        × Fresh f.new s.new
        × IfOk result (λ _. Analyzed s.new.analyses f.new)
    }
{
    walk_with_preheaders(f, spare, s, eq)?;
    fuse_loops(f, spare, s, eq)
}

/// Returns whether a loop gained a copy that holds cells in registers, and the function is in SSA
/// form again.
fn copy_loops(f: &mut Func, spare: &mut Func, s: &mut Scratch, eq: &mut Equations) -> bool
    requires { Ready_ f.old spare.old s.old × StateOk eq.old.state × Analyzed s.old.analyses f.old }
    ensures {
        Stepped f.old f.new spare.new s.new
        × StateOk eq.new.state
        × (T result → Analyzed s.new.analyses f.new)
    }
{
    let Ok(()) = settle_unrolled(f, spare, s, eq) else {
        return false;
    };
    if !hold_cells(f, spare, s) {
        return false;
    }
    let Ok(()) = settle_loops(f, spare, s, eq) else {
        return false;
    };
    !s.stopped
}

/// Moves the stores to fixed places out of loops that may then be wide.
fn hold_stores(
    f: &mut Func,
    spare: &mut Func,
    s: &mut Scratch,
    eq: &mut Equations,
) -> Result<(), Stopped>
    requires { Ready_ f.old spare.old s.old × StateOk eq.old.state × Analyzed s.old.analyses f.old }
    ensures {
        Stepped f.old f.new spare.new s.new
        × StateOk eq.new.state
        × Fresh f.new s.new
        × IfOk result (λ _. Analyzed s.new.analyses f.new)
    }
{
    if !vector::may_sink(f) {
        return Ok(());
    }
    if !hold_cells(f, spare, s) {
        return Ok(());
    }
    settle_loops(f, spare, s, eq)
}

/// Gives a loop whose last value is kept a copy for its last turn.
fn part_last_turns(
    f: &mut Func,
    spare: &mut Func,
    s: &mut Scratch,
    eq: &mut Equations,
) -> Result<(), Stopped>
    requires { Ready_ f.old spare.old s.old × StateOk eq.old.state × Analyzed s.old.analyses f.old }
    ensures {
        Stepped f.old f.new spare.new s.new
        × StateOk eq.new.state
        × Fresh f.new s.new
        × IfOk result (λ _. Analyzed s.new.analyses f.new)
    }
{
    if !copy_last_turns(f, spare, s) {
        return Ok(());
    }
    build_with_preheaders(f, spare, s, eq)?;
    number_values(f, spare, s, Stage::Early);
    note_maps(f, s, true);
    rotate_loops(f, spare, s);
    settle_loops(f, spare, s, eq)
}

/// Clears loops of what keeps them from being wide.
pub fn sink_stores(
    f: &mut Func,
    spare: &mut Func,
    s: &mut Scratch,
    eq: &mut Equations,
) -> Result<(), Stopped>
    requires { Ready_ f.old spare.old s.old × StateOk eq.old.state × Analyzed s.old.analyses f.old }
    ensures {
        Stepped f.old f.new spare.new s.new
        × StateOk eq.new.state
        × Fresh f.new s.new
        × IfOk result (λ _. Analyzed s.new.analyses f.new)
    }
{
    part_in_loops(f, spare, s);
    hold_stores(f, spare, s, eq)?;
    part_last_turns(f, spare, s, eq)
}

/// Where the pass vectorizes and some loop looks to have cells, gives it a copy that holds them in
/// registers, once all unrolling but the partial kind is done. Where no copy is made, the function
/// has the lines and roles that it had. A copy that later rounds fold away keeps what they did.
pub fn hold_loops(
    f: &mut Func,
    spare: &mut Func,
    back: &mut Saved,
    s: &mut Scratch,
    eq: &mut Equations,
    vectorizes: bool,
)
    requires {
        Ready_ f.old spare.old s.old
        × StateOk eq.old.state
        × Analyzed s.old.analyses f.old
        × SavedSized back.old
    }
    ensures {
        Stepped f.old f.new spare.new s.new
        × StateOk eq.new.state
        × Analyzed s.new.analyses f.new
        × SavedSized back.new
    }
{
    if !vectorizes | s.stopped || !vector::may_hold(f) {
        return;
    }
    back.save(f, s);
    let outcome = s.outcome;
    if !copy_loops(f, spare, s, eq) {
        back.go_back(f, s, outcome);
    }
}
