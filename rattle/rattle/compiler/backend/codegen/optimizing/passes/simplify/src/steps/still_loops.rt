// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Peels the loops that write no memory and load from a place that they do not move. It runs where
//! walks follow anyway: after the first round of threading and, for a loop that is of this kind
//! only later, before rotation.

ghost { from Rattle.simplify.specs.Bounds.Lent use Fresh, Ready as Ready_, Stepped };
ghost { from Rattle.simplify.specs.View use Analyzed };

use crate::Scratch;
use crate::branches::spans;
use crate::motion::still;
use crate::steps::keep::{keep_if_reshaped};
use crate::steps::round::thread_or_flatten;
use crate::steps::start_copy;
use crate::unroll::peel::{finds_still, peel_still};
use equation_func::Tables as Equations;
use mid::Func;

/// Returns whether it may have changed `f`, which is then no longer in SSA form.
pub fn peel_still_loops(f: &mut Func, spare: &mut Func, s: &mut Scratch) -> bool
    requires { Ready_ f.old spare.old s.old × Fresh f.old s.old }
    ensures {
        Stepped f.old f.new spare.new s.new
        × Fresh f.new s.new
        × (Analyzed s.old.analyses f.old → Analyzed s.new.analyses f.new)
    }
{
    if s.stopped {
        return false;
    }
    // Blocks may have been added or renumbered since the last walk, so the claim is made anew.
    still::claim(f, &mut s.analyses, true);
    if !finds_still(f, &s.analyses, &s.roles, &mut s.twins) {
        return false;
    }
    start_copy(f, spare, s);
    if !peel_still(
        f,
        spare,
        &mut s.origins,
        &s.analyses,
        &s.roles,
        &mut s.twins,
    ) {
        return false;
    }
    keep_if_reshaped(f, spare, s);
    s.analyses.update(f);
    true
}

/// Threads or flattens, and peels if this is the function's first round. Returns whether another
/// round may find more.
pub fn end_round(f: &mut Func, spare: &mut Func, s: &mut Scratch, rounds: u32) -> bool
    requires { Ready_ f.old spare.old s.old × Analyzed s.old.analyses f.old }
    ensures {
        Stepped f.old f.new spare.new s.new × (result ≡ false → Analyzed s.new.analyses f.new)
    }
{
    let peels = s.peels_still && s.analyses.has_loop();
    s.peels_still = false;
    let changed = thread_or_flatten(f, spare, s, rounds);
    if !peels {
        return changed || spans::is_veiled(f);
    }
    s.analyses.update(f);
    let peeled = peel_still_loops(f, spare, s);
    peeled || changed
}
