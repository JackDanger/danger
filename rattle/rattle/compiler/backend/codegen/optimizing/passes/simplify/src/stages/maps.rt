// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The stage that flattens the branches of loops which may become wide.

ghost { from Rattle.equation_func.specs.Views use StateOk };
ghost { from Rattle.simplify.specs.Bounds.Lent use Fresh, Ready as Ready_, Stepped };
ghost { from Rattle.simplify.specs.View use Analyzed };
ghost { from RattleLemmas.Results use IfOk };

use crate::stages::widening::settle_loops;
use crate::steps::keep::Stopped;
use crate::{Effort, Scratch, steps};
use equation_func::Tables as Equations;
use mid::Func;

/// The steps that turn branches into selects, in a fixed order: in each round of seven, a copy of
/// shared arms, a raising of loads, and then five flattenings.
const MAP_STEPS: u32 = 20;

const MAP_ROUND: u32 = 7;

/// Returns whether the step reshaped the loops that `vector` may take.
fn reshape_maps(f: &mut Func, spare: &mut Func, s: &mut Scratch, step: u32) -> bool
    requires { Ready_ f.old spare.old s.old × Analyzed s.old.analyses f.old }
    ensures {
        Stepped f.old f.new spare.new s.new
        × (result ≡ false → (f.new ≡ f.old) × (s.new.analyses ≡ s.old.analyses))
    }
{
    match step % MAP_ROUND {
        0 => steps::maps::part_maps(f, spare, s),
        1 => steps::maps::raise_in_maps(f, spare, s),
        _ => steps::maps::flatten_maps(f, spare, s),
    }
}

/// Turns the branches of short inner loops into selects, so that `vector` may take the loops. A
/// step that changes nothing costs no rebuild, and a round in which none changes anything ends the
/// work.
pub fn flatten_map_loops(
    f: &mut Func,
    spare: &mut Func,
    s: &mut Scratch,
    eq: &mut Equations,
    effort: Effort,
) -> Result<(), Stopped>
    requires { Ready_ f.old spare.old s.old × StateOk eq.old.state × Analyzed s.old.analyses f.old }
    ensures {
        Stepped f.old f.new spare.new s.new
        × StateOk eq.new.state
        × Fresh f.new s.new
        × IfOk result (λ _. Analyzed s.new.analyses f.new)
    }
{
    if !effort.vectorizes || mid_func::lanes::is_empty(&s.walk.lanes) {
        return Ok(());
    }
    steps::maps::free_singles(f, spare, s);
    let mut idle = 0;
    for step in 0..MAP_STEPS {
        if reshape_maps(f, spare, s, step) {
            settle_loops(f, spare, s, eq)?;
            idle = 0;
        } else {
            idle += 1;
            if idle == MAP_ROUND {
                return Ok(());
            }
        }
    }
    Ok(())
}
