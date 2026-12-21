// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The steps that turn the branches of short inner loops into selects, so that `vector` may take
//! the loops: copies of the arms that branches share, one load for both arms, and the flattening.

ghost { from Rattle.simplify.specs.Kept use Good };
ghost { from Rattle.simplify.specs.Bounds.Lent use Fresh, Ready as Ready_, ScratchSized, Stepped };
ghost { from Rattle.simplify.specs.View use Analyzed };

use crate::analyses::marks;
use crate::branches::copies;
use crate::diamonds::forks;
use crate::steps::keep::{keep_if_carried, keep_if_reshaped, is_ssa_so_far};
use crate::steps::numbering::number_values;
use crate::steps::round::end_unreached;
use crate::steps::start_copy;
use crate::walk::state::Stage;
use crate::{Effort, Scratch, diamonds};
use mid::Func;

/// Finds the loops that `vector` may take, if it is to run.
pub fn find_maps(f: &Func, s: &mut Scratch, effort: Effort)
    requires { Good f.now × ScratchSized s.old × Fresh f.now s.old }
    ensures { ScratchSized s.new × Fresh f.now s.new }
{
    note_maps(f, s, effort.unrolls && effort.vectorizes);
}

pub fn note_maps(f: &Func, s: &mut Scratch, is_wanted: bool)
    requires { Good f.now × ScratchSized s.old × Fresh f.now s.old }
    ensures { ScratchSized s.new × Fresh f.now s.new }
{
    if is_wanted && !s.stopped && !mid_func::lanes::is_empty(&s.walk.lanes) {
        s.maps.fill(f, &s.analyses, &s.roles);
    } else {
        s.maps.clear(f);
    }
}

/// Writes the operations on `f32` in the arms of those loops as lines that may run early.
pub fn free_singles(f: &mut Func, spare: &mut Func, s: &mut Scratch)
    requires { Ready_ f.old spare.old s.old × Analyzed s.old.analyses f.old }
    ensures { Stepped f.old f.new spare.new s.new × Analyzed s.new.analyses f.new }
{
    s.maps.fill(f, &s.analyses, &s.roles);
    let marked = f.nblocks;
    if s.maps.mark_singles(f, &s.analyses, &mut s.walk.raised) {
        number_values(f, spare, s, Stage::Early);
        marks::clear(&mut s.walk.raised, marked);
    }
}

/// Copies the arms that branches share, in the loops that `vector` may take. Returns whether it
/// wrote any.
pub fn part_maps(f: &mut Func, spare: &mut Func, s: &mut Scratch) -> bool
    requires { Ready_ f.old spare.old s.old × Analyzed s.old.analyses f.old }
    ensures {
        Stepped f.old f.new spare.new s.new
        × (result ≡ false → (f.new ≡ f.old) × (s.new.analyses ≡ s.old.analyses))
    }
{
    if s.stopped {
        return false;
    }
    s.maps.fill(f, &s.analyses, &s.roles);
    s.maps.part_arms(f, &s.analyses, &mut s.walk.threading);
    if s.walk.threading.count == 0 {
        return false;
    }
    start_copy(f, spare, s);
    copies::copy_all(f, spare, &mut s.origins, &s.walk.threading);
    keep_if_reshaped(f, spare, s);
    true
}

/// Flattens the branches of those loops. Returns whether it changed `f`, which is then no longer in
/// SSA form.
pub fn flatten_maps(f: &mut Func, spare: &mut Func, s: &mut Scratch) -> bool
    requires { Ready_ f.old spare.old s.old × Analyzed s.old.analyses f.old }
    ensures {
        Stepped f.old f.new spare.new s.new
        × (result ≡ false → (f.new ≡ f.old) × (s.new.analyses ≡ s.old.analyses))
    }
{
    if !s.maps.any || !is_ssa_so_far(f, s) {
        return false;
    }
    s.maps.fill(f, &s.analyses, &s.roles);
    diamonds::flatten_maps(f, &s.analyses, &s.roles, &s.maps)
}

/// Moves the load that both arms make to before the branch. Returns whether it planned one.
pub fn raise_in_maps(f: &mut Func, spare: &mut Func, s: &mut Scratch) -> bool
    requires { Ready_ f.old spare.old s.old × Analyzed s.old.analyses f.old }
    ensures {
        Stepped f.old f.new spare.new s.new
        × (result ≡ false → (f.new ≡ f.old) × (s.new.analyses ≡ s.old.analyses))
    }
{
    if !s.maps.any || s.stopped {
        return false;
    }
    s.maps.fill(f, &s.analyses, &s.roles);
    s.plans.clear(f.nblocks);
    if !forks::plan_in_maps(f, &s.analyses, &s.maps, &mut s.plans) {
        return false;
    }
    end_unreached(f, spare, s);
    // The copy dropped each `Nop`, so a load may stand in another row.
    s.plans.clear(f.nblocks);
    if forks::plan_in_maps(f, &s.analyses, &s.maps, &mut s.plans) {
        start_copy(f, spare, s);
        forks::move_loads(f, spare, &mut s.plans);
        keep_if_carried(f, spare, s);
    }
    true
}
