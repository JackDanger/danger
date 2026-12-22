// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The steps of the pass. None runs once the pass has stopped. Most build in the spare function,
//! which replaces the original only if it is complete and passes a check. Dead code, merged stores, joined tests
//! and flattened diamonds are rewritten in place, by rules that need no check.

pub mod ends;
pub mod exits;
pub mod keep;
pub mod ladders;
pub mod maps;
pub mod moving;
pub mod numbering;
pub mod rebuilding;
pub mod reshaping;
pub mod round;
pub mod runs;
pub mod skipped;
pub mod still_loops;
pub mod tidying;

ghost { from Rattle.equation_func.specs.Views use StateOk };
ghost { from Rattle.mid.specs.Graph use graph };
ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.mid.specs.Meaning use meaning };
ghost { from Rattle.simplify.specs.Fitting use Fitting };
ghost { from Rattle.simplify.specs.Bounds.Lent use Fresh, Ready as Ready_, Stays, Stepped };
ghost { from Rattle.simplify.specs.Renaming use EndsIn };
ghost { from Rattle.simplify.specs.View use Analyzed };
ghost { from Rattle.wide_run.specs.Run use ◌⊑◌ };

use crate::steps::skipped::Check;
use crate::values::ranges::Phis;
use crate::walk::state::Stage;
use crate::{Scratch, edit, mates};
use check_reshape::Origin;
use equation_func::Tables as Equations;
use expand::small::{Which, as_tests};
use ids::Label;
use keep::{is_whole, keep_if_renamed, note_check};
use mid::Func;
use mid_func::lanes;
use numbering::number_with_ranges;
use reshaping::insert_fronts;
use tidying::tidy_graph;
use vector::chain::Chain;

pub mod vectors;

/// Drops the loops that do nothing, and then the blocks that are no longer reached.
pub fn drop_idle_loops<level l>(f: &mut Func, spare: &mut Func, s: &mut Scratch)
where
    l >= 1,
    logic l
    requires { Ready_ f.old spare.old s.old × Fresh f.old s.old }
    ensures {
        Stepped f.old f.new spare.new s.new
        × Fresh f.new s.new
        × (meaning (graph f.old) ⊑ meaning (graph f.new))
    }
{
    if s.stopped || !s.idle.search(f, &s.analyses.graph, &s.analyses.loops) {
        return;
    }
    let passed = s.idle.holds(f);
    if note_check(s, Check::Idle, passed) {
        s.idle.drop_loops(f);
        tidy_graph(f, spare, s);
    }
}

/// Returns whether it may have changed `f`, which is then no longer in SSA form.
pub fn fuse_chains(f: &mut Func, spare: &mut Func, s: &mut Scratch) -> bool
    requires { Ready_ f.old spare.old s.old × Analyzed s.old.analyses f.old }
    ensures { Stepped f.old f.new spare.new s.new × Analyzed s.new.analyses f.new }
{
    if s.stopped {
        return false;
    }
    let mut chain = Chain::new();
    let fronts = insert_fronts(f, spare, s, &mut chain);
    if !vector::chain::fuse(f, spare, &s.analyses.loops, &mut chain) || !is_whole(spare, s) {
        return fronts;
    }
    edit::replace_with(f, spare);
    s.analyses.update(f);
    true
}

/// Walks once more, where an operand of a chain arrives late and is taken early.
pub fn reorder_chains(f: &mut Func, spare: &mut Func, s: &mut Scratch)
    requires { Ready_ f.old spare.old s.old × Analyzed s.old.analyses f.old }
    ensures { Stepped f.old f.new spare.new s.new × Analyzed s.new.analyses f.new }
{
    s.walk.arrivals.fill(f, &s.analyses, &s.roles);
    if s.walk.arrivals.any {
        number_with_ranges(f, spare, s, Stage::Last, Phis::New);
        s.walk.arrivals.any = false;
    }
}

/// Returns whether the function was written anew for a short copy. It is then no longer in SSA
/// form.
pub fn widen_copies(f: &mut Func, spare: &mut Func, s: &mut Scratch) -> bool
    requires { Ready_ f.old spare.old s.old × Analyzed s.old.analyses f.old }
    ensures { Stepped f.old f.new spare.new s.new × Analyzed s.new.analyses f.new }
{
    if s.stopped || !expand::known::widen(f, spare) || !is_whole(spare, s) {
        return false;
    }
    edit::replace_with(f, spare);
    s.analyses.update(f);
    true
}

/// Writes small switches as tests.
pub fn part_switches(f: &mut Func, spare: &mut Func, s: &mut Scratch)
    requires { Ready_ f.old spare.old s.old }
    ensures { Stepped f.old f.new spare.new s.new }
{
    if s.stopped || !as_tests(f, spare, Which::FewCases) || !is_whole(spare, s) {
        return;
    }
    edit::replace_with(f, spare);
}

/// Writes switches of few arms as tests, of masks where they pay. Returns whether it did: the
/// function is then no longer in SSA form.
pub fn part_sets(f: &mut Func, spare: &mut Func, s: &mut Scratch) -> bool
    requires { Ready_ f.old spare.old s.old × Analyzed s.old.analyses f.old }
    ensures { Stepped f.old f.new spare.new s.new × Analyzed s.new.analyses f.new }
{
    if s.stopped || !as_tests(f, spare, Which::FewArms) || !is_whole(spare, s) {
        return false;
    }
    edit::replace_with(f, spare);
    s.analyses.update(f);
    true
}

/// Puts words that are worked on side by side in the two halves of one vector register.
pub fn pair_words(
    f: &mut Func,
    spare: &mut Func,
    s: &mut Scratch,
    tables: &mut mates::Tables,
    eq: &mut Equations,
)
    requires { Ready_ f.old spare.old s.old × StateOk eq.old.state × Analyzed s.old.analyses f.old }
    ensures {
        Stepped f.old f.new spare.new s.new × StateOk eq.new.state × Analyzed s.new.analyses f.new
    }
{
    if lanes::is_empty(&s.walk.lanes) {
        return;
    }
    if s.stopped {
        return;
    }
    let renamed = mates::pair(
        f,
        spare,
        &mut s.analyses,
        &s.roles,
        &s.walk.lanes,
        tables,
        eq,
    );
    keep_if_renamed(f, spare, s, eq, renamed);
}

/// Makes `spare` a copy of `f`, for a step that adds blocks.
pub fn start_copy(f: &Func, spare: &mut Func, s: &mut Scratch)
    requires { Ready_ f.now spare.old s.old }
    ensures {
        Sized spare.new
        × EndsIn spare.new
        × (spare.new.nblocks ≡ f.now.nblocks)
        × Stays s.old s.new
        × Fitting f.now spare.new
    }
{
    edit::copy(f, spare);
    for b in 0..f.nblocks {
        let block = Label { id: b as u32 };
        s.origins[b] = Origin::From { block };
    }
}
