// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The steps that the crate `vector` does. Each writes a function with a new loop before an old
//! one. The rounds that `hold` needs change code on their own, so a function in which no copy is
//! made goes back to what it was before them.

ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.simplify.specs.Kept use Copied, Good };
ghost {
  from Rattle.simplify.specs.Bounds.Lent use Ready as Ready_, SavedSized, ScratchSized, Stepped
};
ghost { from Rattle.simplify.specs.View use Analyzed };

use crate::cleanup::{blank, classes, stores};
use crate::sink::packs;
use crate::ssa::roles::Roles;
use crate::steps::keep::{is_whole, keep_if_packed, keep_if_sunk, note_room};
use crate::steps::numbering::number_values;
use crate::steps::reshaping::part_copies;
use crate::steps::skipped::Room;
use crate::steps::tidying::{drop_overwritten, merge_stores, sweep_dead, tidy_graph};
use crate::walk::state::Stage;
use crate::{Scratch, edit, mates, sink};
use equation_func::Tables as Equations;
use expand::composed;
use machine::Width;
use mid::{BinOp, Func, LaneOp, LaneSet, VectorOp};
use mid_func::lanes;
use refusal::{Outcome, Refusal};

/// The fields of these names in the tables of unrolling.
#[derive(Clone, Copy)]
pub struct Progress {
    pub grown: u32,
    pub widened: bool,
}

/// What a function goes back to where no copy is made, or a stage is undone.
#[derive(Drop)]
pub struct Saved {
    pub func: Func,
    pub roles: Roles,
    /// The tables of `pair_words`. `Scratch` has no room for them.
    pub mates: mates::Tables,
    pub unrolled: Progress,
}

impl Saved {
    /// Keeps `f`, the roles of its registers and what unrolling has noted of it.
    pub fn save(&mut self, f: &Func, s: &Scratch)
        requires { Sized f.now × SavedSized self.old × ScratchSized s.now }
        ensures { Copied f.now self.new.func × SavedSized self.new }
    {
        edit::replace_with(&mut self.func, f);
        self.roles.copy(&s.roles, f.nregs);
        self.unrolled = Progress {
            grown: s.unroll.grown,
            widened: s.unroll.widened,
        };
    }

    /// Makes `f` what was kept. The last walk then takes its phis as new, since what the rounds
    /// walked is gone. A refusal by a check of the rounds stays: it tells of a fault in the search.
    pub fn go_back(&self, f: &mut Func, s: &mut Scratch, outcome: Outcome)
        requires { Good self.now.func × SavedSized self.now × Sized f.old × ScratchSized s.old }
        ensures { Copied self.now.func f.new × ScratchSized s.new × Analyzed s.new.analyses f.new }
    {
        edit::replace_with(f, &self.func);
        s.roles.copy(&self.roles, self.func.nregs);
        s.unroll.grown = self.unrolled.grown;
        s.unroll.widened = self.unrolled.widened;
        s.stopped = false;
        s.outcome = outcome_after(s.outcome, outcome);
        s.went_back = true;
        s.analyses.update(f);
    }
}

/// Merges stores ahead of `vectorize`, where a loop may store a word byte by byte.
pub fn join_bytes(f: &mut Func, spare: &mut Func, s: &mut Scratch)
    requires { Ready_ f.old spare.old s.old × Analyzed s.old.analyses f.old }
    ensures { Stepped f.old f.new spare.new s.new × Analyzed s.new.analyses f.new }
{
    if !stores::parts_words_in_loop(f) {
        return;
    }
    merge_stores(f, s);
    sweep_dead(f, s, Stage::Early);
}

/// The set, with products of words and their shifts with a sign, which `spell_products` spells.
fn with_products(set: &LaneSet) -> LaneSet {
    let mut more = *set;
    let halves = LaneOp::Vector {
        op: VectorOp::MulWide,
    };
    if lanes::has(set, halves, Width::W32) {
        lanes::add(&mut more, LaneOp::Each { op: BinOp::Mul }, Width::W64);
        let signed = LaneOp::Vector { op: VectorOp::Sar };
        lanes::add(&mut more, signed, Width::W64);
    }
    more
}

/// Spells what `vectorize` wrote and the machine lacks. Where that fails, the pass stops, and the
/// stage goes back to the function without its wide loops.
pub fn spell_products(f: &mut Func, spare: &mut Func, s: &mut Scratch)
    requires { Ready_ f.old spare.old s.old }
    ensures { Stepped f.old f.new spare.new s.new }
{
    if !composed::is_wanted(f, &s.walk.lanes) {
        return;
    }
    let fits = composed::compose(f, spare, &s.walk.lanes);
    if !note_room(s, fits, Room::Function) {
        return;
    }
    if !is_whole(spare, s) {
        return;
    }
    edit::replace_with(f, spare);
}

fn takes_nothing(f: &Func, set: &LaneSet, laps: bool) -> bool {
    lanes::is_empty(set) || (laps && !vector::may_lap(f))
}

/// Returns whether some loop gained a vector loop before it. The function is then no longer in SSA
/// form.
pub fn vectorize(f: &mut Func, spare: &mut Func, s: &mut Scratch, laps: bool) -> bool
    requires { Ready_ f.old spare.old s.old × Analyzed s.old.analyses f.old }
    ensures { Stepped f.old f.new spare.new s.new × Analyzed s.new.analyses f.new }
{
    if takes_nothing(f, &s.walk.lanes, laps) {
        return false;
    }
    if s.stopped {
        return false;
    }
    let set = with_products(&s.walk.lanes);
    if !vector::vectorize(f, spare, &set, &mut s.vector, laps) {
        return false;
    }
    if !is_whole(spare, s) {
        return false;
    }
    edit::replace_with(f, spare);
    s.analyses.update(f);
    true
}

/// Returns whether some loop gained a copy that holds cells in registers. The function is then no
/// longer in SSA form.
pub fn hold_cells(f: &mut Func, spare: &mut Func, s: &mut Scratch) -> bool
    requires { Ready_ f.old spare.old s.old × Analyzed s.old.analyses f.old }
    ensures { Stepped f.old f.new spare.new s.new × Analyzed s.new.analyses f.new }
{
    if s.stopped {
        return false;
    }
    if !vector::hold(f, spare, &s.walk.lanes, &mut s.vector) {
        return false;
    }
    if !is_whole(spare, s) {
        return false;
    }
    edit::replace_with(f, spare);
    s.analyses.update(f);
    true
}

/// The outcome after the rounds have gone back: what it was before them, unless a check refused.
pub fn outcome_after(now: Outcome, before: Outcome) -> Outcome {
    match now {
        Outcome::Refused {
            why: Refusal::SearchRefused,
            ..
        } => now,
        _ => before,
    }
}

/// Makes loads and stores of the short copies in loops.
pub fn part_in_loops(f: &mut Func, spare: &mut Func, s: &mut Scratch)
    requires { Ready_ f.old spare.old s.old × Analyzed s.old.analyses f.old }
    ensures { Stepped f.old f.new spare.new s.new × Analyzed s.new.analyses f.new }
{
    if !vector::may_part(f) {
        return;
    }
    if part_copies(f, spare, s) {
        number_values(f, spare, s, Stage::Early);
    }
}

/// A copy may be all that keeps a store of a word that may hold anything, and no loop with such a
/// store is fused.
pub fn part_for_blanks(f: &mut Func, spare: &mut Func, s: &mut Scratch)
    requires { Ready_ f.old spare.old s.old × Analyzed s.old.analyses f.old }
    ensures { Stepped f.old f.new spare.new s.new × Analyzed s.new.analyses f.new }
{
    if !blank::has_any(f) {
        return;
    }
    if part_copies(f, spare, s) {
        number_values(f, spare, s, Stage::Early);
        sweep_dead(f, s, Stage::Early);
    }
}

fn move_beside(f: &mut Func, spare: &mut Func, s: &mut Scratch)
    requires { Ready_ f.old spare.old s.old × Analyzed s.old.analyses f.old }
    ensures { Stepped f.old f.new spare.new s.new × Analyzed s.new.analyses f.new }
{
    if !sink::ranks::has_wanted(f, &s.analyses) {
        return;
    }
    if s.stopped {
        return;
    }
    if sink::ranks::line_up(f, spare, &s.analyses, &mut s.sink.plan) {
        keep_if_sunk(f, spare, s);
    }
}

/// Walks once more, where words that only pass between lines on lanes or floats have left general
/// registers.
pub fn keep_in_lanes(f: &mut Func, spare: &mut Func, s: &mut Scratch)
    requires { Ready_ f.old spare.old s.old × Analyzed s.old.analyses f.old }
    ensures { Stepped f.old f.new spare.new s.new × Analyzed s.new.analyses f.new }
{
    if classes::keep_in_lanes(f, &s.analyses.loops, &mut s.classes) {
        number_values(f, spare, s, Stage::Last);
    }
}

/// Packs are found within a block, so blocks are joined first.
pub fn join_blocks(f: &mut Func, spare: &mut Func, s: &mut Scratch)
    requires { Ready_ f.old spare.old s.old }
    ensures { Stepped f.old f.new spare.new s.new × Analyzed s.new.analyses f.new }
{
    tidy_graph(f, spare, s);
    drop_overwritten(f, s);
    s.roles.follow_blocks(f);
    s.analyses.update(f);
}

fn pack_lines(f: &mut Func, spare: &mut Func, s: &mut Scratch)
    requires { Ready_ f.old spare.old s.old × Analyzed s.old.analyses f.old }
    ensures { Stepped f.old f.new spare.new s.new × Analyzed s.new.analyses f.new }
{
    if s.stopped {
        return;
    }
    if packs::pack(f, spare, &s.walk.lanes, &mut s.packs) {
        keep_if_packed(f, spare, s);
    }
}

/// Brings like operations on doubles side by side, for `pair_words`.
pub fn pack_doubles(f: &mut Func, spare: &mut Func, s: &mut Scratch)
    requires { Ready_ f.old spare.old s.old × Analyzed s.old.analyses f.old }
    ensures { Stepped f.old f.new spare.new s.new × Analyzed s.new.analyses f.new }
{
    if lanes::is_empty(&s.walk.lanes) || !packs::may_pack(f) {
        return;
    }
    join_blocks(f, spare, s);
    pack_lines(f, spare, s);
}

/// Brings like lines on lanes side by side, for `pair_words`.
pub fn line_up(f: &mut Func, spare: &mut Func, s: &mut Scratch)
    requires { Ready_ f.old spare.old s.old × Analyzed s.old.analyses f.old }
    ensures { Stepped f.old f.new spare.new s.new × Analyzed s.new.analyses f.new }
{
    if lanes::is_empty(&s.walk.lanes) {
        return;
    }
    move_beside(f, spare, s);
}
