// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the steps for iterators, trees, keys, short copies and cells make of Mid written by hand,
//! and the near miss of each, which stays as it is.

mod cases;
mod choosing;
mod floats;
mod lines;
mod looping;
mod memory;
mod numbers;
mod vectors;

use cases::{
    asked_fields, batches, carried_copies, carried_updates, divided_lanes, dropped_sides,
    held_bytes, held_values, idle_branches, inverses, joined_keys, joined_shifts, joined_signs,
    kept_copies, late_terms, lines_in_arms, mates_past_loops, members, merged_bytes, narrow_lanes,
    numbered_floats, numbers_in_arms, numbers_in_lanes, own_flags, parted_copies, parted_loads,
    read_fields, rings, rotated_words, shared_masks, shared_terms, shared_upper_words, short_rows,
    split_branches, split_selects, still_loops, stores_back, swapped_stores, tested_sets,
    twin_words, unwrapped_sums, updated_words, whole_loads,
};
use choosing::{choices, decided, joins, ladders, waiting};
use equation_func::Tables;
use floats::by_hand;
use looping::nests::{
    dropped_states, hidden_diamonds, inclusive_ends, joined_loops, kept_places, kept_reducible,
    known_starts, late_diamonds, late_steps, lowered_steps, nested_latches, parted_arms,
    peeled_fills, peeled_flags, quiet_loops, raised_loads, spent_counts, split_states,
    threaded_flags, whole_triangles,
};
use looping::{arms, cells, folds, maps};
use mid::{Func, LaneSet, Reg};
use mid_func::lanes;
use numbers::{quotients, widths};
use refusal::Outcome;
use simplify::{Effort, Saved, Scratch, simplify};
use vectors::{anys, tallies};

#[derive(Drop)]
pub struct Run {
    f: &'static mut Func,
    spare: &'static mut Func,
    back: &'static mut Saved,
    s: &'static mut Scratch,
    eq: &'static mut Tables,
    lanes: LaneSet,
}

impl Run {
    fn simplified(&mut self, unrolls: bool) -> &Func {
        self.run(unrolls, false)
    }

    fn run(&mut self, unrolls: bool, vectorizes: bool) -> &Func {
        let effort = Effort {
            unrolls,
            vectorizes,
            parts_exits: false,
            unroll_growth: u32::MAX,
        };
        let outcome = simplify(
            self.f, self.spare, self.back, self.s, self.eq, effort, self.lanes,
        );
        assert!(matches!(outcome, Outcome::Ok));
        self.f
    }
}

/// A value that no step knows.
const UNKNOWN: Reg = Reg { id: 2 };

fn main() {
    let r = &mut Run {
        f: zeroed(),
        spare: zeroed(),
        back: zeroed(),
        s: zeroed(),
        eq: zeroed(),
        lanes: lanes::NONE,
    };
    joined_loops(r);
    maps::arms_for_lanes(r);
    arms::guarded_prefetches(r);
    raised_loads(r);
    parted_arms(r);
    hidden_diamonds(r);
    late_diamonds(r);
    split_states(r);
    spent_counts(r);
    peeled_flags(r);
    peeled_fills(r);
    kept_reducible(r);
    nested_latches(r);
    threaded_flags(r);
    whole_triangles(r);
    dropped_states(r);
    joined_keys(r);
    parted_loads(r);
    whole_loads(r);
    updated_words(r);
    memory::copied_words(r);
    memory::frame_addresses(r);
    memory::high_halves(r);
    memory::short_sums(r);
    swapped_stores(r);
    parted_copies(r);
    merged_bytes(r);
    carried_copies(r);
    carried_updates(r);
    still_loops(r);
    kept_copies(r);
    joined_signs(r);
    held_values(r);
    held_bytes(r);
    shared_upper_words(r);
    batches(r);
    own_flags(r);
    rings(r);
    members(r);
    tested_sets(r);
    numbers_in_lanes(r);
    numbers_in_arms(r);
    narrow_lanes(r);
    widths::unpacks(r);
    read_fields(r);
    shared_terms(r);
    unwrapped_sums(r);
    shared_masks(r);
    twin_words(r);
    lowered_steps(r);
    asked_fields(r);
    short_rows(r);
    late_terms(r);
    dropped_sides(r);
    joined_shifts(r);
    numbered_floats(r);
    floats::bits_on_lanes(r);
    floats::general_loads(r);
    split_selects(r);
    floats::tests_of_numbers(r);
    by_hand::lanes_by_hand(r);
    split_branches(r);
    inverses(r);
    floats::whole_numbers(r);
    floats::numbered::all(r);
    inclusive_ends(r);
    late_steps(r);
    rotated_words(r);
    anys::cases(r);
    lines_in_arms(r);
    mates_past_loops(r);
    divided_lanes(r);
    tallies::joined_sums(r);
    vectors::means::cases(r);
    looping::chosen::cases(r);
    looping::entries::cases(r);
    looping::paces::cases(r);
    looping::periods::cases(r);
    looping::pivots::cases(r);
    looping::looks::cases(r);
    floats::halved::cases(r);
    floats::loose::cases(r);
    floats::moved::cases(r);
    choosing::apart::cases(r);
    choosing::undone::cases(r);
    floats::quotients::cases(r);
    floats::signs::cases(r);
    vectors::counts::cases(r);
    vectors::clipped::cases(r);
    vectors::unloaded::cases(r);
    vectors::crossed::cases(r);
    vectors::long::cases(r);
    vectors::unclamped::cases(r);
    known_starts(r);
    idle_branches(r);
    kept_places(r);
    quiet_loops(r);
    quotients::shared_divisions(r);
    stores_back(r);
    cells::held_cells(r);
    joins::all(r);
    choices::all(r);
    folds::all(r);
    ladders::joined(r);
    decided::cases(r);
    looping::rings::cases(r);
    numbers::small::cases(r);
    numbers::lesser::cases(r);
    numbers::multiples::cases(r);
    floats::both::cases(r);
    looping::moved::cases(r);
    numbers::bits::cases(r);
    numbers::closed::cases(r);
    looping::abreast::cases(r);
    numbers::learned::cases(r);
    choosing::counted::cases(r);
    numbers::rooms::cases(r);
    numbers::down::cases(r);
    looping::bytes::cases(r);
    choosing::carried::cases(r);
    numbers::left::cases(r);
    choosing::selected::cases(r);
    looping::paired::cases(r);
    looping::heads::cases(r);
    numbers::forgotten::cases(r);
    numbers::rests::cases(r);
    choosing::extremes::cases(r);
    choosing::opposed::cases(r);
    numbers::parts::cases(r);
    numbers::bytes::cases(r);
    looping::ties::cases(r);
    looping::orders::cases(r);
    choosing::sides::cases(r);
    looping::settled::cases(r);
    vectors::mated::cases(r);
    looping::checked::cases(r);
    looping::lengths::cases(r);
    looping::lookups::cases(r);
    looping::stops::cases(r);
    choosing::places::cases(r);
    numbers::copied::cases(r);
    numbers::crowded::cases(r);
    looping::steady::cases(r);
    looping::unset::cases(r);
    choosing::thirds::cases(r);
    choosing::keys::cases(r);
    choosing::ties::all(r);
    choosing::clamps::cases(r);
    choosing::costly::cases(r);
    looping::machines::split(r);
    numbers::near::all(r);
    choosing::steps::cases(r);
    choosing::longs::cases(r);
    looping::counters::widened(r);
    choosing::signed::cases(r);
    choosing::rungs::cases(r);
    choosing::checks::cases(r);
    choosing::tags::cases(r);
    waiting::fields_in_arms(r);
    choosing::orders::all(r);
    choosing::nests::all(r);
}

/// The value whose bytes are all 0.
pub fn zeroed<T: Drop + 'static>() -> &'static mut T {
    (unsafe { fresh_pages::zeroed(size_of::<T>()) }).expect("room for a table")
}
