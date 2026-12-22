// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the steps make of loops that iterators and searches leave.

use crate::choosing::{pairs, trees};
use crate::lines::{
    branches, copies, is_reducible, loads, loop_loads, loops, selects, stores, stores_number,
    tests_of,
};
use crate::looping::iterators::Key;
use crate::looping::{counts, iterators};
use crate::memory::Writing;
use crate::numbers::words;
use crate::vectors::turned;
use crate::vectors::turned::Runs;
use crate::{Run, UNKNOWN, memory, zeroed};
use machine::{Size, Width};
use mid::{BinOp, LaneOp, Reg};
use mid_flow::dom::Dom;
use mid_flow::graph::Graph;
use mid_flow::loops::Loops;
use mid_func::lanes;
use mid_func::operand::{imm, reg};

/// A loop that writes nothing keeps what was loaded before it, and one that loads loses its first
/// turn to that load. Each way of writing keeps the load in the loop.
pub fn quiet_loops(r: &mut Run) {
    let (mut g, mut d, mut l) = (zeroed::<Graph>(), zeroed::<Dom>(), zeroed::<Loops>());
    memory::sums_word(&mut r.f, true, Writing::Nothing);
    assert!(loop_loads(r.simplified(false), &mut g, &mut d, &mut l, 0) == 0);
    memory::sums_word(&mut r.f, false, Writing::Nothing);
    assert!(loop_loads(r.simplified(true), &mut g, &mut d, &mut l, 0) == 0);
    for writing in [Writing::InInnerLoop, Writing::Calls, Writing::Copies] {
        memory::sums_word(&mut r.f, true, writing);
        assert!(loop_loads(r.simplified(false), &mut g, &mut d, &mut l, 0) == 1);
    }
    // Two turns are peeled in time for a branch to be flattened. Other loops unroll too late.
    for (turns, writes, left) in [(2, false, 1), (2, true, 2), (3, false, 3)] {
        counts::least_of(&mut r.f, turns, writes);
        assert!(branches(r.simplified(true)) == left);
    }
    // A loop that moves its place is not peeled, so it unrolls.
    counts::pieces(&mut r.f);
    assert!(loads(r.simplified(true), Width::W8).0 > 2);
}

pub fn joined_loops(r: &mut Run) {
    iterators::filtered_count(&mut r.f, 0, reg(iterators::END), false);
    let f = r.simplified(false);
    assert!(loops(f) == 1 && branches(f) == 2);
    iterators::filtered_count(&mut r.f, 20, reg(iterators::END), false);
    assert!(loops(r.simplified(false)) == 2);
    // Few known turns join the loops whatever the arm costs, and the one loop unrolls.
    iterators::filtered_count(&mut r.f, 20, imm(4), false);
    assert!(loops(r.simplified(true)) == 0);
    for (end, restarts) in [(17, false), (4, true)] {
        iterators::filtered_count(&mut r.f, 20, imm(end), restarts);
        assert!(loops(r.simplified(false)) == 2);
    }
}

/// The second test becomes a select, unless its arm adds 1 to another value than the other
/// arm hands on.
pub fn hidden_diamonds(r: &mut Run) {
    counts::twice_tested(&mut r.f, true);
    let flattened = branches(r.simplified(false));
    counts::twice_tested(&mut r.f, false);
    assert!(flattened < branches(r.simplified(false)));
}

/// A short arm that adds 1, and that only the last round lays bare, is flattened. Others stay.
pub fn late_diamonds(r: &mut Run) {
    counts::told_on(&mut r.f, 1, 0);
    let flattened = branches(r.simplified(false));
    for (step, work) in [(1, 5), (2, 0)] {
        counts::told_on(&mut r.f, step, work);
        assert!(flattened < branches(r.simplified(false)));
    }
}

pub fn raised_loads(r: &mut Run) {
    trees::walk(&mut r.f, false);
    let f = r.simplified(true);
    assert!(loads(f, Width::W64) == (2, 0) && branches(f) == 1);
    trees::walk(&mut r.f, true);
    let f = r.simplified(true);
    assert!(loads(f, Width::W64) == (2, 1) && branches(f) == 2);
}

pub fn parted_arms(r: &mut Run) {
    pairs::counted(&mut r.f, 0);
    assert!(branches(r.simplified(false)) == 2);
    pairs::counted(&mut r.f, 1);
    assert!(branches(r.simplified(false)) == 4);
    pairs::least(&mut r.f);
    assert!(branches(r.simplified(false)) == 4);
}

pub fn split_states(r: &mut Run) {
    iterators::chained(&mut r.f, imm(iterators::IN_FIRST), false);
    let f = r.simplified(true);
    assert!(loops(f) > 1 && tests_of(f, iterators::IN_FIRST).0 == 0);
    iterators::chained(&mut r.f, reg(UNKNOWN), false);
    let f = r.simplified(true);
    assert!(loops(f) > 1 && tests_of(f, iterators::IN_FIRST).1);
    iterators::chained(&mut r.f, imm(iterators::IN_FIRST), true);
    let f = r.simplified(true);
    assert!(loops(f) == 1 && tests_of(f, iterators::IN_FIRST) == (1, false));
}

pub fn peeled_flags(r: &mut Run) {
    iterators::skips_later(&mut r.f, imm(0));
    assert!(words::flags(r.simplified(true)) == 0);
    iterators::skips_later(&mut r.f, reg(UNKNOWN));
    assert!(words::flags(r.simplified(true)) > 0);
}

/// A word that stays after the first turn has that turn peeled, so the copy adds one store.
pub fn peeled_fills(r: &mut Run) {
    counts::fill_after(&mut r.f, false);
    let unpeeled = stores(r.simplified(true), Width::W64);
    counts::fill_after(&mut r.f, true);
    assert!(stores(r.simplified(true), Width::W64) == unpeeled + 1);
}

pub fn spent_counts(r: &mut Run) {
    for start in [reg(Reg { id: 1 }), imm(1000)] {
        iterators::halves(&mut r.f, start, false);
        assert!(iterators::has_untested_loop(r.simplified(true)));
        iterators::halves(&mut r.f, start, true);
        assert!(!iterators::has_untested_loop(r.simplified(true)));
    }
}

/// The second loop of a state that is set partway round has one entry.
pub fn kept_reducible(r: &mut Run) {
    let (mut g, mut d) = (zeroed::<Graph>(), zeroed::<Dom>());
    iterators::set_partway(&mut r.f);
    assert!(is_reducible(r.simplified(true), &mut g, &mut d));
}

pub fn nested_latches(r: &mut Run) {
    iterators::flat(&mut r.f, true);
    assert!(loops(r.simplified(true)) > 1);
    iterators::flat(&mut r.f, false);
    assert!(loops(r.simplified(true)) == 1);
    iterators::searches(&mut r.f, imm(0));
    assert!(loops(r.simplified(true)) > 1);
    iterators::searches(&mut r.f, reg(UNKNOWN));
    assert!(loops(r.simplified(true)) == 1);
}

/// A test of a flag goes to each arm that computes it, unless it is against another register.
pub fn threaded_flags(r: &mut Run) {
    iterators::flag_tested(&mut r.f, imm(1));
    assert!(branches(r.simplified(false)) == 3);
    iterators::flag_tested(&mut r.f, reg(UNKNOWN));
    assert!(branches(r.simplified(false)) == 2);
}

/// A loop round a loop that it counts unrolls whole, if its own turns are known.
pub fn whole_triangles(r: &mut Run) {
    iterators::triangle(&mut r.f, imm(4));
    assert!(loops(r.simplified(true)) == 0);
    iterators::triangle(&mut r.f, reg(UNKNOWN));
    assert!(loops(r.simplified(true)) > 0);
}

pub fn dropped_states(r: &mut Run) {
    iterators::never_entered(&mut r.f, imm(0));
    assert!(!stores_number(r.simplified(true), iterators::IN_THE_ARM));
    iterators::never_entered(&mut r.f, reg(UNKNOWN));
    assert!(stores_number(r.simplified(true), iterators::IN_THE_ARM));
}

pub fn lowered_steps(r: &mut Run) {
    iterators::stepped_early(&mut r.f);
    assert!(iterators::steps_after_load(r.simplified(false)));
    // The step goes to the end of the turn, unless the loop calls.
    for calls in [false, true] {
        iterators::stepped_over_arm(&mut r.f, calls);
        assert!(iterators::steps_after_load(r.simplified(false)) == calls);
    }
}

/// The place of the greatest key stays a branch where the key comes from what lies at that place.
/// It becomes a select where the key is xored with another number, comes from another place or lies
/// too deep.
pub fn kept_places(r: &mut Run) {
    for how in [
        Key::Shifted,
        Key::Sum,
        Key::Signed,
        Key::Deep { sixth: false },
    ] {
        iterators::greatest_key(&mut r.f, how);
        assert!(selects(r.simplified(false)) == 0);
    }
    for how in [
        Key::Xored { other: UNKNOWN },
        Key::Elsewhere,
        Key::Deep { sixth: true },
    ] {
        iterators::greatest_key(&mut r.f, how);
        assert!(selects(r.simplified(false)) == 1);
    }
}

/// A loop that runs while `n <= last` is one copy, if it is short.
pub fn inclusive_ends(r: &mut Run) {
    memory::bytes_through(&mut r.f, 7);
    assert!(copies(r.simplified(true)) == 1);
    memory::bytes_through(&mut r.f, 99);
    assert!(copies(r.simplified(true)) == 0);
}

/// The turns that pass a test of the counter get a loop of their own.
pub fn late_steps(r: &mut Run) {
    iterators::stepped_late(&mut r.f, true);
    assert!(loops(r.simplified(true)) == 2);
    iterators::stepped_late(&mut r.f, false);
    assert!(loops(r.simplified(true)) == 1);
}

/// A fast loop tests each length once, so its copies keep the test of a word alone. A loop copied
/// whole in a nest gets a second set of copies, for a length of 8 or more.
pub fn guarded_sides(r: &mut Run) {
    counts::two_lengths(&mut r.f, true);
    let counted = branches(r.simplified(true));
    counts::two_lengths(&mut r.f, false);
    assert!(counted < branches(r.simplified(true)));
    counts::eight_beside_length(&mut r.f, true);
    assert!(tests_of(r.simplified(true), 7).0 == 1);
    counts::eight_beside_length(&mut r.f, false);
    assert!(tests_of(r.simplified(true), 7).0 == 0);
}

/// Runs on next words come to stand side by side, where their lines pair. A run that reads an
/// earlier one stays, and so do runs with a store in them and words that are side by side already.
pub fn lined_runs(r: &mut Run) {
    let before = r.lanes;
    let op = BinOp::Xor;
    lanes::add(&mut r.lanes, LaneOp::Each { op }, Width::W32);
    turned::four_runs(&mut r.f, Runs::Apart);
    assert!(!turned::waits_for_product(r.simplified(false), 8));
    turned::four_runs(&mut r.f, Runs::Chained);
    assert!(turned::waits_for_product(r.simplified(false), 8));
    turned::four_runs(&mut r.f, Runs::Storing);
    assert!(turned::waits_for_product(r.simplified(false), 8));
    turned::side_by_side(&mut r.f);
    assert!(turned::waits_for_product(r.simplified(false), 16));
    lanes::add(&mut r.lanes, turned::SUM, Width::W64);
    lanes::add(&mut r.lanes, turned::PRODUCT, Width::W64);
    turned::four_runs(&mut r.f, Runs::Apart);
    assert!(turned::paired_loads(r.simplified(false)) == 2);
    r.lanes = before;
}

/// A loop that starts from a number which is known, though no line moves it, unrolls whole. The
/// low bits of a counter that starts at 0 and steps by 128 stay 0, also where it may wrap.
pub fn known_starts(r: &mut Run) {
    iterators::chunks(&mut r.f, imm(3));
    assert!(!iterators::counts_down(r.simplified(true)));
    iterators::chunks(&mut r.f, reg(UNKNOWN));
    assert!(iterators::counts_down(r.simplified(true)));
    for s in [Size::S32, Size::S64] {
        for (step, is_known) in [(128, true), (48, false)] {
            counts::low_bits_of_counter(&mut r.f, s, step);
            assert!(stores_number(r.simplified(false), 5) == is_known);
        }
    }
}
