// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The cases that have no module of their own, each with its near miss.

use crate::choosing::{fields, sets, signs};
use crate::lines::{
    branches, copies, loads, loops, selects, stores, stores_before_loads, tests_of,
};
use crate::looping::{arms, iterators, rows, scans};
use crate::memory::Update;
use crate::numbers::{joined, sums, widths, words};
use crate::vectors::{divisions, turned};
use crate::{Run, floats, memory};
use expand::parted::{ALL_BATCHES, part};
use machine::{Float, Width};
use mid::{BinOp, INSTS, LaneOp, VectorOp};
use mid_func::lanes;

pub fn joined_keys(r: &mut Run) {
    memory::ordered(&mut r.f, Width::W32);
    assert!(selects(r.simplified(true)) == 0);
    memory::ordered(&mut r.f, Width::W64);
    assert!(selects(r.simplified(true)) == 1);
}

pub fn parted_loads(r: &mut Run) {
    memory::load_after(&mut r.f, Width::W8, 1);
    assert!(loads(r.simplified(true), Width::W64) == (0, 3));
    memory::load_after_chosen(&mut r.f);
    assert!(loads(r.simplified(true), Width::W64).0 == 0);
    memory::load_after(&mut r.f, Width::W64, 0);
    assert!(loads(r.simplified(true), Width::W64) == (0, 0));
}

/// A store of what a load of the place gave is dropped, unless a call comes between them.
pub fn stores_back(r: &mut Run) {
    memory::store_back(&mut r.f, false);
    assert!(stores(r.simplified(false), Width::W64) == 0);
    memory::store_back(&mut r.f, true);
    assert!(stores(r.simplified(false), Width::W64) == 1);
}

/// A loop has had time to write its stores out, so the load need not go in parts, whichever way
/// reached it.
pub fn whole_loads(r: &mut Run) {
    memory::load_past(&mut r.f, true);
    assert!(loads(r.simplified(false), Width::W64) == (1, 0));
    memory::load_past(&mut r.f, false);
    assert!(loads(r.simplified(false), Width::W64) == (0, 3));
}

/// The word that a loop updates in memory is loaded again, and one that it only writes is not.
pub fn updated_words(r: &mut Run) {
    memory::load_after_loop(&mut r.f, true);
    assert!(loads(r.simplified(false), Width::W64) == (2, 0));
    memory::load_after_loop(&mut r.f, false);
    assert!(loads(r.simplified(false), Width::W64) == (0, 0));
}

/// Bytes of a word that stand in the opposite order come from the swapped word, and merge.
pub fn swapped_stores(r: &mut Run) {
    memory::bytes_in_reverse(&mut r.f, 1);
    assert!(stores(r.simplified(true), Width::W8) == 0);
    memory::bytes_in_reverse(&mut r.f, 2);
    assert!(stores(r.simplified(true), Width::W8) == 4);
}

pub fn parted_copies(r: &mut Run) {
    memory::copy_after(&mut r.f, Width::W8, 1);
    assert!(copies(r.simplified(true)) == 0);
    memory::repeated(&mut r.f);
    assert!(copies(r.simplified(true)) == 2);
}

/// Bytes that merge into one store are loaded as one word.
pub fn merged_bytes(r: &mut Run) {
    memory::bytes_then_copy(&mut r.f);
    let f = r.simplified(false);
    assert!(stores(f, Width::W8) == 0 && loads(f, Width::W32) == (1, 0));
}

/// The load after a short copy into the frame moves to the ways in, where the walk sees the stores.
pub fn carried_copies(r: &mut Run) {
    memory::copy_before_join(&mut r.f, 2, 16);
    let f = r.simplified(false);
    assert!(copies(f) == 0 && loads(f, Width::W64) == (4, 0));
    memory::copy_before_join(&mut r.f, 4, 15);
    let f = r.simplified(false);
    assert!(copies(f) == 0 && loads(f, Width::W64).0 == 4);
    memory::copy_before_join(&mut r.f, 2, 24);
    let f = r.simplified(false);
    assert!(copies(f) == 2 && loads(f, Width::W64) == (1, 0));
    memory::copy_before_dead_rows(&mut r.f);
    assert!(loads(r.simplified(false), Width::W64) == (4, 0));
    memory::copy_then_load(&mut r.f);
    assert!(copies(r.simplified(false)) == 0);
    // The caller may have just stored a short argument's words.
    for (len, left) in [(24, 0), (40, 1)] {
        memory::copy_argument(&mut r.f, len);
        assert!(copies(r.simplified(false)) == left);
    }
}

/// The load of a word that a join in a loop updates moves to the ways in, where the walk drops it.
pub fn carried_updates(r: &mut Run) {
    memory::update_after_join(&mut r.f, Update::Loaded);
    assert!(loads(r.simplified(false), Width::W64) == (1, 0));
    memory::update_after_join(&mut r.f, Update::Stored);
    assert!(loads(r.simplified(false), Width::W64) == (0, 0));
    memory::update_after_join(&mut r.f, Update::Beside);
    assert!(loads(r.simplified(false), Width::W64) == (2, 0));
    memory::update_after_join(&mut r.f, Update::Once);
    assert!(loads(r.simplified(false), Width::W64) == (2, 0));
}

/// What is known of memory lasts through a loop that writes none, but for a word of the frame.
pub fn still_loops(r: &mut Run) {
    for (turn, in_frame, loaded) in [
        (memory::Turn::Nothing, false, 0),
        (memory::Turn::Nothing, true, 0),
        (memory::Turn::Stores, false, 1),
        (memory::Turn::Calls, false, 1),
    ] {
        memory::load_in_loop(&mut r.f, turn, in_frame);
        assert!(loads(r.simplified(false), Width::W64).0 == loaded);
    }
    memory::load_in_inner_loop(&mut r.f);
    assert!(loads(r.simplified(false), Width::W64).0 == 0);
    for (in_frame, loaded) in [(false, 0), (true, 1)] {
        memory::load_past_loop(&mut r.f, in_frame);
        assert!(loads(r.simplified(false), Width::W64).0 == loaded);
    }
}

/// What the rule leaves: the copies stay whole, or the load stays at the join.
pub fn kept_copies(r: &mut Run) {
    memory::copy_through_register(&mut r.f);
    let f = r.simplified(false);
    assert!(copies(f) == 2 && loads(f, Width::W64) == (1, 0));
    memory::copy_before_float(&mut r.f);
    let f = r.simplified(false);
    assert!(copies(f) == 2 && loads(f, Width::W64) == (1, 0));
    memory::copy_before_join(&mut r.f, 5, 16);
    let f = r.simplified(false);
    assert!(copies(f) == 0 && loads(f, Width::W64) == (11, 0));
    memory::copy_past_branch(&mut r.f);
    let f = r.simplified(false);
    assert!(copies(f) == 0 && loads(f, Width::W64) == (5, 0));
}

/// A copy of ranges that do not overlap goes by 32 bytes, and any other all at once.
pub fn batches(r: &mut Run) {
    let wanted = [ALL_BATCHES; INSTS];
    memory::long_copy(&mut r.f, true);
    assert!(part(&r.f, &mut r.spare, &wanted) && stores_before_loads(&r.spare) == 4);
    memory::long_copy(&mut r.f, false);
    assert!(part(&r.f, &mut r.spare, &wanted) && stores_before_loads(&r.spare) == 0);
}

pub fn joined_signs(r: &mut Run) {
    signs::between(&mut r.f, 0);
    assert!(branches(r.simplified(true)) == 1);
    signs::between(&mut r.f, 0xffff_ffff);
    assert!(branches(r.simplified(true)) == 2);
}

pub fn held_values(r: &mut Run) {
    signs::clamped(&mut r.f, 0);
    assert!(branches(r.simplified(false)) == 1);
    signs::clamped(&mut r.f, 0xffff_ff9c);
    assert!(branches(r.simplified(false)) == 2);
}

/// `vector` sees a test of two bytes at its own width, though a join gave one of them.
pub fn narrow_lanes(r: &mut Run) {
    let before = r.lanes;
    r.lanes.widths = [u64::MAX; 8];
    widths::greater_bytes(&mut r.f);
    let f = r.run(false, true);
    assert!(widths::lanes_of(f, Width::W8) > 0 && widths::lanes_of(f, Width::W32) == 0);
    r.lanes = before;
}

/// `vector` sees the numbers of a choice, and takes lanes of bytes for them.
pub fn numbers_in_lanes(r: &mut Run) {
    let before = r.lanes;
    r.lanes.widths = [u64::MAX; 8];
    scans::sum_of_choices(&mut r.f);
    assert!(scans::blends(r.run(false, true)) == 4);
    r.lanes = before;
}

/// A number that two arms take leaves the loop once.
pub fn numbers_in_arms(r: &mut Run) {
    scans::number_in_arms(&mut r.f);
    assert!(scans::set_first(r.simplified(false), 77) == 1);
}

/// A term that both sides of a choice have is added after it.
pub fn shared_terms(r: &mut Run) {
    sums::in_loop(&mut r.f, sums::Round::Both);
    assert!(sums::adds_choice(r.simplified(false)));
    sums::in_loop(&mut r.f, sums::Round::One);
    assert!(sums::adds_choice(r.simplified(false)));
    sums::in_loop(&mut r.f, sums::Round::Tested);
    assert!(!sums::adds_choice(r.simplified(false)));
    sums::in_loop(&mut r.f, sums::Round::Count);
    assert!(selects(r.simplified(false)) == 0);
    sums::counted(&mut r.f, Width::W32);
    assert!(selects(r.simplified(false)) == 0);
    for w in [Width::W16, Width::W64] {
        sums::counted(&mut r.f, w);
        assert!(selects(r.simplified(false)) == 1);
    }
}

/// A sum that lowering says did not wrap is no less than its first operand.
pub fn unwrapped_sums(r: &mut Run) {
    sums::wrapped(&mut r.f, true);
    assert!(branches(r.simplified(false)) == 0);
    sums::wrapped(&mut r.f, false);
    assert!(branches(r.simplified(false)) == 1);
}

/// The lowest bit is its own flag.
pub fn own_flags(r: &mut Run) {
    words::is_set(&mut r.f, 1);
    assert!(words::flags(r.simplified(false)) == 0);
    words::is_set(&mut r.f, 2);
    assert!(words::flags(r.simplified(false)) == 1);
}

/// A step round a ring divides only behind a test. A hash and a kept sum go by the reciprocal.
pub fn rings(r: &mut Run) {
    words::ring(&mut r.f, words::Step::Plain);
    assert!(scans::lines_of(r.simplified(false), BinOp::MulHigh) == 0);
    for step in [words::Step::Mixed, words::Step::Kept] {
        words::ring(&mut r.f, step);
        assert!(scans::lines_of(r.simplified(false), BinOp::MulHigh) == 1);
    }
}

pub fn read_fields(r: &mut Run) {
    for how in [
        joined::Read::Masked,
        joined::Read::Extended,
        joined::Read::Loaded,
    ] {
        joined::packed(&mut r.f, how, false);
        assert!(scans::lines_of(r.simplified(false), BinOp::Shr) == 0);
        joined::packed(&mut r.f, how, true);
        assert!(scans::lines_of(r.simplified(false), BinOp::Shr) == 1);
    }
}

pub fn members(r: &mut Run) {
    words::one_of(&mut r.f, &[32, 9, 10, 13]);
    assert!(words::flags(r.simplified(false)) == 0);
    words::one_of(&mut r.f, &[9, 13, 32]);
    assert!(words::flags(r.simplified(false)) == 0);
    words::one_of(&mut r.f, &[9, 32]);
    assert!(words::flags(r.simplified(false)) == 2);
    words::one_of(&mut r.f, &[0, 3, 63]);
    assert!(words::flags(r.simplified(false)) == 3);
}

/// Arms that only pick become selects, past one arm that does more, which is tested first.
pub fn tested_sets(r: &mut Run) {
    for (storing, left) in [(0, (0, 0)), (1, (0, 1)), (2, (1, 0))] {
        sets::days(&mut r.f, storing, sets::Key::Given);
        let f = r.simplified(false);
        assert!((sets::switches(f), branches(f)) == left);
    }
    // A branch that divides to make the key stays.
    for (by, left) in [(16, 1), (14, 2)] {
        sets::days(&mut r.f, 1, sets::Key::Wrapped { by });
        assert!(branches(r.simplified(false)) == left);
    }
    // Threading comes first, and leaves no mask to shift.
    sets::days(&mut r.f, 1, sets::Key::Chosen);
    assert!(scans::lines_of(r.simplified(false), BinOp::Shr) == 0);
}

pub fn shared_masks(r: &mut Run) {
    scans::either(&mut r.f, scans::TOPS, false);
    assert!(scans::lines_of(r.simplified(false), BinOp::And) == 1);
    scans::either(&mut r.f, scans::TOPS, true);
    assert!(scans::lines_of(r.simplified(false), BinOp::Xor) == 1);
    scans::either(&mut r.f, scans::TOPS >> 1, false);
    assert!(scans::lines_of(r.simplified(false), BinOp::And) == 2);
    scans::either(&mut r.f, scans::TOPS >> 1, true);
    assert!(scans::lines_of(r.simplified(false), BinOp::Xor) == 2);
    scans::both_are(&mut r.f, Width::W64, 0);
    assert!(words::flags(r.simplified(false)) == 1);
    scans::both_are(&mut r.f, Width::W64, 1);
    assert!(words::flags(r.simplified(false)) == 1);
    scans::both_are(&mut r.f, Width::W32, 0);
    assert!(words::flags(r.simplified(false)) == 1);
}

pub fn twin_words(r: &mut Run) {
    scans::eight(&mut r.f, 8);
    assert!(scans::lines_of(r.simplified(false), BinOp::Or) == 7);
    let before = r.lanes;
    lanes::add(&mut r.lanes, LaneOp::Each { op: BinOp::Or }, Width::W64);
    scans::eight(&mut r.f, 8);
    assert!(scans::lines_of(r.simplified(false), BinOp::Or) == 1);
    scans::eight(&mut r.f, 64);
    assert!(scans::lines_of(r.simplified(false), BinOp::Or) == 7);
    scans::in_turn(&mut r.f, 8, false);
    assert!(scans::lines_of(r.simplified(false), BinOp::Or) == 1);
    scans::in_turn(&mut r.f, 4, false);
    assert!(scans::lines_of(r.simplified(false), BinOp::Or) == 3);
    // What the words lack is joined by `And`, and one more is the mask.
    scans::in_turn(&mut r.f, 8, true);
    assert!(scans::lines_of(r.simplified(false), BinOp::And) == 8);
    lanes::add(&mut r.lanes, LaneOp::Each { op: BinOp::And }, Width::W64);
    scans::in_turn(&mut r.f, 8, true);
    assert!(scans::lines_of(r.simplified(false), BinOp::And) == 2);
    r.lanes = before;
}

pub fn late_terms(r: &mut Run) {
    words::sum_after(&mut r.f, 3);
    assert!(!words::keeps_order(r.simplified(false)));
    words::sum_after(&mut r.f, 1);
    assert!(words::keeps_order(r.simplified(false)));
    for (by, spread) in [(63, 1), (62, 0)] {
        words::negated_top(&mut r.f, by);
        assert!(scans::lines_of(r.simplified(false), BinOp::Sar) == spread);
    }
    words::sum_of_eight(&mut r.f);
    assert!(!words::starts_late(r.simplified(false)));
}

/// A shift drops a side that has low bits alone, but not from a rotation or a packed word.
pub fn dropped_sides(r: &mut Run) {
    let (short, whole) = (Width::W32, Width::W64);
    for op in [BinOp::Xor, BinOp::Or] {
        words::upper_part(&mut r.f, op, short, whole, 32);
        assert!(scans::lines_of(r.simplified(false), op) == 0);
        words::upper_part(&mut r.f, op, whole, short, 32);
        assert!(scans::lines_of(r.simplified(false), op) == 0);
        words::above_number(&mut r.f, op, 3);
        assert!(scans::lines_of(r.simplified(false), op) == 0);
        words::upper_part(&mut r.f, op, short, whole, 31);
        assert!(scans::lines_of(r.simplified(false), op) == 1);
        words::upper_part(&mut r.f, op, whole, whole, 32);
        assert!(scans::lines_of(r.simplified(false), op) == 1);
        words::above_number(&mut r.f, op, 2);
        assert!(scans::lines_of(r.simplified(false), op) == 1);
    }
    words::packed(&mut r.f, Width::W16, 36);
    assert!(scans::lines_of(r.simplified(false), BinOp::Or) == 1);
    words::rotated(&mut r.f);
    assert!(scans::lines_of(r.simplified(false), BinOp::Rol) == 1);
}

/// Only a power of two has an exact inverse, and that of the greatest is subnormal.
pub fn inverses(r: &mut Run) {
    for (format, bits, stays) in [
        (Float::F64, 4.0f64.to_bits(), false),
        (Float::F64, 3.0f64.to_bits(), true),
        (Float::F64, 0, true),
        (Float::F64, 2045 << 52, false),
        (Float::F64, 2046 << 52, true),
        (Float::F32, 0.5f32.to_bits() as u64, false),
        (Float::F32, 254 << 23, true),
    ] {
        floats::divided(&mut r.f, format, bits);
        assert!(floats::divides(r.simplified(false)) == stays);
    }
}

pub fn split_branches(r: &mut Run) {
    floats::greatest(&mut r.f, BinOp::Or);
    assert!(floats::branches(r.simplified(false)) == (2, true));
    floats::greatest(&mut r.f, BinOp::And);
    assert!(floats::branches(r.simplified(false)).0 == 0);
}

/// Two shifts one way are one while their counts fit the word, and a packed field comes back.
pub fn joined_shifts(r: &mut Run) {
    for op in [BinOp::Shl, BinOp::Shr] {
        words::shifted_twice(&mut r.f, op, op, 62);
        assert!(scans::lines_of(r.simplified(false), op) == 1);
        words::shifted_twice(&mut r.f, op, op, 63);
        assert!(scans::lines_of(r.simplified(false), op) != 1);
    }
    words::shifted_twice(&mut r.f, BinOp::Shl, BinOp::Shr, 12);
    assert!(scans::lines_of(r.simplified(false), BinOp::Shl) == 1);
    words::packed(&mut r.f, Width::W16, 41);
    assert!(scans::lines_of(r.simplified(false), BinOp::Shl) == 0);
    words::packed(&mut r.f, Width::W32, 41);
    assert!(scans::lines_of(r.simplified(false), BinOp::Shl) == 1);
}

/// A machine that chooses between floats on lanes keeps the one test.
pub fn split_selects(r: &mut Run) {
    floats::picked(&mut r.f, 7);
    assert!(selects(r.simplified(false)) == 0);
    floats::picked(&mut r.f, 6);
    assert!(selects(r.simplified(false)) == 1);
    floats::raised(&mut r.f);
    let f = r.simplified(false);
    assert!(selects(f) == 1 && floats::picks_floats(f));
    floats::chosen(&mut r.f, BinOp::And);
    assert!(selects(r.simplified(false)) == 1);
    let before = r.lanes;
    let chooses = LaneOp::FloatChoose { greater: false };
    lanes::add(&mut r.lanes, chooses, Width::W64);
    floats::chosen(&mut r.f, BinOp::Or);
    assert!(selects(r.simplified(false)) == 1);
    for greater in [false, true] {
        lanes::add(&mut r.lanes, LaneOp::FloatChoose { greater }, Width::W32);
    }
    floats::clamped(&mut r.f);
    assert!(selects(r.simplified(false)) == 0);
    r.lanes = before;
}

pub fn held_bytes(r: &mut Run) {
    memory::byte_after(&mut r.f, 7);
    assert!(loads(r.simplified(false), Width::W8).0 == 0);
    memory::byte_after(&mut r.f, 8);
    assert!(loads(r.simplified(false), Width::W8).0 == 1);
}

pub fn numbered_floats(r: &mut Run) {
    words::differences(&mut r.f, false);
    assert!(words::float_lines(r.simplified(false)) == 2);
    words::differences(&mut r.f, true);
    assert!(words::float_lines(r.simplified(false)) == 3);
}

/// A run of three loads shares its words with the upper three of the run of four before it, and a
/// run of two, whose words lie at other places of a vector, shares none.
pub fn shared_upper_words(r: &mut Run) {
    memory::words_again(&mut r.f, 3);
    assert!(loads(r.simplified(false), Width::W64).0 == 4);
    memory::words_again(&mut r.f, 2);
    assert!(loads(r.simplified(false), Width::W64).0 == 6);
}

pub fn idle_branches(r: &mut Run) {
    iterators::same_arms(&mut r.f, false);
    assert!(tests_of(r.simplified(false), iterators::SPLIT).0 == 0);
    iterators::same_arms(&mut r.f, true);
    assert!(tests_of(r.simplified(false), iterators::SPLIT).0 == 1);
}

pub fn asked_fields(r: &mut Run) {
    fields::less(&mut r.f, false);
    assert!(selects(r.simplified(false)) == 0);
    fields::less(&mut r.f, true);
    assert!(selects(r.simplified(false)) == 2);
}

pub fn short_rows(r: &mut Run) {
    let before = r.lanes;
    lanes::add(&mut r.lanes, LaneOp::Each { op: BinOp::Add }, Width::W32);
    rows::raised(&mut r.f, false);
    let f = r.run(true, true);
    assert!(floats::lines_on_lanes(f) > 0 && loops(f) == 1);
    rows::raised(&mut r.f, true);
    let f = r.run(true, true);
    assert!(floats::lines_on_lanes(f) > 0 && loops(f) == 2);
    // The inner loop unrolls, and the chain of blocks that it leaves is joined for `vector`.
    rows::summed(&mut r.f);
    assert!(floats::lines_on_lanes(r.run(true, true)) > 0);
    r.lanes = before;
}

pub fn rotated_words(r: &mut Run) {
    let before = r.lanes;
    lanes::add(&mut r.lanes, turned::SLIDE, Width::W64);
    lanes::add(&mut r.lanes, turned::XOR, Width::W64);
    turned::folded(&mut r.f);
    assert!(turned::starts_low(r.simplified(false)));
    r.lanes = before;
}

/// A quotient of lanes of 32 bits goes by whole products.
pub fn divided_lanes(r: &mut Run) {
    let before = r.lanes;
    let op = VectorOp::MulWide;
    lanes::add(&mut r.lanes, LaneOp::Vector { op }, Width::W32);
    divisions::divided(&mut r.f);
    assert!(floats::lines_on_lanes(r.simplified(false)) > 2);
    r.lanes = before;
}

pub fn mates_past_loops(r: &mut Run) {
    let before = r.lanes;
    lanes::add(&mut r.lanes, turned::XOR, Width::W64);
    turned::summed(&mut r.f);
    let f = r.simplified(false);
    assert!(turned::has_pair(f) && !turned::copies_out(f));
    r.lanes = before;
}

/// In a long loop that calls, numbers for vector registers stay in an arm, and each general number
/// moves out.
pub fn lines_in_arms(r: &mut Run) {
    arms::turns(&mut r.f, 0);
    assert!(arms::in_place(r.simplified(false), arms::THIRD) == (false, 4));
    for (padding, stays) in [(0, false), (36, false), (37, true)] {
        arms::turns(&mut r.f, padding);
        let f = r.simplified(false);
        assert!(arms::in_place(f, arms::THIRD) == (false, 4 + stays as u32));
        assert!(arms::in_place(f, arms::THIRD + 1).0 == stays);
        assert!(!arms::in_place(f, arms::FIRST).0 && arms::in_place(f, arms::FIRST + 1).0 == stays);
    }
}
