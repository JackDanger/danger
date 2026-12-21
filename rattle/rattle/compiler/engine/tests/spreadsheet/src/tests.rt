// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use crate::cells::Formula::{Constant, Indirect, Max};
use crate::cells::Key::{Shown, Typed};
use crate::cells::{Formula, Key, Value};
use crate::queries::Sheet;
use engine::{Engine, Mode};
use pool::Pool;

fn enter(sheet: &mut Engine<Sheet>, cell: u32, formula: Formula)
    total_if { bounds-end }
    panics_only_if { ⊤ }
{
    sheet.set(Typed(cell), Value::Text(formula));
}

/// What the cell shows, unless it reaches a cycle.
#[partial]
fn show(sheet: &mut Engine<Sheet>, cell: u32) -> Option<u32> {
    let _ = engine::build(sheet, &Sheet, &[Shown(cell)], &Pool::new(1));
    match sheet.get(Shown(cell)) {
        Some(Value::Number(number)) => Some(*number),
        _ => None,
    }
}

fn assert_keys(found: &[Key], expected: &[Key])
    total_if { bounds-end }
    panics_only_if { ⊤ }
{
    assert_eq!(found, expected);
}

/// Cell 2 reads cells 0 and 1, and cell 3 reads cell 2. All have been built.
#[partial]
fn example(mode: Mode) -> Engine<Sheet> {
    let mut sheet = Engine::new(mode);
    enter(&mut sheet, 0, Constant(5));
    enter(&mut sheet, 1, Constant(7));
    enter(&mut sheet, 2, Max(0, 1));
    enter(&mut sheet, 3, Max(2, 2));
    assert_eq!(show(&mut sheet, 3), Some(7));
    sheet
}

#[test]
#[partial]
fn each_query_completes_once() {
    let mut sheet = example(Mode::Incremental);
    assert_eq!(show(&mut sheet, 3), Some(7));
    assert_keys(sheet.executed(), &[Shown(0), Shown(1), Shown(2), Shown(3)]);
}

#[test]
#[partial]
fn an_edit_reruns_only_what_read_it() {
    let mut sheet = example(Mode::Incremental);
    enter(&mut sheet, 0, Constant(9));
    assert_eq!(show(&mut sheet, 3), Some(9));
    assert_keys(sheet.executed(), &[Shown(0), Shown(2), Shown(3)]);
}

#[test]
#[partial]
fn the_last_value_outlasts_an_edit() {
    let mut sheet = example(Mode::Incremental);
    enter(&mut sheet, 0, Constant(9));
    assert!(sheet.get(Shown(3)).is_none());
    assert!(matches!(sheet.last_value(Shown(3)), Some(Value::Number(7))));
    assert!(sheet.last_value(Shown(4)).is_none());
}

#[test]
#[partial]
fn an_unchanged_value_stops_an_edit() {
    let mut sheet = example(Mode::Incremental);
    enter(&mut sheet, 0, Constant(6));
    assert_eq!(show(&mut sheet, 3), Some(7));
    assert_keys(sheet.executed(), &[Shown(0), Shown(2)]);
}

#[test]
#[partial]
fn an_old_read_is_not_built_once_it_is_unwanted() {
    let mut sheet = example(Mode::Incremental);
    enter(&mut sheet, 4, Constant(3));
    enter(&mut sheet, 5, Indirect(4));
    assert_eq!(show(&mut sheet, 5), Some(7));

    // Cell 5 no longer reads cell 3, so this is no cycle.
    enter(&mut sheet, 4, Constant(0));
    enter(&mut sheet, 3, Max(5, 5));
    assert_eq!(show(&mut sheet, 5), Some(5));
    assert_keys(sheet.executed(), &[Shown(4), Shown(5)]);
}

#[test]
#[partial]
fn a_prefetched_key_does_not_wait_its_turn() {
    let mut sheet = Engine::new(Mode::Incremental);
    enter(&mut sheet, 0, Constant(0));
    enter(&mut sheet, 1, Indirect(0));
    enter(&mut sheet, 2, Constant(4));
    enter(&mut sheet, 3, Max(1, 2));
    assert_eq!(show(&mut sheet, 3), Some(4));
    assert_keys(sheet.executed(), &[Shown(2), Shown(0), Shown(1), Shown(3)]);
}

#[test]
#[partial]
fn an_input_can_replace_a_default() {
    let mut sheet = example(Mode::Incremental);
    assert_eq!(show(&mut sheet, 8), Some(0));
    enter(&mut sheet, 8, Constant(1));
    assert_eq!(show(&mut sheet, 8), Some(1));
}

#[test]
#[partial]
fn a_cycle_stops_only_the_goals_that_reach_it() {
    let mut sheet = example(Mode::Incremental);
    enter(&mut sheet, 0, Max(2, 2));

    let cycle = engine::build(&mut sheet, &Sheet, &[Shown(3), Shown(1)], &Pool::new(1)).expect_err(
        "a cycle",
    );
    assert_keys(cycle.keys(), &[Shown(2), Shown(0)]);
    assert!(sheet.get(Shown(1)).is_some());

    enter(&mut sheet, 0, Constant(8));
    assert_eq!(show(&mut sheet, 3), Some(8));
}

#[test]
#[partial]
fn a_one_shot_engine_reruns_everything_after_an_edit() {
    let mut sheet = example(Mode::OneShot);
    enter(&mut sheet, 0, Constant(6));
    assert_eq!(show(&mut sheet, 3), Some(7));
    assert_eq!(sheet.executed().len(), 4);
}

#[test]
#[partial]
fn a_new_input_is_not_an_edit() {
    let mut sheet = example(Mode::OneShot);
    enter(&mut sheet, 4, Max(3, 3));
    assert_eq!(show(&mut sheet, 4), Some(7));
    assert_keys(sheet.executed(), &[Shown(4)]);
}

#[test]
#[partial]
fn a_long_chain_needs_no_stack() {
    let mut sheet = Engine::new(Mode::Incremental);
    for cell in 0..100_000u32 {
        enter(&mut sheet, cell + 1, Max(cell, cell));
    }
    assert_eq!(show(&mut sheet, 100_000), Some(0));

    enter(&mut sheet, 0, Constant(1));
    assert_eq!(show(&mut sheet, 100_000), Some(1));
}

/// The proofs allow the engine to abort or hang, so this runs it on many small graphs, most with cycles.
#[test]
#[partial]
fn random_edits_always_finish() {
    let mut sheet = Engine::new(Mode::Incremental);
    let pool = Pool::new(2);
    let mut state = 1;
    for _ in 0..10_000u32 {
        let a = random(&mut state);
        let b = random(&mut state);
        let cell = random(&mut state);
        match random(&mut state) {
            0..=2 => enter(&mut sheet, cell, Constant(a)),
            3..=4 => enter(&mut sheet, cell, Max(a, b)),
            _ => enter(&mut sheet, cell, Indirect(a)),
        }
        let _ = engine::build(
            &mut sheet,
            &Sheet,
            &[Shown(a), Shown(b), Shown(cell)],
            &pool,
        );
    }
}

/// A number below 8.
fn random(state: &mut u32) -> u32
    total_if { bounds-end }
    panics_only_if { ⊤ }
{
    *state = state.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
    *state >> 29
}
