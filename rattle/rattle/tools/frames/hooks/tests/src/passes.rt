// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! One case for each thing that a pass may do to lines.

use hooks::listing::{Frame, FrameId, Kind, Line, Variable};
use hooks::matching::{Kept, carry, carry_past_moves};

fn load(to: Variable, from: Variable) -> Line {
    Line::new(Kind::Load).writing(to).reading(from)
}

fn store(value: Variable) -> Line {
    Line::new(Kind::Store).reading(value)
}

fn value(operator: &str, to: Variable, from: Variable) -> Line {
    Line::value(operator).writing(to).reading(from)
}

fn frames_of(lines: &[Line]) -> Vec<FrameId> {
    lines.iter().map(|line| line.frame).collect()
}

/// The old lines' frames count from 1.
fn carried(mut old: Vec<Line>, mut new: Vec<Line>) -> Vec<FrameId> {
    for at in 0..old.len() {
        old[at].frame = at as FrameId + 1;
    }
    carry(&old, &mut new, None);
    frames_of(&new)
}

#[test]
fn renumbers_and_drops() {
    let old = vec![load(1, 0), value("-", 2, 1), value("+", 3, 1), load(4, 3), load(5, 4)];
    let new = vec![load(11, 10), value("+", 12, 11), load(13, 12), load(14, 13)];
    assert_eq!(carried(old, new), vec![1, 3, 4, 5]);
}

#[test]
fn hoists() {
    let old = vec![load(1, 0), store(1), load(2, 9)];
    let new = vec![load(2, 9), load(1, 0), store(1)];
    assert_eq!(carried(old, new), vec![3, 1, 2]);
}

#[test]
fn copies_under_new_names() {
    let old = vec![load(1, 0), value("+", 2, 1), store(2)];
    let new = vec![load(1, 0), value("+", 2, 1), store(2), load(3, 2), value("+", 4, 3), store(4)];
    assert_eq!(carried(old, new), vec![1, 2, 3, 1, 2, 3]);
}

#[test]
fn splits_a_line() {
    let old = vec![load(1, 0), value("make", 2, 1).reading(7), store(0)];
    let new = vec![load(1, 0), value("copy", 3, 1), value("copy", 4, 7), store(0)];
    assert_eq!(carried(old, new), vec![1, 2, 2, 3]);
}

#[test]
fn spills_between_two_callees() {
    let frames = [0, 0, 1, 1].map(|caller| Frame {
        function: "",
        caller,
    });
    let old = [load(1, 0).in_frame(2), store(2).in_frame(3)];
    let (spill, reload) = (
        Line::new(Kind::Move).writing(8),
        Line::new(Kind::Move).writing(2),
    );
    let mut new = [load(1, 0), spill, reload, store(2)];

    carry_past_moves(
        &old,
        &mut new,
        Kept {
            variables: false,
            blocks: false,
        },
        &frames,
    );
    assert_eq!(frames_of(&new), vec![2, 1, 3, 3]);
}
