// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A line of letters for each thread.

#![dialect(Rust)]

use super::{LETTERS, largest, letter, milliseconds};
use crate::events::Name;
use crate::replay::{Run, State, Stretch, Thread};

const COLUMNS: usize = 100;

// What a thread may be doing, after the phases that have a letter.
const OTHER: usize = LETTERS;
const LOCKED: usize = LETTERS + 1;
const WAITING: usize = LETTERS + 2;
const ACTIVITIES: usize = LETTERS + 3;

pub fn threads(text: &mut String, run: &Run, phases: &[Name]) {
    let width = run.end.time / COLUMNS as u64 + 1;
    text.push_str(&format!("\nThreads, with {} ms to a column", milliseconds(width)));
    text.push_str(" (+ is another phase, # a lock and . a wait)\n");

    for index in 0..run.threads.len() {
        let times = times(&run.threads[index], phases, width);
        let mut line = format!("{:>4} ", index + 1);
        for column in 0..COLUMNS {
            line.push(
                match largest(&times[column * ACTIVITIES..(column + 1) * ACTIVITIES], 1).pop() {
                    None => ' ',
                    Some(LOCKED) => '#',
                    Some(WAITING) => '.',
                    Some(rank) => letter(rank),
                },
            );
        }
        text.push_str(line.trim_end());
        text.push('\n');
    }
}

/// For each column, the time of each activity.
fn times(thread: &Thread, phases: &[Name], width: u64) -> Vec<u64> {
    let mut times = vec![0u64; COLUMNS * ACTIVITIES];
    for stretch in &thread.stretches {
        let (activity, mut start) = (activity(*stretch, phases), stretch.start);
        while start < stretch.end {
            let column = start / width;
            let end = stretch.end.min((column + 1) * width);
            times[column as usize * ACTIVITIES + activity] += end - start;
            start = end;
        }
    }
    times
}

fn activity(stretch: Stretch, phases: &[Name]) -> usize {
    match stretch.state {
        State::Locked => LOCKED,
        State::Waiting => WAITING,
        State::Running | State::Kernel => phases
            .iter()
            .position(|it| *it == stretch.context.phase)
            .unwrap_or(OTHER),
    }
}
