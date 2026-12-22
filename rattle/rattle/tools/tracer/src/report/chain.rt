// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The longest chain. From the run's end, it follows each wait back to the thread that ended it.

#![dialect(Rust)]

use super::tables::{cell, end_row, heading};
use super::{largest, milliseconds, title};
use crate::replay::{Run, Stretch};
use std::collections::HashMap;

/// In order of time. In the gaps, a thread was waking or starting.
pub fn stretches(run: &Run) -> Vec<Stretch> {
    let (mut chain, mut next) = (Vec::new(), Some(run.end));
    while let Some(end) = next {
        let thread = &run.threads[end.thread];
        let earlier = thread.wakeups.partition_point(|it| it.time <= end.time);
        let start = if earlier == 0 {
            0
        } else {
            thread.wakeups[earlier - 1].time
        };
        next = if earlier == 0 {
            None
        } else {
            Some(thread.wakeups[earlier - 1].cause)
        };

        let mut count = thread.stretches.partition_point(|it| it.start < end.time);
        while count > 0 && thread.stretches[count - 1].end > start {
            count -= 1;
            let mut stretch = thread.stretches[count];
            stretch.start = stretch.start.max(start);
            stretch.end = stretch.end.min(end.time);
            chain.push(stretch);
        }
    }
    chain.reverse();
    chain
}

pub fn describe(text: &mut String, run: &Run, rows: usize) {
    let (mut firsts, mut times, mut places, mut sum) = (Vec::new(), Vec::new(), HashMap::new(), 0);
    for stretch in stretches(run) {
        let key = (stretch.context.phase, stretch.context.label);
        let place = places.get(&key).copied().unwrap_or(firsts.len());
        if place == firsts.len() {
            places.insert(key, place);
            firsts.push(stretch);
            times.push(0u64);
        }
        times[place] += stretch.end - stretch.start;
        sum += stretch.end - stretch.start;
    }

    let waking = milliseconds(run.end.time - sum);
    heading(
        text,
        &format!("The longest chain's largest parts, in ms. Starting and waking took {waking}"),
        "from time",
    );
    let mut shown = largest(&times, rows);
    shown.sort();
    for place in shown {
        cell(text, &milliseconds(firsts[place].start));
        cell(text, &milliseconds(times[place]));
        end_row(text, &title(run, firsts[place].context));
    }
}
