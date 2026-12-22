// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Shows a run as text, or to a viewer.

#![dialect(Rust)]

mod chain;
mod json;
mod tables;
mod timeline;

use crate::events::{NO_NAME, Name};
use crate::replay::{Context, Run};
pub use json::json;

/// This many phases have a letter in the timeline.
const LETTERS: usize = 26;

/// A table has at most `rows` rows.
pub fn text(run: &Run, rows: usize) -> String {
    let (mut busy, mut alone, mut shares) = (0, 0, Vec::new());
    for totals in &run.totals {
        busy += totals.busy;
        alone += totals.alone;
        shares.push(totals.share);
    }

    let (length, threads, events) = (milliseconds(run.end.time), run.threads.len(), run.events);
    let (mean, one, none) = (
        ratio(busy, run.end.time),
        milliseconds(alone),
        milliseconds(run.idle),
    );
    let mut text =
        format!("{length} ms without loading or exiting, {threads} threads, {events} events.\n");
    text.push_str(
        &format!("Busy threads: {mean} on average, one for {one} ms, none for {none} ms.\n"),
    );

    tables::phases(&mut text, run, &shares, rows);
    timeline::threads(&mut text, run, &largest(&shares, LETTERS.min(rows)));
    chain::describe(&mut text, run, rows);
    tables::zones(&mut text, run, rows);
    tables::counters(&mut text, run, rows);
    tables::heap(&mut text, run, rows);
    text
}

/// The places of the largest amounts that aren't zero, largest first.
fn largest(amounts: &[u64], most: usize) -> Vec<usize> {
    let mut ranked = Vec::new();
    for place in 0..amounts.len() {
        if amounts[place] > 0 {
            ranked.push((u64::MAX - amounts[place], place));
        }
    }
    ranked.sort();
    ranked.iter().take(most).map(|it| it.1).collect()
}

fn letter(rank: usize) -> char {
    if rank < LETTERS {
        (b'a' + rank as u8) as char
    } else {
        '+'
    }
}

fn phase_name(run: &Run, phase: Name) -> &str {
    if phase == NO_NAME {
        "(no phase)"
    } else {
        run.names.text(phase)
    }
}

fn title(run: &Run, context: Context) -> String {
    labeled(run, phase_name(run, context.phase), context.label)
}

fn labeled(run: &Run, name: &str, label: Name) -> String {
    if label == NO_NAME {
        name.to_string()
    } else {
        format!("{name} [{}]", run.names.text(label))
    }
}

fn milliseconds(nanoseconds: u64) -> String {
    let hundredths = (nanoseconds + 5000) / 10_000;
    format!("{}.{:02}", hundredths / 100, hundredths % 100)
}

fn ratio(amount: u64, unit: u64) -> String {
    let tenths = (amount * 10 + unit / 2).checked_div(unit).unwrap_or(0);
    format!("{}.{}", tenths / 10, tenths % 10)
}
