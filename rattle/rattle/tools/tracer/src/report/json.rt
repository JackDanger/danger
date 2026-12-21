// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Writes the Trace Event Format, which many viewers read.

#![dialect(Rust)]

use super::{chain, labeled, phase_name, title};
use crate::replay::{Run, Sample, Stretch};

/// The row of the longest chain, above the threads'.
const CHAIN: usize = 0;

pub fn json(run: &Run) -> String {
    let mut text = String::from("{\"traceEvents\":[");
    name_row(&mut text, CHAIN, "longest chain");
    for stretch in joined(chain::stretches(run)) {
        add_zone(&mut text, run, CHAIN, &title(run, stretch.context), stretch);
    }

    for index in 0..run.threads.len() {
        name_row(&mut text, index + 1, "thread");
        for zone in &run.threads[index].zones {
            let name = labeled(run, run.names.text(zone.name), zone.stretch.context.label);
            add_zone(&mut text, run, index + 1, &name, zone.stretch);
        }
    }

    add_counter(&mut text, "busy threads", &run.busy);
    add_counter(&mut text, "live bytes", &run.live);
    for name in 0..run.sums.len() {
        add_counter(&mut text, run.names.text(name), &run.sums[name]);
    }

    // The last event has a comma after it.
    text.pop();
    text.push_str("\n]}\n");
    text
}

/// Joins neighbors that differ only in their state.
fn joined(stretches: Vec<Stretch>) -> Vec<Stretch> {
    let mut joined: Vec<Stretch> = Vec::new();
    for stretch in stretches {
        let count = joined.len();
        if count > 0
            && joined[count - 1].context == stretch.context
            && joined[count - 1].end == stretch.start
        {
            joined[count - 1].end = stretch.end;
        } else {
            joined.push(stretch);
        }
    }
    joined
}

fn name_row(text: &mut String, row: usize, name: &str) {
    add_event(
        text,
        'M',
        row,
        "thread_name",
        &format!("\"args\":{{\"name\":{}}}", quoted(name)),
    );
}

fn add_zone(text: &mut String, run: &Run, row: usize, name: &str, stretch: Stretch) {
    let (start, length) = (
        microseconds(stretch.start),
        microseconds(stretch.end - stretch.start),
    );
    let phase = quoted(phase_name(run, stretch.context.phase));
    add_event(
        text,
        'X',
        row,
        name,
        &format!("\"ts\":{start},\"dur\":{length},\"cat\":{phase}"),
    );
}

fn add_counter(text: &mut String, name: &str, samples: &[Sample]) {
    for sample in samples {
        let (time, value) = (microseconds(sample.time), sample.value);
        add_event(
            text,
            'C',
            CHAIN,
            name,
            &format!("\"ts\":{time},\"args\":{{\"value\":{value}}}"),
        );
    }
}

fn add_event(text: &mut String, kind: char, row: usize, name: &str, rest: &str) {
    let name = quoted(name);
    text.push_str(
        &format!("\n{{\"ph\":\"{kind}\",\"pid\":1,\"tid\":{row},\"name\":{name},{rest}}},"),
    );
}

fn microseconds(nanoseconds: u64) -> String {
    format!("{}.{:03}", nanoseconds / 1000, nanoseconds % 1000)
}

fn quoted(text: &str) -> String {
    let mut quoted = String::from("\"");
    for it in text.chars() {
        if it < ' ' || it == '"' || it == '\\' {
            quoted.push_str(&format!("\\u{:04x}", it as u32));
        } else {
            quoted.push(it);
        }
    }
    quoted.push('"');
    quoted
}
