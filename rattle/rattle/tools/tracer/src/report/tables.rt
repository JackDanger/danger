// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The tables of totals.

#![dialect(Rust)]

use super::{largest, letter, milliseconds, phase_name, ratio};
use crate::replay::{Run, SHARE_PARTS};

pub fn phases(text: &mut String, run: &Run, shares: &[u64], rows: usize) {
    let phases = largest(shares, rows);
    heading(
        text,
        "Phases, in ms",
        "wall threads alone busy cpu kernel locks faults",
    );
    for rank in 0..phases.len() {
        let it = run.totals[phases[rank]];
        let wall = it.share / SHARE_PARTS;
        cell(text, &milliseconds(wall));
        cell(text, &ratio(it.busy, wall));
        for time in [it.alone, it.busy, it.processor, it.kernel, it.locked] {
            cell(text, &milliseconds(time));
        }
        cell(text, &it.faults.to_string());
        end_row(
            text,
            &format!("{}: {}", letter(rank), phase_name(run, phases[rank])),
        );
    }
    count_rest(text, shares, rows);
}

pub fn zones(text: &mut String, run: &Run, rows: usize) {
    let own: Vec<u64> = run.totals.iter().map(|it| it.own).collect();
    heading(text, "Zones, in ms", "own total longest calls");
    for name in largest(&own, rows) {
        let it = run.totals[name];
        for time in [it.own, it.total, it.longest] {
            cell(text, &milliseconds(time));
        }
        cell(text, &it.calls.to_string());
        end_row(text, run.names.text(name));
    }
    count_rest(text, &own, rows);
}

pub fn counters(text: &mut String, run: &Run, rows: usize) {
    let counted: Vec<u64> = run.totals.iter().map(|it| it.counted).collect();
    let names = largest(&counted, rows);
    if !names.is_empty() {
        heading(text, "Counters", "calls sum");
    }
    for name in names {
        cell(text, &counted[name].to_string());
        cell(text, &run.totals[name].sum.to_string());
        end_row(text, run.names.text(name));
    }
    count_rest(text, &counted, rows);
}

pub fn heap(text: &mut String, run: &Run, rows: usize) {
    let traffic: Vec<u64> = run
        .totals
        .iter()
        .map(|it| it.allocated + it.freed)
        .collect();
    let phases = largest(&traffic, rows);
    if !phases.is_empty() {
        heading(
            text,
            "The heap by phase, in KiB, without inlined calls",
            "blocks taken freed live",
        );
    }
    for phase in phases {
        let it = run.totals[phase];
        for number in [
            it.allocations,
            it.allocated / 1024,
            it.freed / 1024,
            it.most_live as u64 / 1024,
        ] {
            cell(text, &number.to_string());
        }
        end_row(text, phase_name(run, phase));
    }
    count_rest(text, &traffic, rows);
}

fn count_rest(text: &mut String, amounts: &[u64], rows: usize) {
    let count = amounts.iter().filter(|it| **it > 0).count();
    if count > rows {
        end_row(text, &format!("({} more)", count - rows));
    }
}

pub fn heading(text: &mut String, title: &str, columns: &str) {
    text.push_str(&format!("\n{title}\n"));
    for column in columns.split(' ') {
        cell(text, column);
    }
    text.push('\n');
}

pub fn cell(text: &mut String, contents: &str) {
    text.push_str(&format!(" {contents:>9}"));
}

pub fn end_row(text: &mut String, name: &str) {
    text.push_str(&format!("  {name}\n"));
}
