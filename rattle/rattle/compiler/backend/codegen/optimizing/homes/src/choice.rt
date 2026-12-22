// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Chooses between registers and memory, by the instructions that a local's uses would take.

ghost { from Rattle.o3_homes.specs.Bounds use AreLinks };

use crate::LARGEST_IN_REGISTERS;
use crate::rows::{Form, Link, Row, STALL, moves, words};
use crate::survey::Call;

/// How often the choices follow those of linked locals.
const ROUNDS: u32 = 4;

/// What it takes to move a piece to another place in a word.
const SHIFTS: u64 = 3;

/// How many registers a value may take before others have to be spilled.
const FREE_REGISTERS: u64 = 5;

/// How many words the loads of a function's opened locals may have in all.
const MOST_OPENED: u64 = 4096;

const LARGEST_PEEKED: u64 = 64;

#[derive(Clone, Copy)]
struct Costs {
    in_registers: u64,
    in_memory: u64,
}

pub(crate) fn choose(rows: &mut Vec<Row>, links: &mut Vec<Link>, calls: &[Call])
    requires { AreLinks links.old (length rows.old) }
    ensures rows { length rows.new ≡ length rows.old }
    ensures links { AreLinks links.new (length rows.old) }
{
    find_relays(rows, links);
    find_built(rows, links);
    let in_words = find_words(rows, links);
    let alone = all_alone(rows, &in_words, calls);
    follow(rows, &alone, &in_words, true);

    // A round moves locals one way only, so that two neighbors don't trade places.
    for round in 0..ROUNDS {
        let costs = with_links(rows, links, &alone, &in_words, calls);
        follow(rows, &costs, &in_words, round % 2 == 1);
    }
    limit_opened(rows);
}

/// Each load of an opened local is a line for each word, until those that nothing reads are dropped.
fn limit_opened(rows: &mut Vec<Row>)
    ensures { length rows.new ≡ length rows.old }
{
    let mut left = MOST_OPENED;
    for row in 0..rows.len() {
        let size = rows[row].cut.size;
        let is_opened = matches!(rows[row].form, Form::Scalars | Form::Words);
        if size > LARGEST_IN_REGISTERS && is_opened {
            let loads = rows[row].writes.len() as u64;
            match left.checked_sub(words(size).saturating_mul(loads.max(1))) {
                Some(rest) => left = rest,
                None => rows[row].form = Form::Memory,
            }
        }
    }
}

/// Sends locals back to registers, now that it is known which copies stay.
pub(crate) fn reconsider(rows: &mut Vec<Row>, links: &[Link], calls: &[Call])
    requires { AreLinks links.now (length rows.old) }
    ensures { length rows.new ≡ length rows.old }
{
    let in_words = find_words(rows, links);
    let alone = all_alone(rows, &in_words, calls);
    for _round in 0..ROUNDS {
        let costs = with_links(rows, links, &alone, &in_words, calls);
        follow(rows, &costs, &in_words, false);
    }
    limit_opened(rows);
}

fn all_alone(rows: &[Row], in_words: &[bool], calls: &[Call]) -> Vec<Costs>
    requires { length in_words.now ≡ length rows.now }
    ensures { length result ≡ length rows.now }
{
    let mut alone = Vec::new();
    for row in 0..rows.len() {
        alone.push(costs_alone(&rows[row], in_words[row], calls));
    }
    alone
}

/// The fields of such a local are stored, and their links to it count for nothing.
fn find_relays(rows: &mut Vec<Row>, links: &mut Vec<Link>)
    requires { AreLinks links.old (length rows.old) }
    ensures rows { length rows.new ≡ length rows.old }
    ensures links { AreLinks links.new (length rows.old) }
{
    for row in 0..rows.len() {
        if rows[row].suits_relay() {
            rows[row].form = Form::Relay;
        }
    }
    for index in 0..links.len() {
        let link = links[index];
        // It is built only inside a value that is built in its place.
        if rows[link.part].form == Form::Relay && rows[link.whole].form != Form::Relay {
            rows[link.part].form = Form::Memory;
        }
        if rows[link.whole].form == Form::Relay {
            let cost = moves(rows[link.part].cut.size).saturating_mul(link.weight);
            let uses = &mut rows[link.part].uses;
            uses.stored = uses.stored.saturating_add(link.weight);
            uses.in_memory = uses.in_memory.saturating_add(cost);
            links[index] = Link { weight: 0, ..link };
        }
    }
}

/// What lies in line with a local that is built is built too.
fn find_built(rows: &mut Vec<Row>, links: &[Link])
    requires { AreLinks links.now (length rows.old) }
    ensures { length rows.new ≡ length rows.old }
{
    for _round in 0..ROUNDS {
        for link in links {
            let (from, to) = link.ends();
            rows[to].uses.is_built |= rows[from].uses.is_built;
        }
    }
}

/// Words serve a local that mostly moves whole, if they also serve those that it is linked to.
fn find_words(rows: &[Row], links: &[Link]) -> Vec<bool>
    requires { AreLinks links.now (length rows.now) }
    ensures { length result ≡ length rows.now }
{
    let mut in_words = Vec::new();
    for row in rows {
        in_words.push(suits_words(row));
    }
    for _round in 0..ROUNDS {
        for link in links {
            let lines_up = in_words[link.whole] && in_words[link.part] && link.offset % 8 == 0;
            let (whole, part) = (&rows[link.whole], &rows[link.part]);
            let has_storage = whole.is_storage | part.is_storage | whole.is_spare | part.is_spare;
            if link.weight > 0 && !lines_up && !has_storage {
                in_words[link.whole] = false;
                in_words[link.part] = false;
            }
        }
    }
    in_words
}

fn suits_words(row: &Row) -> bool {
    let uses = &row.uses;
    let saved = row.cut.pieces.saturating_sub(words(row.cut.size));
    let moved = uses.loaded.saturating_add(uses.stored);
    let pays = uses.read_whole > 0 && uses.peeked.saturating_mul(2) <= saved.saturating_mul(moved);
    !uses.is_parted && (uses.peeks == 0 || (saved > 0 && pays))
}

fn registers_for(row: &Row, in_words: bool) -> u64 {
    if in_words {
        words(row.cut.size)
    } else {
        row.cut.pieces
    }
}

fn costs_alone(row: &Row, in_words: bool, calls: &[Call]) -> Costs {
    let uses = &row.uses;
    let count = registers_for(row, in_words);
    // Words that only move go two at a time, and a part has to be cut out of its word.
    let (moved, cuts) = if in_words {
        (count / 2 + count % 2, uses.peeked)
    } else {
        (count, 0)
    };
    let needed = if uses.read_whole > 0 {
        moved
    } else {
        uses.peeks.min(count)
    };

    let ends = uses
        .written
        .saturating_add(uses.read_whole.max(uses.peeked));
    let spills = crossed(row, calls).saturating_mul(2).min(ends);
    let in_registers = needed
        .saturating_mul(uses.loaded.saturating_add(spills))
        .saturating_add(moved.saturating_mul(uses.stored))
        .saturating_add(cuts)
        .saturating_add(crowding(row, needed));
    Costs {
        in_registers: in_registers.min(most_if_peeked(row, in_words)),
        in_memory: uses.in_memory.saturating_add(waits(row, uses.is_built)),
    }
}

/// A value that is loaded only for its parts costs a load for each part that is read, since a load
/// can wait for its reader.
fn most_if_peeked(row: &Row, in_words: bool) -> u64 {
    let uses = &row.uses;
    let moves_on = uses.read_whole > 0 || uses.stored > 0;
    if in_words || uses.is_filled || moves_on || row.cut.size > LARGEST_PEEKED {
        u64::MAX
    } else {
        uses.peeked
    }
}

/// A value of many words leaves too few registers for the rest. Floats have their own.
fn crowding(row: &Row, registers: u64) -> u64 {
    if row.cut.has_float {
        return 0;
    }
    registers
        .saturating_sub(FREE_REGISTERS)
        .saturating_mul(row.uses.written)
}

/// What its copies wait for, if narrow stores wrote it.
fn waits(row: &Row, is_built: bool) -> u64 {
    if is_built {
        row.uses.copied.saturating_mul(STALL)
    } else {
        0
    }
}

/// The weight of the calls after which the value is still needed.
pub(crate) fn crossed(row: &Row, calls: &[Call]) -> u64 {
    let mut total: u64 = 0;
    let mut is_start = true;
    for &bound in &row.live {
        // A range that ends at a call's read has the next point as its bound.
        let before = weight_before(calls, bound.saturating_sub(!is_start as u64));
        total = if is_start {
            total.wrapping_sub(before)
        } else {
            total.wrapping_add(before)
        };
        is_start = !is_start;
    }
    total
}

fn weight_before(calls: &[Call], point: u64) -> u64 {
    let count = calls.partition_point(|call| call.point < point);
    if count > 0 {
        calls[count - 1].so_far
    } else {
        0
    }
}

/// A link is free if both ends line up, in memory or in registers.
fn with_links(
    rows: &[Row],
    links: &[Link],
    alone: &[Costs],
    in_words: &[bool],
    calls: &[Call],
) -> Vec<Costs>
    requires {
        AreLinks links.now (length rows.now)
        × (length alone.now ≡ length rows.now)
        × (length in_words.now ≡ length rows.now)
    }
    ensures { length result ≡ length rows.now }
{
    let mut costs = alone.to_vec();
    let in_parts = written_in_parts(rows, links);
    for row in 0..rows.len() {
        let wait = waits(&rows[row], in_parts[row] && !rows[row].uses.is_built);
        costs[row].in_memory = costs[row].in_memory.saturating_add(wait);
    }
    for link in links {
        let (from, to) = link.ends();
        let is_opened = rows[from].is_parameter && is_read_soon(&rows[to], calls);
        let wait = if in_parts[from] || is_opened {
            STALL
        } else {
            0
        };
        let copy = link.copy.saturating_add(wait.saturating_mul(link.weight));
        if link.is_missed {
            add_copy(&mut costs, to, rows[from].form, copy);
        }
        if from != to {
            if link.is_missed {
                add_copy(&mut costs, from, rows[to].form, copy);
            }
            let moved = registers_for(&rows[link.part], in_words[link.part]);
            let cost = moved.saturating_mul(link.weight);
            let is_askew = link.offset % 8 != 0;
            add_link(&mut costs, link.whole, rows[link.part].form, cost, is_askew);
            add_link(&mut costs, link.part, rows[link.whole].form, cost, is_askew);
        }
    }
    costs
}

/// Whether only its parts are read, and before any call. The caller may just have stored them.
fn is_read_soon(row: &Row, calls: &[Call]) -> bool {
    row.uses.read_whole == 0 && crossed(row, calls) == 0
}

/// Whether narrow stores would write each local: it is built, or comes from registers.
fn written_in_parts(rows: &[Row], links: &[Link]) -> Vec<bool>
    requires { AreLinks links.now (length rows.now) }
    ensures { length result ≡ length rows.now }
{
    let mut in_parts = Vec::new();
    for row in rows {
        in_parts.push(row.uses.is_built);
    }
    for link in links {
        let (from, to) = link.ends();
        in_parts[to] |= rows[from].form != Form::Memory && link.weight > 0;
    }
    in_parts
}

fn add_copy(costs: &mut Vec<Costs>, row: usize, other: Form, cost: u64)
    requires { row < length costs.old }
    ensures { length costs.new ≡ length costs.old }
{
    if other == Form::Memory {
        costs[row].in_memory = costs[row].in_memory.saturating_add(cost);
    }
}

fn add_link(costs: &mut Vec<Costs>, row: usize, other: Form, cost: u64, is_askew: bool)
    requires { row < length costs.old }
    ensures { length costs.new ≡ length costs.old }
{
    let mut own = costs[row];
    if other == Form::Memory {
        own.in_registers = own.in_registers.saturating_add(cost);
    } else {
        own.in_memory = own.in_memory.saturating_add(cost);
        if is_askew {
            own.in_registers = own.in_registers.saturating_add(cost.saturating_mul(SHIFTS));
        }
    }
    costs[row] = own;
}

fn follow(rows: &mut Vec<Row>, costs: &[Costs], in_words: &[bool], to_memory: bool)
    requires {
        (length costs.now ≡ length rows.old) × (length in_words.now ≡ length rows.old)
    }
    ensures { length rows.new ≡ length rows.old }
{
    for row in 0..rows.len() {
        if rows[row].has_choice() {
            let was_in_memory = rows[row].form == Form::Memory;
            let is_cheaper = costs[row].in_memory < costs[row].in_registers;
            let is_in_memory = if to_memory {
                was_in_memory || is_cheaper
            } else {
                was_in_memory && is_cheaper
            };
            rows[row].form = form(is_in_memory, in_words[row]);
        }
    }
}

fn form(is_in_memory: bool, in_words: bool) -> Form {
    if is_in_memory {
        Form::Memory
    } else if in_words {
        Form::Words
    } else {
        Form::Scalars
    }
}
