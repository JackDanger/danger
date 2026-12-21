// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The loads that outlast a write to other bytes.

ghost {
  from Rattle.simplify.specs.Walk.Storing use Apart as Apart_, CopiesRow, CopiesSome, Lasted
};
ghost { from Rattle.simplify.specs.Walk.Table use IsIndexed };
ghost { from Rattle.simplify.specs.Walk.Told use WalkOk, table_of };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::walk::memory::key_of;
use crate::walk::memory::reach::stay_apart;
use crate::walk::state::Walk;
use crate::walk::tables::value_table::{ENTRIES, Loaded};
use crate::walk::tables::values::{class, is_of_lanes};
use ids::Class;
use machine::Width;
use mid::Addr;
use mid_func::operand::same_addr;
use support::word;

/// Whether the two ranges surely share no byte: they differ in the displacement alone, by enough.
pub fn are_apart(w: Width, a: Addr, x: Width, b: Addr) -> bool
    ensures { T result → Apart_ w a x b }
{
    let at_zero = Addr {
        base: a.base,
        index: a.index,
        disp: b.disp,
    };
    let from = a.disp as i64;
    let to = b.disp as i64;
    same_addr(at_zero, b)
        && (from + word::bytes(w) as i64 <= to || to + word::bytes(x) as i64 <= from)
}

/// How many of the newest rows a store looks at for loads that outlast it. A word's eight bytes are
/// stored with a load between each two, and all must still be found.
const MAX_RECENT: usize = 48;

/// The same for the words of vectors, which stores of other words often separate from their loads.
const MAX_RECENT_VECTORS: usize = 200;

/// Loads are carried only below this many rows, so that the table keeps room for new values.
const CARRYING_LIMIT: usize = ENTRIES / 4 * 3;

/// Fewer rows say too little of the rate at which the table fills.
const MIN_ROWS_FOR_RATE: usize = 4096;

/// Whether the table, at the rate so far, reaches `CARRYING_LIMIT` before the function ends. A
/// store then looks at half as many rows, so that the later stores still carry some.
fn fills_early(w: &Walk) -> bool
    requires { WalkOk w.now }
{
    let rows = w.t.table.len();
    rows > MIN_ROWS_FOR_RATE && rows * w.f.ninsts > CARRYING_LIMIT * w.out.ninsts
}

/// Gives the new version the recent loads of version `before` that the store did not touch.
pub fn carry_loads(w: &mut Walk, before: u64, from: usize, width: Width, at: Addr)
    requires { WalkOk w.old × IsIndexed at.index }
    ensures { WalkOk w.new × Lasted w.old w.new (CopiesSome w.old before width at) }
{
    let end = w.t.table.len();
    let (recent, vectors) = if fills_early(w) {
        (MAX_RECENT / 2, MAX_RECENT_VECTORS / 2)
    } else {
        (MAX_RECENT, MAX_RECENT_VECTORS)
    };
    let near = if end > recent { end - recent } else { 0 };
    let last = if end > vectors { end - vectors } else { 0 };
    let mut row = if from > last { from } else { last };
    while row < end {
        if w.t.table.len() >= CARRYING_LIMIT {
            return;
        }
        carry_row(w, row, before, width, at, row >= near);
        row += 1;
    }
}

/// Gives the new version the load that the row records, if the store did not touch it.
fn carry_row(w: &mut Walk, row: usize, before: u64, width: Width, at: Addr, near: bool)
    requires { WalkOk w.old × (row < (table_of w.old).nentries) × IsIndexed at.index }
    ensures { WalkOk w.new × Lasted w.old w.new (CopiesRow w.old before width at row) }
{
    if let Loaded::From {
        w: read,
        addr,
        class,
        value,
    } = w.t.table.load_at(&w.analyses.dom, row, before, w.block)
    {
        if near || class == Class::Float || is_of_lanes(w.out, &w.t.values, value) {
            if are_apart(width, at, read, addr) || stay_apart(&w.t.values, width, at, read, addr) {
                w.remember(key_of(w.version.nth, class, read, addr), value);
            }
        }
    }
}
