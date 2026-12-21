// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Chooses the locals whose values stay in the memory that they are loaded from.

ghost { from Rattle.o3_homes.specs.Bounds use AreLinks };

use crate::choice::crossed;
use crate::rows::{Form, Link, Row, Way};
use crate::survey::Call;

/// How many copies and fields lie between a local and its load, at most.
const ROUNDS: u32 = 4;

/// The field that a value lends, if it is built where it is stored.
#[derive(Clone, Copy)]
struct Field {
    size: u64,
    offset: u64,
}

/// A value that is loaded, or cut from one that is lent, stays if nothing loud comes before its
/// last use.
pub(crate) fn lend(rows: &mut Vec<Row>, links: &mut Vec<Link>, louds: &[Call])
    requires { AreLinks links.old (length rows.old) }
    ensures rows { length rows.new ≡ length rows.old }
    ensures links { AreLinks links.new (length rows.old) }
{
    keep_largest(rows, links);
    for _round in 0..ROUNDS {
        let given = given_by_lent(rows, links);
        for row in 0..rows.len() {
            if may_stay(&rows[row], given[row], louds) {
                rows[row].form = Form::Lent;
            }
        }
    }
    for index in 0..links.len() {
        let link = links[index];
        if rows[link.whole].form == Form::Lent || rows[link.part].form == Form::Lent {
            links[index] = Link {
                weight: 0,
                gain: 0,
                ..link
            };
        }
    }
}

pub(crate) fn in_order(mut points: Vec<u64>) -> Vec<Call> {
    points.sort_unstable();
    let mut louds = Vec::new();
    for &point in points.as_slice() {
        let so_far = louds.len() as u64;
        louds.push(Call {
            point,
            so_far: so_far.saturating_add(1),
        });
    }
    louds
}

fn may_stay(row: &Row, given: usize, louds: &[Call]) -> bool {
    let is_needed = row.is_parameter
        || row.is_storage
        || row.is_spare
        || row.is_narrow
        || row.uses.is_pinned
        || row.uses.is_wanted;
    let is_given = row.uses.loads.saturating_add(given) == row.writes.len();
    row.form == Form::Memory
        && !is_needed
        && !row.cut.is_vector
        && !row.writes.is_empty()
        && is_given
        && crossed(row, louds) == 0
}

/// How many of each local's writes take from one that is lent.
fn given_by_lent(rows: &[Row], links: &[Link]) -> Vec<usize>
    requires { AreLinks links.now (length rows.now) }
    ensures { length result ≡ length rows.now }
{
    let mut given: Vec<usize> = vec![0; rows.len()];
    for link in links {
        let (from, to) = link.ends();
        if link.way != Way::In && rows[from].form == Form::Lent {
            given[to] = given[to].saturating_add(1);
        }
    }
    given
}

/// Only one field of a value may be lent, and only if the value is built where it is stored.
fn keep_largest(rows: &mut Vec<Row>, links: &[Link])
    requires { AreLinks links.now (length rows.old) }
    ensures { length rows.new ≡ length rows.old }
{
    let largest = largest_fields(rows, links);
    for link in links {
        let whole = &rows[link.whole];
        let is_stored = whole.form == Form::Relay && !whole.uses.is_wrapped;
        let is_kept = is_stored && largest[link.whole].offset == link.offset;
        if link.way == Way::In && !is_kept {
            rows[link.part].uses.is_wanted = true;
        }
    }
}

fn largest_fields(rows: &[Row], links: &[Link]) -> Vec<Field>
    requires { AreLinks links.now (length rows.now) }
    ensures { length result ≡ length rows.now }
{
    let mut largest = vec![Field { size: 0, offset: 0 }; rows.len()];
    for link in links {
        let size = rows[link.part].cut.size;
        let is_field = link.way == Way::In && rows[link.part].form == Form::Memory;
        if is_field && size > largest[link.whole].size {
            largest[link.whole] = Field {
                size,
                offset: link.offset,
            };
        }
    }
    largest
}
