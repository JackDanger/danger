// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The data of a block.

use bytes::store16;
use common::{Bits, Error, SLACK, copy, copy_exact, copy_short};
use crate::table::{NUMBER, Step, Table};
use crate::tables::{AWAY, Tables, distances, lengths, literals};

/// What a loop keeps at hand of a table.
#[derive(Clone, Copy)]
struct View<'a> {
    table: &'a Table,
    mask: u64,
    steps: &'a [Step],
    totals: &'a [u8],
    ghost room: { specs.HasRoom table.now table.now.bits },
    ghost same: {
        (mask ≡ 2 ^ table.now.bits - 1) × (steps.now ≡ table.now.steps) × (totals.now ≡ table.now.totals)
    },
}

/// Literals or a short match, with no branch on which it is.
#[inline(always)]
fn write(window: &mut [u8], end: usize, step: &Step, distance: usize) -> usize
    requires room { end + 34 ≤ length window.old }
    requires short { step.now.count ≤ 2 × step.now.run ≤ 32 }
    requires distance { step.now.run ≤ distance × distance ≤ end }
    ensures end { result ≡ end + step.now.count + step.now.run }
    ensures written { take result window.new ≡ specs.stepped step.now distance (take end window.old) }
{
    store16(window, end, step.low);
    copy_short(
        window,
        end + step.count as usize,
        step.run as usize,
        distance,
    )
}

#[inline(always)]
fn view(table: &Table) -> View<'_>
    requires { specs.HasRoom table.now table.now.bits }
    ensures { result.table.now ≡ table.now }
{
    View {
        table,
        mask: table.mask(),
        steps: table.steps.as_slice(),
        totals: table.totals.as_slice(),
    }
}

/// A place in the input and the output, with the index of the next entry and its total.
#[derive(Clone, Copy)]
struct Place {
    bits: Bits,
    at: usize,
    total: u64,
    end: usize,
}

#[inline(always)]
fn place(view: View<'_>, bits: Bits, end: usize) -> Place
    ensures same { (result.bits ≡ bits) × (result.end ≡ end) }
    ensures fits { result.at < length view.steps.now × result.total < 2 ^ 8 }
    ensures looked { (input : List ℕ) → specs.Reads input bits 12 → specs.Looked view.table.now input result }
{
    let at = (bits.word & view.mask) as usize;
    Place {
        bits,
        at,
        total: view.totals[at] as u64,
        end,
    }
}

/// Takes an entry that is a whole step. The next lookup comes first, since everything waits for it.
#[inline(always)]
fn whole(main: View<'_>, p: Place, window: &mut [u8]) -> Option<Place>
    requires filled { (ds : List ℕ) × specs.HasEntries main.table.now ds }
    requires looked { (input : List ℕ) × specs.Looked main.table.now input p }
    requires whole { p.total < 128 × 25 ≤ p.bits.count × p.bits.count < 64 }
    requires room { 128 < p.end × p.end + 34 ≤ length window.old }
    ensures {
        (ds input : List ℕ) (n : ℕ)
        → specs.HasEntries main.table.now ds
        → specs.Looked main.table.now input p
        → specs.Reads input p.bits (37 + n)
        → specs.Moves main.table.now ds input p window.old 25 34 (12 + n) window.new result
    }
{
    let mut next = place(main, p.bits.skip(p.total), p.end);
    let step = &main.steps[p.at];
    let distance = step.number(p.bits.word);
    if distance > p.end {
        return None;
    }
    next.end = write(window, p.end, step, distance);
    Some(next)
}

/// Takes a match whose length is at `p`, and whose distance is at `q`.
#[inline(always)]
fn split(main: View<'_>, back: View<'_>, p: Place, q: Place, window: &mut [u8]) -> Option<Place>
    requires split { (input : List ℕ) × specs.Splits main.table.now back.table.now input p q }
    requires room { p.end + 322 ≤ length window.old }
    ensures {
        (input : List ℕ)
        → specs.Splits main.table.now back.table.now input p q
        → specs.Moves main.table.now (specs.lengths_of back.table.now.code) input p window.old 48 258 12 window.new
            result
    }
{
    let run = main.steps[p.at].number(p.bits.word);
    let mut next = place(
        main,
        p.bits.skip(p.total + q.total - 2 * NUMBER as u64),
        p.end,
    );
    let distance = back.steps[q.at].number(q.bits.word);
    if distance > p.end {
        return None;
    }
    next.end = copy(window, p.end, run, distance);
    Some(next)
}

/// Goes on while the tables have the symbols, the input has eight bytes and the output has room.
#[inline(never)]
fn fast(
    tables: &Tables,
    input: &[u8],
    bits: Bits,
    window: &mut [u8],
    end: usize,
) -> Option<(Bits, usize)>
    requires ready { specs.Ready tables.now }
    requires reads { specs.Reads input.now bits 12 }
    requires long { 8 ≤ length input.now × 322 ≤ length window.old }
    requires end { 128 < end × end ≤ length window.old }
    ensures { specs.Went tables.now input.now 0 0 bits (take end window.old) window.new result }
{
    let (stop, last) = (input.len() - 8, window.len() - SLACK);
    let (main, back) = (view(&tables.main), view(&tables.back));
    let mut p = place(main, bits, end);
    'steps: while p.bits.next <= stop && p.end <= last {
        p.bits = p.bits.refill(input);
        if p.total < NUMBER as u64 {
            p = whole(main, p, window)?;
            if p.total < NUMBER as u64 {
                p = whole(main, p, window)?;
            }
            continue;
        }
        if p.total == NUMBER as u64 {
            break;
        }
        let q = place(back, p.bits.skip(p.total - NUMBER as u64), p.end);
        if q.total == NUMBER as u64 {
            break;
        }
        p = split(main, back, p, q, window)?;
    }
    Some((p.bits, p.end))
}

#[derive(Clone, Copy)]
enum Found {
    Entry(Step, u8),
    End(u64),
    Nothing,
}

/// The entry for the bits, also if the table has none.
#[inline(always)]
fn find(tables: &Tables, bits: Bits) -> Found
    requires { specs.Ready tables.now }
    ensures {
        (input : List ℕ)
        → specs.Reads input bits 15
        → specs.Finds tables.now (specs.num input (specs.position bits)) result
    }
{
    let p = place(view(&tables.main), bits, 0);
    if p.total != NUMBER as u64 {
        return Found::Entry(tables.main.steps[p.at], p.total as u8);
    }
    let (symbol, length) = tables.main.code.find(bits.word);
    if length == 0 || symbol > 285 {
        Found::Nothing
    } else if symbol < 256 {
        Found::Entry(literals(symbol as u16, 1), length as u8)
    } else if symbol == 256 {
        Found::End(length as u64)
    } else {
        let (step, total) = lengths().entry(symbol - 257, length);
        Found::Entry(step, NUMBER + total)
    }
}

/// A step's literals, with no room to spare.
#[inline(always)]
fn put_literals(window: &mut [u8], end: usize, step: &Step) -> usize
    requires { step.now.count ≤ 2 × end + step.now.count ≤ length window.old }
    ensures end { result ≡ end + step.now.count }
    ensures written {
        take result window.new ≡ take end window.old ++ take step.now.count (specs.little_endian 2 step.now.low)
    }
{
    let count = step.count as usize;
    if window.len() - end >= 2 {
        store16(window, end, step.low);
    } else {
        bytes::put(window, end, step.low.to_le_bytes().split_at(count).0);
    }
    end + count
}

/// Takes an entry of any kind, anywhere.
#[inline(always)]
fn any(
    tables: &Tables,
    bits: Bits,
    step: Step,
    total: u8,
    window: &mut [u8],
    end: usize,
) -> Result<(Bits, usize), Error>
    requires ready { specs.Ready tables.now }
    requires found { (input : List ℕ) × specs.IsNext tables.now input bits step total }
    requires end { end ≤ length window.old }
    ensures {
        (input : List ℕ)
        → specs.IsNext tables.now input bits step total
        → specs.Took tables.now input bits (take end window.old) window.new result
    }
{
    let (bits, run, step, total) = if total < NUMBER {
        (bits, step.run as usize, step, total)
    } else {
        if (total - NUMBER) as u64 > bits.count {
            return Err(Error::Invalid);
        }
        let after = bits.skip((total - NUMBER) as u64);
        let Some((back, more)) = tables.back.number(distances(), after) else {
            return Err(Error::Invalid)
        };
        (after, step.number(bits.word), back, more)
    };
    if total as u64 > bits.count {
        return Err(Error::Invalid);
    }
    let room = window.len() - end;
    if run == 0 {
        if step.count as usize > room {
            return Err(Error::TooSmall);
        }
        return Ok((bits.skip(total as u64), put_literals(window, end, &step)));
    }
    let distance = step.number(bits.word);
    if distance > end {
        return Err(Error::Invalid);
    }
    if run > room {
        return Err(Error::TooSmall);
    }
    Ok((
        bits.skip(total as u64),
        copy_exact(window, end, run, distance),
    ))
}

pub fn symbols(
    tables: &Tables,
    input: &[u8],
    mut bits: Bits,
    window: &mut [u8],
    mut end: usize,
) -> Result<(Bits, usize), Error>
    requires ready { specs.Ready tables.now }
    requires reads { specs.Reads input.now bits 0 }
    requires end { end ≤ length window.old }
    ensures { specs.Gives (specs.rest tables.now input.now bits (take end window.old)) input.now window.new result }
{
    'turns: loop {
        bits = bits.fill(input);
        let (step, total) = match find(tables, bits) {
            Found::Entry(step, total) => (step, total),
            Found::End(length) => {
                return if length > bits.count {
                    Err(Error::Invalid)
                } else {
                    Ok((bits.skip(length), end))
                };
            }
            Found::Nothing => return Err(Error::Invalid),
        };
        let mut reached = any(tables, bits, step, total, window, end)?;
        if input.len() - bits.next >= 8 && reached.1 > AWAY && window.len() - reached.1 >= SLACK {
            let Some(further) = fast(tables, input, reached.0, window, reached.1) else {
                return Err(Error::Invalid)
            };
            reached = further;
        }
        (bits, end) = reached;
    }
}
