// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A switch's cases sorted by key, and its spans: runs of neighboring cases with one target.

ghost { from Rattle.expand.specs.Bands use Banded, Inside, Outside, SortedBelow };
ghost { from Rattle.expand.specs.Depth use breaks, spans_in };
ghost { from Rattle.expand.specs.TheConstants use switch-spans-BANDS as BANDS };
ghost {
  from Rattle.expand_theory.specs.Choosing use
    Inserted, OneSpan, Rising, Sorted, Without, joins_at, key_at, to_at
};
ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.mid.specs.TheConstants use LISTS };

use ids::{Case, Run};
use mid::{Func, Otherwise};
use mid_func::build;
use support::sort;

/// Pushes the cases to `out` in rising order of their keys. Of two cases with one key the first
/// stays.
pub fn sorted(f: &Func, cases: Run, out: &mut Func) -> Run
    requires { Sized f.now × Sized out.old × (cases.first + cases.len ≤ f.now.ncases) }
    ensures {
        Sized out.new
        × (out.old.ncases ≤ out.new.ncases)
        × Sorted f.now cases out.old out.new result
    }
{
    let first = out.ncases;
    let low = insert_lower_bands(f, cases, out);
    let last = Band {
        low,
        high: low,
        is_last: true,
    };
    insert_band(f, cases, out, first, last);
    support::run::from(first, out.ncases)
}

/// The keys from `low` up to `high`, or all from `low` on.
#[derive(Clone, Copy)]
struct Band {
    low: u64,
    high: u64,
    is_last: bool,
}

impl Band {
    fn has(self, key: u64) -> bool
        ensures { (result ≡ true → Inside self key) × (result ≡ false → Outside self key) }
    {
        if key < self.low {
            return false;
        }
        self.is_last || key < self.high
    }
}

/// The most bands before the last.
const BANDS: usize = 256;

/// The fewest cases for each band.
const MIN_BAND: usize = 256;

#[derive(Drop)]
struct Samples {
    keys: [u64; BANDS],
    len: usize,
}

/// Keys from evenly spaced rows, in rising order.
fn samples(f: &Func, cases: Run) -> Samples
    requires { Sized f.now × (cases.first + cases.len ≤ f.now.ncases) }
    ensures { (result.len ≤ BANDS) × (length result.keys ≡ BANDS) }
{
    let mut keys = [0; BANDS];
    let step = MIN_BAND + cases.len as usize / BANDS;
    let (mut at, mut len) = (step, 0);
    while at < cases.len as usize && len < BANDS {
        keys[len] = f.cases[cases.first as usize + at].key;
        len += 1;
        at += step;
    }
    sort::sort(&mut keys[..len]);
    Samples { keys, len }
}

/// Many cases go in by bands of keys, so that in any order an insertion passes only rows of its own
/// band. Returns the key below which all are in.
fn insert_lower_bands(f: &Func, cases: Run, out: &mut Func) -> u64
    requires { Sized f.now × Sized out.old × (cases.first + cases.len ≤ f.now.ncases) }
    ensures {
        Sized out.new
        × (out.old.ncases ≤ out.new.ncases)
        × SortedBelow f.now cases result out.old out.new
    }
{
    if cases.len as usize <= MIN_BAND {
        return 0;
    }
    let (first, ends) = (out.ncases, samples(f, cases));
    let mut low = 0;
    for k in 0..ends.len {
        let high = ends.keys[k];
        if low < high {
            let is_last = false;
            insert_band(f, cases, out, first, Band { low, high, is_last });
            low = high;
        }
    }
    low
}

fn insert_band(f: &Func, cases: Run, out: &mut Func, first: usize, band: Band)
    requires {
        Sized f.now
        × Sized out.old
        × (cases.first + cases.len ≤ f.now.ncases)
        × (first ≤ out.old.ncases)
    }
    ensures {
        Sized out.new
        × (out.old.ncases ≤ out.new.ncases)
        × Banded f.now cases cases.len first band out.old out.new
    }
{
    for k in 0..cases.len {
        let case = f.cases[(cases.first + k) as usize];
        if band.has(case.key) {
            insert(out, first, case);
        }
    }
}

/// Pushes the cases again, but for those that lead where the case at `row` does.
pub fn without(out: &mut Func, cases: Run, row: u32) -> Run
    requires {
        Sized out.old
        × (cases.first + cases.len ≤ out.old.ncases)
        × (cases.first ≤ row)
        × (row < cases.first + cases.len)
    }
    ensures {
        Sized out.new
        × (result.len < cases.len)
        × Without out.old out.new cases (to_at out.old row) result
    }
{
    let first = out.ncases;
    let to = out.cases[row as usize].to;
    for k in cases.first..cases.first + cases.len {
        let case = out.cases[k as usize];
        if k != row && case.to.id != to.id {
            insert(out, first, case);
        }
    }
    support::run::from(first, out.ncases)
}

/// One step of an insertion sort. Cases mostly arrive in rising order, where each step is short.
/// The first case of a key wins.
fn insert(out: &mut Func, first: usize, case: Case)
    requires { Sized out.old × (first ≤ out.old.ncases) }
    ensures {
        Sized out.new
        × (out.old.ncases ≤ out.new.ncases)
        × Inserted first case out.old out.new
        × (out.new.ncases ≤ out.old.ncases + 1)
    }
{
    let mut at = out.ncases;
    while at > first && out.cases[at - 1].key >= case.key {
        at -= 1;
    }
    if at < out.ncases && out.cases[at].key == case.key {
        return;
    }
    build::push_case(out, case);
    if out.full {
        return;
    }
    let mut i = out.ncases - 1;
    while i > at {
        out.cases[i] = out.cases[i - 1];
        i -= 1;
    }
    out.cases[at] = case;
}

/// Whether the sorted case at `i` is in one span with the case before it. With `Otherwise::Stuck`
/// a value that matches no key may go anywhere, so a gap does not separate them.
fn joins(out: &Func, i: u32, otherwise: Otherwise) -> bool
    requires { (0 < i) × (i < LISTS) × (key_at out.now (i - 1) < key_at out.now i) }
    ensures { result ≡ joins_at out.now otherwise i }
{
    let before = out.cases[(i - 1) as usize];
    let case = out.cases[i as usize];
    let joinable = match otherwise {
        Otherwise::Stuck => true,
        Otherwise::Goto { .. } => case.key - before.key == 1,
    };
    joinable && before.to.id == case.to.id
}

/// The row after the span that starts the run.
pub fn first_end(out: &Func, cases: Run, otherwise: Otherwise) -> u32
    requires { Sized out.now × Rising out.now cases × (0 < cases.len) }
    ensures one_span {
        (cases.first < result)
        × (result ≤ cases.first + cases.len)
        × OneSpan out.now otherwise cases.first result
    }
    ensures no_join { result < cases.first + cases.len → joins_at out.now otherwise result ≡ false }
{
    let mut i = cases.first + 1;
    while i < cases.first + cases.len && joins(out, i, otherwise) {
        i += 1;
    }
    i
}

pub fn count(out: &Func, cases: Run, otherwise: Otherwise) -> u32
    requires { Sized out.now × Rising out.now cases × (0 < cases.len) }
    ensures bounds {
        (1 ≤ result)
        × (result ≤ cases.len)
        × (result ≡ 1 → OneSpan out.now otherwise cases.first (cases.first + cases.len))
    }
    ensures one_if_single_span {
        OneSpan out.now otherwise cases.first (cases.first + cases.len) → result ≡ 1
    }
    ensures spans { result ≡ spans_in out.now otherwise cases }
{
    let mut spans = 1;
    for i in cases.first + 1..cases.first + cases.len {
        if !joins(out, i, otherwise) {
            spans += 1;
        }
    }
    spans
}

/// The row at which the nth span starts.
pub fn start(out: &Func, cases: Run, otherwise: Otherwise, nth: u32) -> u32
    requires { Sized out.now × Rising out.now cases × (1 ≤ nth) × (2 ≤ cases.len) }
    ensures inside { (cases.first < result) × (result < cases.first + cases.len) }
    ensures starts {
        let seen = breaks out.now otherwise (cases.first + 1) + nth in
        nth < spans_in out.now otherwise cases
        → (breaks out.now otherwise result + 1 ≡ seen)
          × (breaks out.now otherwise (result + 1) ≡ seen)
    }
{
    let mut seen = 0;
    let mut i = cases.first;
    while seen < nth && i + 1 < cases.first + cases.len {
        i += 1;
        if !joins(out, i, otherwise) {
            seen += 1;
        }
    }
    i
}
