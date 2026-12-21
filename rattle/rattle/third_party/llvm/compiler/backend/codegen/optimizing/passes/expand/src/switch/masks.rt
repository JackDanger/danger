//===- llvm/CodeGen/TargetLowering.h - Target Lowering Info -----*- C++ -*-===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
// Modified by Anthropic, 2026-12-14

//! The keys of a switch that lead to one block, as the bits of a mask.

ghost { from Rattle.expand.specs.View use RowOf };
ghost {
  from Rattle.expand_theory.specs.Choosing use
    Marks, Near, Reaches, Rising, SetOf, cases_of, hits, to_at
};
ghost { from Rattle.mid.specs.Grown use Sized };

use ids::{Case, Label, Run};
use mid::{Func, LISTS, Otherwise};

/// A mask has a bit for this many numbers. The bit after them stands for every other number.
pub const REACH: u64 = 63;

/// A mask starts below this, so that no number in its reach wraps.
pub const BASE_LIMIT: u64 = 1 << 63;

/// Whether the first row with the key leads to the block.
fn leads(f: &Func, cases: Run, key: u64, to: Label) -> bool
    requires { Sized f.now × (cases.first + cases.len ≤ f.now.ncases) }
    ensures { result ≡ hits (cases_of f.now cases) to.id key }
{
    for row in cases.first..cases.first + cases.len {
        let case = f.cases[row as usize];
        if case.key == key {
            return case.to.id == to.id;
        }
    }
    false
}

/// The numbers from `least` on that lead to the block.
fn mask_for(f: &Func, cases: Run, to: Label, least: u64) -> u64
    requires { Sized f.now × (cases.first + cases.len ≤ f.now.ncases) × (least < 2 ^ 63) }
    ensures { Marks 63 result (λ j. hits (cases_of f.now cases) to.id (least + j)) }
{
    let mut mask = 0;
    for k in 0..REACH {
        if leads(f, cases, least + k, to) {
            mask |= 1u64 << k;
        }
    }
    mask
}

/// The numbers `least + k` whose bit `k` is set, of which `key` is one.
#[derive(Clone, Copy)]
pub struct Set {
    pub least: u64,
    pub mask: u64,
    pub key: u64,
}

/// The keys that lead where the case at `row` does.
pub fn set_of(f: &Func, cases: Run, row: u32) -> Set
    requires {
        Sized f.now
        × Rising f.now cases
        × Near f.now cases
        × (cases.first ≤ row)
        × (row < cases.first + cases.len)
    }
    ensures {
        Reaches result.least result.mask result.key
        × SetOf (cases_of f.now cases) (to_at f.now row) result.least result.mask
    }
{
    let most = f.cases[(cases.first + cases.len - 1) as usize].key;
    let least = if most < REACH {
        0
    } else {
        f.cases[cases.first as usize].key
    };
    let Case { key, to } = f.cases[row as usize];
    let mask = mask_for(f, cases, to, least);
    Set { least, mask, key }
}

pub fn case_at(f: &Func, cases: Run, k: u32) -> Case {
    f.cases[(cases.first as usize + k as usize) % LISTS]
}

/// The most masks that one set of cases takes.
pub(crate) const MAX_MASKS: u64 = 3;

/// The rows that a case may need: one when sorted, three for masks, and one that is kept for it.
const ROWS_PER_CASE: usize = 5;

/// Whether the table of cases has room for masks in every switch.
pub fn has_room(f: &Func) -> bool {
    f.ncases <= LISTS / ROWS_PER_CASE
}

/// Whether one mask reaches every key.
pub fn in_reach(f: &Func, cases: Run) -> bool {
    let mut least = u64::MAX;
    let mut most = 0;
    for k in 0..cases.len {
        let key = case_at(f, cases, k).key;
        least = least.min(key);
        most = most.max(key);
    }
    most.saturating_sub(least) < REACH && least < BASE_LIMIT
}

/// The first row, counted from the run's start, that leads to the block.
pub fn first_to(f: &Func, cases: Run, to: Label) -> Option<u32>
    ensures { RowOf cases result }
{
    for k in 0..cases.len {
        if case_at(f, cases, k).to.id == to.id {
            return Some(k);
        }
    }
    None
}

fn has_case(f: &Func, cases: Run, key: u64, to: Label) -> bool {
    for k in 0..cases.len {
        let case = case_at(f, cases, k);
        if case.key == key && case.to.id == to.id {
            return true;
        }
    }
    false
}

/// Whether the case lies past the second key of a span, which takes two tests however long it is.
fn is_spanned(f: &Func, cases: Run, case: Case) -> bool {
    case.key >= 2
        && has_case(f, cases, case.key - 1, case.to)
        && has_case(f, cases, case.key - 2, case.to)
}

/// The block that needs no test of its own.
fn rest_of(f: &Func, cases: Run, otherwise: Otherwise, first: Option<Label>) -> Label {
    if let Otherwise::Goto { to } = otherwise {
        return to;
    }
    let mut rest = case_at(f, cases, 0).to;
    for k in 0..cases.len {
        let to = case_at(f, cases, k).to;
        match first {
            Some(b) if b.id == to.id => {}
            _ => rest = to,
        }
    }
    rest
}

/// How many tests of single keys and of spans' ends the masks must replace, for 1 to 3 masks.
/// The numbers are LLVM's.
const MIN_TESTS: [u32; 3] = [3, 5, 6];

fn pays(f: &Func, cases: Run, rest: Label) -> bool {
    let mut masks = 0usize;
    let mut tests = 0u32;
    for k in 0..cases.len {
        let case = case_at(f, cases, k);
        if case.to.id == rest.id {
            continue;
        }
        if first_to(f, cases, case.to) == Some(k) {
            masks = masks.saturating_add(1);
        }
        if !is_spanned(f, cases, case) {
            tests = tests.saturating_add(1);
        }
    }
    are_worth(masks, tests)
}

/// Whether so many masks pay for so many tests.
pub fn are_worth(masks: usize, tests: u32) -> bool {
    1 <= masks && masks <= MIN_TESTS.len() && tests >= MIN_TESTS[masks - 1]
}

/// The row, counted from the run's start, whose block is to be tested for, if masks pay or
/// `has_begun`. `first` goes before the others.
pub fn row_to_test(
    f: &Func,
    cases: Run,
    otherwise: Otherwise,
    first: Option<Label>,
    has_begun: bool,
) -> Option<u32>
    ensures { RowOf cases result }
{
    if cases.len as u64 > REACH {
        return None;
    }
    let rest = rest_of(f, cases, otherwise, first);
    if !has_begun && !pays(f, cases, rest) {
        return None;
    }
    if let Some(b) = first {
        if let Some(k) = first_to(f, cases, b) {
            return Some(k);
        }
    }
    for k in 0..cases.len {
        if case_at(f, cases, k).to.id != rest.id {
            return Some(k);
        }
    }
    None
}
