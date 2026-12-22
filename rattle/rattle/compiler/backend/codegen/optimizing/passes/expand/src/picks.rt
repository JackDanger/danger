// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The search for switches that only pick numbers, which loads from columns can replace.

use crate::switch::guarded::Guard;
use crate::switch::masks;
use ids::{Label, Run};
use machine::Width;
use mid::{BLOCKS, Func, INSTS, Inst, LISTS, Operand, Otherwise, Term};
use support::word;

/// Fewer cases are better served by selects.
const MIN_CASES: u32 = 3;

/// A table has fewer rows than this, and than so many for each case.
const MAX_ROWS: u64 = 512;

const MAX_SPREAD: u64 = 12;

/// The most numbers that an arm picks, and the most lines that it has.
const MAX_NUMBERS: u32 = 4;

const MAX_LINES: u32 = 24;

pub fn case_to(f: &Func, cases: Run, k: u32) -> Label {
    f.cases[(cases.first as usize + k as usize) % LISTS].to
}

fn line(f: &Func, insts: Run, k: u32) -> Inst {
    f.insts[(insts.first as usize + k as usize) % INSTS]
}

/// How far the greatest key lies above the least.
fn span(f: &Func, cases: Run) -> u64 {
    let mut lo = u64::MAX;
    let mut hi = 0;
    for k in 0..cases.len {
        let key = f.cases[(cases.first as usize + k as usize) % LISTS].key;
        lo = lo.min(key);
        hi = hi.max(key);
    }
    word::sub(hi, lo)
}

/// Whether the keys are enough, and lie close enough together.
pub fn are_dense(f: &Func, cases: Run) -> bool {
    let width = span(f, cases);
    cases.len >= MIN_CASES && width < MAX_ROWS && width < MAX_SPREAD * cases.len as u64
}

/// How many numbers the block moves to registers, if it does nothing else and goes to `join`.
fn numbers_picked(f: &Func, b: Label, join: Label) -> Option<u32> {
    let block = f.blocks[b.id as usize % BLOCKS];
    let Term::Jump { to } = block.term else {
        return None;
    };
    if to.id != join.id || block.insts.len > MAX_LINES {
        return None;
    }
    let mut count = 0u32;
    for k in 0..block.insts.len {
        match line(f, block.insts, k) {
            Inst::Nop => {}
            Inst::Move {
                src: Operand::Imm { .. },
                ..
            } => count = count.saturating_add(1),
            _ => return None,
        }
    }
    Some(count)
}

fn picks_as_many(f: &Func, b: Label, join: Label, count: u32) -> bool {
    match numbers_picked(f, b, join) {
        Some(own) => own == count,
        None => false,
    }
}

/// Where the arms meet, and how many numbers each picks.
#[derive(Clone, Copy)]
struct Picked {
    join: Label,
    count: u32,
}

/// The last number that the block moves to a register.
fn last_number(f: &Func, b: Label) -> u64 {
    let insts = f.blocks[b.id as usize % BLOCKS].insts;
    let mut last = 0;
    for k in 0..insts.len {
        if let Inst::Move {
            src: Operand::Imm { bits },
            ..
        } = line(f, insts, k)
        {
            last = bits;
        }
    }
    last
}

/// Whether the middle one of three cases picks what a neighbor picks, as where an `Ordering` is
/// asked a question. One test tells them apart.
fn asks_once(f: &Func, cases: Run) -> bool {
    let middle = last_number(f, case_to(f, cases, 1));
    cases.len == 3
        && (last_number(f, case_to(f, cases, 0)) == middle
            || last_number(f, case_to(f, cases, 2)) == middle)
}

fn picked_by(f: &Func, cases: Run) -> Option<Picked> {
    if !are_dense(f, cases) {
        return None;
    }
    let first = case_to(f, cases, 0);
    let Term::Jump { to: join } = f.blocks[first.id as usize % BLOCKS].term else {
        return None;
    };
    let count = numbers_picked(f, first, join)?;
    if count == 0 || count > MAX_NUMBERS {
        return None;
    }
    for k in 0..cases.len {
        if !picks_as_many(f, case_to(f, cases, k), join, count) {
            return None;
        }
    }
    if count == 1 && asks_once(f, cases) {
        return None;
    }
    Some(Picked { join, count })
}

/// Whether a number among the keys goes to a default that does more than pick.
fn has_holes(f: &Func, cases: Run, otherwise: Otherwise, p: Picked) -> bool {
    let has_gaps = span(f, cases) >= cases.len as u64;
    match otherwise {
        Otherwise::Goto { to } => has_gaps && !picks_as_many(f, to, p.join, p.count),
        Otherwise::Stuck => false,
    }
}

/// Where the arms meet, if the block's end is a switch that a table can replace.
pub fn table_join(f: &Func, term: Term) -> Option<Label> {
    let Term::Switch {
        cases,
        otherwise,
        ..
    } = term
    else {
        return None;
    };
    let p = picked_by(f, cases)?;
    if has_holes(f, cases, otherwise, p) {
        None
    } else {
        Some(p.join)
    }
}

/// Whether a table can replace the switch, once a mask has told its keys from the gaps.
pub fn wants_mask(f: &Func, cases: Run, otherwise: Otherwise) -> bool {
    match picked_by(f, cases) {
        Some(p) => has_holes(f, cases, otherwise, p) && masks::in_reach(f, cases),
        None => false,
    }
}

/// The narrowest width that holds the number.
fn width_of(most: u64) -> Width {
    if most > 0xFFFF_FFFF {
        Width::W64
    } else if most > 0xFFFF {
        Width::W32
    } else if most > 0xFF {
        Width::W16
    } else {
        Width::W8
    }
}

/// What brings the keys together, if they are dense only when read with a sign.
pub fn wrap_for(f: &Func, cases: Run) -> Option<Guard> {
    let mut all = 0;
    for k in 0..cases.len {
        all |= masks::case_at(f, cases, k).key;
    }
    let w = width_of(all);
    let (mut least, mut most) = (word::mask(w), 0);
    for k in 0..cases.len {
        let key = masks::case_at(f, cases, k).key;
        if key > word::mask(w) / 2 {
            least = least.min(key);
        } else {
            most = most.max(key);
        }
    }
    let by = word::low(w, word::neg(least));
    let together = most.saturating_add(by);
    let is_dense = cases.len >= MIN_CASES && together < MAX_SPREAD * cases.len as u64;
    if is_dense && together < span(f, cases) / 2 {
        Some(Guard::Wrap { w, by })
    } else {
        None
    }
}

/// Whether a line among the first `k` writes the operand, or it is a number.
fn is_own(f: &Func, insts: Run, k: u32, operand: Operand) -> bool {
    let Operand::Reg { reg } = operand else {
        return true;
    };
    for above in 0..k {
        match line(f, insts, above) {
            Inst::Move { dst, .. } | Inst::Zext { dst, .. } | Inst::Bin { dst, .. } => {
                if dst.id == reg.id {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

fn moves_number(f: &Func, insts: Run) -> bool {
    for k in 0..insts.len {
        if let Inst::Move {
            src: Operand::Imm { .. },
            ..
        } = line(f, insts, k)
        {
            return true;
        }
    }
    false
}

/// Whether the block only computes from numbers. Beside a number it may pass a value on, as for the
/// payload that a variant lacks, which goes once the test of the variant is threaded.
fn is_closed(f: &Func, b: Label) -> bool {
    let insts = f.blocks[b.id as usize % BLOCKS].insts;
    if insts.len > MAX_LINES {
        return false;
    }
    let picks = moves_number(f, insts);
    for k in 0..insts.len {
        let closed = match line(f, insts, k) {
            Inst::Nop | Inst::Havoc { .. } => true,
            Inst::Move { .. } => picks,
            Inst::Zext { src, .. } => is_own(f, insts, k, Operand::Reg { reg: src }),
            Inst::Bin { lhs, rhs, .. } => is_own(f, insts, k, lhs) && is_own(f, insts, k, rhs),
            _ => false,
        };
        if !closed {
            return false;
        }
    }
    true
}

/// Whether each arm only computes from numbers.
pub fn are_closed(f: &Func, cases: Run) -> bool {
    for k in 0..cases.len {
        if !is_closed(f, case_to(f, cases, k)) {
            return false;
        }
    }
    true
}

/// Whether a table may replace the switch, once its arms are simplified.
pub fn may_be_table(f: &Func, cases: Run) -> bool {
    are_dense(f, cases) && are_closed(f, cases)
}
