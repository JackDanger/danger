// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Bytes that one function stores and another loads soon after. A load that is wider than the
//! stores before it waits until they are done, so such bytes are loaded by 16. Their stores show
//! which registers are halves, so pairs start there.

use crate::reading::{depth_of, insts_of};
use crate::walk::alone::is_zeroing;
use crate::{at_row, follows};
use machine::Reg;
use wide_low::Loc;
use wide_x64_low::{FIRST_VIRTUAL, Func, Inst};
use x64::{Mem, Op, RSP, Xm};

/// How many rows at the function's start may take its arguments.
const MAX_TAKING: usize = 24;

/// How many rows are read for the call that a store serves, from the store on.
const MAX_TO_CALL: usize = 24;

/// How many rows to each side may hold the other pieces of a value.
const MAX_NEAR: usize = 32;

/// How many pieces to each side count.
const MAX_RUN: usize = 16;

/// The fewest lines on lanes for each call. With fewer, the wider spills and the clearing of upper
/// halves round the calls cost more than the pairs gain.
const MIN_FOR_CALL: u32 = 4;

/// Whether rows compute on the lanes of vectors, and enough of them for the calls.
pub fn works_on_lanes(f: &Func) -> bool {
    let (mut works, mut calls): (u32, u32) = (0, 0);
    for row in 0..f.ninsts {
        match at_row(f, row) {
            Inst::Op {
                op: Op::Vector {
                    by,
                    first,
                    src: Xm::Xmm { xmm },
                    ..
                },
            } if is_zeroing(by, first, xmm) => {}
            Inst::Op {
                op: Op::Vector { .. } | Op::MixLanes { .. },
            } => works = works.saturating_add(1),
            Inst::Call { .. } => calls = calls.saturating_add(1),
            _ => {}
        }
    }
    works > 0 && works / MIN_FOR_CALL >= calls
}

/// Where the function was given what `x` holds.
fn given_in(f: &Func, x: Reg) -> Option<Loc> {
    match moved_from(f, x) {
        Some(Loc::Gpr { reg }) if reg.n >= FIRST_VIRTUAL => match moved_from(f, reg) {
            Some(Loc::Gpr { reg }) if reg.n >= FIRST_VIRTUAL => None,
            found => found,
        },
        found => found,
    }
}

/// What one of the function's first rows moves to `x`.
fn moved_from(f: &Func, x: Reg) -> Option<Loc> {
    let insts = insts_of(f, 0);
    for k in 0..MAX_TAKING.min(insts.len as usize) {
        if let Inst::Move {
            dst: Loc::Gpr { reg },
            src,
        } = at_row(f, insts.first as usize + k)
        {
            if reg.n == x.n {
                return Some(src);
            }
        }
    }
    None
}

/// Whether only stores, vector loads and rows that set registers stand between the row and a call.
fn precedes_call(f: &Func, row: usize, end: usize) -> bool {
    for k in row..row.saturating_add(MAX_TO_CALL) {
        if k >= end {
            return false;
        }
        match at_row(f, k) {
            Inst::Call { .. } => return true,
            Inst::Op { op } => match op {
                Op::VecStore { .. }
                | Op::VecLoad { .. }
                | Op::Store { .. }
                | Op::StoreImm { .. }
                | Op::FloatStore { .. }
                | Op::Lea { .. }
                | Op::Const { .. } => {}
                _ => return false,
            },
            _ => {}
        }
    }
    false
}

/// The place that the row loads 16 bytes from, or with `stores` stores them to.
fn piece_at(f: &Func, row: usize, stores: bool) -> Option<Mem> {
    match at_row(f, row) {
        Inst::Op {
            op: Op::VecStore { dst, .. },
        } if stores => Some(dst),
        Inst::Op {
            op: Op::VecLoad { src, .. },
        } if !stores => Some(src),
        _ => None,
    }
}

/// The stored piece that follows `at`, or with `down` goes before it, among the rows near `row`.
fn next_piece(f: &Func, b: usize, row: usize, at: Mem, down: bool) -> Option<Mem> {
    let insts = insts_of(f, b);
    let first = insts.first as usize;
    for k in row.saturating_sub(MAX_NEAR)..row.saturating_add(MAX_NEAR) {
        if first <= k && k < first + insts.len as usize {
            if let Some(other) = piece_at(f, k, true) {
                let (low, high) = if down { (other, at) } else { (at, other) };
                if follows(low, high) {
                    return Some(other);
                }
            }
        }
    }
    None
}

/// How many stored pieces lie side by side with the row's, itself counted, or 1 past `MAX_RUN`.
fn run_at(f: &Func, b: usize, row: usize) -> u32 {
    let Some(start) = piece_at(f, row, true) else {
        return 1;
    };
    let mut pieces: u32 = 1;
    for down in [false, true] {
        let mut at = start;
        for step in 0..MAX_RUN {
            let Some(next) = next_piece(f, b, row, at, down) else {
                break;
            };
            if step == MAX_RUN - 1 {
                return 1;
            }
            at = next;
            pieces = pieces.saturating_add(1);
        }
    }
    pieces
}

/// Whether the row stores 16 bytes for a callee, or outside loops through a pointer of the
/// caller's. A value of an odd number of pieces is not made of vectors of 32 bytes.
pub fn is_handed_on(f: &Func, b: usize, row: usize) -> bool {
    let Inst::Op {
        op: Op::VecStore {
            dst: Mem::Base { base, .. },
            ..
        },
    } = at_row(f, row)
    else {
        return false;
    };
    let insts = insts_of(f, b);
    let handed = if base.n == RSP.n {
        precedes_call(f, row, insts.first as usize + insts.len as usize)
    } else {
        depth_of(f, b) == 0 && given_in(f, base).is_some()
    };
    handed && run_at(f, b, row) % 2 == 0
}

/// Whether the block calls.
fn calls(f: &Func, b: usize) -> bool {
    let insts = insts_of(f, b);
    for row in insts.first as usize..insts.first as usize + insts.len as usize {
        if let Inst::Call { .. } = at_row(f, row) {
            return true;
        }
    }
    false
}

/// Whether every load of the block stays single, if pairs may not start all over it: it calls, or
/// lies outside loops.
pub fn holds_loads(f: &Func, b: usize) -> bool {
    depth_of(f, b) == 0 || calls(f, b)
}

/// Whether the row loads 16 bytes of the frame.
pub fn loads_frame(f: &Func, row: usize) -> bool {
    match piece_at(f, row, false) {
        Some(Mem::Base { base, .. }) => base.n == RSP.n,
        _ => false,
    }
}

/// Whether the function hands on 32 bytes or more.
pub fn hands_vectors(f: &Func) -> bool {
    for b in 0..f.nblocks {
        let insts = insts_of(f, b);
        for row in insts.first as usize..insts.first as usize + insts.len as usize {
            if is_handed_on(f, b, row) {
                return true;
            }
        }
    }
    false
}
