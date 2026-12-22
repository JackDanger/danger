// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! How far a loop's counter has still to go.

ghost { from Rattle.mid.specs.TheConstants use INSTS };
ghost { from Rattle.simplify.specs.Kept use Good };
ghost { from Rattle.simplify.specs.Checks.Versions use Listed };

use crate::edit;
use crate::edit::Written;
use crate::motion::versions::check::facts::disp_of;
use crate::motion::versions::search::blocks::{Blocks, has};
use ids::Run;
use mid::{Addr, Base, BinOp, Func, Index, Inst, Operand, Term, Test};
use mid_func::operand::{reg, same};
use support::word;

/// A loop of fewer turns does not pay for its tests.
const LEAST_TURNS: u64 = 16;

/// A loop with a known count up to this is better unrolled.
const UNROLLED_TURNS: u64 = 64;

const MAX_STEP: u64 = 256;

/// How many lines back a counter is followed.
const MAX_LINES: u32 = 3;

/// The copy is entered where `high` less `low` is at least `least`.
#[derive(Clone, Copy)]
pub struct Count {
    pub high: Operand,
    pub low: Operand,
    pub least: u64,
    /// Whether a turn loads one of the two, so that they are known only after the first.
    pub is_loaded: bool,
}

fn step_at(inst: &Inst, x: Operand) -> Option<u64> {
    match *inst {
        Inst::Bin {
            op: BinOp::Add,
            dst,
            lhs,
            rhs: Operand::Imm { bits },
            ..
        } if same(reg(dst), x) || same(lhs, x) => Some(bits),
        Inst::Lea { dst, addr } if same(reg(dst), x) && matches!(addr.index, Index::None) => {
            Some(disp_of(addr))
        }
        _ => None,
    }
}

fn sides(term: &Term) -> Option<(Operand, Operand)> {
    match *term {
        Term::Branch {
            test: Test::Int { lhs, rhs, .. },
            ..
        } => Some((lhs, rhs)),
        _ => None,
    }
}

/// What the rows add to the operand, or to a register to give it.
fn step_in(f: &Func, rows: Run, x: Operand) -> Option<u64>
    requires { rows.first + rows.len ≤ INSTS }
{
    for row in rows.first..rows.first + rows.len {
        if let Some(by) = step_at(&f.insts[row as usize], x) {
            return Some(by);
        }
    }
    None
}

pub fn step_of(f: &Func, blocks: &Blocks, x: Operand) -> Option<u64>
    requires { Good f.now × Listed f.now blocks.now }
{
    for k in 0..blocks.len {
        if let Some(by) = step_in(f, blocks.rows(f, k), x) {
            return Some(by);
        }
    }
    None
}

/// The row of the loop that writes the operand.
pub fn writer(f: &Func, blocks: &Blocks, x: Operand) -> Option<Inst>
    requires { Good f.now × Listed f.now blocks.now }
{
    for k in 0..blocks.len {
        if let Some(inst) = writer_in(f, blocks.rows(f, k), x) {
            return Some(inst);
        }
    }
    None
}

pub fn writer_in(f: &Func, rows: Run, x: Operand) -> Option<Inst>
    requires { rows.first + rows.len ≤ INSTS }
{
    for row in rows.first..rows.first + rows.len {
        if let Written::One { dst } = edit::written_by(&f.insts[row as usize]) {
            if same(reg(dst), x) {
                return Some(f.insts[row as usize]);
            }
        }
    }
    None
}

/// Whether the operand stays, or is a counter.
pub fn is_counted(f: &Func, blocks: &Blocks, x: Operand) -> bool
    requires { Good f.now × Listed f.now blocks.now }
{
    at_entry(f, blocks, x).is_some()
}

/// What holds about the same before the loop: the register that the first turn takes it from.
fn at_entry(f: &Func, blocks: &Blocks, x: Operand) -> Option<Operand>
    requires { Good f.now × Listed f.now blocks.now }
{
    let mut at = x;
    for counter in 0..MAX_LINES {
        at = match writer(f, blocks, at) {
            None => return Some(at),
            Some(Inst::Move { src, .. }) => return Some(src),
            Some(
                Inst::Bin {
                    op: BinOp::Add,
                    lhs,
                    ..
                },
            ) => lhs,
            Some(Inst::Lea { addr, .. }) => base_of(addr)?,
            Some(_) => return None,
        };
    }
    None
}

fn base_of(at: Addr) -> Option<Operand> {
    match at.base {
        Base::Reg { reg: base } => Some(reg(base)),
        Base::Area => None,
    }
}

/// Where no count is known, no run is too short.
pub const UNKNOWN: Count = Count {
    high: Operand::Imm { bits: 0 },
    low: Operand::Imm { bits: 0 },
    least: 0,
    is_loaded: false,
};

/// Whether each way round loads the operand.
fn is_loaded(f: &Func, blocks: &Blocks, x: Operand) -> bool
    requires { Good f.now × Listed f.now blocks.now }
{
    for k in 0..blocks.len {
        if let Some(Inst::Load { .. }) = writer_in(f, blocks.rows(f, k), x) {
            return blocks.is_on_each_way(k);
        }
    }
    false
}

/// The count where `moving` steps toward `limit`.
fn toward(f: &Func, blocks: &Blocks, moving: Operand, limit: Operand) -> Option<Count>
    requires { Good f.now × Listed f.now blocks.now }
{
    let by = step_of(f, blocks, moving)?;
    let (lies, ends) = (is_loaded(f, blocks, moving), is_loaded(f, blocks, limit));
    let moving = if lies {
        moving
    } else {
        at_entry(f, blocks, moving)?
    };
    if writer(f, blocks, limit).is_some() && !ends {
        return None;
    }
    let is_loaded = lies || ends;
    if by <= MAX_STEP {
        if matches!(limit, Operand::Imm { bits } if bits <= by * UNROLLED_TURNS) {
            return None;
        }
        return Some(Count {
            high: limit,
            low: moving,
            least: by * LEAST_TURNS,
            is_loaded,
        });
    }
    let back = word::neg(by);
    if back > MAX_STEP {
        return None;
    }
    Some(Count {
        high: moving,
        low: limit,
        least: back * LEAST_TURNS,
        is_loaded,
    })
}

fn ends_soon(f: &Func, blocks: &Blocks, term: &Term) -> bool
    requires { Good f.now × Listed f.now blocks.now }
{
    let Some((moving, Operand::Imm { bits })) = sides(term) else {
        return false;
    };
    match step_of(f, blocks, moving) {
        Some(by) => 0 < by && by <= MAX_STEP && 0 < bits && bits < by * LEAST_TURNS,
        None => false,
    }
}

/// Whether a test that leaves the loop holds a rising value below a small number.
pub fn is_short(f: &Func, blocks: &Blocks) -> bool
    requires { Good f.now × Listed f.now blocks.now }
{
    for k in 0..blocks.len {
        let term = &f.blocks[blocks.list[k].id as usize].term;
        if blocks.next[k].count_ones() == 1 && ends_soon(f, blocks, term) {
            return true;
        }
    }
    false
}

/// By the last test at which the copy may leave the loop.
pub fn find(f: &Func, blocks: &Blocks) -> Option<Count>
    requires { Good f.now × Listed f.now blocks.now }
{
    for back in 0..blocks.len {
        let k = blocks.len - 1 - back;
        if !has(blocks.copied, k) || blocks.next[k].count_ones() != 1 {
            continue;
        }
        if let Some((lhs, rhs)) = sides(&f.blocks[blocks.list[k].id as usize].term) {
            return match toward(f, blocks, lhs, rhs) {
                Some(count) => Some(count),
                None => toward(f, blocks, rhs, lhs),
            };
        }
    }
    None
}
