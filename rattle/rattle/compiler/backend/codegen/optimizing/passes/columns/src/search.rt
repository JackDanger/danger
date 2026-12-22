// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The search for columns: which switches may be turned, and where the numbers have their rows.

ghost { from Rattle.columns.specs.Columning use IfSomePlan, IfSomeRow, PlanLong, RowsLong };
ghost { from Rattle.mid.specs.Grown use Sized };

use crate::numbers::number_at;
use crate::{COLUMNS, Column, Given, Plan, ROWS, WORDS, given_by};
use expand::picks::{are_dense, case_to};
use ids::{Class, Label, Run};
use machine::Width;
use mid::{BLOCKS, BinOp, Block, Func, INSTS, Inst, LISTS, Operand, Otherwise, REGS, Reg, Term};
use support::word;

/// A longer arm is not worth a look.
const MAX_LINES: u32 = 24;

/// Whether the block is short, only moves, and goes to `join`.
fn is_arm(f: &Func, b: Label, join: Label) -> bool
    requires { Sized f.now }
{
    let block = f.blocks[b.id as usize % BLOCKS];
    let Term::Jump { to } = block.term else {
        return false;
    };
    if to.id != join.id || block.insts.len > MAX_LINES {
        return false;
    }
    for k in 0..block.insts.len {
        match f.insts[(block.insts.first as usize + k as usize) % INSTS] {
            Inst::Nop | Inst::Move { .. } => {}
            _ => return false,
        }
    }
    true
}

/// Where the arms meet, if each is short and the keys suit a table.
fn join_of(f: &Func, cases: Run) -> Option<Label>
    requires { Sized f.now }
{
    if !are_dense(f, cases) {
        return None;
    }
    let Term::Jump { to: join } = f.blocks[case_to(f, cases, 0).id as usize % BLOCKS].term else {
        return None;
    };
    for k in 0..cases.len {
        if !is_arm(f, case_to(f, cases, k), join) {
            return None;
        }
    }
    Some(join)
}

/// What the nth line of the block that gives a register a number gives.
fn nth_given(f: &Func, b: Label, nth: usize) -> Option<Given>
    requires { Sized f.now }
{
    let insts = f.blocks[b.id as usize % BLOCKS].insts;
    let mut seen = 0;
    for k in 0..insts.len {
        if let Some(line) = given_by(f.insts[(insts.first as usize + k as usize) % INSTS]) {
            if seen == nth {
                return Some(line);
            }
            seen += 1;
        }
    }
    None
}

/// What a column must hold, where a key leads anywhere.
#[derive(Drop)]
pub struct Rows {
    pub bits: [Option<u64>; ROWS],
    pub len: usize,
    pub w: Width,
}

/// A float is loaded whole.
fn width_for(most: u64, is_wide: bool) -> Width {
    if most > 0xFFFF_FFFF {
        Width::W64
    } else if most > 0xFFFF || is_wide {
        Width::W32
    } else if most > 0xFF {
        Width::W16
    } else {
        Width::W8
    }
}

/// Whether the column's rows are floats.
fn is_wide(f: &Func, c: Column) -> bool
    requires { Sized f.now }
{
    f.classes[c.dst.id as usize % REGS] != Class::Int
}

fn bits_of(line: Option<Given>) -> Option<u64> {
    Some(line?.bits)
}

pub fn rows_of(f: &Func, p: &Plan, nth: usize, cases: Run, otherwise: Otherwise) -> Rows
    requires { Sized f.now × PlanLong p.now × (nth < 4) }
    ensures { RowsLong result }
{
    let gap = match otherwise {
        Otherwise::Goto { to } if is_arm(f, to, p.join) => bits_of(nth_given(f, to, nth)),
        _ => None,
    };
    let mut rows = Rows {
        bits: [gap; ROWS],
        len: (p.rows as usize).min(ROWS),
        w: Width::W8,
    };
    let mut left = cases.len;
    while left > 0 {
        left -= 1;
        let case = f.cases[(cases.first as usize + left as usize) % LISTS];
        let row = word::sub(case.key, p.lo);
        if row < p.rows {
            rows.bits[row as usize % ROWS] = bits_of(nth_given(f, case.to, nth));
        }
    }
    let mut most = 0;
    for k in 0..rows.len {
        most |= rows.bits[k].unwrap_or(0);
    }
    rows.w = width_for(most, is_wide(f, p.columns[nth]));
    rows
}

/// How many numbers the rows take.
pub fn words_for(rows: &Rows) -> usize
    requires { RowsLong rows.now }
    ensures { result ≤ 512 }
{
    (rows.len * word::bytes(rows.w) as usize + 7) / 8
}

pub fn lies_at(numbers: &[u64], first: usize, rows: &Rows) -> bool
    requires { RowsLong rows.now × (first ≤ length numbers.now) × (length numbers.now < 2 ^ 32) }
{
    let size = word::bytes(rows.w) as usize;
    for k in 0..rows.len {
        if let Some(bits) = rows.bits[k] {
            let at = 8 * first + size * k;
            if at + size > 8 * numbers.len() || number_at(numbers, at, rows.w) != bits {
                return false;
            }
        }
    }
    true
}

/// The number at which the rows start.
pub fn find(numbers: &[u64], rows: &Rows) -> Option<usize>
    requires { RowsLong rows.now × (length numbers.now < 2 ^ 32) }
    ensures { IfSomeRow result }
{
    let len = numbers.len().min(WORDS);
    let words = words_for(rows);
    let mut first = 0;
    while first + words <= len {
        if lies_at(numbers, first, rows) {
            return Some(first);
        }
        first += 1;
    }
    None
}

/// The most that the block's lines let the register hold.
fn most_in(f: &Func, insts: Run, on: Reg) -> u64
    requires { Sized f.now }
{
    let mut most = u64::MAX;
    for k in 0..insts.len {
        let inst = f.insts[(insts.first as usize + k as usize) % INSTS];
        most = match inst {
            Inst::Load { w, dst, .. } | Inst::Zext { from: w, dst, .. } if dst.id == on.id => {
                word::mask(w)
            }
            Inst::Bin {
                op: BinOp::And,
                dst,
                rhs: Operand::Imm { bits },
                ..
            } if dst.id == on.id => bits,
            _ => most,
        };
    }
    most
}

/// The most bytes of a table that has a row for each value of its key.
const MAX_WHOLE_BYTES: u64 = 512;

/// About how many bytes the columns take for each key.
fn row_bytes(f: &Func, cases: Run) -> u64
    requires { Sized f.now }
    ensures { 0 < result }
{
    let mut bytes = 0;
    for nth in 0..COLUMNS {
        let mut most = None;
        for k in 0..cases.len {
            if let Some(line) = nth_given(f, case_to(f, cases, k), nth) {
                most = Some(most.unwrap_or(0) | line.bits);
            }
        }
        if let Some(bits) = most {
            bytes = word::add(bytes, word::bytes(width_for(bits, false)) as u64);
        }
    }
    bytes.max(1)
}

/// The greatest key that the block's switch can meet, if the default only picks numbers too. With a
/// row for each, no test is left.
fn last_key(f: &Func, block: Block, join: Label) -> Option<u64>
    requires { Sized f.now }
{
    match block.term {
        Term::Switch {
            on,
            otherwise: Otherwise::Goto { to },
            ..
        } if is_arm(f, to, join) && nth_given(f, to, 0).is_some() => {
            Some(most_in(f, block.insts, on))
        }
        _ => None,
    }
}

/// The rows and the registers for the block's switch, with no column placed yet.
pub fn plan(f: &Func, block: Block, cases: Run) -> Option<Plan>
    requires { Sized f.now }
    ensures { IfSomePlan result }
{
    let join = join_of(f, cases)?;
    let mut lo = u64::MAX;
    let mut hi = 0;
    for k in 0..cases.len {
        let key = f.cases[(cases.first as usize + k as usize) % LISTS].key;
        lo = lo.min(key);
        hi = hi.max(key);
    }
    let span = word::sub(hi, lo);
    if span >= ROWS as u64 {
        return None;
    }
    let (lo, span) = match last_key(f, block, join) {
        Some(last) if last >= hi && last < MAX_WHOLE_BYTES / row_bytes(f, cases) => (0, last),
        _ => (lo, span),
    };
    let mut p = Plan {
        lo,
        rows: span + 1,
        join,
        columns: [Column {
            dst: Reg { id: 0 },
            w: Width::W8,
            start: 0,
        }; COLUMNS],
        ncolumns: 0,
    };
    while p.ncolumns < COLUMNS {
        let Some(line) = nth_given(f, case_to(f, cases, 0), p.ncolumns) else {
            break;
        };
        let class = f.classes[line.dst.id as usize % REGS];
        if class != Class::Int && class != Class::Float {
            return None;
        }
        p.columns[p.ncolumns].dst = line.dst;
        p.ncolumns += 1;
    }
    if p.ncolumns == 0 { None } else { Some(p) }
}

/// The plan with each column where the numbers have it.
pub fn placed(
    f: &Func,
    numbers: &[u64],
    block: Block,
    cases: Run,
    otherwise: Otherwise,
) -> Option<Plan>
    requires { Sized f.now × (length numbers.now < 2 ^ 32) }
    ensures { IfSomePlan result }
{
    let mut p = plan(f, block, cases)?;
    for k in 0..p.ncolumns {
        let rows = rows_of(f, &p, k, cases, otherwise);
        p.columns[k].w = rows.w;
        p.columns[k].start = 8 * find(numbers, &rows)? as u32;
    }
    Some(p)
}
