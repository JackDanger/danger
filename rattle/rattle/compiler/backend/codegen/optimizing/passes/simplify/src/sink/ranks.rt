// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Runs of rows that repeat, each on the next word of memory, as unrolled turns over an array's
//! lanes are. The rows move down until like lines stand side by side, where `mates` pairs them.

ghost { from Rattle.mid.specs.Grown use RowsGrew, Sized };
ghost { from Rattle.mid.specs.Shape use Within as Within_ };
ghost { from Rattle.mid.specs.TheConstants use BLOCKS };
ghost { from Rattle.simplify.specs.Kept use Good };
ghost { from Rattle.simplify.specs.Checks.Sinking use PlanFit, RowsBelow };
ghost { from Rattle.simplify.types use sink-ranks-Found as Found };
ghost {
  from Rattle.simplify.specs.TheConstants use sink-LINES as LINES, sink-ranks-MAX_ROWS as MAX_ROWS
};

use crate::analyses::Analyses;
use crate::edit;
use crate::edit::Written;
use crate::sink::{EMPTY, LINES, Plan, copy_row};
use check_reshape::is_nop;
use ids::{Class, Label, Run};
use machine::Width;
use mid::{Func, INSTS, Inst, Operand, REGS};
use mid_func::operand::{same, same_start};
use mid_func::{build, lanes};

/// How many lines of a block are searched.
const MAX_ROWS: usize = 256;

/// The words of a register of 32 bytes.
const VECTOR_WORDS: usize = 4;

/// A run is shorter than this.
const MAX_PERIOD: usize = 24;

/// The most runs that are lined up together, the words of the widest vector.
const MAX_TIMES: usize = 8;

/// `times` runs of `period` lines each, from line `first` on.
#[derive(Clone, Copy)]
struct Found {
    first: usize,
    period: usize,
    times: usize,
}

fn is_word_load(f: &Func, inst: Inst) -> bool {
    match inst {
        Inst::Load {
            w: Width::W64,
            dst,
            ..
        } => f.classes[dst.id as usize % REGS] == Class::Float,
        _ => false,
    }
}

/// Whether the second line does what the first does, on the next word if they load.
fn alike(f: &Func, a: Inst, b: Inst) -> bool {
    match (a, b) {
        (Inst::Load { addr: x, .. }, Inst::Load { addr: y, .. }) => {
            is_word_load(f, a)
                && is_word_load(f, b)
                && same_start(x, y)
                && x.disp as i64 + 8 == y.disp as i64
        }
        (
            Inst::Lanes { op, w, .. },
            Inst::Lanes {
                op: other,
                w: x,
                ..
            },
        ) => lanes::same(op, other) && w == x,
        _ => false,
    }
}

/// Whether both lines load words of one array.
fn load_along(f: &Func, a: Inst, b: Inst) -> bool {
    match (a, b) {
        (Inst::Load { addr: x, .. }, Inst::Load { addr: y, .. }) => {
            is_word_load(f, a) && is_word_load(f, b) && same_start(x, y) && x.disp < y.disp
        }
        _ => false,
    }
}

fn reads(inst: Inst, a: Operand) -> bool {
    match inst {
        Inst::Lanes { lhs, rhs, .. } => same(lhs, a) || same(rhs, a),
        _ => false,
    }
}

/// Line `j` of run `k`.
fn line_of(f: &Func, rows: &[u32; MAX_ROWS], x: Found, k: usize, j: usize) -> Inst
    requires { (x.first + x.times * x.period ≤ MAX_ROWS) × (k < x.times) × (j < x.period) }
{
    f.insts[rows[x.first + k * x.period + j] as usize % INSTS]
}

/// Whether no run reads what an earlier one writes.
fn keeps_order(f: &Func, rows: &[u32; MAX_ROWS], x: Found) -> bool
    requires { x.first + x.times * x.period ≤ MAX_ROWS }
{
    for k in 1..x.times {
        for j in 0..x.period {
            let inst = line_of(f, rows, x, k, j);
            for e in 0..k {
                for i in 0..x.period {
                    let earlier = line_of(f, rows, x, e, i);
                    if let Written::One { dst } = edit::written_by(&earlier) {
                        if reads(inst, Operand::Reg { reg: dst }) {
                            return false;
                        }
                    }
                }
            }
        }
    }
    true
}

/// The first runs from line `from` on, in an even number and no more than a vector has words.
fn find(f: &Func, rows: &[u32; MAX_ROWS], len: usize, from: usize) -> Option<Found>
    requires { len ≤ MAX_ROWS }
    ensures {
        (x : Found)
        → result ≡ Option.some x
        → (from ≤ x.first) × (x.first + x.times * x.period ≤ len) × (2 ≤ x.times) × (2 ≤ x.period)
    }
{
    for first in from..len {
        let head = f.insts[rows[first] as usize % INSTS];
        if !is_word_load(f, head) || first + 1 == len {
            continue;
        }
        // Code that was written on vectors has its words side by side already.
        if load_along(f, head, f.insts[rows[first + 1] as usize % INSTS])
            || (first > 0 && load_along(f, f.insts[rows[first - 1] as usize % INSTS], head))
        {
            continue;
        }
        for period in 2..MAX_PERIOD {
            if first + 2 * period > len
                || !alike(f, head, f.insts[rows[first + period] as usize % INSTS])
            {
                continue;
            }
            let mut k = 0;
            while first + k + period < len
                && k < (MAX_TIMES - 1) * period
                && alike(
                    f,
                    f.insts[rows[first + k] as usize % INSTS],
                    f.insts[rows[first + k + period] as usize % INSTS],
                )
            {
                k += 1;
            }
            let mut times = (k / period + 1).min(VECTOR_WORDS) / 2 * 2;
            while times >= 2 {
                let x = Found {
                    first,
                    period,
                    times,
                };
                if keeps_order(f, rows, x) {
                    return Some(x);
                }
                times -= 2;
            }
        }
    }
    None
}

fn copy_rows(f: &Func, out: &mut Func, from: u32, to: u32)
    requires { Good f.now × Sized out.old × (to ≤ f.now.ninsts) }
    ensures { Sized out.new × RowsGrew out.old out.new }
{
    for row in from..to {
        copy_row(f, out, row);
    }
}

/// Puts the rows of a run that are not `Nop`s in `rows`, as many as fit, and returns how many.
fn gather(f: &Func, insts: Run, rows: &mut [u32; MAX_ROWS]) -> usize
    requires { Good f.now × Within_ insts f.now.ninsts }
    ensures { (result ≤ MAX_ROWS) × RowsBelow rows.new result f.now.ninsts }
{
    let mut len = 0;
    for row in insts.first..insts.first + insts.len {
        if !is_nop(&f.insts[row as usize]) && len < MAX_ROWS {
            rows[len] = row;
            len += 1;
        }
    }
    len
}

/// Writes the rows from `next` up to the end of the runs, each line beside its likes, and returns
/// the row that follows. The plan takes all runs but the last.
fn lay_runs(
    f: &Func,
    out: &mut Func,
    plan: &mut Plan,
    rows: &[u32; MAX_ROWS],
    x: Found,
    next: u32,
) -> u32
    requires {
        Good f.now
        × Sized out.old
        × RowsBelow rows.now (x.first + x.times * x.period) f.now.ninsts
        × (x.first + x.times * x.period ≤ MAX_ROWS)
        × (2 ≤ x.times)
        × (2 ≤ x.period)
        × (plan.old.len + (x.times - 1) * x.period ≤ LINES)
    }
    ensures {
        Sized out.new
        × (plan.new.len ≤ plan.old.len + (x.times - 1) * x.period)
        × RowsGrew out.old out.new
    }
{
    let start = rows[x.first];
    let last = x.first + (x.times - 1) * x.period;
    copy_rows(f, out, next, start);
    for k in x.first..last {
        if let Written::One { dst } = edit::written_by(&f.insts[rows[k] as usize]) {
            plan.rows[plan.len] = rows[k];
            plan.numbers[dst.id as usize % REGS] = plan.len as u32;
            plan.len += 1;
        }
    }
    let mut at = start;
    for j in 0..x.period {
        let stays = rows[last + j];
        while at < stays {
            if is_nop(&f.insts[at as usize]) {
                build::push(out, Inst::Nop);
            }
            at += 1;
        }
        for k in 0..x.times {
            build::push(out, line_of(f, rows, x, k, j));
        }
        at = stays + 1;
    }
    at
}

/// Lays the runs of a block's rows, and returns the row from which the rest is copied.
fn move_runs(f: &Func, out: &mut Func, plan: &mut Plan, insts: Run) -> u32
    requires { Good f.now × Sized out.old × Within_ insts f.now.ninsts × PlanFit plan.old }
    ensures { Sized out.new × PlanFit plan.new × RowsGrew out.old out.new }
{
    let mut rows = [0u32; MAX_ROWS];
    let len = gather(f, insts, &mut rows);
    let mut next = insts.first;
    let mut from = 0;
    while let Some(x) = find(f, &rows, len, from) {
        let moved = (x.times - 1) * x.period;
        if plan.len + moved > LINES {
            break;
        }
        next = lay_runs(f, out, plan, &rows, x, next);
        from = x.first + moved + x.period;
    }
    next
}

fn rebuild(f: &Func, out: &mut Func, plan: &mut Plan, b: Label, is_looped: bool)
    requires { Good f.now × Sized out.old × (b.id < f.now.nblocks) × PlanFit plan.old }
    ensures { Sized out.new × PlanFit plan.new }
{
    build::start(out, b);
    let insts = f.blocks[b.id as usize].insts;
    let next = if is_looped {
        move_runs(f, out, plan, insts)
    } else {
        insts.first
    };
    copy_rows(f, out, next, insts.first + insts.len);
    let term = edit::copy_term(f, out, f.blocks[b.id as usize].term);
    build::end(out, b, term);
}

fn is_looped(a: &Analyses, b: usize) -> bool
    requires { b < BLOCKS }
{
    a.graph.reached[b] && a.loops.depth[b] > 0
}

/// Whether a block of a loop has such rows.
pub fn has_wanted(f: &Func, a: &Analyses) -> bool
    requires { Good f.now }
{
    let mut rows = [0u32; MAX_ROWS];
    for b in 0..f.nblocks {
        if is_looped(a, b) {
            let len = gather(f, f.blocks[b].insts, &mut rows);
            if find(f, &rows, len, 0).is_some() {
                return true;
            }
        }
    }
    false
}

/// Writes the result to `spare` and what `check` reads to `plan`, and returns whether a line moved.
pub fn line_up(f: &Func, spare: &mut Func, a: &Analyses, plan: &mut Plan) -> bool
    requires { Good f.now × Sized spare.old }
    ensures { Sized spare.new }
{
    plan.len = 0;
    for r in 0..f.nregs {
        plan.numbers[r] = LINES as u32;
    }
    edit::begin(f, spare);
    edit::name_blocks(f, spare);
    for b in 0..f.nblocks {
        plan.stale[b] = EMPTY;
        plan.owed[b] = EMPTY;
        rebuild(f, spare, plan, Label { id: b as u32 }, is_looped(a, b));
    }
    plan.len > 0
}
