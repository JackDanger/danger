// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Checks a function against its source after the lines of blocks changed places. Each line of a
//! run is one of the source that moved up past lines that are apart from it.

ghost { from Rattle.mid.specs.Graph use graph };
ghost { from Rattle.mid.specs.TheConstants use INSTS };
ghost { from Rattle.mid_func.specs.Filled use Room as Room_ };
ghost { from Rattle.packs_theory.specs.Packed use Apart as Apart_, Beside, Misses, Packed, Reads };
ghost { from Rattle.simplify.specs.Kept use Good };
ghost {
  from Rattle.simplify.specs.Checks.Packing use
    AllTaken, Answers, ClearBelow, Movable, Movables, NoneTaken, OutputIs, PackedAt, Plain, Spared,
    TakenFit, Took, Window, row_at
};
ghost { from Rattle.simplify.specs.TheConstants use sink-packs-WINDOW as WINDOW };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::edit;
use crate::edit::Written;
use crate::motion::hoist_check::same_term;
use crate::sink::check::{is_listed, is_quiet};
use crate::sink::packs::WINDOW;
use crate::walk::memory::carrying;
use check_reshape::equal;
use machine::{Float, Width};
use mid::{Addr, Func, INSTS, Inst, LaneOp, Reg};
use mid_func::lanes;
use mid_func::operand::{reg, same};
use mid_func::regs::{Regs, reads};

#[derive(Drop)]
pub struct Taken {
    /// The lines of the run that the target has had.
    pub lines: [bool; WINDOW],
    pub list: Regs,
}

/// Whether the line may change places with its neighbors. An `Inst::Div` may trap, so it stays.
pub fn is_movable(inst: &Inst) -> bool
    ensures { T result → Movable inst.now }
{
    match *inst {
        Inst::Call { .. } | Inst::Havoc { .. } | Inst::Div { .. } => false,
        Inst::Copy { .. } | Inst::Bulk { .. } => false,
        _ => true,
    }
}

pub fn only_reads(inst: &Inst) -> bool
    ensures { T result → Reads inst.now }
{
    match *inst {
        Inst::Load { .. } => true,
        _ => is_quiet(inst),
    }
}

fn misses(inst: &Inst, w: Width, at: Addr) -> bool
    ensures { T result → Misses inst.now w at }
{
    match *inst {
        Inst::Load { w: x, addr, .. } => carrying::are_apart(w, at, x, addr),
        Inst::Store { w: x, addr, .. } => carrying::are_apart(w, at, x, addr),
        _ => is_quiet(inst),
    }
}

fn is_beside(inst: &Inst, store: &Inst) -> bool
    ensures { T result → Beside inst.now store.now }
{
    match *store {
        Inst::Store { w, addr, .. } => misses(inst, w, addr),
        _ => false,
    }
}

fn output_of(f: &Func, inst: &Inst) -> Option<Reg>
    requires { Good f.now × Plain inst.now }
    ensures { OutputIs inst.now result }
{
    match edit::written_by(inst) {
        Written::One { dst } => Some(dst),
        Written::None => None,
        Written::Many { .. } => None,
    }
}

/// Whether `other` neither reads nor writes the register that `inst` writes.
fn spares(f: &Func, inst: &Inst, other: &Inst, list: &mut Regs) -> bool
    requires { Good f.now × Plain inst.now × Plain other.now × Room_ list.old }
    ensures { Room_ list.new × (T result → Spared inst.now other.now) }
{
    let Some(dst) = output_of(f, inst) else {
        return true;
    };
    if let Some(also) = output_of(f, other) {
        if also.id == dst.id {
            return false;
        }
    }
    reads(f, other, list);
    !is_listed(list, dst)
}

/// Whether the two lines do the same in either order.
pub fn are_apart(f: &Func, a: &Inst, b: &Inst, list: &mut Regs) -> bool
    requires { Good f.now × Room_ list.old }
    ensures { Room_ list.new × (T result → Apart_ a.now b.now) }
{
    if !is_movable(a) || !is_movable(b) {
        return false;
    }
    if !spares(f, a, b, list) || !spares(f, b, a, list) {
        return false;
    }
    if only_reads(a) && only_reads(b) {
        return true;
    }
    if is_beside(a, b) {
        return true;
    }
    is_beside(b, a)
}

/// Whether row `y` of `target` is row `x` of `source`, or the same as a line on lanes.
fn answers(source: &Func, target: &Func, x: usize, y: usize) -> bool
    requires { Good source.now × Good target.now × (x < INSTS) × (y < INSTS) }
    ensures { T result → Movable (row_at source.now x) → Answers source.now target.now x y }
{
    if equal::inst(source, target, x, y) {
        return true;
    }
    let Inst::FloatBin {
        op,
        f: Float::F64,
        dst,
        lhs,
        rhs,
    } = source.insts[x]
    else {
        return false;
    };
    let Inst::Lanes {
        op: done,
        w: Width::W64,
        dst: to,
        lhs: a,
        rhs: b,
    } = target.insts[y]
    else {
        return false;
    };
    if !lanes::same(done, LaneOp::Float { op }) || to.id != dst.id || !same(a, reg(lhs)) {
        return false;
    }
    same(b, reg(rhs))
}

fn are_movable(f: &Func, first: usize, len: usize) -> bool
    requires { Good f.now × (first + len ≤ INSTS) }
    ensures { T result → Movables f.now first len }
{
    for k in 0..len {
        if !is_movable(&f.insts[first + k]) {
            return false;
        }
    }
    true
}

impl Taken {
    fn clear(&mut self, len: usize)
        requires { TakenFit self.old × (len ≤ WINDOW) }
        ensures { TakenFit self.new × NoneTaken self.new len }
    {
        for k in 0..len {
            self.lines[k] = false;
        }
    }

    fn is_all(&self, len: usize) -> bool
        requires { TakenFit self.now × (len ≤ WINDOW) }
        ensures { T result → AllTaken self.now len }
    {
        for k in 0..len {
            if !self.lines[k] {
                return false;
            }
        }
        true
    }

    /// Whether line `nth` is apart from each earlier one that is left.
    fn is_clear(&mut self, f: &Func, first: usize, nth: usize) -> bool
        requires { Good f.now × TakenFit self.old × (nth < WINDOW) × (first + nth < INSTS) }
        ensures {
            TakenFit self.new
            × (self.new.lines ≡ self.old.lines)
            × (T result → ClearBelow f.now self.old first nth)
        }
    {
        for k in 0..nth {
            if !self.lines[k] {
                let (a, b) = (&f.insts[first + k], &f.insts[first + nth]);
                if !are_apart(f, a, b, &mut self.list) {
                    return false;
                }
            }
        }
        true
    }

    /// Takes row `x` of the run for row `y` of `target`.
    fn take(&mut self, source: &Func, target: &Func, run: Rows, x: usize, y: usize) -> bool
        requires {
            Good source.now
            × Good target.now
            × TakenFit self.old
            × (run.len ≤ WINDOW)
            × (run.first + run.len ≤ INSTS)
            × (y < INSTS)
            × Movables source.now run.first run.len
        }
        ensures {
            TakenFit self.new
            × (T result → Took source.now target.now self.old self.new run.first run.len y)
        }
    {
        if x < run.first || x - run.first >= run.len {
            return false;
        }
        let nth = x - run.first;
        if self.lines[nth] || !answers(source, target, x, y) {
            return false;
        }
        if !self.is_clear(source, run.first, nth) {
            return false;
        }
        self.lines[nth] = true;
        true
    }

    /// Whether the rows from `y` on are those of the run in another order.
    fn takes_all(&mut self, source: &Func, target: &Func, from: &From, run: Rows, y: usize) -> bool
        requires {
            Good source.now
            × Good target.now
            × TakenFit self.old
            × (length from.now ≡ INSTS)
            × (run.len ≤ WINDOW)
            × (run.first + run.len ≤ INSTS)
            × (y + run.len ≤ INSTS)
        }
        ensures {
            TakenFit self.new × (T result → Window source.now target.now run.first y run.len)
        }
    {
        if !are_movable(source, run.first, run.len) {
            return false;
        }
        self.clear(run.len);
        for k in 0..run.len {
            if !self.take(source, target, run, from[y + k] as usize, y + k) {
                return false;
            }
        }
        self.is_all(run.len)
    }
}

/// For each row of the target, the row of the source that it came from.
pub type From = [u32; INSTS];

#[derive(Clone, Copy)]
struct Rows {
    first: usize,
    len: usize,
}

/// How many rows from `y` on came from as many from `x` on, up to `most`.
fn closed_run(from: &From, x: usize, y: usize, most: usize) -> usize
    requires { (length from.now ≡ INSTS) × (x + most ≤ INSTS) × (y + most ≤ INSTS) × (0 < most) }
    ensures { (0 < result) × (result ≤ most) }
{
    let mut last = x;
    for k in 0..most {
        last = last.max(from[y + k] as usize);
        if last <= x + k {
            return k + 1;
        }
    }
    most
}

fn block_holds(source: &Func, target: &Func, from: &From, b: usize, t: &mut Taken) -> bool
    requires {
        Good source.now
        × Good target.now
        × (length from.now ≡ INSTS)
        × TakenFit t.old
        × (b < source.now.nblocks)
        × (b < target.now.nblocks)
    }
    ensures { TakenFit t.new × (T result → PackedAt source.now target.now b) }
{
    let code = &source.blocks[b];
    let code2 = &target.blocks[b];
    if code.insts.len != code2.insts.len || !same_term(source, target, &code.term, &code2.term) {
        return false;
    }
    let mut x = code.insts.first as usize;
    let mut y = code2.insts.first as usize;
    let mut left = code.insts.len as usize;
    while left > 0 {
        let mut len = 1;
        if from[y] as usize != x || !equal::inst(source, target, x, y) {
            len = closed_run(from, x, y, left.min(WINDOW));
            if !t.takes_all(source, target, from, Rows { first: x, len }, y) {
                return false;
            }
        }
        x += len;
        y += len;
        left -= len;
    }
    true
}

/// Whether `target` is `source` with lines in other places.
pub fn holds(source: &Func, target: &Func, from: &From, t: &mut Taken) -> bool
    requires { Good source.now × Good target.now }
    ensures { T result → Packed (graph source.now) (graph target.now) }
{
    t.list = Regs::new();
    if source.nblocks != target.nblocks
        || source.area != target.area
        || !equal::results(source, target, source.params, target.params)
    {
        return false;
    }
    for b in 0..source.nblocks {
        if !block_holds(source, target, from, b, t) {
            return false;
        }
    }
    true
}
