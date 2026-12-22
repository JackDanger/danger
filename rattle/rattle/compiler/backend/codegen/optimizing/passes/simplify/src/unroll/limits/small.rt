// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Ranges within a turn, if the limit and the values that the loop keeps are small numbers. Tests
//! before the copy say so of each value that a decided test needs.

ghost { from Rattle.simplify.specs.Bounds.Unrolling use Turns };
ghost { from Rattle.simplify.specs.Walk.Known use Ordered, k_of };

use crate::edit;
use crate::edit::Written;
use crate::unroll::limits::{Counter, Ends, MAX_COST, RUNS, Sight, Want, int, is_kept};
use crate::unroll::measure::def;
use crate::unroll::peel::Loop;
use crate::values::known;
use crate::values::known::Known;
use machine::{Size, Width};
use mid::{BinOp, Cond, INSTS, Inst, Operand, Reg, Test, UnOp};
use mid_func::operand::{imm, is_imm, reg, same};
use support::run;

/// The product of two such numbers, and a few sums of them, stay below half of a word's range.
pub const FACTOR: u64 = 1 << 30;

/// So does the sum of a few of these.
pub const SUMMAND: u64 = 1 << 60;

/// What the complement of a number that is no larger is at least.
const LARGE: u64 = 1 << 63;

/// The most values that are taken to be small. The limit has the bit after theirs.
pub const LEAVES: usize = 6;

const ROWS: usize = MAX_COST as usize;

/// A range, and a bit for each value that it takes to be small.
#[derive(Clone, Copy)]
struct Found {
    known: Known,
    needs: u8,
}

const NOTHING: Found = Found {
    known: known::ANY,
    needs: 0,
};

#[derive(Drop)]
pub struct Small {
    counter: Counter,
    /// What the values are taken to be at most.
    most: u64,
    regs: [Reg; ROWS],
    found: [Found; ROWS],
    len: usize,
    leaves: [Option<Test>; LEAVES],
    /// The bits of the values that the decided tests need.
    needs: u8,
    /// How many selects on a word's sign are decided.
    pub signs: u32,
}

impl Found {
    fn range(self) -> Known
        ensures { Ordered (k_of result) }
    {
        if self.known.lo <= self.known.hi {
            self.known
        } else {
            known::ANY
        }
    }
}

impl Small {
    fn leaf(&mut self, turns: &Loop, s: &Sight, r: Reg) -> Found
        requires { Turns turns.now }
    {
        let is_flipped = matches!(def(turns.f, s.rows, r), Inst::Un { op: UnOp::Not, .. });
        let (test, known) = if is_flipped {
            let known = known::range(LARGE, u64::MAX);
            (int(Cond::Uge, reg(r), imm(LARGE)), known)
        } else {
            let known = known::range(0, self.most);
            (int(Cond::Ule, reg(r), imm(self.most)), known)
        };
        for k in 0..LEAVES {
            let is_free = match self.leaves[k] {
                Some(Test::Int { lhs, .. }) => same(lhs, reg(r)),
                _ => true,
            };
            if is_free {
                self.leaves[k] = Some(test);
                let needs = 1 << k;
                return Found { known, needs };
            }
        }
        NOTHING
    }

    fn read(&mut self, turns: &Loop, s: &Sight, a: Operand) -> Found
        requires { Turns turns.now }
    {
        let r = match a {
            Operand::Imm { bits } => {
                let known = known::exactly(bits);
                return Found { known, needs: 0 };
            }
            Operand::Reg { reg } => reg,
        };
        if r.id == self.counter.read.id {
            let known = known::range(0, self.most);
            let needs = 1 << LEAVES;
            return Found { known, needs };
        }
        for k in 0..self.len.min(ROWS) {
            if self.regs[k].id == r.id {
                return self.found[k];
            }
        }
        if is_kept(turns, s, a) {
            self.leaf(turns, s, r)
        } else {
            NOTHING
        }
    }

    /// What the line writes, if that is a sum, a product, a shift or a part of a word.
    fn result(&mut self, turns: &Loop, s: &Sight, inst: Inst) -> Found
        requires { Turns turns.now }
    {
        match inst {
            Inst::Bin {
                op: op @ (BinOp::Add
                | BinOp::Mul
                | BinOp::MulHigh
                | BinOp::Shl
                | BinOp::Shr
                | BinOp::And),
                s: size,
                lhs,
                rhs,
                ..
            } => {
                let (a, b) = (self.read(turns, s, lhs), self.read(turns, s, rhs));
                let known = known::bin(op, size, a.range(), b.range());
                let needs = a.needs | b.needs;
                Found { known, needs }
            }
            Inst::Un {
                op: UnOp::Not,
                s: size,
                src,
                ..
            } => {
                let a = self.read(turns, s, reg(src));
                let known = known::un(UnOp::Not, size, a.range());
                Found { known, ..a }
            }
            Inst::Zext { from, src, .. } => {
                let a = self.read(turns, s, reg(src));
                let known = known::low(from, a.range());
                Found { known, ..a }
            }
            Inst::Load { w, .. } => {
                let known = known::of_width(w);
                Found { known, needs: 0 }
            }
            _ => NOTHING,
        }
    }

    /// Whether `sum < part` asks for a carry, and none comes.
    fn lacks_carry(&mut self, turns: &Loop, s: &Sight, sum: Operand, part: Operand) -> bool
        requires { Turns turns.now }
    {
        let Operand::Reg { reg: whole } = sum else {
            return false;
        };
        let Inst::Bin {
            op: BinOp::Add,
            s: Size::S64,
            lhs,
            rhs,
            ..
        } = def(turns.f, s.rows, whole)
        else {
            return false;
        };
        if !same(part, lhs) && !same(part, rhs) {
            return false;
        }
        let (a, b) = (self.read(turns, s, lhs), self.read(turns, s, rhs));
        let fits = a.known.hi <= u64::MAX - b.known.hi;
        self.needs |= if fits { a.needs | b.needs } else { 0 };
        fits
    }

    /// Whether the test is sure to have that outcome.
    pub fn decides(&mut self, turns: &Loop, s: &Sight, test: Test, holds: bool) -> bool
        requires { Turns turns.now }
    {
        let Test::Int { cond, w, lhs, rhs } = test else {
            return false;
        };
        let asks_carry = (cond == Cond::Ult && !holds) || (cond == Cond::Uge && holds);
        if asks_carry && w == Width::W64 && self.lacks_carry(turns, s, lhs, rhs) {
            return true;
        }
        let (a, b) = (self.read(turns, s, lhs), self.read(turns, s, rhs));
        let (x, y) = (a.range(), b.range());
        let found = known::compare(known::unsigned_if_positive(cond, w, x, y), w, x, y);
        let is_sure = found == known::truth_of(holds);
        self.needs |= if is_sure { a.needs | b.needs } else { 0 };
        is_sure
    }

    fn take(&mut self, turns: &Loop, s: &Sight, inst: Inst)
        requires { Turns turns.now }
    {
        if let Inst::Select {
            test: test @ Test::Int {
                cond: Cond::Slt,
                w: Width::W64,
                ..
            },
            ..
        } = inst
        {
            let is_sure = self.decides(turns, s, test, false);
            self.signs = self.signs.saturating_add(is_sure as u32);
        }
        let found = self.result(turns, s, inst);
        if let Written::One { dst } = edit::written_by(&inst) {
            if self.len < ROWS {
                self.regs[self.len] = dst;
                self.found[self.len] = found;
                self.len += 1;
            }
        }
    }

    /// The test that the nth value is small, if one that was decided needs it.
    pub fn want(&self, nth: usize) -> Want {
        let test = if nth < LEAVES {
            self.leaves[nth]
        } else {
            Some(int(Cond::Ule, self.counter.limit, imm(self.most)))
        };
        match test {
            Some(test) if nth <= LEAVES && self.needs >> nth & 1 == 1 => {
                Want::Kept { test, holds: true }
            }
            _ => Want::None,
        }
    }
}

pub fn ranges(turns: &Loop, s: &Sight, ends: &Ends, counter: Counter, most: u64) -> Small
    requires { Turns turns.now }
{
    let mut small = Small {
        counter,
        most,
        regs: [counter.read; ROWS],
        found: [NOTHING; ROWS],
        len: 0,
        leaves: [None; LEAVES],
        needs: 0,
        signs: 0,
    };
    for k in 0..RUNS {
        let insts = ends.rows[k];
        if run::within(insts, INSTS) {
            for row in insts.first..insts.first + insts.len {
                small.take(turns, s, turns.f.insts[row as usize]);
            }
        }
    }
    small
}

/// The most of a number that the loop keeps, whose product with a signed one of 16 bits fits 32.
const GAIN: u64 = 0xffff;

fn is_short(turns: &Loop, s: &Sight, a: Operand) -> bool
    requires { Turns turns.now }
{
    let Operand::Reg { reg } = a else {
        return false;
    };
    match def(turns.f, s.rows, reg) {
        Inst::Sext { from, .. } => from == Width::W8 || from == Width::W16,
        _ => false,
    }
}

/// What decides the test, if it asks whether such a product fits.
pub fn gain(turns: &Loop, s: &Sight, test: Test) -> Want
    requires { Turns turns.now }
{
    let Test::Int {
        cond: Cond::Ne | Cond::Eq,
        w: Width::W64,
        rhs: Operand::Reg { reg: product },
        ..
    } = test
    else {
        return Want::None;
    };
    let Inst::Bin {
        op: BinOp::Mul,
        lhs,
        rhs,
        ..
    } = def(turns.f, s.rows, product)
    else {
        return Want::None;
    };
    let kept = if is_short(turns, s, lhs) { rhs } else { lhs };
    if is_imm(kept)
        || !is_kept(turns, s, kept)
        || !(is_short(turns, s, lhs) || is_short(turns, s, rhs))
    {
        return Want::None;
    }
    let test = int(Cond::Ule, kept, imm(GAIN));
    Want::Kept { test, holds: true }
}
