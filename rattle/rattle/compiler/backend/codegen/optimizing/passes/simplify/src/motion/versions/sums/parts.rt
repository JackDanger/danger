// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The sums of a loop, what each turn may add to them, and the facts that the check is to follow.

ghost { from Rattle.mid.specs.TheConstants use INSTS };
ghost { from Rattle.simplify.specs.Kept use Good };
ghost {
  from Rattle.simplify.specs.TheConstants use motion-versions-sums-parts-MAX_LINKS as MAX_LINKS
};
ghost { from Rattle.simplify.specs.Checks.Versions use Gathered as Gathered_, Listed };

use crate::motion::versions::check::room::{HALF, has_turns, product, shifted};
use crate::motion::versions::plan::{AT_ONCE, Fact, Space};
use crate::motion::versions::search::blocks::Blocks;
use crate::motion::versions::search::count::writer;
use ids::{Label, Run};
use machine::Width;
use mid::{BLOCKS, BinOp, Cond, Func, Inst, Operand, Reg, Term, Test, UnOp};
use mid_func::operand::{imm, reg, same};
use support::word;

pub const MAX_SUMS: usize = 3;

/// The most registers through which a sum goes in a turn.
pub const MAX_LINKS: usize = 8;

/// A version for fewer turns does not pay.
const LEAST_TURNS: u64 = 1024;

/// The register that takes a sum from turn to turn.
#[derive(Clone, Copy)]
pub struct Sum {
    phi: Reg,
    top: u64,
    /// The fact that it is low.
    pub low: u64,
}

pub fn is_low(sum: Sum) -> Test {
    Test::Int {
        cond: Cond::Ule,
        w: Width::W64,
        lhs: reg(sum.phi),
        rhs: imm(sum.top / 2),
    }
}

/// The registers that hold one sum, each with what was added so far.
#[derive(Drop)]
struct Links {
    regs: [Reg; MAX_LINKS],
    added: [u64; MAX_LINKS],
    len: usize,
    each: u64,
}

#[derive(Drop)]
pub struct Parts {
    pub facts: [Fact; AT_ONCE],
    pub len: usize,
    pub sums: [Sum; MAX_SUMS],
    pub nsums: usize,
    counter: Reg,
    pub turns: u64,
    /// The facts that hold as a turn starts, as it ends, and that one is left.
    pub fresh: u64,
    pub spent: u64,
    pub left: u64,
}

fn plain_bound(inst: Inst) -> Option<u64> {
    match inst {
        Inst::Load { w, .. } => Some(word::mask(w)),
        Inst::Zext { from, .. } => Some(word::mask(from)),
        Inst::Set { .. } => Some(1),
        Inst::Bin {
            op: BinOp::Shr,
            s,
            rhs: Operand::Imm { bits },
            ..
        } => shifted(s, bits),
        Inst::Bin {
            op: BinOp::And,
            rhs: Operand::Imm { bits },
            ..
        } => Some(bits),
        Inst::Un {
            op: UnOp::CountOnes,
            ..
        } => Some(64),
        _ => None,
    }
}

fn factor(f: &Func, blocks: &Blocks, x: Operand) -> Option<u64>
    requires { Good f.now × Listed f.now blocks.now }
{
    match x {
        Operand::Imm { bits } => Some(bits),
        Operand::Reg { .. } => plain_bound(writer(f, blocks, x)?),
    }
}

/// The most that the operand holds.
fn bound(f: &Func, blocks: &Blocks, x: Operand) -> Option<u64>
    requires { Good f.now × Listed f.now blocks.now }
{
    match writer(f, blocks, x) {
        Some(
            Inst::Bin {
                op: BinOp::Mul,
                lhs,
                rhs,
                ..
            },
        ) => product(factor(f, blocks, lhs)?, factor(f, blocks, rhs)?),
        Some(Inst::Select { yes, no, .. }) => {
            Some(factor(f, blocks, yes)?.max(factor(f, blocks, no)?))
        }
        _ => factor(f, blocks, x),
    }
}

fn traps(f: &Func, to: Label) -> bool {
    matches!(f.blocks[to.id as usize % BLOCKS].term, Term::Stuck)
}

/// The test before a panic, if the block ends in one.
fn guard(f: &Func, block: Label) -> Option<Test> {
    let term = &f.blocks[block.id as usize % BLOCKS].term;
    match *term {
        Term::Branch { test, yes, no } if traps(f, yes) || traps(f, no) => Some(test),
        _ => None,
    }
}

/// The same, or a test that was raised from before a panic, and leads to the rest of it.
fn early_guard(f: &Func, block: Label) -> Option<Test> {
    let term = &f.blocks[block.id as usize % BLOCKS].term;
    match *term {
        Term::Branch { test, yes, .. } if guard(f, yes).is_some() => Some(test),
        _ => guard(f, block),
    }
}

/// Whether the loop makes a test before a panic.
pub fn may_have(f: &Func, blocks: &Blocks) -> bool
    requires { Listed f.now blocks.now }
{
    for k in 0..blocks.len {
        if guard(f, blocks.list[k]).is_some() {
            return true;
        }
    }
    false
}

/// Whether the row moves what the turn before left, as the first rows of a head do.
fn is_first(f: &Func, first: u32, row: u32) -> bool
    requires { row < INSTS }
{
    let Inst::Move { src, .. } = f.insts[row as usize] else {
        return false;
    };
    for before in first..row {
        if let Inst::Move { dst, .. } = f.insts[before as usize] {
            if same(src, reg(dst)) {
                return false;
            }
        }
    }
    true
}

/// Whether every way round hands the register the same value.
fn takes_only(f: &Func, blocks: &Blocks, phi: Reg, next: Operand) -> bool
    requires { Good f.now × Listed f.now blocks.now }
{
    for k in 0..blocks.len {
        let rows = blocks.rows(f, k);
        for row in rows.first..rows.first + rows.len {
            if let Inst::Move { dst, src } = f.insts[row as usize] {
                if dst.id == phi.id && !same(src, next) {
                    return false;
                }
            }
        }
    }
    true
}

/// Whether each turn adds a number to the register, so that a chain can count its tests.
fn is_counter(f: &Func, blocks: &Blocks, phi: Reg) -> bool
    requires { Good f.now × Listed f.now blocks.now }
{
    let Some(Inst::Move { src: next, .. }) = writer(f, blocks, reg(phi)) else {
        return false;
    };
    let Some(
        Inst::Bin {
            op: BinOp::Add,
            lhs,
            rhs: Operand::Imm { .. },
            ..
        },
    ) = writer(f, blocks, next)
    else {
        return false;
    };
    matches!(writer(f, blocks, lhs), Some(Inst::Move { src, .. }) if same(src, reg(phi)))
        && takes_only(f, blocks, phi, next)
}

impl Links {
    fn of(&self, x: Operand) -> Option<u64>
        requires { self.now.len ≤ MAX_LINKS }
    {
        for k in 0..self.len {
            if same(x, reg(self.regs[k])) {
                return Some(self.added[k]);
            }
        }
        None
    }

    fn put(&mut self, r: Reg, added: u64) -> bool
        requires { self.old.len ≤ MAX_LINKS }
        ensures { self.new.len ≤ MAX_LINKS }
    {
        self.each = self.each.max(added);
        if self.of(reg(r)).is_some() {
            return true;
        }
        if self.len == MAX_LINKS {
            return false;
        }
        self.regs[self.len] = r;
        self.added[self.len] = added;
        self.len += 1;
        true
    }

    /// Follows the sum over the row. Returns false where it takes what has no bound.
    fn follow(&mut self, f: &Func, blocks: &Blocks, inst: &Inst) -> bool
        requires { Good f.now × Listed f.now blocks.now × (self.old.len ≤ MAX_LINKS) }
        ensures { self.new.len ≤ MAX_LINKS }
    {
        match *inst {
            Inst::Move { dst, src } => match self.of(src) {
                Some(added) => self.put(dst, added),
                None => true,
            },
            Inst::Bin {
                op: BinOp::Add,
                dst,
                lhs,
                rhs,
                ..
            } => {
                let (added, part) = match (self.of(lhs), self.of(rhs)) {
                    (Some(added), None) => (added, rhs),
                    (None, Some(added)) => (added, lhs),
                    _ => return true,
                };
                match bound(f, blocks, part) {
                    Some(most) => self.put(dst, added.saturating_add(most)),
                    None => false,
                }
            }
            Inst::Select { dst, yes, no, .. } => match (self.of(yes), self.of(no)) {
                (Some(one), Some(other)) => self.put(dst, one.max(other)),
                _ => true,
            },
            _ => true,
        }
    }

    fn follow_all(&mut self, f: &Func, blocks: &Blocks) -> bool
        requires { Good f.now × Listed f.now blocks.now × (self.old.len ≤ MAX_LINKS) }
        ensures { self.new.len ≤ MAX_LINKS }
    {
        for k in 0..blocks.len {
            let rows = blocks.rows(f, k);
            for row in rows.first..rows.first + rows.len {
                if !self.follow(f, blocks, &f.insts[row as usize]) {
                    return false;
                }
            }
        }
        true
    }

    fn is_seen(&self, f: &Func, blocks: &Blocks, x: Operand) -> bool
        requires { Good f.now × Listed f.now blocks.now × (self.now.len ≤ MAX_LINKS) }
    {
        if let Some(Inst::Un { src, .. }) = writer(f, blocks, x) {
            return self.of(reg(src)).is_some();
        }
        self.of(x).is_some()
    }

    /// The greatest number that a test before a panic lets the sum reach.
    fn top(&self, f: &Func, blocks: &Blocks) -> Option<u64>
        requires { Good f.now × Listed f.now blocks.now × (self.now.len ≤ MAX_LINKS) }
    {
        for k in 0..blocks.len {
            if let Some(Test::Int { cond, w, lhs, rhs }) = early_guard(f, blocks.list[k]) {
                if self.is_seen(f, blocks, lhs) || self.is_seen(f, blocks, rhs) {
                    let is_signed = matches!(cond, Cond::Slt | Cond::Sge);
                    return Some(word::mask(w) >> is_signed as u32);
                }
            }
        }
        None
    }
}

impl Parts {
    pub fn new(counter: Reg) -> Parts
        ensures { Gathered_ result }
    {
        Parts {
            facts: [Fact::Nothing; AT_ONCE],
            len: 0,
            sums: [Sum {
                phi: counter,
                top: 0,
                low: 0,
            }; MAX_SUMS],
            nsums: 0,
            counter,
            turns: HALF,
            fresh: 0,
            spent: 0,
            left: 0,
        }
    }

    /// Returns the fact's bit, or none if there is no room.
    fn add(&mut self, fact: Fact) -> u64
        requires { Gathered_ self.old }
        ensures { Gathered_ self.new × (self.new.nsums ≡ self.old.nsums) }
    {
        if self.len == AT_ONCE {
            return 0;
        }
        self.facts[self.len] = fact;
        self.len += 1;
        1 << (self.len - 1)
    }

    fn add_room(&mut self, of: Reg, each: u64, extra: u64, top: u64) -> u64
        requires { Gathered_ self.old }
        ensures { Gathered_ self.new × (self.new.nsums ≡ self.old.nsums) }
    {
        let space = Space {
            turns: self.counter,
            each,
            extra,
            top,
        };
        self.add(Fact::Room { of, space })
    }

    fn add_sum(&mut self, links: &Links, top: u64)
        requires { Gathered_ self.old × (links.now.len ≤ MAX_LINKS) }
        ensures { Gathered_ self.new }
    {
        let (phi, each) = (links.regs[0], links.each);
        if self.nsums == MAX_SUMS || each == 0 || each > HALF || top / 2 / each < LEAST_TURNS {
            return;
        }
        self.turns = self.turns.min(top / 2 / each);
        self.fresh |= self.add_room(phi, each, each, top);
        self.spent |= self.add_room(phi, each, 0, top);
        for k in 1..links.len {
            self.add_room(
                links.regs[k],
                each,
                each.saturating_sub(links.added[k]),
                top,
            );
            self.add_room(links.regs[k], each, 0, top);
        }
        let mut sum = Sum { phi, top, low: 0 };
        sum.low = self.add(Fact::Tested {
            test: is_low(sum),
            out: true,
        });
        self.sums[self.nsums] = sum;
        self.nsums += 1;
    }

    fn note(&mut self, f: &Func, blocks: &Blocks, inst: Inst)
        requires { Good f.now × Listed f.now blocks.now × Gathered_ self.old }
        ensures { Gathered_ self.new }
    {
        match inst {
            Inst::Un {
                op: UnOp::Not,
                s,
                dst,
                src: of,
            } => {
                self.add(Fact::Flip { dst, of, s });
            }
            Inst::Bin {
                op: BinOp::Add,
                dst,
                lhs: Operand::Reg { reg: of },
                ..
            } => {
                self.add(Fact::Above { dst, of });
            }
            Inst::Load { dst: of, .. }
            | Inst::Zext { dst: of, .. }
            | Inst::Set { dst: of, .. }
            | Inst::Select { dst: of, .. }
            | Inst::Un { dst: of, .. }
            | Inst::Bin { dst: of, .. } => {
                if let Some(top) = bound(f, blocks, reg(of)) {
                    self.add(Fact::Most { of, top });
                }
            }
            _ => {}
        }
    }

    fn take(&mut self, f: &Func, blocks: &Blocks, inst: &Inst)
        requires { Good f.now × Listed f.now blocks.now × Gathered_ self.old }
        ensures { Gathered_ self.new }
    {
        let Inst::Move { src, .. } = *inst else {
            return;
        };
        let Operand::Reg { reg: phi } = src else {
            return;
        };
        let mut links = Links {
            regs: [phi; MAX_LINKS],
            added: [0; MAX_LINKS],
            len: 1,
            each: 0,
        };
        if is_counter(f, blocks, phi) || !links.follow_all(f, blocks) {
            return;
        }
        if let Some(top) = links.top(f, blocks) {
            self.add_sum(&links, top);
        }
    }

    fn note_rows(&mut self, f: &Func, blocks: &Blocks, rows: Run)
        requires {
            Good f.now
            × Listed f.now blocks.now
            × Gathered_ self.old
            × (rows.first + rows.len ≤ INSTS)
        }
        ensures { Gathered_ self.new }
    {
        for row in rows.first..rows.first + rows.len {
            self.note(f, blocks, f.insts[row as usize]);
        }
    }

    /// Whether the loop has such a sum.
    pub fn find(&mut self, f: &Func, blocks: &Blocks) -> bool
        requires { Good f.now × Listed f.now blocks.now × (0 < blocks.now.len) × Gathered_ self.old }
        ensures { Gathered_ self.new }
    {
        let rows = blocks.rows(f, 0);
        for row in rows.first..rows.first + rows.len {
            if !is_first(f, rows.first, row) {
                break;
            }
            self.take(f, blocks, &f.insts[row as usize]);
        }
        if self.nsums == 0 {
            return false;
        }
        self.left = self.add(Fact::Tested {
            test: has_turns(self.counter),
            out: true,
        });
        for k in 0..blocks.len {
            self.note_rows(f, blocks, blocks.rows(f, k));
        }
        true
    }
}
