// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A select of which one arm alone waits for the steps of a long division becomes a branch. The
//! lines from the test to the last such select get a block of their own, the block before branches
//! on the test to two copies of it, and the next walk decides the selects of each, which leaves the
//! other arm dead. Other selects stay, since the source may have asked for them.

ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.mid.specs.TheConstants use BLOCKS, INSTS };
ghost { from Rattle.simplify.specs.Kept use Good };
ghost { from Rattle.simplify.specs.Bounds.Lent use Ready as Ready_, Stays, Stepped };
ghost { from Rattle.simplify.specs.Renaming use EndsIn };
ghost { from Rattle.simplify.specs.View use Analyzed };

use crate::branches::copies::has_room;
use crate::branches::heads;
use crate::mates::kinds::is_float;
use crate::sink::delay::rows::read_by_row;
use crate::steps::keep::{is_whole, keep_if_reshaped};
use crate::steps::start_copy;
use crate::unroll::copying::copy_block;
use crate::{Scratch, edit};
use check_reshape::Origin;
use edit::Written;
use ids::{Label, Run};
use machine::Width;
use mid::{
    BLOCKS, BinOp, Cond, FloatOp, Func, INSTS, Inst, LaneOp, Operand, REGS, Term, Test, ThreeOp,
};
use mid_func::operand::{imm, is_imm, reg, same, same_test};
use mid_func::regs::Regs;

#[derive(Drop)]
pub struct Tables {
    /// The rows of each block that are to be copied.
    pub cuts: [Run; BLOCKS],
    pub tests: [Option<Test>; BLOCKS],
    /// The arms that wait for each register, as bits.
    pub arms: [u8; REGS],
}

const YES: u8 = 1;

const NO: u8 = 2;

/// So many divisions are steps of one long division.
const LONG_DIVISION: u32 = 3;

/// How many tests of a block are tried.
const MAX_TRIES: u32 = 4;

const NO_CUT: Run = Run { first: 0, len: 0 };

fn mark(arms: &mut [u8; REGS], a: Operand, arm: u8) {
    if let Operand::Reg { reg } = a {
        arms[reg.id as usize % REGS] |= arm;
    }
}

/// How many divisions of one word the line counts as.
fn weight(inst: Inst) -> u32 {
    match inst {
        Inst::Div { .. } => 1,
        Inst::Three {
            op: ThreeOp::Divide { .. },
            ..
        } => 2,
        _ => 0,
    }
}

fn divisions(f: &Func, insts: Run) -> u32
    requires { insts.first + insts.len ≤ INSTS }
{
    let mut count: u32 = 0;
    for row in insts.first..insts.first + insts.len {
        count = count.saturating_add(weight(f.insts[row as usize]));
    }
    count
}

/// What a walk back from the selects on one test finds.
#[derive(Clone, Copy)]
struct Found {
    /// The divisions for which one arm alone waits.
    yes: u32,
    no: u32,
    /// The row after the last that writes an operand of the test.
    after: u32,
}

fn is_read_by(test: Test, id: u32) -> bool {
    let (lhs, rhs) = match test {
        Test::Int { lhs, rhs, .. } => (lhs, rhs),
        Test::Float { lhs, rhs, .. } => (Operand::Reg { reg: lhs }, Operand::Reg { reg: rhs }),
    };
    matches!(lhs, Operand::Reg { reg } if reg.id == id)
        || matches!(rhs, Operand::Reg { reg } if reg.id == id)
}

/// Walks the rows from `last` back to the first that follows the test's operands.
fn walk_back(f: &Func, arms: &mut [u8; REGS], first: u32, last: u32, test: Test) -> Found
    requires { Good f.now × (first ≤ last) × (last < f.now.ninsts) }
    ensures { result.after ≤ last + 1 }
{
    let mut found = Found {
        yes: 0,
        no: 0,
        after: first,
    };
    let mut list = Regs::new();
    let mut row = last + 1;
    while row > first {
        row -= 1;
        let inst = f.insts[row as usize];
        let Written::One { dst } = edit::written_by(&inst) else {
            continue;
        };
        if is_read_by(test, dst.id) {
            found.after = row + 1;
            return found;
        }
        let wanted = arms[dst.id as usize % REGS];
        match inst {
            Inst::Select {
                test: own,
                yes,
                no,
                ..
            } if same_test(own, test) => {
                mark(arms, yes, YES);
                mark(arms, no, NO);
            }
            _ => {
                read_by_row(f, row as usize, &mut list);
                for k in 0..list.len {
                    arms[list.regs[k].id as usize] |= wanted;
                }
            }
        }
        if wanted == YES {
            found.yes = found.yes.saturating_add(weight(inst));
        }
        if wanted == NO {
            found.no = found.no.saturating_add(weight(inst));
        }
    }
    found
}

/// Clears the marks of what the rows read.
fn clear(f: &Func, arms: &mut [u8; REGS], first: u32, last: u32)
    requires { Good f.now × (last < f.now.ninsts) }
{
    let mut list = Regs::new();
    for row in first..last + 1 {
        read_by_row(f, row as usize, &mut list);
        for k in 0..list.len {
            arms[list.regs[k].id as usize] = 0;
        }
    }
}

#[derive(Clone, Copy, PartialEq)]
pub enum Wanted {
    /// A choice between a long division and a short one.
    Long,
    /// In a long division, a quotient of 0 where the dividend's word is below the divisor.
    Spared,
    /// A float of a word without a sign, which is halved first and then doubled if its top bit is
    /// set. Few numbers have it.
    Halved,
}

impl Wanted {
    fn divisions(self) -> u32 {
        match self {
            Wanted::Long => LONG_DIVISION,
            Wanted::Spared => 1,
            Wanted::Halved => 0,
        }
    }
}

/// Whether a row gives `quotient` by dividing `a` by the register `b`.
fn is_quotient(f: &Func, insts: Run, quotient: Operand, a: Operand, b: Operand) -> bool
    requires { insts.first + insts.len ≤ INSTS }
{
    for row in insts.first..insts.first + insts.len {
        if let Inst::Div { dst, lhs, rhs, .. } = f.insts[row as usize] {
            if same(reg(dst), quotient) {
                return same(lhs, a) && same(rhs, b) && !is_imm(b);
            }
        }
    }
    false
}

fn spares_quotient(f: &Func, insts: Run, test: Test, yes: Operand, no: Operand) -> bool
    requires { insts.first + insts.len ≤ INSTS }
{
    let Test::Int { cond, lhs, rhs, .. } = test else {
        return false;
    };
    match cond {
        Cond::Ult => same(yes, imm(0)) && is_quotient(f, insts, no, lhs, rhs),
        Cond::Ugt => same(yes, imm(0)) && is_quotient(f, insts, no, rhs, lhs),
        Cond::Uge => same(no, imm(0)) && is_quotient(f, insts, yes, lhs, rhs),
        Cond::Ule => same(no, imm(0)) && is_quotient(f, insts, yes, rhs, lhs),
        _ => false,
    }
}

/// Whether a float is picked by the sign of a word.
fn picks_by_sign(f: &Func, test: Test, yes: Operand) -> bool {
    let is_of_sign = matches!(
        test,
        Test::Int {
            cond: Cond::Slt,
            w: Width::W64,
            rhs: Operand::Imm { bits: 0 },
            ..
        }
    );
    is_of_sign && matches!(yes, Operand::Reg { reg } if is_float(f, reg))
}

/// Whether a row gives `yes` by doubling the float `no`.
fn is_doubled(f: &Func, insts: Run, yes: Operand, no: Operand) -> bool
    requires { insts.first + insts.len ≤ INSTS }
{
    for row in insts.first..insts.first + insts.len {
        let line = f.insts[row as usize];
        match line {
            Inst::FloatBin {
                op: FloatOp::Add,
                dst,
                lhs,
                rhs,
                ..
            } if same(reg(dst), yes) => return same(reg(lhs), no) && same(reg(rhs), no),
            Inst::Lanes {
                op: LaneOp::Float { op: FloatOp::Add },
                dst,
                lhs,
                rhs,
                ..
            } if same(reg(dst), yes) => return same(lhs, no) && same(rhs, no),
            _ => {}
        }
    }
    false
}

/// The longest step of a count.
const MAX_STEP: u64 = 0xffff;

/// How many times one search reads the whole function.
const MAX_SCANS: u32 = 16;

/// Whether the tested word counts up, or is a float made whole. The top bit of a hash or a loaded
/// word may be set as often as not, and a branch on it would be guessed wrong.
fn is_of_count(f: &Func, test: Test, scans: &mut u32) -> bool
    requires { Good f.now }
{
    let Test::Int { lhs: word, .. } = test else {
        return false;
    };
    if *scans >= MAX_SCANS {
        return false;
    }
    *scans += 1;
    for row in 0..f.ninsts {
        let line = f.insts[row];
        match line {
            Inst::Bin {
                op: BinOp::Add,
                lhs,
                rhs: Operand::Imm { bits },
                ..
            } if same(lhs, word) && bits <= MAX_STEP => return true,
            Inst::Select {
                test: Test::Float { .. },
                dst,
                ..
            } if same(reg(dst), word) => return true,
            _ => {}
        }
    }
    false
}

/// A block is cut only before a line that computes.
fn first_line(f: &Func, from: u32, end: u32) -> u32
    requires { Good f.now × (from ≤ end) × (end ≤ f.now.ninsts) }
    ensures { result ≤ end }
{
    for row in from..end {
        match f.insts[row as usize] {
            Inst::Nop | Inst::AssumeFits { .. } | Inst::AssumeIs { .. } => {}
            _ => return row,
        }
    }
    end
}

/// Finds the block's last select that is worth a branch.
fn search_block(f: &Func, t: &mut Tables, b: usize, wanted: Wanted, scans: &mut u32) -> bool
    requires { Good f.now × (b < f.now.nblocks) }
{
    let insts = f.blocks[b].insts;
    if wanted != Wanted::Halved && divisions(f, insts) < LONG_DIVISION {
        return false;
    }
    let mut tries = 0;
    let mut row = insts.first + insts.len;
    while row > insts.first && tries < MAX_TRIES {
        row -= 1;
        let Inst::Select { test, yes, no, .. } = f.insts[row as usize] else {
            continue;
        };
        if wanted == Wanted::Spared && !spares_quotient(f, insts, test, yes, no) {
            continue;
        }
        if wanted == Wanted::Halved && !picks_by_sign(f, test, yes) {
            continue;
        }
        tries += 1;
        if wanted == Wanted::Halved
            && !(is_doubled(f, insts, yes, no) && is_of_count(f, test, scans))
        {
            continue;
        }
        let found = walk_back(f, &mut t.arms, insts.first, row, test);
        clear(f, &mut t.arms, found.after, row);
        if found.yes.max(found.no) >= wanted.divisions() {
            let first = first_line(f, found.after, row + 1);
            let len = row + 1 - first;
            t.cuts[b] = Run { first, len };
            t.tests[b] = Some(test);
            return true;
        }
    }
    false
}

/// Returns how many blocks it found.
fn search(f: &Func, t: &mut Tables, wanted: Wanted) -> u32
    requires { Good f.now }
{
    if !has_room(f) {
        return 0;
    }
    let (mut found, mut scans) = (0u32, 0);
    for b in 0..f.nblocks {
        t.cuts[b] = NO_CUT;
        t.tests[b] = None;
        found = found.saturating_add(search_block(f, t, b, wanted, &mut scans) as u32);
    }
    found
}

/// Each block among the first `count` that was cut branches to the lines and to a copy of them.
fn add_tests(f: &Func, out: &mut Func, origins: &mut [Origin], t: &Tables, count: usize)
    requires {
        Good f.now
        × Sized out.old
        × EndsIn out.old
        × (length origins.old ≡ BLOCKS)
        × (count ≤ BLOCKS)
    }
    ensures { Sized out.new × (length origins.new ≡ BLOCKS) }
{
    for b in 0..count {
        let end = f.blocks[b].term;
        if let (Some(test), Term::Jump { to }) = (t.tests[b], end) {
            if !has_room(out) || to.id as usize >= f.nblocks {
                return;
            }
            let no = Label {
                id: out.nblocks as u32,
            };
            copy_block(f, out, origins, to);
            out.blocks[b].term = Term::Branch { test, yes: to, no };
        }
    }
}

fn cut(f: &mut Func, spare: &mut Func, s: &mut Scratch) -> bool
    requires { Ready_ f.old spare.old s.old }
    ensures { Stepped f.old f.new spare.new s.new }
{
    if s.stopped || !expand::cuts::part(f, spare, &s.costly.cuts) || !is_whole(spare, s) {
        return false;
    }
    edit::replace_with(f, spare);
    true
}

fn branch(f: &mut Func, spare: &mut Func, s: &mut Scratch, count: usize)
    requires { Ready_ f.old spare.old s.old × (count ≤ BLOCKS) }
    ensures { Stepped f.old f.new spare.new s.new }
{
    start_copy(f, spare, s);
    add_tests(f, spare, &mut s.origins, &s.costly, count);
    keep_if_reshaped(f, spare, s);
}

/// Returns how many blocks had such a select.
pub fn part(f: &mut Func, spare: &mut Func, s: &mut Scratch, wanted: Wanted) -> u32
    requires { Ready_ f.old spare.old s.old }
    ensures {
        Stepped f.old f.new spare.new s.new
        × (result ≡ 0 → (f.new ≡ f.old) × (s.new.analyses ≡ s.old.analyses))
    }
{
    let count = f.nblocks;
    let found = search(f, &mut s.costly, wanted);
    if found == 0 {
        return 0;
    }
    if cut(f, spare, s) {
        branch(f, spare, s, count);
    }
    found
}

fn finds_heads(f: &Func, s: &mut Scratch) -> bool
    requires { Good f.now }
    ensures { Stays s.old s.new }
{
    has_room(f) && heads::search(f, &s.analyses, &mut s.costly.cuts)
}

/// Cuts the joins that `heads` finds. Returns whether it found one.
pub fn cut_heads(f: &mut Func, spare: &mut Func, s: &mut Scratch) -> bool
    requires { Ready_ f.old spare.old s.old × Analyzed s.old.analyses f.old }
    ensures { Stepped f.old f.new spare.new s.new × Analyzed s.new.analyses f.new }
{
    if !finds_heads(f, s) {
        return false;
    }
    cut(f, spare, s);
    s.analyses.update(f);
    true
}
