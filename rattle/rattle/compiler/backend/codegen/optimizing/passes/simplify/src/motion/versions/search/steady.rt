// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Whether the tests of a loop's copy can leave it: each compares counters, or what the loop keeps.

ghost { from Rattle.mid.specs.TheConstants use INSTS };
ghost { from Rattle.simplify.specs.Kept use Good };
ghost {
  from Rattle.simplify.specs.TheConstants use
    motion-versions-search-steady-MAX_REGS as MAX_REGS,
    motion-versions-search-tests-MAX_TESTS as MAX_TESTS
};
ghost { from Rattle.simplify.specs.Checks.Versions use Few, Listed, Seen };
ghost { from RattleLemmas.Options use IfSome };

use crate::edit;
use crate::edit::Written;
use crate::motion::versions::search::blocks::{Blocks, has};
use crate::motion::versions::search::count::{writer, writer_in};
use crate::motion::versions::search::tests::Tests;
use crate::motion::versions::search::words::Words;
use crate::unroll::peel::code_in;
use ids::Run;
use machine::{Scale, Width};
use mid::{Addr, Base, BinOp, Func, Index, Inst, Operand, Reg, Term, Test, UnOp};
use mid_func::operand::{reg, same};

/// A longer turn seldom goes wide, and its copies cost more than the loads that go.
const MAX_LINES: u32 = 24;

const MAX_REGS: usize = 64;

/// The test of the count, and those for room of up to four pushes, each with a store after it.
const MAX_BRANCHES: u32 = 5;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    /// The same in each turn.
    Kept,
    /// A sum of counters.
    Counts,
    Data,
}

impl Kind {
    /// What a sum of the two is.
    fn with(self, other: Kind) -> Kind {
        match (self, other) {
            (Kind::Data, _) | (_, Kind::Data) => Kind::Data,
            (Kind::Counts, _) | (_, Kind::Counts) => Kind::Counts,
            (Kind::Kept, Kind::Kept) => Kind::Kept,
        }
    }
}

#[derive(Drop)]
struct Loop<'a> {
    f: &'a Func,
    blocks: &'a Blocks,
    words: &'a Words,
}

/// What the registers of the copy hold.
#[derive(Drop)]
struct Kinds {
    regs: [Reg; MAX_REGS],
    kinds: [Kind; MAX_REGS],
    len: usize,
    /// An array in the frame is short, and its loop is often unrolled whole.
    has_array: bool,
}

/// What an operation gives that is no sum.
fn mixed(kind: Kind) -> Kind {
    if kind == Kind::Kept {
        Kind::Kept
    } else {
        Kind::Data
    }
}

fn is_in_array(inst: &Inst) -> bool {
    let at = match *inst {
        Inst::Load { addr, .. } => addr,
        Inst::Store { addr, .. } => addr,
        _ => return false,
    };
    matches!((at.base, at.index), (Base::Area, Index::Scaled { .. }))
}

fn is_beside(w: Width, at: Addr) -> bool {
    match at.index {
        Index::Scaled { scale, .. } => !matches!(
            (w, scale),
            (Width::W16, Scale::X1)
                | (Width::W32, Scale::X1 | Scale::X2)
                | (Width::W64, Scale::X1 | Scale::X2 | Scale::X4)
        ),
        Index::None => true,
    }
}

/// Whether a turn takes the next `carried` from `now` in one line that lanes can share, as a sum.
fn is_reduced(l: &Loop, now: Reg, carried: Operand) -> bool
    requires { Seen l.now }
{
    let Some(Inst::Move { src: next, .. }) = writer(l.f, l.blocks, carried) else {
        return false;
    };
    match writer(l.f, l.blocks, next) {
        Some(
            Inst::Bin {
                op: BinOp::Add | BinOp::And | BinOp::Or | BinOp::Xor,
                lhs: a,
                rhs: b,
                ..
            },
        )
        | Some(Inst::Select { yes: a, no: b, .. }) => same(a, reg(now)) || same(b, reg(now)),
        _ => false,
    }
}

impl Kinds {
    fn place(&self, r: Reg) -> Option<usize>
        requires { self.now.len ≤ MAX_REGS }
        ensures { IfSome result λ k. k < MAX_REGS }
    {
        for k in 0..self.len {
            if self.regs[k].id == r.id {
                return Some(k);
            }
        }
        None
    }

    /// A register that a later line writes comes from the turn before.
    fn of(&self, l: &Loop, x: Operand) -> Kind
        requires { (self.now.len ≤ MAX_REGS) × Seen l.now }
    {
        let Operand::Reg { reg } = x else {
            return Kind::Kept;
        };
        match self.place(reg) {
            Some(k) => self.kinds[k],
            None if l.blocks.keep(l.f, reg) => Kind::Kept,
            None => Kind::Counts,
        }
    }

    fn of_address(&self, l: &Loop, at: Addr) -> Kind
        requires { (self.now.len ≤ MAX_REGS) × Seen l.now }
    {
        let base = match at.base {
            Base::Reg { reg: base } => self.of(l, reg(base)),
            Base::Area => Kind::Kept,
        };
        match at.index {
            Index::Scaled { reg: index, .. } => base.with(self.of(l, reg(index))),
            Index::None => base,
        }
    }

    fn given(&self, l: &Loop, inst: &Inst) -> Kind
        requires { (self.now.len ≤ MAX_REGS) × Seen l.now }
    {
        match *inst {
            Inst::Load { w, addr, .. } => match l.words.at(w, addr) {
                Some(k) if l.words.of[k].is_stored => Kind::Counts,
                Some(_) => Kind::Kept,
                None => Kind::Data,
            },
            Inst::Move { src, .. } => self.of(l, src),
            Inst::AssumeFits { src, .. } => self.of(l, reg(src)),
            Inst::Lea { addr, .. } => self.of_address(l, addr),
            Inst::Un {
                op: UnOp::Not,
                src,
                ..
            } => self.of(l, reg(src)),
            Inst::Bin { op, lhs, rhs, .. } => {
                let both = self.of(l, lhs).with(self.of(l, rhs));
                match (op, rhs) {
                    (BinOp::Add | BinOp::Sub, _) => both,
                    (BinOp::Mul | BinOp::MulHigh | BinOp::Shl, Operand::Imm { .. }) => both,
                    (BinOp::Shr, Operand::Imm { bits }) if bits > 32 => both,
                    _ => mixed(both),
                }
            }
            Inst::Zext { src, .. } => mixed(self.of(l, reg(src))),
            Inst::Sext { src, .. } => mixed(self.of(l, reg(src))),
            _ => Kind::Data,
        }
    }

    fn put(&mut self, r: Reg, kind: Kind)
        requires { self.old.len ≤ MAX_REGS }
        ensures { self.new.len ≤ MAX_REGS }
    {
        if let Some(k) = self.place(r) {
            self.kinds[k] = kind;
        } else if self.len < MAX_REGS {
            self.regs[self.len] = r;
            self.kinds[self.len] = kind;
            self.len += 1;
        }
    }

    fn note(&mut self, l: &Loop, rows: Run)
        requires { (self.old.len ≤ MAX_REGS) × Seen l.now × (rows.first + rows.len ≤ INSTS) }
        ensures { self.new.len ≤ MAX_REGS }
    {
        for row in rows.first..rows.first + rows.len {
            let inst = &l.f.insts[row as usize];
            self.has_array |= is_in_array(inst);
            if let Written::One { dst } = edit::written_by(inst) {
                let kind = self.given(l, inst);
                self.put(dst, kind);
            }
        }
    }

    fn note_all(&mut self, l: &Loop)
        requires { (self.old.len ≤ MAX_REGS) × Seen l.now }
        ensures { self.new.len ≤ MAX_REGS }
    {
        for k in 0..l.blocks.len {
            if has(l.blocks.copied, k) {
                self.note(l, l.blocks.rows(l.f, k));
            }
        }
    }

    /// Whether lanes may take the row: it works on numbers, or on items that lie side by side.
    fn is_lane(&self, l: &Loop, inst: &Inst) -> bool
        requires { Seen l.now × (self.now.len ≤ MAX_REGS) }
    {
        match *inst {
            Inst::Load { w, addr, .. } => self.of_address(l, addr) == Kind::Kept
                || is_beside(w, addr),
            Inst::Store { w, addr, .. } => self.of_address(l, addr) == Kind::Kept
                || is_beside(w, addr),
            Inst::Copy { .. } | Inst::Div { .. } => false,
            _ => true,
        }
    }

    fn are_lanes(&self, l: &Loop, rows: Run) -> bool
        requires { Seen l.now × (self.now.len ≤ MAX_REGS) × (rows.first + rows.len ≤ INSTS) }
    {
        for row in rows.first..rows.first + rows.len {
            if !self.is_lane(l, &l.f.insts[row as usize]) {
                return false;
            }
        }
        true
    }

    /// Whether the head takes data from the turn before, as a hash does.
    fn carries_data(&self, l: &Loop, rows: Run) -> bool
        requires { Seen l.now × (self.now.len ≤ MAX_REGS) × (rows.first + rows.len ≤ INSTS) }
    {
        for row in rows.first..rows.first + rows.len {
            if let Inst::Move { dst, src } = l.f.insts[row as usize] {
                let (first, len) = (rows.first, row - rows.first);
                let is_carried = writer_in(l.f, Run { first, len }, src).is_none();
                if is_carried && self.of(l, src) == Kind::Data && !is_reduced(l, dst, src) {
                    return true;
                }
            }
        }
        false
    }

    fn counts(&self, l: &Loop, term: &Term) -> bool
        requires { (self.now.len ≤ MAX_REGS) × Seen l.now }
    {
        match *term {
            Term::Jump { .. } => true,
            Term::Branch {
                test: Test::Int { lhs, rhs, .. },
                ..
            } => self.of(l, lhs).with(self.of(l, rhs)) != Kind::Data,
            _ => false,
        }
    }

    fn place_writes(&self, l: &Loop, tests: &Tests) -> bool
        requires { (self.now.len ≤ MAX_REGS) × Seen l.now × (tests.now.len ≤ MAX_TESTS) }
    {
        for t in 0..tests.len {
            if self.of_address(l, tests.of[t].written.at) == Kind::Data {
                return false;
            }
        }
        true
    }
}

fn kinds_of(l: &Loop) -> Kinds
    requires { Seen l.now }
    ensures { result.len ≤ MAX_REGS }
{
    let mut kinds = Kinds {
        regs: [Reg { id: 0 }; MAX_REGS],
        kinds: [Kind::Kept; MAX_REGS],
        len: 0,
        has_array: false,
    };
    // The second round follows what one turn hands to the next.
    kinds.note_all(l);
    kinds.note_all(l);
    kinds
}

/// What a test of a write adds to a turn, and the least that a turn must lose besides.
const LINES_OF_TEST: u32 = 3;

const MIN_GAIN: u32 = 3;

impl Kinds {
    /// How many of the rows give what stays the same in all turns.
    fn kept_in(&self, l: &Loop, rows: Run) -> u32
        requires { Seen l.now × (self.now.len ≤ MAX_REGS) × (rows.first + rows.len ≤ INSTS) }
    {
        let mut kept: u32 = 0;
        for row in rows.first..rows.first + rows.len {
            let inst = &l.f.insts[row as usize];
            let stays = matches!(*inst, Inst::Move { .. } | Inst::Store { .. } | Inst::Nop);
            kept = kept.saturating_add((!stays && self.given(l, inst) == Kind::Kept) as u32);
        }
        kept
    }
}

/// Whether more lines and tests may leave a turn than the tests of writes add. A block aside counts
/// half.
pub fn gains<'a>(f: &'a Func, blocks: &'a Blocks, words: &'a Words, tests: &Tests) -> bool
    requires { Good f.now × Listed f.now blocks.now × Few words.now × (tests.now.len ≤ MAX_TESTS) }
{
    let none = Words::new();
    let (l, bare) = (
        Loop { f, blocks, words },
        Loop {
            f,
            blocks,
            words: &none,
        },
    );
    let (kinds, before) = (kinds_of(&l), kinds_of(&bare));
    let (mut gain, mut cost) = (0u32, 2 * MIN_GAIN);
    for k in 0..blocks.len {
        let (rows, weight) = (blocks.rows(f, k), 1 + blocks.is_on_each_way(k) as u32);
        let term = &f.blocks[blocks.list[k].id as usize].term;
        let leaves = kinds.counts(&l, term) && !before.counts(&bare, term);
        let lost = kinds.kept_in(&l, rows).saturating_add(leaves as u32);
        gain = gain.saturating_add(lost.saturating_mul(weight));
        cost = cost.saturating_add(tests.count_in(rows).saturating_mul(LINES_OF_TEST * weight));
    }
    gain >= cost
}

/// Whether a later version may take the loop: lanes may take its rows, and no hash goes round.
pub fn suits_lanes<'a>(f: &'a Func, blocks: &'a Blocks, words: &'a Words) -> bool
    requires { Good f.now × Listed f.now blocks.now × Few words.now × (0 < blocks.now.len) }
{
    let l = Loop { f, blocks, words };
    let kinds = kinds_of(&l);
    for k in 0..blocks.len {
        if has(blocks.copied, k) && !kinds.are_lanes(&l, blocks.rows(f, k)) {
            return false;
        }
    }
    !kinds.carries_data(&l, blocks.rows(f, 0))
}

/// The loop must make a test besides that of its count: else the vectorizer takes it as it is.
pub fn may_lose_tests<'a>(
    f: &'a Func,
    blocks: &'a Blocks,
    words: &'a Words,
    tests: &Tests,
    in_place: bool,
) -> bool
    requires {
        Good f.now
        × Listed f.now blocks.now
        × Few words.now
        × (tests.now.len ≤ MAX_TESTS)
        × (0 < blocks.now.len)
    }
{
    let l = Loop { f, blocks, words };
    let kinds = kinds_of(&l);
    if blocks.start == 0 && kinds.carries_data(&l, blocks.rows(f, 0)) {
        return false;
    }
    let mut branches: u32 = 0;
    let mut lines: u32 = 0;
    for k in 0..blocks.len {
        if has(blocks.copied, k) && !kinds.are_lanes(&l, blocks.rows(f, k)) {
            return false;
        }
        if has(blocks.copied, k) {
            lines = lines.saturating_add(code_in(f, blocks.rows(f, k)));
        }
        let term = &f.blocks[blocks.list[k].id as usize].term;
        if has(blocks.copied, k) && !kinds.counts(&l, term) {
            return false;
        }
        if has(blocks.copied, k) && matches!(*term, Term::Branch { .. }) {
            branches = branches.saturating_add(1);
        }
    }
    let pushes = branches <= MAX_BRANCHES && blocks.filling(f).saturating_add(1) >= branches;
    let is_bare = branches == 2 || blocks.are_copied() || pushes;
    branches > 1
        && is_bare
        && lines <= MAX_LINES + if in_place { words.len as u32 } else { 0 }
        && !kinds.has_array
        && kinds.place_writes(&l, tests)
}
