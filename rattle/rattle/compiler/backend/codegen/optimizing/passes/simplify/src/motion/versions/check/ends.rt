// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The end of a block, and the blocks that it goes to.

ghost { from Rattle.machine.types use Size };
ghost { from Rattle.mid.specs.Shape use Within as Within_ };
ghost { from Rattle.mid.types use BinOp, Inst, Operand };
ghost { from Rattle.simplify.specs.TheConstants use motion-versions-check-ends-MEASURE as MEASURE };
ghost { from Rattle.simplify.specs.Variants use a_inst_bin };
ghost {
  from Rattle.simplify.specs.Checks.Versions use
    Alike, Cases, Defaults, Ending, Fits, LastFour, Later, Old, Reaches, Rests, Rows
};
ghost { from Rattle.simplify.types use motion-versions-plan-Place as Place };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::motion::versions::check::Sides;
use crate::motion::versions::check::facts::{Alive, disp_of};
use crate::motion::versions::check::room::decides;
use crate::motion::versions::plan::{Fact, Place};
use check_reshape::equal;
use ids::{Label, Run};
use machine::{Size, Width};
use mid::{Addr, Base, BinOp, Cond, Index, Inst, Otherwise, Reg, Term, Test};
use mid_func::operand::{imm, reg, same, same_addr, same_test};
use support::word;

/// The rows that measure how far a write lies from the words that are held.
pub const MEASURE: u32 = 4;

fn is_at(a: Place, b: Place) -> bool
    ensures { T result → a ≡ b }
{
    match (a, b) {
        (Place::Rest { block, row }, Place::Rest { block: l, row: r }) => {
            block.id == l.id && row == r
        }
        (Place::Before { block }, Place::Before { block: l }) => block.id == l.id,
        _ => false,
    }
}

/// Whether the target may go to `to` where the source stands at the place.
fn reaches(s: &Sides, alive: &Alive, place: Place, to: Label) -> bool
    requires { Later s.now × Fits alive.now }
    ensures { T result → Reaches s.now alive.now place to.id }
{
    if to.id as usize >= s.target.nblocks {
        return false;
    }
    let claim = &s.plan.claims[to.id as usize];
    if !alive.shows(claim) {
        return false;
    }
    if let (Place::Before { block }, Place::Start { block: start }) = (place, claim.place) {
        return block.id == start.id;
    }
    to.id as usize > s.block && is_at(claim.place, place)
}

/// Whether each way out may be taken.
pub fn leaves(s: &Sides, alive: &Alive, place: Place) -> bool
    requires { Later s.now × Fits alive.now }
    ensures { T result → Ending s.now alive.now place }
{
    let own = &s.target.blocks[s.block].term;
    match *own {
        Term::Jump { to } => reaches(s, alive, place, to),
        Term::Branch { test, yes, no } => {
            let passed = alive.informed(s.plan, test, true);
            let failed = alive.informed(s.plan, test, false);
            reaches(s, &passed, place, yes) && reaches(s, &failed, place, no)
        }
        _ => false,
    }
}

/// Whether the address reads registers of the source alone.
fn is_old(s: &Sides, at: Addr) -> bool
    ensures { T result → Old s.now at }
{
    let base = match at.base {
        Base::Reg { reg } => (reg.id as usize) < s.source.nregs,
        Base::Area => true,
    };
    let index = match at.index {
        Index::Scaled { reg, .. } => (reg.id as usize) < s.source.nregs,
        Index::None => true,
    };
    base && index
}

/// The registers that the four rows write.
#[derive(Clone, Copy)]
pub struct Measure {
    pub start: Reg,
    pub words: Reg,
    pub gap: Reg,
    pub far: Reg,
    /// The address that `far` takes.
    pub last: Addr,
}

fn sum_at(inst: &Inst) -> Option<(Reg, Addr)>
    ensures { IfSome result λ it. inst.now ≡ Inst.Lea it.0 it.1 }
{
    match *inst {
        Inst::Lea { dst, addr } => Some((dst, addr)),
        _ => None,
    }
}

/// The register that takes the difference of these two.
fn difference_at(inst: &Inst, a: Reg, b: Reg) -> Option<Reg>
    ensures {
        IfSome result λ d. inst.now ≡ a_inst_bin BinOp.Sub Size.S64 d (Operand.Reg a) (Operand.Reg b)
    }
{
    match *inst {
        Inst::Bin {
            op: BinOp::Sub,
            s: Size::S64,
            dst,
            lhs,
            rhs,
        } if same(lhs, reg(a)) && same(rhs, reg(b)) => Some(dst),
        _ => None,
    }
}

fn measure_at(s: &Sides, row: usize, at: Addr, from: Addr) -> Option<Measure>
    requires { Later s.now × (row + MEASURE ≤ s.now.target.now.ninsts) }
    ensures { Rows s.now row at from result }
{
    let (start, first) = sum_at(&s.target.insts[row])?;
    let (words, second) = sum_at(&s.target.insts[row + 1])?;
    let gap = difference_at(&s.target.insts[row + 2], start, words)?;
    let (far, last) = sum_at(&s.target.insts[row + 3])?;
    let bare = Addr {
        base: at.base,
        index: Index::None,
        disp: 0,
    };
    let past = Addr {
        base: Base::Reg { reg: gap },
        index: at.index,
        disp: last.disp,
    };
    if !same_addr(first, bare) || !same_addr(second, from) || !same_addr(last, past) {
        return None;
    }
    Some(Measure {
        start,
        words,
        gap,
        far,
        last,
    })
}

fn are_new(s: &Sides, m: Measure) -> bool
    ensures {
        T result
        → (s.now.source.now.nregs ≤ m.start.id)
          × (s.now.source.now.nregs ≤ m.words.id)
          × (s.now.source.now.nregs ≤ m.gap.id)
          × (s.now.source.now.nregs ≤ m.far.id)
          × (¬ (m.start.id ≡ m.words.id))
    }
{
    let n = s.source.nregs;
    m.start.id as usize >= n
        && m.words.id as usize >= n
        && m.gap.id as usize >= n
        && m.far.id as usize >= n
        && m.start.id != m.words.id
}

/// Whether the rows from `row` on and the end test fact `k`, and either arm may be taken.
pub fn measured(s: &Sides, alive: &Alive, place: Place, row: usize, k: u32) -> bool
    requires { Later s.now × Fits alive.now × LastFour s.now row }
    ensures { T result → Rests s.now alive.now place row }
{
    if k >= alive.set.len {
        return false;
    }
    let Fact::Apart {
        at,
        len,
        from,
        span,
    } = s.plan.facts[(alive.set.first + k) as usize]
    else {
        return false;
    };
    let Term::Branch { test, yes, no } = s.target.blocks[s.block].term else {
        return false;
    };
    let Some(m) = measure_at(s, row, at, from) else {
        return false;
    };
    if len == 0 || !are_new(s, m) || !is_old(s, at) || !is_old(s, from) {
        return false;
    }
    let last = (len - 1) as u64;
    let is_far = Test::Int {
        cond: Cond::Uge,
        w: Width::W64,
        lhs: reg(m.far),
        rhs: imm(span as u64 + last),
    };
    if !same_test(test, is_far) || disp_of(m.last) != word::add(disp_of(at), last) {
        return false;
    }
    let insts = &s.target.insts;
    let one = alive.step(s.plan, &insts[row]);
    let two = one.step(s.plan, &insts[row + 1]);
    let three = two.step(s.plan, &insts[row + 2]);
    let four = three.step(s.plan, &insts[row + 3]);
    reaches(s, &four.with(k as usize), place, yes) && reaches(s, &four, place, no)
}

fn follows(s: &Sides, alive: &Alive, block: Label, to: Label) -> bool
    requires { Later s.now × Fits alive.now }
    ensures { T result → Reaches s.now alive.now (Place.Before block) to.id }
{
    reaches(s, alive, Place::Before { block }, to)
}

fn same_cases(s: &Sides, alive: &Alive, cases: Run, own: Run) -> bool
    requires {
        Later s.now
        × Fits alive.now
        × Within_ cases s.now.source.now.ncases
        × Within_ own s.now.target.now.ncases
    }
    ensures { T result → (own.len ≡ cases.len) × Cases s.now alive.now cases own cases.len }
{
    if cases.len != own.len {
        return false;
    }
    for k in 0..cases.len {
        let case = s.source.cases[(cases.first + k) as usize];
        let other = s.target.cases[(own.first + k) as usize];
        if case.key != other.key || !follows(s, alive, case.to, other.to) {
            return false;
        }
    }
    true
}

fn same_default(s: &Sides, alive: &Alive, otherwise: Otherwise, own: Otherwise) -> bool
    requires { Later s.now × Fits alive.now }
    ensures { T result → Defaults s.now alive.now otherwise own }
{
    match (otherwise, own) {
        (Otherwise::Stuck, Otherwise::Stuck) => true,
        (Otherwise::Goto { to }, Otherwise::Goto { to: other }) => follows(s, alive, to, other),
        _ => false,
    }
}

fn same_switch(s: &Sides, alive: &Alive, block: Label) -> bool
    requires { Later s.now × Fits alive.now × (block.id < s.now.source.now.nblocks) }
    ensures { T result → Alike s.now alive.now block }
{
    let Term::Switch {
        on,
        cases,
        otherwise,
    } = s.source.blocks[block.id as usize].term
    else {
        return false;
    };
    let Term::Switch {
        on: own,
        cases: keys,
        otherwise: rest,
    } = s.target.blocks[s.block].term
    else {
        return false;
    };
    if on.id != own.id || !same_default(s, alive, otherwise, rest) {
        return false;
    }
    same_cases(s, alive, cases, keys)
}

/// Whether the block jumps where the source's test is known to go.
fn skips(s: &Sides, alive: &Alive, block: Label) -> bool
    requires { Later s.now × Fits alive.now × (block.id < s.now.source.now.nblocks) }
    ensures { T result → Alike s.now alive.now block }
{
    let Term::Branch { test, yes, no } = s.source.blocks[block.id as usize].term else {
        return false;
    };
    let Term::Jump { to } = s.target.blocks[s.block].term else {
        return false;
    };
    match decides(alive, s.plan, test) {
        Some(true) => follows(s, alive, yes, to),
        Some(false) => follows(s, alive, no, to),
        None => false,
    }
}

/// Whether the block ends as the source's does, and goes to blocks that stand for the source's.
pub fn alike(s: &Sides, alive: &Alive, block: Label) -> bool
    requires { Later s.now × Fits alive.now × (block.id < s.now.source.now.nblocks) }
    ensures { T result → Alike s.now alive.now block }
{
    let own = &s.target.blocks[s.block].term;
    match s.source.blocks[block.id as usize].term {
        Term::Jump { to } => match *own {
            Term::Jump { to: other } => follows(s, alive, to, other),
            _ => false,
        },
        Term::Branch { test, yes, no } => match *own {
            Term::Branch {
                test: other,
                yes: a,
                no: b,
            } if same_test(test, other) && follows(s, alive, yes, a) => follows(s, alive, no, b),
            Term::Jump { .. } => skips(s, alive, block),
            _ => false,
        },
        Term::Switch { .. } => same_switch(s, alive, block),
        Term::Return { values } => match *own {
            Term::Return { values: other } => equal::operands(s.source, s.target, values, other),
            _ => false,
        },
        Term::Stuck => matches!(*own, Term::Stuck),
    }
}
