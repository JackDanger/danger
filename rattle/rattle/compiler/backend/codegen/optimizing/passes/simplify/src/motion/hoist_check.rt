// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Checks a function after hoisting against the one before. In each block a line stays, leaves for
//! a block above that computes the same word, or is a new line that never gets stuck.

ghost { from Rattle.check_reshape.specs.Paths use cases_of };
ghost { from Rattle.mid.specs.Graph use end_of };
ghost { from Rattle.mid.specs.Shape use TermRuns, Within as Within_ };
ghost { from Rattle.mid.specs.TheConstants use BLOCKS };
ghost { from Rattle.simplify.specs.Checks.Forming use Listed };
ghost { from Rattle.simplify.specs.Checks.Hoisting use Fit, Left as Left_, Moves, Raises, Sides };
ghost { from Rattle.simplify.specs.Kept use BuiltBy, Good, SsaBy };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::analyses::Analyses;
use crate::edit;
use crate::edit::Written;
use crate::motion::hoist::{is_total, writes_phi};
use crate::ssa::roles::Roles;
use check_reshape::equal;
use ids::{Label, Run};
use mid::{Func, Inst, Operand, Otherwise, REGS, Term};

#[derive(Drop)]
pub struct Tables {
    /// Where the function after hoisting writes each register: the block, and the row in it. An
    /// old entry does no harm: `is_hoisted` takes it only if the block is reached, and the row lies
    /// in that block and holds the same line.
    pub block: [Label; REGS],
    pub row: [u32; REGS],
}

fn note_block(target: &Func, t: &mut Tables, b: Label)
    requires { Good target.now × (b.id < target.now.nblocks) }
{
    let insts = target.blocks[b.id as usize].insts;
    for row in insts.first..insts.first + insts.len {
        if let Written::One { dst } = edit::written_by(&target.insts[row as usize]) {
            t.block[dst.id as usize] = b;
            t.row[dst.id as usize] = row;
        }
    }
}

/// Need not clear the tables: see `Tables`.
fn note_writes(target: &Func, a: &Analyses, t: &mut Tables)
    requires { Good target.now × (a.now.graph.norder ≤ BLOCKS) }
{
    for i in 0..a.graph.norder {
        let b = a.dom.preorder[i];
        if (b.id as usize) < target.nblocks {
            note_block(target, t, b);
        }
    }
}

/// Whether the line may run outside its own block: it never gets stuck, writes no phi register and
/// is not a move from one.
fn can_hoist(roles: &Roles, inst: &Inst) -> bool
    requires { Fit inst.now }
    ensures { T result → Moves roles.now inst.now }
{
    if !is_total(inst) || writes_phi(roles, inst) {
        return false;
    }
    match *inst {
        Inst::Move {
            src: Operand::Reg { reg },
            ..
        } => !roles.is_phi(reg),
        _ => true,
    }
}

/// Whether `b` is reached. `first` is stale for any other block, and `preorder` then has another
/// block there.
fn is_reached(a: &Analyses, b: Label) -> bool
    requires { (a.now.graph.norder ≤ BLOCKS) × (b.id < BLOCKS) }
    ensures { T result → Listed a.now.dom a.now.graph.norder b.id }
{
    let at = a.dom.first[b.id as usize] as usize;
    at < a.graph.norder && a.dom.preorder[at].id == b.id
}

/// Whether a block above `b` computes the word of row `x` of `source`.
fn is_hoisted(
    source: &Func,
    target: &Func,
    a: &Analyses,
    roles: &Roles,
    t: &Tables,
    b: Label,
    x: usize,
) -> bool
    requires {
        Sides source.now target.now a.now roles.now
        × (b.id < BLOCKS)
        × (x < source.now.ninsts)
        × Listed a.now.dom a.now.graph.norder b.id
    }
    ensures { T result → Left_ source.now target.now a.now roles.now b.id x }
{
    let inst = &source.insts[x];
    let Written::One { dst } = edit::written_by(inst) else {
        return false;
    };
    let home = t.block[dst.id as usize];
    let row = t.row[dst.id as usize];
    if home.id == b.id
        || (home.id as usize) >= target.nblocks
        || !is_reached(a, home)
        || !a.dom.dominates(home, b)
    {
        return false;
    }
    let insts = target.blocks[home.id as usize].insts;
    if row < insts.first || row >= insts.first + insts.len {
        return false;
    }
    equal::inst(source, target, x, row as usize) && can_hoist(roles, inst)
}

fn same_cases(source: &Func, target: &Func, run: Run, run2: Run) -> bool
    requires {
        Good source.now
        × Good target.now
        × Within_ run source.now.ncases
        × Within_ run2 target.now.ncases
    }
    ensures { T result → cases_of target.now run2 ≡ cases_of source.now run }
{
    if run.len != run2.len {
        return false;
    }
    for k in 0..run.len {
        let case = source.cases[(run.first + k) as usize];
        let case2 = target.cases[(run2.first + k) as usize];
        if case.key != case2.key || case.to.id != case2.to.id {
            return false;
        }
    }
    true
}

fn same_otherwise(rest: Otherwise, rest2: Otherwise) -> bool
    ensures { T result → rest2 ≡ rest }
{
    match rest {
        Otherwise::Stuck => match rest2 {
            Otherwise::Stuck => true,
            _ => false,
        },
        Otherwise::Goto { to } => match rest2 {
            Otherwise::Goto { to: to2 } => to.id == to2.id,
            _ => false,
        },
    }
}

pub fn same_term(source: &Func, target: &Func, term: &Term, term2: &Term) -> bool
    requires {
        Good source.now
        × Good target.now
        × TermRuns source.now term.now
        × TermRuns target.now term2.now
    }
    ensures { T result → end_of target.now term2.now ≡ end_of source.now term.now }
{
    match *term {
        Term::Jump { to } => match *term2 {
            Term::Jump { to: to2 } => to.id == to2.id,
            _ => false,
        },
        Term::Branch { test, yes, no } => match *term2 {
            Term::Branch {
                test: test2,
                yes: yes2,
                no: no2,
            } => yes.id == yes2.id && no.id == no2.id && equal::test(test, test2),
            _ => false,
        },
        Term::Switch {
            on,
            cases,
            otherwise,
        } => match *term2 {
            Term::Switch {
                on: on2,
                cases: cases2,
                otherwise: rest2,
            } => {
                on.id == on2.id
                    && same_otherwise(otherwise, rest2)
                    && same_cases(source, target, cases, cases2)
            }
            _ => false,
        },
        Term::Return { values } => match *term2 {
            Term::Return { values: values2 } => equal::operands(source, target, values, values2),
            _ => false,
        },
        Term::Stuck => match *term2 {
            Term::Stuck => true,
            _ => false,
        },
    }
}

/// Walks the lines of block `b` on both sides. Lines that match stay; what is left of `source` is
/// a `Nop` or hoisted away, and what is left of `target` is a line hoisted here.
fn block_holds(
    source: &Func,
    target: &Func,
    a: &Analyses,
    roles: &Roles,
    t: &Tables,
    b: Label,
) -> bool
    requires {
        Sides source.now target.now a.now roles.now
        × (b.id < source.now.nblocks)
        × (b.id < target.now.nblocks)
        × Listed a.now.dom a.now.graph.norder b.id
    }
    ensures { T result → Raises source.now target.now a.now roles.now b.id }
{
    let code = &source.blocks[b.id as usize];
    let code2 = &target.blocks[b.id as usize];
    if !same_term(source, target, &code.term, &code2.term) {
        return false;
    }
    let insts = code.insts;
    let insts2 = code2.insts;
    let end = (insts.first + insts.len) as usize;
    let end2 = (insts2.first + insts2.len) as usize;
    let mut x = insts.first as usize;
    let mut y = insts2.first as usize;
    while x < end || y < end2 {
        if x < end && y < end2 && equal::inst(source, target, x, y) {
            x += 1;
            y += 1;
        } else if x < end && check_reshape::is_nop(&source.insts[x]) {
            x += 1;
        } else if x < end && is_hoisted(source, target, a, roles, t, b, x) {
            x += 1;
        } else if y < end2 && can_hoist(roles, &target.insts[y]) {
            y += 1;
        } else {
            return false;
        }
    }
    true
}

/// Whether `target` is `source` with lines moved up the tree of blocks, if `target` is in SSA form,
/// which the caller checks.
pub fn holds(source: &Func, target: &Func, a: &Analyses, roles: &Roles, t: &mut Tables) -> bool
    requires { Good source.now × Good target.now × SsaBy source.now a.now roles.now }
    ensures { T result → BuiltBy source.now target.now a.now roles.now }
{
    if source.nblocks != target.nblocks
        || source.area != target.area
        || !equal::results(source, target, source.params, target.params)
    {
        return false;
    }
    note_writes(target, a, t);
    for i in 0..a.graph.norder {
        let b = a.dom.preorder[i];
        if (b.id as usize) >= source.nblocks || !block_holds(source, target, a, roles, t, b) {
            return false;
        }
    }
    true
}
