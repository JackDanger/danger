// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Control-flow clean-up: skips empty blocks, merges a block into its only predecessor, and removes
//! unreachable blocks. Blocks are renumbered in reverse postorder, with those that stop the program
//! last, so that they don't cut the live ranges of the rest. `check_reshape` checks the result.

ghost { from Rattle.ids.types use Run };
ghost { from Rattle.mid.specs.Edges use case_count };
ghost { from Rattle.mid.specs.Grown use RowsGrew, Sized };
ghost { from Rattle.mid.specs.Shape use Within as Within_ };
ghost { from Rattle.mid.specs.TheConstants use BLOCKS, LISTS };
ghost { from Rattle.mid.types use Term };
ghost { from Rattle.mid_flow.specs.Flow use Linked };
ghost { from Rattle.simplify.specs.Fitting use Fitting };
ghost { from Rattle.simplify.specs.Kept use Good };
ghost { from Rattle.simplify.specs.Moved use Forgotten, Noting };
ghost {
  from Rattle.simplify.specs.Bounds.Tidy use
    ApartOk, CasesGo, Goes, Listed, Made, Renames, Short, ShortGraph, Shortened, TermOk, TidySized
};

use crate::blocks::is_empty;
use crate::edit;
use check_reshape::Origin;
use ids::{Case, ENTRY, Label, Run};
use machine::Width;
use mid::{BLOCKS, Cond, Func, LISTS, Otherwise, Reg, Term, Test};
use mid_flow::graph::Graph;
use mid_func::build;
use mid_func::operand::{imm, reg};
use support::run;

#[derive(Drop)]
pub struct Tables {
    pub names: Names,
    /// The rows to which the last tidying copied each block.
    pub moved: [Run; BLOCKS],
}

#[derive(Drop)]
pub struct Names {
    /// Each block's simplified terminator, and the cases of those terminators.
    pub terms: [Term; BLOCKS],
    pub cases: [Case; LISTS],
    pub renamed: [Label; BLOCKS],
    /// The block is merged into its predecessor.
    pub merged: [bool; BLOCKS],
    /// No block is merged into this one in this tidying.
    pub closed: [bool; BLOCKS],
}

impl Names {
    /// Whether the block is stuck at its end, or jumps to one that is.
    fn stops(&self, block: Label) -> bool {
        match self.terms[block.id as usize % BLOCKS] {
            Term::Stuck => true,
            Term::Jump { to } => matches!(self.terms[to.id as usize % BLOCKS], Term::Stuck),
            _ => false,
        }
    }

    fn starts_chain(&self, block: Label, last: bool) -> bool {
        let is_last = block.id != ENTRY.id && self.stops(block);
        !self.merged[block.id as usize % BLOCKS] && is_last == last
    }

    fn relabel(&self, label: &mut Label)
        requires { Renames self.now × (label.old.id < BLOCKS) }
        ensures { label.new.id < BLOCKS }
    {
        *label = self.renamed[label.id as usize];
    }
}

/// Writes the result to `spare`, the origin of each of its blocks to `origins`, and the rows to
/// which it copied each block of `f` to `t.moved`.
pub fn tidy(f: &Func, spare: &mut Func, g: &mut Graph, t: &mut Tables, origins: &mut [Origin])
    requires { Good f.now × Sized spare.old × TidySized t.old × (length origins.old ≡ BLOCKS) }
    ensures {
        Sized spare.new
        × TidySized t.new
        × (length origins.new ≡ BLOCKS)
        × Fitting f.now spare.new
        × Noting f.now spare.new t.new.moved
    }
{
    shorten(f, spare, g, &mut t.names);
    edit::begin(f, spare);
    name_chains(spare, g, &mut t.names, origins, false);
    name_chains(spare, g, &mut t.names, origins, true);
    forget(f, &mut t.moved);
    for i in 0..g.norder {
        let head = g.order[i];
        if !t.names.merged[head.id as usize] {
            chain(f, spare, g, &t.names, &mut t.moved, head);
        }
    }
}

fn forget(f: &Func, moved: &mut [Run])
    requires { (f.now.nblocks ≤ BLOCKS) × (length moved.old ≡ BLOCKS) }
    ensures { (length moved.new ≡ BLOCKS) × Forgotten f.now.nblocks moved.new }
{
    for b in 0..f.nblocks {
        moved[b] = run::EMPTY;
    }
}

/// Simplifies the terminators and computes their graph, using `spare` as a temporary function.
fn shorten(f: &Func, spare: &mut Func, g: &mut Graph, t: &mut Names)
    requires { Good f.now × Sized spare.old × Renames t.old }
    ensures {
        Sized spare.new
        × Renames t.new
        × Linked g.new
        × Listed f.now.nblocks g.new
        × ((c : ℕ) × Shortened f.now t.new c)
    }
{
    build::clear(spare);
    edit::name_blocks(f, spare);
    for b in 0..f.nblocks {
        t.terms[b] = shortened(f, spare, f.blocks[b].term);
        spare.blocks[b].term = t.terms[b];
        t.closed[b] = leads_far(f, &f.blocks[b].term, &t.terms[b]);
    }
    for k in 0..spare.ncases {
        t.cases[k] = spare.cases[k];
    }
    g.fill(spare);
}

/// Three times this must not exceed the number of empty blocks that `check_reshape` follows.
const MAX_SKIPPED: u32 = 12;

/// The target of an edge after skipping empty blocks that only jump.
pub fn past_empty(f: &Func, to: Label) -> Label
    requires { Good f.now × Goes f.now.nblocks to }
    ensures { Goes f.now.nblocks result }
{
    let mut at = to;
    let mut steps = 0;
    while steps < MAX_SKIPPED && is_empty(f, at) {
        match f.blocks[at.id as usize].term {
            Term::Jump { to: next } => at = next,
            _ => return at,
        }
        steps += 1;
    }
    at
}

/// Whether a test became a jump with empty blocks left after three skips. `check_reshape` follows
/// only so many from a test, and any number from a jump.
fn leads_far(f: &Func, old: &Term, new: &Term) -> bool
    requires { Good f.now }
{
    let Term::Jump { to } = *new else {
        return false;
    };
    if matches!(*old, Term::Jump { .. }) || to.id == ENTRY.id || to.id as usize >= f.nblocks {
        return false;
    }
    let far = past_empty(f, past_empty(f, to));
    is_empty(f, far) && matches!(f.blocks[far.id as usize].term, Term::Jump { .. })
}

pub fn is_stuck(f: &Func, b: Label) -> bool
    requires { Good f.now × (b.id < f.now.nblocks) }
{
    match f.blocks[b.id as usize].term {
        Term::Stuck => is_empty(f, b),
        _ => false,
    }
}

fn shortened(f: &Func, spare: &mut Func, term: Term) -> Term
    requires {
        Good f.now
        × Sized spare.old
        × (spare.old.full ≡ false)
        × Short f.now term
        × CasesGo f.now.nblocks spare.old
        × (spare.old.ncases + case_count term ≤ LISTS)
    }
    ensures { Made f.now spare.old spare.new term result }
{
    match term {
        Term::Return { .. } | Term::Stuck => term,
        Term::Jump { to } => jump(f, past_empty(f, to)),
        Term::Branch { test, yes, no } => branch(f, test, past_empty(f, yes), past_empty(f, no)),
        Term::Switch {
            on,
            cases,
            otherwise,
        } => switch(f, spare, on, cases, otherwise),
    }
}

fn jump(f: &Func, to: Label) -> Term
    requires { Good f.now × Goes f.now.nblocks to }
    ensures { ((c : ℕ) → TermOk f.now.nblocks c f.now.noperands result) × (case_count result ≡ 0) }
{
    if is_stuck(f, to) {
        Term::Stuck
    } else {
        Term::Jump { to }
    }
}

/// A branch to a stuck block stays, so that a run that is not proved stops there.
fn branch(f: &Func, test: Test, yes: Label, no: Label) -> Term
    requires { Good f.now × Goes f.now.nblocks yes × Goes f.now.nblocks no }
    ensures { ((c : ℕ) → TermOk f.now.nblocks c f.now.noperands result) × (case_count result ≡ 0) }
{
    if yes.id == no.id {
        jump(f, yes)
    } else {
        Term::Branch { test, yes, no }
    }
}

fn switch(f: &Func, spare: &mut Func, on: Reg, cases: Run, otherwise: Otherwise) -> Term
    requires {
        Good f.now
        × Sized spare.old
        × (spare.old.full ≡ false)
        × Short f.now (Term.Switch on cases otherwise)
        × CasesGo f.now.nblocks spare.old
        × (spare.old.ncases + cases.len ≤ LISTS)
    }
    ensures { Made f.now spare.old spare.new (Term.Switch on cases otherwise) result }
{
    if cases.len == 0 {
        return Term::Switch {
            on,
            cases,
            otherwise,
        };
    }
    let first = spare.ncases;
    for k in 0..cases.len {
        let case = f.cases[(cases.first + k) as usize];
        let to = past_empty(f, case.to);
        build::push_case(spare, Case { key: case.key, to });
    }
    let cases = run::from(first, spare.ncases);
    let mut otherwise = otherwise;
    // With a stuck default a miss may go anywhere, so the last case's target serves.
    let mut rest = spare.cases[spare.ncases - 1].to;
    if let Otherwise::Goto { to } = otherwise {
        rest = past_empty(f, to);
        otherwise = Otherwise::Goto { to: rest };
    }
    match apart_from(spare, cases, rest) {
        Apart::None => jump(f, rest),
        Apart::One { case } => branch(f, equals(on, case.key), case.to, rest),
        Apart::Others => Term::Switch {
            on,
            cases,
            otherwise,
        },
    }
}

fn equals(on: Reg, key: u64) -> Test {
    Test::Int {
        cond: Cond::Eq,
        w: Width::W64,
        lhs: reg(on),
        rhs: imm(key),
    }
}

/// The cases that do not go to a given block.
#[derive(Drop)]
enum Apart {
    None,
    One { case: Case },
    Others,
}

fn apart_from(f: &Func, cases: Run, to: Label) -> Apart
    requires { Sized f.now × Within_ cases f.now.ncases × (0 < cases.len) }
    ensures { ApartOk f.now result }
{
    let mut found = Apart::None;
    for k in 0..cases.len {
        let case = f.cases[(cases.first + k) as usize];
        if case.to.id != to.id {
            let Apart::None = found else {
                return Apart::Others;
            };
            found = Apart::One { case };
        }
    }
    found
}

/// Names the chains that come `last`, or the others.
fn name_chains(out: &mut Func, g: &Graph, t: &mut Names, origins: &mut [Origin], last: bool)
    requires {
        Sized out.old
        × Linked g.now
        × Renames t.old
        × (length origins.old ≡ BLOCKS)
        × ShortGraph g.now t.old
    }
    ensures {
        Sized out.new
        × Renames t.new
        × (length origins.new ≡ BLOCKS)
        × (t.new.terms ≡ t.old.terms)
        × (t.new.cases ≡ t.old.cases)
        × (out.new.ninsts ≡ out.old.ninsts)
        × (out.new.nregs ≡ out.old.nregs)
    }
{
    for i in 0..g.norder {
        t.merged[g.order[i].id as usize] = false;
    }
    for i in 0..g.norder {
        let block = g.order[i];
        if t.starts_chain(block, last) {
            let new = build::label(out);
            t.renamed[block.id as usize] = new;
            origins[new.id as usize] = Origin::From { block };
        }
        if let Term::Jump { to } = t.terms[block.id as usize] {
            let is_open = !t.closed[block.id as usize];
            t.merged[to.id as usize] = is_open && g.npreds(to) == 1 && to.id != ENTRY.id;
        }
    }
}

/// Follows jumps into merged blocks. A merged block comes after its one predecessor in the order,
/// so the test of `rank` never stops a chain: it is there to show that the loop ends.
fn chain(f: &Func, out: &mut Func, g: &Graph, t: &Names, moved: &mut [Run], head: Label)
    requires {
        Good f.now
        × Sized out.old
        × Renames t.now
        × ((c : ℕ) × Shortened f.now t.now c)
        × (head.id < f.now.nblocks)
        × (length moved.old ≡ BLOCKS)
    }
    ensures {
        Sized out.new
        × (Fitting f.now out.old → Fitting f.now out.new)
        × (length moved.new ≡ BLOCKS)
        × (Fitting f.now out.old → Noting f.now out.old moved.old → Noting f.now out.new moved.new)
    }
{
    let label = t.renamed[head.id as usize];
    build::start(out, label);
    let mut b = head;
    copy_block(f, out, moved, b);
    while let Term::Jump { to } = t.terms[b.id as usize] {
        if !t.merged[to.id as usize] || g.rank[to.id as usize] <= g.rank[b.id as usize] {
            break;
        }
        b = to;
        copy_block(f, out, moved, b);
    }
    let term = relabeled(f, out, t, t.terms[b.id as usize]);
    build::end(out, label, term);
}

/// Copies the rows of a block, and notes where they go.
fn copy_block(f: &Func, out: &mut Func, moved: &mut [Run], block: Label)
    requires {
        Good f.now × Sized out.old × (block.id < f.now.nblocks) × (length moved.old ≡ BLOCKS)
    }
    ensures {
        Sized out.new
        × (Fitting f.now out.old → Fitting f.now out.new)
        × (length moved.new ≡ BLOCKS)
        × (Fitting f.now out.old → Noting f.now out.old moved.old → Noting f.now out.new moved.new)
        × RowsGrew out.old out.new
    }
{
    let first = out.ninsts;
    edit::copy_insts(f, out, f.blocks[block.id as usize].insts);
    moved[block.id as usize] = run::from(first, out.ninsts);
}

fn relabeled(f: &Func, out: &mut Func, t: &Names, term: Term) -> Term
    requires {
        Sized f.now
        × Sized out.old
        × Renames t.now
        × ((c : ℕ) × Shortened f.now t.now c × TermOk f.now.nblocks c f.now.noperands term)
    }
    ensures {
        Sized out.new
        × (Fitting f.now out.old → Fitting f.now out.new)
        × (Fitting f.now out.old
            → (rs : List Run) → Noting f.now out.old rs
            → Noting f.now out.new rs)
        × RowsGrew out.old out.new
    }
{
    let mut new = term;
    match &mut new {
        Term::Stuck => {}
        Term::Return { values } => *values = edit::copy_operands(f, out, *values),
        Term::Jump { to } => t.relabel(to),
        Term::Branch { yes, no, .. } => {
            t.relabel(yes);
            t.relabel(no);
        }
        Term::Switch {
            cases,
            otherwise,
            ..
        } => {
            let first = out.ncases;
            for k in 0..cases.len {
                let mut case = t.cases[(cases.first + k) as usize];
                t.relabel(&mut case.to);
                build::push_case(out, case);
            }
            *cases = run::from(first, out.ncases);
            if let Otherwise::Goto { to } = otherwise {
                t.relabel(to);
            }
        }
    }
    new
}
