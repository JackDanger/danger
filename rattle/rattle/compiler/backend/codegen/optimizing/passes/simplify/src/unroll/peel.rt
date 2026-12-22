// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Copies the first turn of a loop that tests a value which is one number on all later turns, as
//! an `Option` that starts as `None` or a count of items to skip is. The loop then loses the test.
//! Also of a loop that writes no memory, in two cases. One of one or two turns is then gone when
//! branches are flattened. One that loads from a place it does not move loses the load. And of a
//! short loop that writes memory and carries a value which its first turn replaces for good. The
//! loop then loses the test that `vector` makes in each run, that the value stays. And of a loop
//! with a test that tells its first turns from the rest (`firsts`).

ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.mid.specs.Shape use Within as Within_ };
ghost { from Rattle.mid.specs.TheConstants use BLOCKS };
ghost { from Rattle.mid_flow.specs.Tree use InOrder };
ghost { from Rattle.simplify.specs.Bounds.Copying use Grew };
ghost { from Rattle.simplify.specs.Kept use Good };
ghost { from Rattle.simplify.specs.Renaming use EndsIn };
ghost { from Rattle.simplify.specs.Bounds.Unrolling use Turns };
ghost { from Rattle.simplify.specs.View use Analyzed };

use crate::analyses::Analyses;
use crate::blocks::{in_order, input_from};
use crate::branches::copies::{has_room, redirect};
use crate::edit;
use crate::edit::Written;
use crate::ssa::roles::{Role, Roles};
use crate::unroll::firsts::tells_first_turns;
use crate::values::known::Known;
use crate::walk::state::Tables;
use check_reshape::Origin;
use ids::{Class, ENTRY, Label, Run};
use machine::Width;
use mid::{Addr, BLOCKS, Base, BinOp, Cond, Func, Index, Inst, Operand, REGS, Reg, Term, Test};
use mid_flow::loops;
use mid_func::build;
use mid_func::operand::{reg, same};
use mid_func::regs::{edge, edges};

/// The most blocks and instructions that a copy may add.
const MAX_COST: u32 = 80;

/// The same, for the first turn of a loop that writes no memory, whose later turns reuse its loads.
const MAX_STILL_COST: u32 = 400;

/// The same, for a loop whose first turn replaces a value for good.
const MAX_RESTING_COST: u32 = 24;

#[derive(Drop)]
pub struct Loop<'a> {
    pub f: &'a Func,
    pub analyses: &'a Analyses,
    pub head: Label,
}

/// For each block of a copied loop, its copy.
#[derive(Drop)]
pub struct Twins {
    pub has: [bool; BLOCKS],
    pub copy: [Label; BLOCKS],
    /// The heads that `mark_short` found.
    pub short: [bool; BLOCKS],
}

impl Twins {
    /// Leaves each block of the function with no copy.
    pub fn clear(&mut self, f: &Func)
        requires { Good f.now }
    {
        for b in 0..f.nblocks {
            self.has[b] = false;
            self.copy[b] = ENTRY;
        }
    }
}

/// Whether the end tests `r` against a number, or as the bound of a count, which a bound of 0
/// decides.
pub fn compares(term: &Term, r: Reg) -> bool {
    match *term {
        Term::Branch { test, .. } if asks_number(test, r) => true,
        Term::Branch {
            test: Test::Int {
                cond: Cond::Ult,
                rhs: Operand::Reg { reg },
                ..
            },
            ..
        } => reg.id == r.id,
        Term::Switch { on, .. } => on.id == r.id,
        _ => false,
    }
}

fn has_pick(f: &Func, insts: Run, r: Reg) -> bool
    requires { Good f.now × Within_ insts f.now.ninsts }
{
    for row in insts.first..insts.first + insts.len {
        let inst = f.insts[row as usize];
        if let Inst::Select { test, .. } | Inst::Set { test, .. } = inst {
            if asks_number(test, r) {
                return true;
            }
        }
    }
    false
}

fn asks_number(test: Test, r: Reg) -> bool {
    match test {
        Test::Int {
            lhs: Operand::Reg { reg },
            rhs: Operand::Imm { .. },
            ..
        } => reg.id == r.id,
        _ => false,
    }
}

/// Whether the loop leaves the register as it found it.
fn keeps(turns: &Loop, roles: &Roles, r: Reg) -> bool
    requires { Turns turns.now }
{
    if r.id as usize >= REGS {
        return false;
    }
    !roles.is_phi(r) && !turns.sets(r)
}

fn is_set_in(f: &Func, insts: Run, r: Reg) -> bool
    requires { Good f.now × Within_ insts f.now.ninsts }
{
    for row in insts.first..insts.first + insts.len {
        let is_written = match edit::written_by(&f.insts[row as usize]) {
            Written::None => false,
            Written::One { dst } => dst.id == r.id,
            Written::Many { results } => {
                let all = f.results.iter().skip(results.first as usize);
                all.take(results.len as usize).any(|dst| dst.id == r.id)
            }
        };
        if is_written {
            return true;
        }
    }
    false
}

fn keeps_word(turns: &Loop, roles: &Roles, x: Operand) -> bool
    requires { Turns turns.now }
{
    match x {
        Operand::Reg { reg } => keeps(turns, roles, reg),
        Operand::Imm { .. } => true,
    }
}

/// Whether the loop keeps the register, or the rows compute it from what the loop keeps, as a
/// scaled index that has yet to be hoisted.
fn is_steady(turns: &Loop, roles: &Roles, insts: Run, r: Reg) -> bool
    requires { Turns turns.now × Within_ insts turns.now.f.now.ninsts }
{
    for row in insts.first..insts.first + insts.len {
        if let Inst::Bin { dst, lhs, rhs, .. } = turns.f.insts[row as usize] {
            if dst.id == r.id {
                return keeps_word(turns, roles, lhs) && keeps_word(turns, roles, rhs);
            }
        }
    }
    keeps(turns, roles, r)
}

fn keeps_place(turns: &Loop, roles: &Roles, insts: Run, addr: Addr) -> bool
    requires { Turns turns.now × Within_ insts turns.now.f.now.ninsts }
{
    // A word of the frame is loaded again in each turn, whatever was loaded before the loop.
    let base = match addr.base {
        Base::Reg { reg } => keeps(turns, roles, reg),
        Base::Area => false,
    };
    let index = match addr.index {
        Index::Scaled { reg, .. } => is_steady(turns, roles, insts, reg),
        Index::None => true,
    };
    base && index
}

/// Whether the rows load from a place that the loop does not move a word that the walk would find
/// again: an integer, or a word of a vector.
fn loads_kept(turns: &Loop, roles: &Roles, insts: Run) -> bool
    requires { Turns turns.now × Within_ insts turns.now.f.now.ninsts }
{
    for row in insts.first..insts.first + insts.len {
        if let Inst::Load { w, dst, addr } = turns.f.insts[row as usize] {
            let is_found = w == Width::W64 || turns.f.classes[dst.id as usize % REGS] == Class::Int;
            if is_found && keeps_place(turns, roles, insts, addr) {
                return true;
            }
        }
    }
    false
}

/// Whether the rows make `later` by a sum or a difference that has `held` in it.
fn is_stepped_in(f: &Func, insts: Run, held: Reg, later: Reg) -> bool
    requires { Good f.now × Within_ insts f.now.ninsts }
{
    for row in insts.first..insts.first + insts.len {
        let inst = f.insts[row as usize];
        if let Inst::Bin {
            op: BinOp::Add | BinOp::Sub,
            dst,
            lhs,
            rhs,
            ..
        } = inst
        {
            if dst.id == later.id && (same(lhs, reg(held)) || same(rhs, reg(held))) {
                return true;
            }
        }
    }
    false
}

pub fn code_in(f: &Func, insts: Run) -> u32
    requires { Good f.now × Within_ insts f.now.ninsts }
    ensures { result ≤ insts.len }
{
    let mut count = 0;
    for k in 0..insts.len {
        match f.insts[(insts.first + k) as usize] {
            Inst::Nop
            | Inst::Move { .. }
            | Inst::Havoc { .. }
            | Inst::AssumeFits { .. }
            | Inst::AssumeIs { .. } => {}
            _ => count += 1,
        }
    }
    count
}

impl Loop<'_> {
    /// The loop's blocks lie in the rows of the order from `first` up to `end`.
    pub fn first(&self) -> usize
        requires { Turns self.now }
        ensures { result < self.now.analyses.now.graph.norder }
    {
        self.analyses.graph.rank[self.head.id as usize] as usize
    }

    pub fn end(&self) -> usize
        requires { Turns self.now }
        ensures { result ≤ self.now.analyses.now.graph.norder }
    {
        self.analyses.loops.end(&self.analyses.graph, self.head)
    }

    /// The next row after this one with a block of the loop, or else `end` or a later one.
    pub fn after(&self, row: usize) -> usize
        requires { Turns self.now × (row < self.now.analyses.now.graph.norder) }
        ensures { row < result }
    {
        self.analyses.next_in(self.head, row)
    }

    pub fn has(&self, b: Label) -> bool
        requires { Turns self.now × InOrder self.now.analyses.now.graph b.id }
    {
        // The head dominates each block of its loop, which is the quicker test.
        let a = self.analyses;
        a.dom.dominates(self.head, b) && a.loops.contains(&a.graph, self.head, b)
    }

    pub fn tests(&self, r: Reg) -> bool
        requires { Turns self.now }
    {
        let (mut i, end) = (self.first(), self.end());
        while i < end {
            let b = self.analyses.graph.order[i];
            if compares(&self.f.blocks[b.id as usize].term, r) {
                return true;
            }
            i = self.after(i);
        }
        false
    }

    /// Whether each turn that comes round has passed the block.
    fn passes(&self, b: Label) -> bool
        requires { Turns self.now × InOrder self.now.analyses.now.graph b.id }
    {
        let a = self.analyses;
        for k in 0..a.graph.npreds(self.head) {
            let p = a.graph.pred(self.head, k);
            if self.has(p) && !a.dom.dominates(b, p) {
                return false;
            }
        }
        true
    }

    /// What the head's way round, if `round`, or else its way in, moves to the phi register. None
    /// unless the head has exactly those two.
    fn handed(&self, phi: Reg, round: bool) -> Option<Operand>
        requires { Turns self.now }
    {
        let g = &self.analyses.graph;
        if g.npreds(self.head) != 2 {
            return None;
        }
        for k in 0..g.npreds(self.head) {
            let from = g.pred(self.head, k);
            if self.has(from) == round {
                return input_from(self.f, from, phi);
            }
        }
        None
    }

    pub fn holds_loop(&self) -> bool
        requires { Turns self.now }
    {
        let a = self.analyses;
        let (mut i, end) = (self.first(), self.end());
        while i < end {
            let b = a.graph.order[i].id as usize;
            if let loops::Within::Loop { head } = a.loops.parent_loop[b] {
                if a.loops.is_head[b] && head.id == self.head.id {
                    return true;
                }
            }
            i = self.after(i);
        }
        false
    }

    /// Whether the loop may write memory, holds no other, and gives the phi on its way round a
    /// number or a register that it does not change, other than the value that came in.
    fn comes_to_rest(&self, roles: &Roles, phi: Reg) -> bool
        requires { Turns self.now }
    {
        if self.analyses.still[self.head.id as usize] {
            return false;
        }
        let Some(later) = self.handed(phi, true) else {
            return false;
        };
        if let Operand::Reg { reg: kept } = later {
            if !keeps(self, roles, kept) {
                return false;
            }
        }
        let Some(first) = self.handed(phi, false) else {
            return false;
        };
        !same(first, later) && !self.holds_loop()
    }

    /// The most that a peeled first turn may cost for this phi of the head, or 0 if the phi gives
    /// no reason to peel.
    fn room_for(&self, walked: &Tables, roles: &Roles, phi: Reg, held: Reg, nth: u32) -> u32
        requires { Turns self.now }
        ensures { result ≤ 1000 }
    {
        let seen = walked.phis.found(nth);
        let is_over = walked.met_phi(nth)
            && (walked.phis.settles(nth)
                || has_few_turns(self.f, self.analyses, self.head, held, seen));
        if is_over && (self.tests(held) || self.picks_by(held)) {
            MAX_COST
        } else if self.comes_to_rest(roles, phi) {
            MAX_RESTING_COST
        } else {
            0
        }
    }

    /// Whether each turn loads from a place that the loop does not move.
    fn rereads(&self, roles: &Roles) -> bool
        requires { Turns self.now }
    {
        let (mut i, end) = (self.first(), self.end());
        while i < end {
            let b = self.analyses.graph.order[i];
            if self.passes(b) && loads_kept(self, roles, self.f.blocks[b.id as usize].insts) {
                return true;
            }
            i = self.after(i);
        }
        false
    }

    fn steps(&self, held: Reg, later: Reg) -> bool
        requires { Turns self.now }
    {
        let (mut i, end) = (self.first(), self.end());
        while i < end {
            let b = self.analyses.graph.order[i];
            let insts = self.f.blocks[b.id as usize].insts;
            if is_stepped_in(self.f, insts, held, later) {
                return true;
            }
            i = self.after(i);
        }
        false
    }

    /// Whether a way round moves to the phi register what it held, gone on by a step.
    pub fn is_stepped(&self, phi: Reg, held: Reg) -> bool
        requires { Turns self.now }
    {
        let g = &self.analyses.graph;
        for k in 0..g.npreds(self.head) {
            let from = g.pred(self.head, k);
            if self.has(from)
                && let Some(Operand::Reg { reg: later }) = input_from(self.f, from, phi)
                && self.steps(held, later)
            {
                return true;
            }
        }
        false
    }

    /// Whether some value that the head's rows take in goes on by a step in each turn.
    fn counts(&self, insts: Run) -> bool
        requires { Turns self.now × Within_ insts self.now.f.now.ninsts }
    {
        for row in insts.first..insts.first + insts.len {
            let inst = self.f.insts[row as usize];
            if let Inst::Move {
                dst,
                src: Operand::Reg { reg: phi },
            } = inst
                && self.is_stepped(phi, dst)
            {
                return true;
            }
        }
        false
    }

    /// A loop that only follows links, as to a root, is taken to end within a turn or two.
    fn may_run_long(&self) -> bool
        requires { Turns self.now }
    {
        self.counts(self.f.blocks[self.head.id as usize].insts) || self.holds_loop()
    }

    fn sets(&self, r: Reg) -> bool
        requires { Turns self.now }
    {
        let (mut i, end) = (self.first(), self.end());
        while i < end {
            let b = self.analyses.graph.order[i];
            if is_set_in(self.f, self.f.blocks[b.id as usize].insts, r) {
                return true;
            }
            i = self.after(i);
        }
        false
    }

    /// Whether a select or a flag of the loop tests `r` against a number.
    fn picks_by(&self, r: Reg) -> bool
        requires { Turns self.now }
    {
        let (mut i, end) = (self.first(), self.end());
        while i < end {
            let b = self.analyses.graph.order[i];
            if has_pick(self.f, self.f.blocks[b.id as usize].insts, r) {
                return true;
            }
            i = self.after(i);
        }
        false
    }

    pub fn may_be_copied(&self, twins: &Twins) -> bool
        requires { Turns self.now }
    {
        self.costs_at_most(twins, MAX_COST)
    }

    /// Whether the loop is that small, and shares no block with one that is copied.
    pub fn costs_at_most(&self, twins: &Twins, most: u32) -> bool
        requires { Turns self.now × (most ≤ 1000) }
    {
        let mut cost = 0;
        let (mut i, end) = (self.first(), self.end());
        while i < end {
            let b = self.analyses.graph.order[i];
            cost += 1 + code_in(self.f, self.f.blocks[b.id as usize].insts);
            if cost > most || twins.has[b.id as usize] {
                return false;
            }
            i = self.after(i);
        }
        true
    }

    fn name_copies(&self, out: &mut Func, origins: &mut [Origin], twins: &mut Twins)
        requires { Turns self.now × Sized out.old × EndsIn out.old × (length origins.old ≡ BLOCKS) }
        ensures { Grew out.old out.new × (length origins.new ≡ BLOCKS) }
    {
        let (mut i, end) = (self.first(), self.end());
        while i < end && has_room(out) {
            let block = self.analyses.graph.order[i];
            let new = build::label(out);
            origins[new.id as usize] = Origin::From { block };
            twins.has[block.id as usize] = true;
            twins.copy[block.id as usize] = new;
            i = self.after(i);
        }
    }

    /// Copies a block. Its edges lead to the other copies, and the way back to the head to the
    /// loop.
    fn copy_block(&self, out: &mut Func, twins: &Twins, b: Label)
        requires {
            Turns self.now
            × Sized out.old
            × EndsIn out.old
            × InOrder self.now.analyses.now.graph b.id
        }
        ensures { Grew out.old out.new }
    {
        let new = twins.copy[b.id as usize];
        if new.id as usize >= out.nblocks {
            return;
        }
        let block = &self.f.blocks[b.id as usize];
        build::start(out, new);
        edit::copy_insts(self.f, out, block.insts);
        let term = edit::copy_term(self.f, out, block.term);
        build::end(out, new, term);
        for k in 0..edges(&block.term) {
            let to = edge(self.f, &block.term, k);
            if to.id != self.head.id && twins.has[to.id as usize] && self.has(to) {
                redirect(out, new, to, twins.copy[to.id as usize]);
            }
        }
    }

    /// Copies one turn.
    pub fn copy_turn(&self, out: &mut Func, origins: &mut [Origin], twins: &mut Twins)
        requires { Turns self.now × Sized out.old × EndsIn out.old × (length origins.old ≡ BLOCKS) }
        ensures { Grew out.old out.new × (length origins.new ≡ BLOCKS) }
    {
        self.name_copies(out, origins, twins);
        let g = &self.analyses.graph;
        let (mut i, end) = (self.first(), self.end());
        while i < end {
            let b = g.order[i];
            if twins.has[b.id as usize] {
                self.copy_block(out, twins, b);
            }
            i = self.after(i);
        }
    }

    pub fn peel(&self, out: &mut Func, origins: &mut [Origin], twins: &mut Twins)
        requires {
            Turns self.now
            × Sized out.old
            × EndsIn out.old
            × (self.now.f.now.nblocks ≤ out.old.nblocks)
            × (length origins.old ≡ BLOCKS)
        }
        ensures { Grew out.old out.new × (length origins.new ≡ BLOCKS) }
    {
        self.copy_turn(out, origins, twins);
        let g = &self.analyses.graph;
        for k in 0..g.npreds(self.head) {
            let from = g.pred(self.head, k);
            if twins.has[self.head.id as usize] && !self.has(from) {
                redirect(out, from, self.head, twins.copy[self.head.id as usize]);
            }
        }
    }
}

/// The most turns that `has_few_turns` takes.
const MAX_TURNS: u64 = 2;

/// Whether the loop writes no memory and its head tests that `r` is below a number, up to which the
/// values `seen` rise from at most `MAX_TURNS` below.
fn has_few_turns(f: &Func, analyses: &Analyses, head: Label, r: Reg, seen: Known) -> bool {
    let row = head.id as usize % BLOCKS;
    let Term::Branch {
        test: Test::Int {
            cond: Cond::Ult,
            lhs: Operand::Reg { reg },
            rhs: Operand::Imm { bits },
            ..
        },
        ..
    } = f.blocks[row].term
    else {
        return false;
    };
    let is_near = seen.hi == bits && bits <= seen.lo.saturating_add(MAX_TURNS);
    reg.id == r.id && is_near && analyses.still[row]
}

/// Marks the heads of the loops that cost at most this, once for all the values that they carry.
/// Leaves no block with a copy.
pub fn mark_short(f: &Func, analyses: &Analyses, twins: &mut Twins, most: u32)
    requires { Good f.now × Analyzed analyses.now f.now × (most ≤ 1000) }
{
    twins.clear(f);
    for i in 0..analyses.graph.norder {
        let head = analyses.graph.order[i];
        let turns = Loop { f, analyses, head };
        let is_short = analyses.loops.is_head[head.id as usize] && turns.costs_at_most(twins, most);
        twins.short[head.id as usize] = is_short;
    }
}

/// Peels loops in `out`, a copy of `f`, by what the last walk found. Returns whether it peeled any.
pub fn peel<'a>(
    f: &'a Func,
    out: &mut Func,
    origins: &mut [Origin],
    analyses: &'a Analyses,
    roles: &Roles,
    walked: &Tables,
    twins: &mut Twins,
) -> bool
    requires {
        Good f.now
        × Analyzed analyses.now f.now
        × Sized out.old
        × EndsIn out.old
        × (f.now.nblocks ≤ out.old.nblocks)
        × (length origins.old ≡ BLOCKS)
    }
    ensures { Grew out.old out.new × (length origins.new ≡ BLOCKS) }
{
    mark_short(f, analyses, twins, MAX_COST);
    let mut any = false;
    for r in 0..f.nregs {
        let Role::Phi {
            block: head,
            result,
            nth,
        } = roles.of[r]
        else {
            continue;
        };
        if !in_order(&analyses.graph, head) || !twins.short[head.id as usize] {
            continue;
        }
        let turns = Loop { f, analyses, head };
        let fits = has_room(out);
        let most = turns.room_for(walked, roles, Reg { id: r as u32 }, result, nth);
        if fits && most > 0 && turns.costs_at_most(twins, most) {
            turns.peel(out, origins, twins);
            any = true;
        }
    }
    let told = peel_told(f, out, origins, analyses, roles, walked, twins);
    any || told
}

/// Peels the loops, not yet copied, that have a test for their first turns.
fn peel_told<'a>(
    f: &'a Func,
    out: &mut Func,
    origins: &mut [Origin],
    analyses: &'a Analyses,
    roles: &Roles,
    walked: &Tables,
    twins: &mut Twins,
) -> bool
    requires {
        Good f.now
        × Analyzed analyses.now f.now
        × Sized out.old
        × EndsIn out.old
        × (f.now.nblocks ≤ out.old.nblocks)
        × (length origins.old ≡ BLOCKS)
    }
    ensures { Grew out.old out.new × (length origins.new ≡ BLOCKS) }
{
    let mut any = false;
    for i in 0..analyses.graph.norder {
        let head = analyses.graph.order[i];
        if !analyses.loops.is_head[head.id as usize] {
            continue;
        }
        let turns = Loop { f, analyses, head };
        let fits = has_room(out);
        let is_small = fits && turns.may_be_copied(twins);
        if is_small && tells_first_turns(&turns, roles, walked) {
            turns.peel(out, origins, twins);
            any = true;
        }
    }
    any
}

/// Whether `peel_still` may find a loop.
pub fn finds_still<'a>(
    f: &'a Func,
    analyses: &'a Analyses,
    roles: &Roles,
    twins: &mut Twins,
) -> bool
    requires { Good f.now × Analyzed analyses.now f.now }
{
    twins.clear(f);
    for i in 0..analyses.graph.norder {
        let head = analyses.graph.order[i];
        let turns = Loop { f, analyses, head };
        if analyses.still[head.id as usize]
            && turns.costs_at_most(twins, MAX_STILL_COST)
            && turns.rereads(roles)
        {
            return true;
        }
    }
    false
}

/// Peels each loop that writes no memory and loads from a place that it does not move: the load
/// then stands before the loop, and the next walk takes the loop's loads from it.
pub fn peel_still<'a>(
    f: &'a Func,
    out: &mut Func,
    origins: &mut [Origin],
    analyses: &'a Analyses,
    roles: &Roles,
    twins: &mut Twins,
) -> bool
    requires {
        Good f.now
        × Analyzed analyses.now f.now
        × Sized out.old
        × EndsIn out.old
        × (f.now.nblocks ≤ out.old.nblocks)
        × (length origins.old ≡ BLOCKS)
    }
    ensures { Grew out.old out.new × (length origins.new ≡ BLOCKS) }
{
    twins.clear(f);
    let mut any = false;
    for i in 0..analyses.graph.norder {
        let head = analyses.graph.order[i];
        if !analyses.still[head.id as usize] {
            continue;
        }
        let turns = Loop { f, analyses, head };
        let fits = has_room(out);
        let is_small = fits && turns.costs_at_most(twins, MAX_STILL_COST);
        if is_small && turns.rereads(roles) && turns.may_run_long() {
            turns.peel(out, origins, twins);
            any = true;
        }
    }
    any
}
