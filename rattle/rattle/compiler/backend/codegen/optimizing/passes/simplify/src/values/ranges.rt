// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The search for what holds of a value that comes round a loop. It starts from the values that
//! enter, follows only the ways that the ranges so far leave open, as conditional constant
//! propagation does, and widens until nothing changes.
//! The walk checks what is claimed (`walk/tables/phis.rt`), so the tables need no invariant.

pub mod guards;

ghost { from Rattle.mid.specs.TheConstants use BLOCKS, REGS };
ghost { from Rattle.simplify.specs.Kept use Good };
ghost { from Rattle.simplify.specs.View use ClaimsOnly };
ghost { from Rattle.simplify.specs.Walk.Known use Ordered, k_of };

use crate::analyses::Analyses;
use crate::edit;
use crate::edit::Written;
use crate::ssa::roles::{PHIS, Role, Roles};
use crate::values::known::{Known, Truth};
use crate::values::{eval, known};
use crate::walk::deciding::picked::numbers::sizes::{infinite, signed};
use crate::walk::format_known;
use crate::walk::lanes::floats::singles::keeps_zero;
use crate::walk::tables::phis;
use guards::{Guards, place_of};
use ids::{ENTRY, Label, Run};
use machine::{Size, Width};
use mid::{
    BLOCKS, BinOp, Cond, FloatCond, Func, INSTS, Inst, LaneOp, Operand, REGS, Reg, Term, Test,
};
use mid_func::operand::{is_imm, reg, same};
use mid_func::regs::{edge, edges};

#[derive(Drop)]
pub struct Ranges {
    pub of: [Known; REGS],
    /// Whether a phi register has had an input.
    pub entered: [bool; REGS],
    /// Whether its range has grown since.
    pub grew: [bool; REGS],
    /// The phi registers of counters of 32 bits that are claimed not to be negative.
    pub signed: [bool; REGS],
    /// Whether an open way leads to the block.
    pub reached: [bool; BLOCKS],
    /// Whether the phis of the loop's head have lost their ranges, so that the search ends.
    pub gave_up: [bool; BLOCKS],
    pub guards: Guards,
    /// Where the block at hand stands in the tree of dominators.
    pub place: u32,
    /// Whether the search follows tests between registers, and keeps a bound that does not move.
    /// Once loops are unrolled, the walk rewrites such tests and could not confirm it.
    pub is_close: bool,
}

impl Ranges {
    fn get(&self, reg: Reg) -> Known
        ensures { Ordered (k_of result) }
    {
        let k = self.of[reg.id as usize % REGS];
        if k.lo <= k.hi { k } else { known::ANY }
    }

    fn set(&mut self, reg: Reg, k: Known) {
        self.of[reg.id as usize % REGS] = k;
    }

    fn read(&self, operand: Operand) -> Known
        ensures { Ordered (k_of result) }
    {
        match operand {
            Operand::Reg { reg } => self.get(reg),
            Operand::Imm { bits } => known::exactly(bits),
        }
    }

    /// As the tests above the block at hand leave it.
    fn read_here(&self, operand: Operand) -> Known
        ensures { Ordered (k_of result) }
    {
        match operand {
            Operand::Reg { reg } => self.guards.narrowed(reg, self.place, self.get(reg)),
            Operand::Imm { bits } => known::exactly(bits),
        }
    }

    /// A side of a select. A float with no sign that the test finds in order is at most infinite,
    /// which an early walk shows of the greater and the lesser.
    fn taken(&self, test: Test, side: Operand, holds: bool) -> Known
        ensures { Ordered (k_of result) }
    {
        let k = self.read(side);
        if let Test::Float { cond, f, lhs, rhs } = test {
            let is_read = same(side, reg(lhs)) || same(side, reg(rhs));
            if self.is_close && holds && cond == FloatCond::Ne && lhs.id == rhs.id {
                // A number does not differ from itself, so the side adds nothing.
                if self.get(lhs).hi <= infinite(f) {
                    return self.get(lhs);
                }
            }
            let is_number = match cond {
                FloatCond::Lt | FloatCond::Le => holds,
                FloatCond::Ne => !holds && lhs.id == rhs.id,
                FloatCond::Eq => false,
            };
            if self.is_close && is_number && k.hi == signed(f) - 1 && is_read {
                return known::range(0, infinite(f));
            }
        }
        k
    }

    fn result(&self, inst: &Inst) -> Known
        ensures { Ordered (k_of result) }
    {
        match *inst {
            Inst::Move { src, .. } => self.read(src),
            Inst::Bin {
                op,
                s,
                lhs,
                rhs,
                ..
            } => known::bin(op, s, self.read_here(lhs), self.read(rhs)),
            Inst::Div {
                op,
                s,
                lhs,
                rhs,
                ..
            } => known::div(op, s, self.read(lhs), self.read(rhs)),
            Inst::Un { op, s, src, .. } => known::un(op, s, self.get(src)),
            Inst::Zext { from, src, .. } => known::low(from, self.get(src)),
            Inst::Set { test, .. } => self.flag(test),
            Inst::Select { test, yes, no, .. } => match self.outcome(test) {
                Truth::Holds => self.read(yes),
                Truth::Fails => self.read(no),
                Truth::Unknown => {
                    let taken = self.taken(test, yes, true);
                    taken.join(self.taken(test, no, false))
                }
            },
            Inst::Load { w, .. } => known::of_width(w),
            Inst::FloatBin { f, .. }
            | Inst::FloatNeg { f, .. }
            | Inst::IntToFloat { f, .. }
            | Inst::FloatToFloat { to: f, .. } => format_known(f),
            Inst::Lanes {
                op,
                w,
                lhs,
                rhs,
                ..
            } => on_lanes(op, w, self.read(lhs), self.read(rhs)),
            _ => known::ANY,
        }
    }

    /// A signed counter stays within the numbers that are not negative, so it keeps its start.
    fn as_claimed(&self, at: usize, k: Known) -> Known
        requires { at < REGS }
        ensures { Ordered (k_of k) → Ordered (k_of result) }
    {
        if self.signed[at] && k.lo <= i32::MAX as u64 {
            Known {
                hi: k.hi.min(i32::MAX as u64),
                ..k
            }
        } else {
            k
        }
    }

    /// Returns whether the phi register's range grew. After its first growth it is widened.
    fn feed(&mut self, phi: Reg, k: Known, stop: u64) -> bool
        requires { Ordered (k_of k) }
    {
        let at = phi.id as usize % REGS;
        if !self.entered[at] {
            self.entered[at] = true;
            self.set(phi, k);
            return true;
        }
        let was = self.get(phi);
        let k = self.as_claimed(at, k);
        if k.within(was) {
            return false;
        }
        let joined = was.join(k);
        let grown = if self.grew[at] {
            widened(was, joined, stop, self.is_close)
        } else {
            joined
        };
        self.set(phi, self.as_claimed(at, grown));
        self.grew[at] = true;
        true
    }

    /// Sets what the line writes, unless that is a phi register. Returns whether it is one.
    fn put(&mut self, roles: &Roles, dst: Reg, k: Known) -> bool {
        if let Role::Phi { .. } = roles.of[dst.id as usize % REGS] {
            return true;
        }
        self.set(dst, k);
        false
    }

    /// Takes a line, unless it writes a phi register. Returns whether it does.
    fn step(&mut self, roles: &Roles, inst: &Inst) -> bool {
        match *inst {
            Inst::Nop
            | Inst::Store { .. }
            | Inst::Copy { .. }
            | Inst::Bulk { .. }
            | Inst::Call { .. } => false,
            Inst::AssumeFits { w, dst, src } => {
                if let Role::Phi { .. } = roles.of[dst.id as usize % REGS] {
                    return true;
                }
                let fitting = self.get(src).meet(known::of_width(w));
                self.set(src, fitting);
                self.set(dst, fitting);
                false
            }
            Inst::Move { dst, .. }
            | Inst::Bin { dst, .. }
            | Inst::Zext { dst, .. }
            | Inst::Set { dst, .. }
            | Inst::Load { dst, .. }
            | Inst::Div { dst, .. }
            | Inst::Un { dst, .. }
            | Inst::Select { dst, .. }
            | Inst::FloatBin { dst, .. }
            | Inst::FloatNeg { dst, .. }
            | Inst::IntToFloat { dst, .. }
            | Inst::FloatToFloat { dst, .. }
            | Inst::Lanes { dst, .. } => {
                let k = self.result(inst);
                self.put(roles, dst, k)
            }
            Inst::Sext { dst, .. }
            | Inst::AssumeIs { dst, .. }
            | Inst::Lea { dst, .. }
            | Inst::Three { dst, .. }
            | Inst::FloatToInt { dst, .. }
            | Inst::Block { dst, .. }
            | Inst::Address { dst, .. }
            | Inst::Havoc { dst } => self.put(roles, dst, known::ANY),
        }
    }

    /// The outcome of the test, by the ranges so far.
    fn outcome(&self, test: Test) -> Truth {
        let Test::Int { cond, w, lhs, rhs } = test else {
            return Truth::Unknown;
        };
        let a = self.read(lhs);
        let b = self.read(rhs);
        known::compare(known::unsigned_if_positive(cond, w, a, b), w, a, b)
    }

    fn flag(&self, test: Test) -> Known
        ensures { Ordered (k_of result) }
    {
        match self.outcome(test) {
            Truth::Holds => known::exactly(1),
            Truth::Fails => known::exactly(0),
            Truth::Unknown => known::range(0, 1),
        }
    }

    /// The arm that the end never takes, by the ranges so far.
    fn shut_arm(&self, term: Term) -> Option<Label> {
        let Term::Branch { test, yes, no } = term else {
            return None;
        };
        match self.outcome(test) {
            Truth::Holds if yes.id != no.id => Some(no),
            Truth::Fails if yes.id != no.id => Some(yes),
            _ => None,
        }
    }

    /// What the line gives a phi register of `to`, on the edge that the end takes there.
    fn input(&self, inst: &Inst, term: Term, to: Label) -> Known
        ensures { Ordered (k_of result) }
    {
        let k = self.result(inst);
        let Inst::Move { src, .. } = *inst else {
            return k;
        };
        let Term::Branch {
            test: Test::Int { cond, w, lhs, rhs },
            yes,
            no,
        } = term
        else {
            return k;
        };
        if yes.id == no.id || !(self.is_close || is_imm(rhs)) {
            return k;
        }
        let holding = if yes.id == to.id {
            cond
        } else {
            eval::negated(cond)
        };
        if same(lhs, src) {
            given(holding, w, k, self.read(rhs))
        } else if same(rhs, src) {
            given(eval::swapped(holding), w, k, self.read(lhs))
        } else {
            k
        }
    }

    /// Notes what the test says of its operands on a way that is the only one into its block.
    fn note_way(&mut self, a: &Analyses, test: Test, way: Label, holds: bool) {
        let Test::Int { cond, w, lhs, rhs } = test else {
            return;
        };
        if a.graph.preds[way.id as usize % BLOCKS].len != 1 {
            return;
        }
        let holding = if holds { cond } else { eval::negated(cond) };
        let (left, right) = (self.read(lhs), self.read(rhs));
        if let Operand::Reg { reg } = lhs {
            self.guards.note(a, reg, way, told(holding, w, left, right));
        }
        if let Operand::Reg { reg } = rhs {
            let turned = eval::swapped(holding);
            self.guards.note(a, reg, way, told(turned, w, right, left));
        }
    }

    fn note_test(&mut self, a: &Analyses, term: Term) {
        if let (true, Term::Branch { test, yes, no }) = (self.is_close, term) {
            self.note_way(a, test, yes, true);
            self.note_way(a, test, no, false);
        }
    }

    /// Whether a phi of a loop's head has had no input, or one number so far.
    fn may_find_constant(&self, f: &Func, a: &Analyses, roles: &Roles) -> bool
        requires { f.now.nregs ≤ REGS }
    {
        for n in 0..f.nregs {
            if let Role::Phi { block, .. } = roles.of[n] {
                if a.loops.is_head[block.id as usize % BLOCKS]
                    && (!self.entered[n] || self.of[n].is_exact())
                {
                    return true;
                }
            }
        }
        false
    }

    /// Whether the search found one number for a phi of a loop's head.
    fn has_constant_phi(&self, f: &Func, a: &Analyses, roles: &Roles) -> bool
        requires { f.now.nregs ≤ REGS }
    {
        for n in 0..f.nregs {
            if let Role::Phi { block, .. } = roles.of[n] {
                if a.loops.is_head[block.id as usize % BLOCKS] && self.of[n].is_exact() {
                    return true;
                }
            }
        }
        false
    }
}

/// What is left of `k` where the condition holds of it and `other`.
fn given(cond: Cond, w: Width, k: Known, other: Known) -> Known
    requires { Ordered (k_of k) × Ordered (k_of other) }
    ensures { Ordered (k_of result) }
{
    if !k.fits(w) {
        return k;
    }
    let bound = known::low(w, other);
    known::refine(known::unsigned_if_positive(cond, w, k, bound), k, bound)
}

/// The same for any value that `k` may yet grow to.
fn told(cond: Cond, w: Width, k: Known, other: Known) -> Known
    requires { Ordered (k_of k) × Ordered (k_of other) }
{
    if !k.fits(w) {
        return known::ANY;
    }
    let bound = known::low(w, other);
    known::refine(
        known::unsigned_if_positive(cond, w, k, bound),
        known::ANY,
        bound,
    )
}

/// What the walk knows of the lines that stand for an operation on `f32`.
fn on_lanes(op: LaneOp, w: Width, a: Known, b: Known) -> Known
    requires { Ordered (k_of a) × Ordered (k_of b) }
    ensures { Ordered (k_of result) }
{
    if w == Width::W32 && keeps_zero(op) && a.fits(w) && b.fits(w) {
        return known::of_width(w);
    }
    match op {
        LaneOp::Each { op: BinOp::And } => known::bin(BinOp::And, Size::S64, a, b),
        _ => known::ANY,
    }
}

/// All the values of the least width that holds `k`, or with `is_close` what `kept` leaves. The low
/// bits that are 0 stay so, as in a counter that steps by 64, unless some were lost since `was`:
/// then all go, so that the search ends soon.
fn widened(was: Known, k: Known, stop: u64, is_close: bool) -> Known {
    let wide = if k.hi < stop {
        known::range(0, stop - 1)
    } else {
        least_width(k)
    };
    let whole = if is_close { kept(was, k, wide) } else { wide };
    if k.low_zeros() != was.low_zeros() {
        return whole;
    }
    let zeros = whole.zeros | k.low_zeros();
    let loose = Known { zeros, ..whole };
    let tight = whole.meet(loose);
    if k.within(tight) { tight } else { loose }
}

/// Of `wide`, but for a bound that did not move. A counter that stays below another word stays
/// below the greatest one, and one that stays above stays above 0.
fn kept(was: Known, k: Known, wide: Known) -> Known {
    let lo = if k.lo == was.lo { k.lo } else { k.lo.min(1) };
    let hi = if k.hi == was.hi {
        k.hi
    } else if k.hi < u64::MAX {
        wide.hi.min(u64::MAX - 1)
    } else {
        k.hi
    };
    Known { lo, hi, ..wide }
}

fn least_width(k: Known) -> Known {
    if k.fits(Width::W8) {
        known::of_width(Width::W8)
    } else if k.fits(Width::W16) {
        known::of_width(Width::W16)
    } else if k.fits(Width::W32) {
        known::of_width(Width::W32)
    } else {
        known::ANY
    }
}

/// A phi register that a line writes, and its block.
#[derive(Clone, Copy)]
struct Fed {
    phi: Reg,
    block: Label,
}

fn fed_by(roles: &Roles, inst: &Inst) -> Option<Fed> {
    let Written::One { dst } = edit::written_by(inst) else {
        return None;
    };
    match roles.of[dst.id as usize % REGS] {
        Role::Phi { block, .. } => Some(Fed { phi: dst, block }),
        Role::Value => None,
    }
}

/// The number that the line's value is not, on the edge to `to`, or else 0. A counter that rises
/// toward it may stay below it.
fn stop_of(inst: &Inst, term: Term, to: Label) -> u64 {
    let (
        Inst::Move { src, .. },
        Term::Branch {
            test: Test::Int { cond, lhs, rhs, .. },
            yes,
            ..
        },
    ) = (*inst, term)
    else {
        return 0;
    };
    let differs = if yes.id == to.id { Cond::Ne } else { Cond::Eq };
    match rhs {
        Operand::Imm { bits } if cond == differs && same(lhs, src) => bits,
        _ => 0,
    }
}

fn is_shut(shut: Option<Label>, to: Label) -> bool {
    match shut {
        Some(arm) => arm.id == to.id,
        None => false,
    }
}

/// The way out of `b` that is not yet open. A way out of a loop is always open: else each of
/// several loops in sequence would wait for the one before it to widen.
fn shut_way(f: &Func, a: &Analyses, r: &Ranges, b: Label) -> Option<Label> {
    let at = b.id as usize % BLOCKS;
    let arm = r.shut_arm(f.blocks[at].term)?;
    if a.loops.depth[arm.id as usize % BLOCKS] < a.loops.depth[at] {
        None
    } else {
        Some(arm)
    }
}

/// The place in the order where nothing grew.
const NOWHERE: u32 = u32::MAX;

/// Returns how many lines come before the first that writes a phi register.
fn step_values(f: &Func, roles: &Roles, r: &mut Ranges, insts: Run) -> u32 {
    let mut first = insts.len;
    for k in 0..insts.len {
        let inst = &f.insts[(insts.first as usize + k as usize) % INSTS];
        if r.step(roles, inst) && first == insts.len {
            first = k;
        }
    }
    first
}

/// Takes the lines of the block that write phi registers. None comes before line `first`. `late` has
/// the loops once the search has run long. Returns the first place in the order whose phi grew.
fn feed_phis(
    f: &Func,
    roles: &Roles,
    r: &mut Ranges,
    b: Label,
    shut: Option<Label>,
    first: u32,
    late: Option<&Analyses>,
    ranks: &[u32; BLOCKS],
) -> u32 {
    let block = &f.blocks[b.id as usize % BLOCKS];
    let mut grew = NOWHERE;
    for k in first..block.insts.len {
        let inst = &f.insts[(block.insts.first as usize + k as usize) % INSTS];
        if let Some(fed) = fed_by(roles, inst) {
            if !is_shut(shut, fed.block) {
                let to = fed.block.id as usize % BLOCKS;
                let input = if r.gave_up[to] {
                    known::ANY
                } else {
                    r.input(inst, block.term, fed.block)
                };
                let stop = stop_of(inst, block.term, fed.block);
                if r.feed(fed.phi, input, stop) {
                    grew = grew.min(ranks[to]);
                    r.gave_up[to] |= late.is_some_and(|a| a.loops.is_head[to]);
                }
            }
        }
    }
    grew
}

/// Returns the first place in the order that it reached.
fn open_ways(f: &Func, r: &mut Ranges, b: Label, shut: Option<Label>, ranks: &[u32; BLOCKS]) -> u32
    requires { Good f.now }
{
    if b.id as usize >= f.nblocks {
        return NOWHERE;
    }
    let term = &f.blocks[b.id as usize].term;
    let mut grew = NOWHERE;
    for k in 0..edges(term) {
        let to = edge(f, term, k);
        if !is_shut(shut, to) && !r.reached[to.id as usize % BLOCKS] {
            r.reached[to.id as usize % BLOCKS] = true;
            grew = grew.min(ranks[to.id as usize % BLOCKS]);
        }
    }
    grew
}

/// Takes the blocks from place `from` on, and returns the first place that has to be taken again.
fn sweep(f: &Func, a: &Analyses, roles: &Roles, r: &mut Ranges, nth: u32, from: u32) -> u32
    requires { Good f.now × (a.now.graph.norder ≤ BLOCKS) }
{
    let late = if nth >= PATIENT_SWEEPS { Some(a) } else { None };
    let mut again = NOWHERE;
    for i in from as usize..a.graph.norder {
        let b = a.graph.order[i];
        if r.reached[b.id as usize % BLOCKS] {
            r.place = place_of(a, b);
            let first = step_values(f, roles, r, f.blocks[b.id as usize % BLOCKS].insts);
            let shut = shut_way(f, a, r, b);
            let grew = feed_phis(f, roles, r, b, shut, first, late, &a.graph.rank);
            let opened = open_ways(f, r, b, shut, &a.graph.rank);
            if grew.min(opened) as usize <= i {
                again = again.min(grew.min(opened));
            }
            r.note_test(a, f.blocks[b.id as usize % BLOCKS].term);
        }
    }
    again
}

/// After this many sweeps a loop gives up its ranges when one of them grows. Other loops keep theirs.
const PATIENT_SWEEPS: u32 = 24;

/// After this many the search gives up, and nothing is claimed.
const MAX_SWEEPS: u32 = 48;

fn begin(f: &Func, r: &mut Ranges)
    requires { Good f.now }
{
    for n in 0..f.nregs {
        r.of[n] = known::ANY;
        r.entered[n] = false;
        r.grew[n] = false;
        r.guards.forget(n);
    }
    for b in 0..f.nblocks {
        r.reached[b] = b == ENTRY.id as usize;
        r.gave_up[b] = false;
    }
}

/// Returns whether the ranges settled.
pub fn search(f: &Func, a: &Analyses, roles: &Roles, r: &mut Ranges) -> bool
    requires { Good f.now × (a.now.graph.norder ≤ BLOCKS) }
{
    begin(f, r);
    let mut from = 0;
    for nth in 0..MAX_SWEEPS {
        from = sweep(f, a, roles, r, nth, from);
        if from == NOWHERE {
            return true;
        }
    }
    false
}

/// Whether the ranges settle with one number for a phi of a loop's head. A range only grows, so the
/// search ends once it has two numbers for each such phi.
pub fn finds_constant_phi(f: &Func, a: &Analyses, roles: &Roles, r: &mut Ranges) -> bool
    requires { Good f.now × (a.now.graph.norder ≤ BLOCKS) }
{
    r.is_close = false;
    begin(f, r);
    let mut from = 0;
    for nth in 0..MAX_SWEEPS {
        from = sweep(f, a, roles, r, nth, from);
        if from == NOWHERE {
            return r.has_constant_phi(f, a, roles);
        }
        if !r.may_find_constant(f, a, roles) {
            return false;
        }
    }
    false
}

/// Whether the phis are new or those of the last walk, whose findings can then narrow a claim.
#[derive(Clone, Copy, PartialEq)]
pub enum Phis {
    New,
    Walked,
    /// Those of the last walk, in loops that lost their first turns and so start further on.
    Peeled,
}

fn put_claim(a: &mut Analyses, role: Role, k: Known)
    ensures { ClaimsOnly a.old a.new }
{
    if let Role::Phi { nth, .. } = role {
        a.claims[nth as usize % PHIS] = Some(k);
    }
}

/// Only a loop head's phi gets a claim.
fn claim_for(
    a: &Analyses,
    role: Role,
    searched: Known,
    before: &phis::Tables,
    phis: Phis,
) -> Known {
    let Role::Phi { block, nth, .. } = role else {
        return known::ANY;
    };
    if !a.loops.is_head[block.id as usize % BLOCKS] {
        known::ANY
    } else if phis == Phis::New {
        searched
    } else {
        searched.meet(before.found(nth))
    }
}

/// A top just below the greatest word only serves to keep a least value.
fn eased(k: Known) -> Known {
    if k.lo == 0 && k.hi == u64::MAX - 1 {
        Known { hi: u64::MAX, ..k }
    } else {
        k
    }
}

pub fn claim(
    f: &Func,
    a: &mut Analyses,
    roles: &Roles,
    r: &Ranges,
    before: &phis::Tables,
    phis: Phis,
)
    requires { f.now.nregs ≤ REGS }
    ensures { ClaimsOnly a.old a.new }
{
    for n in 0..f.nregs {
        let role = roles.of[n];
        let found = if r.signed[n] {
            r.of[n].meet(known::range(0, i32::MAX as u64))
        } else {
            eased(r.of[n])
        };
        let k = claim_for(a, role, found, before, phis);
        put_claim(a, role, k);
    }
}

/// Drops the claims that the last walk did not find to hold. Returns whether it dropped any.
pub fn claim_less(f: &Func, a: &mut Analyses, roles: &Roles, found: &phis::Tables) -> bool
    requires { f.now.nregs ≤ REGS }
    ensures { ClaimsOnly a.old a.new }
{
    let mut any = false;
    for n in 0..f.nregs {
        let role = roles.of[n];
        if let Role::Phi { nth, .. } = role {
            if found.passes(nth, a.claim(nth % PHIS as u32)) {
                put_claim(a, role, known::ANY);
                any = true;
            }
        }
    }
    any
}

pub fn claim_nothing(f: &Func, a: &mut Analyses, roles: &Roles)
    requires { f.now.nregs ≤ REGS }
    ensures { ClaimsOnly a.old a.new }
{
    for n in 0..f.nregs {
        put_claim(a, roles.of[n], known::ANY);
    }
}
