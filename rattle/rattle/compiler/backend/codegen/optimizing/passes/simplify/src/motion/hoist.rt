// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Loop-invariant code motion: moves total instructions to the preheader of the loop.

ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.mid.specs.Shape use Below as Below_ };
ghost { from Rattle.mid.specs.TheConstants use BLOCKS, INSTS, REGS };
ghost { from Rattle.mid.types use Func };
ghost { from Rattle.mid_flow.specs.Tree use InOrder };
ghost { from Rattle.mid_func.specs.Filled use Room as Room_, ids_of };
ghost { from Rattle.simplify.specs.Flattening use writes_phi };
ghost {
  from Rattle.simplify.specs.Checks.Hoisting use
    ByNumber, Fit, Homes, LastIn, Links, Philess, SameHomes, Total
};
ghost { from Rattle.simplify.specs.Kept use Good };
ghost { from Rattle.simplify.specs.View use Analyzed };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::analyses::Analyses;
use crate::edit;
use crate::edit::Written;
use crate::link::Link;
use crate::ssa::roles::Roles;
use ids::{Class, ENTRY, Label, Run};
use machine::{Float, Size, Width};
use mid::{
    Addr, BLOCKS, Base, BinOp, Cond, DivOp, Func, INSTS, Index, Inst, Operand, REGS, Reg, Term,
    Test, ThreeOp, UnOp,
};
use mid_flow::loops::Within;
use mid_func::build;
use mid_func::regs::{Regs, reads};
use support::{run, word};

#[derive(Drop)]
pub struct Tables {
    pub home: [Label; REGS],
    /// How many registers have a row there. The rows past them are another function's.
    pub homed: usize,
    /// For each block, the list of rows that move to it, and the last of them.
    pub first: [Link; BLOCKS],
    pub last: [Link; BLOCKS],
    pub next: [Link; INSTS],
    pub moved: [bool; INSTS],
    pub regs: Regs,
    /// The loop with this head holds a call.
    pub calls: [bool; BLOCKS],
    /// The first and the last row in the dominator tree's preorder from which a jump or a branch
    /// goes back to this head.
    pub first_latch: [u32; BLOCKS],
    pub last_latch: [u32; BLOCKS],
    /// How many blocks lie in the loop with this head.
    pub sizes: [u16; BLOCKS],
    /// How many rows the block has, with those that move to it.
    pub rows: [u32; BLOCKS],
    pub parts: [Part; REGS],
}

/// What a register is to a division.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Part {
    None,
    /// A loop writes it, and it is no part.
    InLoop,
    /// It divides what no loop writes.
    Divisor,
    /// The divisor's reciprocal, or what is computed from it.
    Product,
}

impl Tables {
    /// The block that writes the register after the last hoisting, unless it was made since.
    pub fn home_of(&self, reg: Reg) -> Option<Label> {
        if reg.id as usize >= self.homed {
            return None;
        }
        Some(self.home[reg.id as usize % REGS])
    }

    fn append(&mut self, to: Label, row: u32)
        requires {
            (to.id < BLOCKS) × (row < INSTS) × ((n : ℕ) × (n ≤ INSTS) × LastIn n self.old to.id)
        }
        ensures {
            SameHomes self.old self.new
            × ((f : Func)
                → to.id < f.nblocks
                → row < f.ninsts
                → Links f self.old
                → Links f self.new)
        }
    {
        self.moved[row as usize] = true;
        self.rows[to.id as usize] = self.rows[to.id as usize].saturating_add(1);
        match self.last[to.id as usize] {
            Link::End => self.first[to.id as usize] = Link::Row { row },
            Link::Row { row: last } => self.next[last as usize] = Link::Row { row },
        }
        self.last[to.id as usize] = Link::Row { row };
    }
}

/// Whether the division is unsigned and by a number other than 0.
pub fn divides_by_number(op: DivOp, s: Size, by: Operand) -> bool
    ensures { T result → ByNumber op s by }
{
    let Operand::Imm { bits } = by else {
        return false;
    };
    match op {
        DivOp::Div | DivOp::Rem => word::low(word::width_of(s), bits) != 0,
        DivOp::SignedDiv | DivOp::SignedRem => false,
    }
}

/// Whether the instruction is never stuck. A narrowing `Sext` is stuck, and so are single-precision
/// arithmetic on a register with high bits set, a division by 0 and one whose quotient overflows.
pub fn is_total(inst: &Inst) -> bool
    ensures { T result → Total inst.now }
{
    match *inst {
        Inst::Move { .. } | Inst::Bin { .. } | Inst::Un { .. } | Inst::Zext { .. } => true,
        Inst::Sext { from, to, .. } => from != Width::W64 || to == Size::S64,
        Inst::Set { .. }
        | Inst::Select { .. }
        | Inst::Lea { .. }
        | Inst::IntToFloat { .. }
        | Inst::FloatToInt { .. }
        | Inst::FloatToFloat { .. }
        | Inst::Lanes { .. }
        | Inst::Block { .. }
        | Inst::Address { .. } => true,
        Inst::FloatBin { f, .. }
        | Inst::FloatNeg { f, .. }
        | Inst::Three {
            op: ThreeOp::Fma { f },
            ..
        } => f == Float::F64,
        Inst::Div { op, s, rhs, .. } => divides_by_number(op, s, rhs),
        Inst::Three { .. }
        | Inst::Nop
        | Inst::AssumeFits { .. }
        | Inst::AssumeIs { .. }
        | Inst::Load { .. }
        | Inst::Store { .. }
        | Inst::Copy { .. }
        | Inst::Bulk { .. }
        | Inst::Call { .. }
        | Inst::Havoc { .. } => false,
    }
}

/// Whether the line may run where a test would have passed it by. A test keeps a prefetch from
/// pages that are not mapped, where it is slow.
pub fn may_run_early(inst: &Inst) -> bool
    ensures { T result → Total inst.now }
{
    match *inst {
        Inst::Un {
            op: UnOp::Prefetch,
            ..
        } => false,
        _ => is_total(inst),
    }
}

/// A loop of fewer blocks is likely to read what is hoisted out of it often enough.
const MIN_LONG_LOOP: u16 = 40;

/// What is hoisted lives through each block of the loop. This bounds values times blocks.
const MAX_CROSSINGS: u64 = 1 << 20;

/// How many loops round a block count it.
const MAX_NESTING: u32 = 64;

/// Writes the result to `spare`, and returns true, if some line moves.
pub fn hoist(f: &Func, spare: &mut Func, analyses: &Analyses, roles: &Roles, t: &mut Tables) -> bool
    requires { Good f.now × Sized spare.old × Analyzed analyses.now f.now }
    ensures { Sized spare.new }
{
    note_calls(f, analyses, t);
    note_latches(f, analyses, t);
    note_divisions(f, analyses, t);
    t.homed = f.nregs;
    reset(f, t);
    for i in 0..analyses.graph.norder {
        let b = analyses.graph.order[i];
        let insts = f.blocks[b.id as usize].insts;
        for row in insts.first..insts.first + insts.len {
            place(f, analyses, roles, t, b, row);
        }
    }
    if !t.moved[..f.ninsts].contains(&true) {
        return false;
    }
    edit::begin(f, spare);
    edit::name_blocks(f, spare);
    for b in 0..f.nblocks {
        rebuild(f, spare, roles, t, Label { id: b as u32 });
    }
    true
}

pub fn has_call(f: &Func, insts: Run) -> bool
    requires { insts.first + insts.len ≤ INSTS }
{
    for row in insts.first..insts.first + insts.len {
        if let Inst::Call { .. } = f.insts[row as usize] {
            return true;
        }
    }
    false
}

/// Marks the loops round the block, up to the first that is marked.
fn mark_loops(analyses: &Analyses, t: &mut Tables, b: Label) {
    let mut at = b;
    for counter in 0..BLOCKS {
        let label = Label {
            id: at.id % BLOCKS as u32,
        };
        let Within::Loop { head } = analyses.loops.innermost(label) else {
            return;
        };
        let row = head.id as usize % BLOCKS;
        if t.calls[row] {
            return;
        }
        t.calls[row] = true;
        at = analyses.dom.idom[row];
    }
}

fn note_calls(f: &Func, analyses: &Analyses, t: &mut Tables)
    requires { Good f.now }
{
    for b in 0..f.nblocks {
        t.calls[b] = false;
    }
    for b in 0..f.nblocks {
        let insts = f.blocks[b].insts;
        if run::within(insts, INSTS) && has_call(f, insts) {
            mark_loops(analyses, t, Label { id: b as u32 });
        }
    }
}

fn note_edge(analyses: &Analyses, t: &mut Tables, from: Label, head: Label) {
    let (to, row) = (head.id as usize % BLOCKS, from.id as usize % BLOCKS);
    let rank = &analyses.graph.rank;
    if analyses.loops.is_head[to] && rank[to] <= rank[row] {
        t.first_latch[to] = t.first_latch[to].min(analyses.dom.first[row]);
        t.last_latch[to] = t.last_latch[to].max(analyses.dom.first[row]);
    }
}

/// Whether some way back to the head misses the block.
fn is_passed_by(analyses: &Analyses, t: &Tables, head: usize, b: Label) -> bool
    requires { head < BLOCKS }
{
    let row = b.id as usize % BLOCKS;
    let first = analyses.dom.first[row];
    t.first_latch[head] < first
        || t.last_latch[head] >= first.saturating_add(analyses.dom.size[row])
}

fn count_in_loops(analyses: &Analyses, t: &mut Tables, b: Label) {
    let mut at = b;
    for counter in 0..MAX_NESTING {
        let label = Label {
            id: at.id % BLOCKS as u32,
        };
        let Within::Loop { head } = analyses.loops.innermost(label) else {
            return;
        };
        let row = head.id as usize % BLOCKS;
        t.sizes[row] = t.sizes[row].saturating_add(1);
        if head.id == ENTRY.id {
            return;
        }
        at = analyses.dom.idom[row];
    }
}

fn note_latches(f: &Func, analyses: &Analyses, t: &mut Tables)
    requires { Good f.now × Analyzed analyses.now f.now }
{
    for b in 0..f.nblocks {
        t.first_latch[b] = u32::MAX;
        t.sizes[b] = 0;
        t.last_latch[b] = 0;
        t.rows[b] = f.blocks[b].insts.len;
    }
    for i in 0..analyses.graph.norder {
        let from = analyses.graph.order[i % BLOCKS];
        count_in_loops(analyses, t, from);
        match f.blocks[from.id as usize % BLOCKS].term {
            Term::Jump { to } => note_edge(analyses, t, from, to),
            Term::Branch { yes, no, .. } => {
                note_edge(analyses, t, from, yes);
                note_edge(analyses, t, from, no);
            }
            Term::Switch { .. } | Term::Return { .. } | Term::Stuck => {}
        }
    }
}

/// Where a line stays in a loop that calls, since few registers last over a call.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Stays {
    /// A division that stays becomes several blocks, so its parts leave however many have left.
    Never,
    Nowhere,
    /// A word of a vector register or a field's address would be made and spilled before the loop
    /// whether or not a turn reads it.
    InArms,
    /// A word of a vector register also stays before the inner loop that reads it.
    BeforeLoops,
    /// The address of a local or a static costs no more than a reload.
    Anywhere,
}

fn stays_where(f: &Func, t: &Tables, inst: &Inst, dst: Reg) -> Stays {
    if let Part::Divisor | Part::Product = t.parts[dst.id as usize % REGS] {
        return Stays::Never;
    }
    if is_address(inst) {
        return Stays::Anywhere;
    }
    if f.classes[dst.id as usize % REGS] != Class::Int {
        return Stays::BeforeLoops;
    }
    if is_offset(inst) {
        return Stays::InArms;
    }
    Stays::Nowhere
}

/// Whether the block jumps into a loop other than the one at `head`.
fn opens_loop(f: &Func, analyses: &Analyses, head: Label, b: Label) -> bool {
    match f.blocks[b.id as usize % BLOCKS].term {
        Term::Jump { to } => to.id != head.id && analyses.loops.is_head[to.id as usize % BLOCKS],
        _ => false,
    }
}

/// Whether the line of block `b`, whose innermost loop has this head, stays in that loop.
fn is_kept(f: &Func, analyses: &Analyses, t: &Tables, stays: Stays, head: Label, b: Label) -> bool {
    let row = head.id as usize % BLOCKS;
    let rows_above = t.rows[analyses.dom.idom[row].id as usize % BLOCKS];
    if rows_above as u64 * t.sizes[row] as u64 > MAX_CROSSINGS && stays != Stays::Never {
        return true;
    }
    let is_long = t.sizes[row] >= MIN_LONG_LOOP;
    let is_aside = t.calls[row] && is_passed_by(analyses, t, row, b);
    match stays {
        Stays::Never | Stays::Nowhere => false,
        Stays::InArms => is_aside && is_long,
        Stays::BeforeLoops => is_aside && (is_long || opens_loop(f, analyses, head, b)),
        Stays::Anywhere => t.calls[row],
    }
}

fn is_offset(inst: &Inst) -> bool {
    match *inst {
        Inst::Lea { addr, .. } => matches!(addr.index, Index::None),
        Inst::Bin { op, s, rhs, .. } => {
            op == BinOp::Add && s == Size::S64 && matches!(rhs, Operand::Imm { .. })
        }
        _ => false,
    }
}

fn is_address(inst: &Inst) -> bool {
    match *inst {
        Inst::Lea {
            addr: Addr {
                base: Base::Area,
                index: Index::None,
                ..
            },
            ..
        }
        | Inst::Address { .. } => true,
        _ => false,
    }
}

fn is_part(t: &Tables, a: Operand, part: Part) -> bool {
    matches!(a, Operand::Reg { reg } if t.parts[reg.id as usize % REGS] == part)
}

fn is_product(t: &Tables, a: Operand) -> bool {
    is_part(t, a, Part::Product)
}

fn note_written(f: &Func, t: &mut Tables, insts: Run)
    requires { insts.first + insts.len ≤ INSTS }
{
    for row in insts.first..insts.first + insts.len {
        if let Written::One { dst } = edit::written_by(&f.insts[row as usize]) {
            t.parts[dst.id as usize % REGS] = Part::InLoop;
        }
    }
}

fn note_divisions(f: &Func, analyses: &Analyses, t: &mut Tables)
    requires { Good f.now }
{
    for r in 0..f.nregs {
        t.parts[r] = Part::None;
    }
    for b in 0..f.nblocks {
        let insts = f.blocks[b].insts;
        if analyses.loops.depth[b] > 0 && run::within(insts, INSTS) {
            note_written(f, t, insts);
        }
    }
    for row in 0..f.ninsts {
        let (of, part) = match f.insts[row] {
            Inst::Div {
                lhs,
                rhs: Operand::Reg { reg },
                ..
            } if !is_part(t, lhs, Part::InLoop) => (reg, Part::Divisor),
            Inst::Un {
                op: UnOp::Reciprocal,
                dst,
                ..
            } => (dst, Part::Product),
            Inst::Bin { dst, lhs, rhs, .. } if is_product(t, lhs) || is_product(t, rhs) => {
                (dst, Part::Product)
            }
            Inst::Set {
                dst,
                test: Test::Int { lhs, .. },
            }
            | Inst::Select {
                dst,
                test: Test::Int { lhs, .. },
                ..
            } if is_product(t, lhs) => (dst, Part::Product),
            _ => continue,
        };
        t.parts[of.id as usize % REGS] = part;
    }
}

fn reset(f: &Func, t: &mut Tables)
    requires { Good f.now }
    ensures { Homes f.now t.new (λ b. b ≡ 0) × Room_ t.new.regs × Links f.now t.new }
{
    for r in 0..f.nregs {
        t.home[r] = Label { id: 0 };
    }
    for b in 0..f.nblocks {
        t.first[b] = Link::End;
        t.last[b] = Link::End;
    }
    for row in 0..f.ninsts {
        t.next[row] = Link::End;
        t.moved[row] = false;
    }
    t.regs = Regs::new();
}

/// Whether the loop has a preheader, and all of `t.regs` are written outside the loop.
fn may_leave(f: &Func, analyses: &Analyses, t: &Tables, head: Label) -> bool
    requires {
        Good f.now
        × Analyzed analyses.now f.now
        × InOrder analyses.now.graph head.id
        × ¬ (head.id ≡ 0)
        × Homes f.now t.now (InOrder analyses.now.graph)
        × Room_ t.now.regs
        × Below_ f.now.nregs (ids_of t.now.regs)
    }
{
    match f.blocks[analyses.dom.idom[head.id as usize].id as usize].term {
        Term::Jump { .. } => {}
        _ => return false,
    }
    for k in 0..t.regs.len {
        if analyses
            .loops
            .contains(&analyses.graph, head, t.home[t.regs.regs[k].id as usize])
        {
            return false;
        }
    }
    true
}

fn reads_phi(roles: &Roles, t: &Tables) -> bool
    requires { Room_ t.now.regs × Below_ REGS (ids_of t.now.regs) }
{
    for k in 0..t.regs.len {
        if roles.is_phi(t.regs.regs[k]) {
            return true;
        }
    }
    false
}

/// The outermost block that an instruction of `b` that reads `t.regs` may move to. The climb stops
/// at the entry, whose `idom` is itself.
fn highest(f: &Func, analyses: &Analyses, t: &Tables, b: Label, stays: Stays) -> Label
    requires {
        Good f.now
        × Analyzed analyses.now f.now
        × InOrder analyses.now.graph b.id
        × Homes f.now t.now (InOrder analyses.now.graph)
        × Room_ t.now.regs
        × Below_ f.now.nregs (ids_of t.now.regs)
    }
    ensures { InOrder analyses.now.graph result.id }
{
    let mut at = b;
    let mut within = analyses.loops.innermost(b);
    while let Within::Loop { head } = within {
        if head.id == ENTRY.id
            || !may_leave(f, analyses, t, head)
            || is_kept(f, analyses, t, stays, head, at)
        {
            break;
        }
        at = analyses.dom.idom[head.id as usize];
        within = analyses.loops.innermost(at);
    }
    at
}

/// How many rows that move to a block are searched for a number.
const MAX_SOUGHT: u32 = 64;

/// The largest number that counts as short.
const MAX_SHORT: u64 = 0xffff;

/// The short number to which the line sets a general register.
fn short_number(f: &Func, inst: Inst) -> Option<u64> {
    match inst {
        Inst::Move {
            dst,
            src: Operand::Imm { bits },
        } if bits <= MAX_SHORT && f.classes[dst.id as usize % REGS] == Class::Int => Some(bits),
        _ => None,
    }
}

/// Whether the line sets a short number, and a line that sets the same moves to the block.
fn is_repeated(f: &Func, t: &Tables, to: Label, inst: &Inst) -> bool {
    let Some(bits) = short_number(f, *inst) else {
        return false;
    };
    let mut link = t.first[to.id as usize % BLOCKS];
    for counter in 0..MAX_SOUGHT {
        let Link::Row { row } = link else {
            return false;
        };
        let at = row as usize % INSTS;
        if short_number(f, f.insts[at]) == Some(bits) {
            return true;
        }
        link = t.next[at];
    }
    false
}

/// As `highest`, but a short number leaves for a block once. A walk seldom follows the last
/// hoisting to merge the copies, and each would hold a register through the loop.
fn target(f: &Func, analyses: &Analyses, t: &Tables, b: Label, stays: Stays, inst: &Inst) -> Label
    requires {
        Good f.now
        × Analyzed analyses.now f.now
        × InOrder analyses.now.graph b.id
        × Homes f.now t.now (InOrder analyses.now.graph)
        × Room_ t.now.regs
        × Below_ f.now.nregs (ids_of t.now.regs)
    }
    ensures { InOrder analyses.now.graph result.id }
{
    let to = highest(f, analyses, t, b, stays);
    if is_repeated(f, t, to, inst) { b } else { to }
}

/// A switch of this many cases runs each arm seldom.
const MIN_CASES: u32 = 8;

/// Whether the block is an arm of such a switch.
fn is_one_of_many(f: &Func, analyses: &Analyses, b: Label) -> bool
    requires { b.id < BLOCKS }
{
    let above = analyses.dom.idom[b.id as usize % BLOCKS];
    match f.blocks[above.id as usize % BLOCKS].term {
        Term::Switch { cases, .. } => cases.len >= MIN_CASES && analyses.graph.npreds(b) == 1,
        _ => false,
    }
}

/// Whether the block's test compares this flag of a sign with another register, as a test for
/// overflow does, and that register stays. Selection makes one instruction of such a test where
/// all its lines are in the block.
fn tells_overflow(f: &Func, t: &Tables, b: Label, inst: &Inst, dst: Reg) -> bool {
    let Inst::Set {
        test: Test::Int {
            cond: Cond::Slt,
            rhs: Operand::Imm { bits: 0 },
            ..
        },
        ..
    } = *inst
    else {
        return false;
    };
    let block = f.blocks[b.id as usize % BLOCKS];
    let Term::Branch {
        test: Test::Int {
            lhs: Operand::Reg { reg: one },
            rhs: Operand::Reg { reg: other },
            ..
        },
        ..
    } = block.term
    else {
        return false;
    };
    let stays = |r: Reg| t.home[r.id as usize % REGS].id == b.id;
    (one.id == dst.id && stays(other)) || (other.id == dst.id && stays(one))
}

fn place(f: &Func, analyses: &Analyses, roles: &Roles, t: &mut Tables, b: Label, row: u32)
    requires {
        Good f.now
        × Analyzed analyses.now f.now
        × InOrder analyses.now.graph b.id
        × Homes f.now t.old (InOrder analyses.now.graph)
        × Room_ t.old.regs
        × (row < f.now.ninsts)
        × Links f.now t.old
    }
    ensures { Homes f.now t.new (InOrder analyses.now.graph) × Room_ t.new.regs × Links f.now t.new }
{
    let inst = &f.insts[row as usize];
    match edit::written_by(inst) {
        Written::None => {}
        Written::Many { results } => {
            for k in 0..results.len {
                t.home[f.results[(results.first + k) as usize].id as usize] = b;
            }
        }
        Written::One { dst } => {
            reads(f, inst, &mut t.regs);
            // A line that reads nothing would rise out of the arm and run on every path.
            let stays = !may_run_early(inst)
                || roles.is_phi(dst)
                || reads_phi(roles, t)
                || (t.regs.len == 0 && is_one_of_many(f, analyses, b))
                || tells_overflow(f, t, b, inst, dst);
            let to = if stays {
                b
            } else {
                let kept = stays_where(f, t, inst, dst);
                target(f, analyses, t, b, kept, inst)
            };
            t.home[dst.id as usize] = to;
            if to.id != b.id {
                t.append(to, row);
            }
        }
    }
}

pub fn writes_phi(roles: &Roles, inst: &Inst) -> bool
    requires { Fit inst.now }
    ensures { Philess roles.now inst.now result × (result ≡ writes_phi roles.now inst.now) }
{
    match edit::written_by(inst) {
        Written::One { dst } => roles.is_phi(dst),
        Written::None | Written::Many { .. } => false,
    }
}

/// Hoisted rows go before the writes of phi registers, which end the block.
fn rebuild(f: &Func, out: &mut Func, roles: &Roles, t: &Tables, b: Label)
    requires { Good f.now × Sized out.old × (b.id < f.now.nblocks) × Links f.now t.now }
    ensures { Sized out.new }
{
    build::start(out, b);
    let insts = f.blocks[b.id as usize].insts;
    let end = insts.first + insts.len;
    let mut row = insts.first;
    while row < end && !writes_phi(roles, &f.insts[row as usize]) {
        if !t.moved[row as usize] {
            edit::copy_insts(f, out, Run { first: row, len: 1 });
        }
        row += 1;
    }
    let mut moved = t.first[b.id as usize];
    while let Link::Row { row } = moved {
        if out.full {
            break;
        }
        build::push(out, f.insts[row as usize]);
        moved = t.next[row as usize];
    }
    let len = end - row;
    edit::copy_insts(f, out, Run { first: row, len });
    let term = edit::copy_term(f, out, f.blocks[b.id as usize].term);
    build::end(out, b, term);
}
