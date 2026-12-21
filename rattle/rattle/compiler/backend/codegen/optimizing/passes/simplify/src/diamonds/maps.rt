// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The loops that `vector` may take once their branches are selects: short inner loops that
//! counters end, whose addresses follow from counters, and whose tests wait for nothing that a turn
//! hands on. This is a search. What it picks goes through the steps' own checks.

mod sizes;
mod twins;

ghost { from Rattle.mid.specs.Shape use Below as Below_, addr_regs };
ghost { from Rattle.mid.specs.TheConstants use BLOCKS, REGS };
ghost { from Rattle.mid_flow.specs.Tree use InOrder };
ghost { from Rattle.mid_func.specs.Filled use Room as Room_, ids_of };
ghost { from Rattle.simplify.specs.Bounds.Copying use OnlyListed };
ghost { from Rattle.simplify.specs.Checks.Hoisting use Fit };
ghost { from Rattle.simplify.specs.Kept use Good };
ghost { from Rattle.simplify.specs.View use Analyzed, Seen };

use crate::analyses::Analyses;
use crate::edit;
use crate::edit::Written;
use crate::ssa::roles::{Role, Roles};
use crate::walk::threading::{COPIES, Copied, Copies};
use ids::{ENTRY, Label};
use machine::{Float, Width};
use mid::{Addr, BLOCKS, Base, BinOp, Func, Index, Inst, Operand, REGS, Reg, Term, UnOp};
use mid_flow::loops::Within;
use mid_func::regs::{Regs, reads, term_reads};
use twins::Twins;

/// What a register follows from: a load of this turn, or data that an earlier turn handed on.
const LOADED: u8 = 1;

const HANDED: u8 = 2;

const MAX_ROWS: u32 = 48;

/// With few lanes, both arms of a longer loop cost more than its branches.
const MAX_WIDE_ROWS: u32 = 16;

const MAX_LOADS: u32 = 10;

const MAX_STORES: u32 = 2;

/// An arm that more branches than this share, or that has more rows, stays one block.
const MAX_SHARERS: u32 = 4;

const MAX_ARM_ROWS: u32 = 12;

/// The passes that carry what a register follows from round a loop.
const SPREADS: u32 = 3;

/// What the rows of a loop come to.
#[derive(Clone, Copy)]
pub struct Tally {
    pub rows: u32,
    pub loads: u32,
    pub stores: u32,
    /// Each turn loads a whole word of its own, so a register holds few lanes.
    pub is_wide: bool,
    pub suits: bool,
}

impl Tally {
    /// Whether the loop is one that `vector` may take, but for what its registers follow from.
    fn is_small(&self) -> bool {
        self.suits
            && self.rows <= MAX_ROWS
            && 0 < self.loads
            && self.loads <= MAX_LOADS
            && self.stores <= MAX_STORES
    }
}

const EMPTY: Tally = Tally {
    rows: 0,
    loads: 0,
    stores: 0,
    is_wide: false,
    suits: true,
};

/// What a register follows from, which counts only in the innermost loop that writes it: to a later
/// loop the register is a value that it keeps.
#[derive(Clone, Copy)]
pub struct Mark {
    pub from: u8,
    pub head: Label,
}

const UNMARKED: Mark = Mark {
    from: 0,
    head: ENTRY,
};

#[derive(Drop)]
pub struct Maps {
    /// Some such loop has a branch within it.
    pub any: bool,
    pub marks: [Mark; REGS],
    pub twins: Twins,
    /// By the head of each loop.
    pub loops: [Tally; BLOCKS],
}

/// Whether the block runs in every turn of the loop.
fn runs_always(a: &Analyses, head: Label, b: Label) -> bool
    requires { Seen a.now × InOrder a.now.graph head.id × InOrder a.now.graph b.id }
{
    for k in 0..a.graph.npreds(head) {
        let from = a.graph.pred(head, k);
        if a.loops.is_in(head, from) && !a.dom.dominates(b, from) {
            return false;
        }
    }
    true
}

fn has_single(f: &Func, b: Label) -> bool
    requires { Good f.now × (b.id < f.now.nblocks) }
{
    let insts = f.blocks[b.id as usize].insts;
    for row in insts.first..insts.first + insts.len {
        let inst = f.insts[row as usize];
        match inst {
            Inst::FloatBin { f: Float::F32, .. } | Inst::FloatNeg { f: Float::F32, .. } => {
                return true;
            }
            _ => {}
        }
    }
    false
}

/// Adds a row to a tally, as far as no mark decides. Its arms repeat those of `Maps::count`: a row
/// that only `count` takes would rule the loop out here, in silence.
fn weigh_row(t: &mut Tally, inst: &Inst) {
    match *inst {
        Inst::Nop | Inst::Move { .. } | Inst::AssumeFits { .. } => return,
        Inst::Load { .. } => t.loads = t.loads.saturating_add(1),
        Inst::Store { .. } => t.stores = t.stores.saturating_add(1),
        Inst::Lanes { op, w, .. } => t.suits &= vector::takes_line(op, w),
        Inst::Un { op, .. } => t.suits &= op != UnOp::Prefetch,
        Inst::FloatBin { .. }
        | Inst::Bin { .. }
        | Inst::Zext { .. }
        | Inst::Sext { .. }
        | Inst::Set { .. }
        | Inst::Select { .. }
        | Inst::Lea { .. }
        | Inst::FloatNeg { .. }
        | Inst::IntToFloat { .. }
        | Inst::FloatToInt { .. }
        | Inst::FloatToFloat { .. } => {}
        Inst::Div {
            rhs: Operand::Imm { .. },
            ..
        } => {}
        _ => t.suits = false,
    }
    t.rows = t.rows.saturating_add(1);
}

impl Maps {
    fn of(&self, r: Reg, head: Label) -> u8
        requires { r.id < REGS }
    {
        let mark = self.marks[r.id as usize];
        if mark.head.id == head.id {
            mark.from
        } else {
            0
        }
    }

    fn of_all(&self, list: &Regs, head: Label) -> u8
        requires { Room_ list.now × Below_ REGS (ids_of list.now) }
    {
        let mut all = 0;
        for k in 0..list.len {
            all |= self.of(list.regs[k], head);
        }
        all
    }

    /// Whether no row of the loop writes what the address reads. `vector` may then load it once
    /// before the loop, and test that no store meets the place.
    fn stays(&self, addr: Addr, head: Label) -> bool
        requires { Below_ REGS (addr_regs addr) }
    {
        let base = match addr.base {
            Base::Reg { reg } => self.marks[reg.id as usize].head.id != head.id,
            Base::Area => true,
        };
        let index = match addr.index {
            Index::Scaled { reg, .. } => self.marks[reg.id as usize].head.id != head.id,
            Index::None => true,
        };
        base && index
    }

    /// Whether the address follows from counters alone.
    fn is_counted(&self, addr: Addr, head: Label) -> bool
        requires { Below_ REGS (addr_regs addr) }
    {
        let base = match addr.base {
            Base::Reg { reg } => self.of(reg, head),
            Base::Area => 0,
        };
        let index = match addr.index {
            Index::Scaled { reg, .. } => self.of(reg, head),
            Index::None => 0,
        };
        base | index == 0
    }

    /// Notes what the row's result follows from. What a head reads of a phi that data reach was
    /// handed on. A write to a phi of another loop's block marks nothing.
    fn follow(
        &mut self,
        f: &Func,
        a: &Analyses,
        roles: &Roles,
        b: Label,
        inst: &Inst,
        list: &mut Regs,
    )
        requires { Good f.now × (b.id < BLOCKS) × Fit inst.now × Room_ list.old }
        ensures { Room_ list.new }
    {
        let Written::One { dst } = edit::written_by(inst) else {
            return;
        };
        let Within::Loop { head } = a.loops.innermost(b) else {
            return;
        };
        if let Role::Phi { block, .. } = roles.of[dst.id as usize] {
            if block.id < BLOCKS as u32 && !a.loops.is_in(head, block) {
                return;
            }
        }
        reads(f, inst, list);
        let mut from = self.of_all(list, head);
        match *inst {
            Inst::Select { .. } => from |= LOADED,
            Inst::Load { addr, .. } => {
                if !self.stays(addr, head) {
                    from = LOADED;
                }
            }
            Inst::Move {
                src: Operand::Reg { reg },
                ..
            } if roles.is_phi(reg) => {
                if !a.loops.is_head[b.id as usize] {
                    from |= if self.twins.picks(reg) { LOADED } else { 0 };
                } else if from != 0 {
                    from = HANDED;
                }
            }
            _ => {}
        }
        from |= self.of(dst, head);
        self.marks[dst.id as usize] = Mark { from, head };
    }

    /// Adds a block of the loop to its tally, as far as no mark decides.
    fn weigh(&mut self, f: &Func, b: Label, head: Label)
        requires { Good f.now × (b.id < f.now.nblocks) × (head.id < BLOCKS) }
    {
        let mut t = self.loops[head.id as usize];
        let insts = f.blocks[b.id as usize].insts;
        for row in insts.first..insts.first + insts.len {
            if !t.suits || t.rows > MAX_ROWS {
                break;
            }
            weigh_row(&mut t, &f.insts[row as usize]);
        }
        self.loops[head.id as usize] = t;
    }

    /// Rules out the loops that are too long, hold another loop or have a row that `vector` does
    /// not take, and empties the tallies of the others. Returns whether there are others.
    fn begin(&mut self, f: &Func, a: &Analyses) -> bool
        requires { Good f.now × Analyzed a.now f.now }
    {
        self.clear(f);
        for i in 0..a.graph.norder {
            let b = a.graph.order[i];
            let Within::Loop { head } = a.loops.innermost(b) else {
                continue;
            };
            if a.loops.is_head[b.id as usize] {
                if let Within::Loop { head: outer } = a.loops.parent_loop[b.id as usize] {
                    self.loops[outer.id as usize].suits = false;
                }
            }
            self.weigh(f, b, head);
        }
        let mut any = false;
        for i in 0..a.graph.norder {
            let t = &mut self.loops[a.graph.order[i].id as usize];
            let suits = t.is_small();
            any |= suits;
            *t = Tally { suits, ..EMPTY };
        }
        any
    }

    /// One pass over the rows in the loops that are not ruled out.
    fn spread(&mut self, f: &Func, a: &Analyses, roles: &Roles, list: &mut Regs)
        requires { Good f.now × Analyzed a.now f.now × Room_ list.old }
        ensures { Room_ list.new }
    {
        for i in 0..a.graph.norder {
            let b = a.graph.order[i];
            if self.may_suit(a, b) {
                let insts = f.blocks[b.id as usize].insts;
                for row in insts.first..insts.first + insts.len {
                    self.follow(f, a, roles, b, &f.insts[row as usize], list);
                }
            }
        }
    }

    /// Adds a row to its loop's tally. A row that this comes to take needs an arm in `weigh_row`
    /// too.
    fn count(&self, t: &mut Tally, inst: &Inst, head: Label, always: bool)
        requires { Fit inst.now }
    {
        match *inst {
            Inst::Nop | Inst::Move { .. } | Inst::AssumeFits { .. } => return,
            Inst::Load { w, addr, .. } => {
                t.is_wide |= w == Width::W64 && !self.stays(addr, head);
                t.loads = t.loads.saturating_add(1);
                t.suits &= self.is_counted(addr, head);
            }
            Inst::Store { addr, .. } => {
                t.stores = t.stores.saturating_add(1);
                t.suits &= always && self.is_counted(addr, head);
            }
            Inst::Lanes { op, w, dst, .. } => {
                t.suits &= vector::takes_line(op, w) && self.of(dst, head) & HANDED == 0
            }
            Inst::FloatBin { dst, .. } => t.suits &= self.of(dst, head) & HANDED == 0,
            Inst::Bin { op, dst, .. } => {
                let sums = op == BinOp::Add
                    || op == BinOp::And
                    || op == BinOp::Or
                    || op == BinOp::Xor;
                t.suits &= sums || self.of(dst, head) & HANDED == 0;
            }
            Inst::Un { op, .. } => t.suits &= op != UnOp::Prefetch,
            Inst::Zext { .. }
            | Inst::Sext { .. }
            | Inst::Set { .. }
            | Inst::Select { .. }
            | Inst::Lea { .. }
            | Inst::FloatNeg { .. }
            | Inst::IntToFloat { .. }
            | Inst::FloatToInt { .. }
            | Inst::FloatToFloat { .. } => {}
            Inst::Div {
                rhs: Operand::Imm { .. },
                ..
            } => {}
            _ => t.suits = false,
        }
        t.rows = t.rows.saturating_add(1);
    }

    /// Adds a block of the loop to its tally.
    fn tally(&mut self, f: &Func, a: &Analyses, b: Label, head: Label, list: &mut Regs)
        requires {
            Good f.now
            × Analyzed a.now f.now
            × InOrder a.now.graph b.id
            × InOrder a.now.graph head.id
            × Room_ list.old
        }
        ensures { Room_ list.new }
    {
        let mut t = self.loops[head.id as usize];
        let always = runs_always(a, head, b);
        let block = &f.blocks[b.id as usize];
        for row in block.insts.first..block.insts.first + block.insts.len {
            self.count(&mut t, &f.insts[row as usize], head, always);
        }
        term_reads(f, &block.term, list);
        let tested = self.of_all(list, head);
        match block.term {
            Term::Jump { .. } => {}
            Term::Branch { yes, no, .. } => {
                let stays = a.loops.is_in(head, yes) && a.loops.is_in(head, no);
                t.suits &= if stays {
                    tested & HANDED == 0 || sizes::are_compared(f, &a.graph, b)
                } else {
                    tested == 0
                };
            }
            _ => t.suits = false,
        }
        self.loops[head.id as usize] = t;
    }

    /// Names no loop.
    pub fn clear(&mut self, f: &Func)
        requires { Good f.now }
    {
        self.any = false;
        for b in 0..f.nblocks {
            self.loops[b] = EMPTY;
        }
    }

    pub fn fill(&mut self, f: &Func, a: &Analyses, roles: &Roles)
        requires { Good f.now × Analyzed a.now f.now }
    {
        if !self.begin(f, a) {
            return;
        }
        let mut list = Regs::new();
        for r in 0..f.nregs {
            self.marks[r] = UNMARKED;
        }
        self.twins.fill(f, roles);
        for counter in 0..SPREADS {
            self.spread(f, a, roles, &mut list);
        }
        for i in 0..a.graph.norder {
            let b = a.graph.order[i];
            if let Within::Loop { head } = a.loops.innermost(b) {
                if self.loops[head.id as usize].suits {
                    self.tally(f, a, b, head, &mut list);
                }
            }
        }
        self.any = self.has_branch(f, a);
    }

    /// Whether a loop that `vector` may take has a branch that stays within it.
    fn has_branch(&self, f: &Func, a: &Analyses) -> bool
        requires { Good f.now × Analyzed a.now f.now }
    {
        for i in 0..a.graph.norder {
            let b = a.graph.order[i];
            if let Term::Branch { yes, no, .. } = f.blocks[b.id as usize].term {
                if let Within::Loop { head } = a.loops.innermost(b) {
                    if self.has(a, b) && a.loops.is_in(head, yes) && a.loops.is_in(head, no) {
                        return true;
                    }
                }
            }
        }
        false
    }

    /// Whether the block, which ends in a jump inside the loop, is an arm that branches share.
    fn is_shared_arm(&self, f: &Func, a: &Analyses, b: Label, head: Label, to: Label) -> bool
        requires {
            Good f.now
            × Analyzed a.now f.now
            × InOrder a.now.graph b.id
            × InOrder a.now.graph head.id
        }
    {
        let sharers = a.graph.npreds(b);
        self.has(a, b)
            && 2 <= sharers
            && sharers <= MAX_SHARERS
            && f.blocks[b.id as usize].insts.len <= MAX_ARM_ROWS
            && self.stays_short(f, a, b, head, sharers)
            && to.id != head.id
            && !runs_always(a, head, b)
    }

    /// Whether the loop's rows stay in bounds with a copy of the arm for each sharer but the first.
    fn stays_short(&self, f: &Func, a: &Analyses, b: Label, head: Label, sharers: u32) -> bool
        requires {
            Good f.now
            × Analyzed a.now f.now
            × InOrder a.now.graph b.id
            × InOrder a.now.graph head.id
        }
    {
        let rows = f.blocks[b.id as usize].insts.len;
        let after = self.loops[head.id as usize]
            .rows
            .saturating_add(rows.saturating_mul(sharers));
        after <= MAX_ROWS.saturating_add(rows)
    }

    /// Proposes a copy of each arm that several branches share, for each but the first.
    pub fn part_arms(&self, f: &Func, a: &Analyses, copies: &mut Copies)
        requires { Good f.now × Analyzed a.now f.now }
        ensures { OnlyListed copies.old copies.new }
    {
        copies.count = 0;
        for i in 0..a.graph.norder {
            let b = a.graph.order[i];
            let Within::Loop { head } = a.loops.innermost(b) else {
                continue;
            };
            let Term::Jump { to } = f.blocks[b.id as usize].term else {
                continue;
            };
            if self.is_shared_arm(f, a, b, head, to) {
                for k in 1..a.graph.npreds(b) {
                    if copies.count < COPIES {
                        let from = a.graph.pred(b, k);
                        copies.list[copies.count] = Copied {
                            from,
                            to: b,
                            blocks: 1,
                        };
                        copies.count += 1;
                    }
                }
            }
        }
    }

    /// Marks the arms that work on `f32` of the loops that `vector` may take. Returns whether there
    /// are any.
    pub fn mark_singles(&self, f: &Func, a: &Analyses, marks: &mut [bool; BLOCKS]) -> bool
        requires { Good f.now × Analyzed a.now f.now }
    {
        let mut any = false;
        for i in 0..a.graph.norder {
            let b = a.graph.order[i];
            let Within::Loop { head } = a.loops.innermost(b) else {
                continue;
            };
            if self.has(a, b) && !runs_always(a, head, b) && has_single(f, b) {
                marks[b.id as usize] = true;
                any = true;
            }
        }
        any
    }

    /// Whether the block is in a loop that is not ruled out.
    fn may_suit(&self, a: &Analyses, b: Label) -> bool
        requires { b.id < BLOCKS }
    {
        match a.loops.innermost(b) {
            Within::Loop { head } => self.loops[head.id as usize % BLOCKS].suits,
            Within::None => false,
        }
    }

    /// Whether the block is in a loop that `vector` may take.
    pub fn has(&self, a: &Analyses, b: Label) -> bool
        requires { Seen a.now × InOrder a.now.graph b.id }
    {
        let Within::Loop { head } = a.loops.innermost(b) else {
            return false;
        };
        let t = self.loops[head.id as usize];
        t.is_small() && (!t.is_wide || t.rows <= MAX_WIDE_ROWS)
    }
}
