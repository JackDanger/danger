// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Moves the step of a counter down past the lines that read its old value. The old value and the
//! new one then share a register, and the move at the end of the turn goes.

ghost { from Rattle.mid.specs.Grown use RowsGrew, Sized };
ghost { from Rattle.mid.specs.TheConstants use BLOCKS, REGS };
ghost { from Rattle.mid_func.specs.Filled use Room as Room_ };
ghost { from Rattle.simplify.specs.Kept use Good };
ghost { from Rattle.simplify.specs.Checks.Sinking use Numbered };
ghost { from Rattle.simplify.specs.TheConstants use sink-LINES as LINES };

use crate::analyses::Analyses;
use crate::edit;
use crate::edit::Written;
use crate::motion::hoist::has_call;
use crate::sink::delay::rows::{read_by_row, written};
use crate::sink::{
    EMPTY, LINES, Plan, Set, WORDS, add, copy_row, dominates, has, includes, parent, remove,
};
use crate::ssa::roles::{Role, Roles};
use ids::{Class, Label, Run};
use mid::{Addr, BLOCKS, Base, BinOp, Func, INSTS, Index, Inst, Operand, REGS, Reg};
use mid_flow::loops::Within;
use mid_func::build;
use mid_func::regs::{Regs, reads, term_reads};
use support::run;

/// A step that would stand in more blocks than this stays.
const MAX_PLACES: u32 = 4;

/// Loops are searched from this depth outwards, so that the inner ones find room in the plan.
const MAX_DEPTH: u8 = 8;

/// The class of the register that the row writes, or `Int` if it writes none or several.
fn class_written(f: &Func, row: usize) -> Class
    requires { Good f.now × (row < f.now.ninsts) }
{
    match written(f, row) {
        Some(dst) => f.classes[dst],
        None => Class::Int,
    }
}

#[derive(Drop)]
pub struct Tables {
    /// The phi register of a loop's head from which the register is moved, and the one to which it
    /// is.
    pub taken: [Option<Reg>; REGS],
    pub given: [Option<Reg>; REGS],
    /// The number of the step that reads the register, or `LINES` and up for none.
    pub readers: [u32; REGS],
    /// For each step: its block, how many blocks it would stand in, and the first row of the block
    /// in hand that lies past the reads of the old value.
    pub homes: [Label; LINES],
    pub places: [u32; LINES],
    pub past: [u32; LINES],
    /// The steps that move, and those whose old value their block's end or a later block reads.
    pub moving: Set,
    pub far: Set,
    /// A block of the loop with this head calls, and lies in no loop within it.
    pub calls: [bool; BLOCKS],
    /// For each block: the steps whose new value it reads, those that come to stand in it, those
    /// that stand in it or above, and those that leave it.
    pub read: [Set; BLOCKS],
    pub taken_in: [Set; BLOCKS],
    pub done: [Set; BLOCKS],
    pub left: [Set; BLOCKS],
}

/// A line that adds a number to `old`.
#[derive(Clone, Copy)]
struct Step {
    new: Reg,
    old: Reg,
}

fn step_of(inst: &Inst) -> Option<Step> {
    match *inst {
        Inst::Bin {
            op: BinOp::Add,
            dst,
            lhs: Operand::Reg { reg },
            rhs: Operand::Imm { .. },
            ..
        }
        | Inst::Lea {
            dst,
            addr: Addr {
                base: Base::Reg { reg },
                index: Index::None,
                ..
            },
        } => Some(Step { new: dst, old: reg }),
        _ => None,
    }
}

fn at(reg: Reg) -> usize
    ensures { result < REGS }
{
    reg.id as usize % REGS
}

fn row_of(b: Label) -> usize
    ensures { result < BLOCKS }
{
    b.id as usize % BLOCKS
}

/// The head of the loop round which the phi register goes.
fn head_of(a: &Analyses, roles: &Roles, phi: Reg) -> Option<Label> {
    let Role::Phi { block, .. } = roles.of[at(phi)] else {
        return None;
    };
    if a.loops.is_head[row_of(block)] {
        Some(block)
    } else {
        None
    }
}

fn depth(a: &Analyses, b: Label) -> u8 {
    a.loops.depth[row_of(b)]
}

fn is_within(a: &Analyses, b: Label, head: Label) -> bool {
    let block = Label {
        id: b.id % BLOCKS as u32,
    };
    match a.loops.innermost(block) {
        Within::Loop { head: own } => own.id == head.id,
        Within::None => false,
    }
}

/// Whether the loop round `b`, if there is one, begins above `home`.
fn holds_both(a: &Analyses, b: Label, home: Label) -> bool {
    let block = Label {
        id: b.id % BLOCKS as u32,
    };
    match a.loops.innermost(block) {
        Within::Loop { head } => dominates(a, head, home),
        Within::None => true,
    }
}

/// The number that the table gives the register, if it gives one.
fn number(numbers: &[u32; REGS], reg: Reg) -> Option<usize>
    ensures { Numbered result }
{
    let k = numbers[at(reg)] as usize;
    if k < LINES { Some(k) } else { None }
}

fn is_empty(set: &Set) -> bool {
    includes(&EMPTY, set)
}

fn moves(plan: &Plan, inst: &Inst) -> bool {
    match edit::written_by(inst) {
        Written::One { dst } => number(&plan.numbers, dst).is_some(),
        Written::None | Written::Many { .. } => false,
    }
}

impl Tables {
    fn reset(&mut self, f: &Func, plan: &mut Plan)
        requires { Good f.now }
    {
        for r in 0..f.nregs {
            self.taken[r] = None;
            self.given[r] = None;
            self.readers[r] = LINES as u32;
            plan.numbers[r] = LINES as u32;
        }
        for b in 0..f.nblocks {
            self.read[b] = EMPTY;
            self.taken_in[b] = EMPTY;
            self.left[b] = EMPTY;
            self.calls[b] = false;
            plan.stale[b] = [u64::MAX; WORDS];
            plan.owed[b] = EMPTY;
        }
        self.moving = EMPTY;
        self.far = EMPTY;
        plan.len = 0;
    }

    /// A move from outside the loop of `dst`, as on the way into a later loop, does not count as
    /// given.
    fn note_move(&mut self, a: &Analyses, roles: &Roles, b: Label, inst: &Inst) {
        let Inst::Move {
            dst,
            src: Operand::Reg { reg },
        } = *inst
        else {
            return;
        };
        if head_of(a, roles, reg).is_some() {
            self.taken[at(dst)] = Some(reg);
        }
        if let Some(head) = head_of(a, roles, dst) {
            if is_within(a, b, head) {
                self.given[at(reg)] = Some(dst);
            }
        }
    }

    /// Whether the step takes its old value from a phi register of the loop round `b`, and gives
    /// the new one back to it.
    fn goes_round(&self, a: &Analyses, roles: &Roles, b: Label, step: Step) -> bool {
        let (Some(from), Some(to)) = (self.taken[at(step.old)], self.given[at(step.new)]) else {
            return false;
        };
        let Some(head) = head_of(a, roles, from) else {
            return false;
        };
        from.id == to.id && is_within(a, b, head)
    }

    fn list_row(
        &mut self,
        f: &Func,
        a: &Analyses,
        roles: &Roles,
        plan: &mut Plan,
        b: Label,
        row: u32,
    ) {
        let Some(step) = step_of(&f.insts[row as usize % INSTS]) else {
            return;
        };
        let k = plan.len;
        if k < LINES
            && number(&self.readers, step.old).is_none()
            && self.goes_round(a, roles, b, step)
        {
            plan.rows[k] = row;
            plan.numbers[at(step.new)] = k as u32;
            plan.len = k + 1;
            self.readers[at(step.old)] = k as u32;
            self.homes[k] = b;
            self.places[k] = 0;
        }
    }

    /// Numbers the steps in the blocks at this depth of loops, but for the entry.
    fn list(&mut self, f: &Func, a: &Analyses, roles: &Roles, plan: &mut Plan, level: u8)
        requires { Good f.now }
    {
        for b in 1..f.nblocks {
            let block = Label { id: b as u32 };
            if a.graph.reached[b] && depth(a, block).min(MAX_DEPTH) == level {
                let insts = f.blocks[b].insts;
                for row in insts.first..insts.first + insts.len {
                    self.list_row(f, a, roles, plan, block, row);
                }
            }
        }
    }

    /// Whether row `row` of `b` runs after step `k` in the same turn.
    fn follows(&self, a: &Analyses, plan: &Plan, k: usize, b: Label, row: u32) -> bool
        requires { k < LINES }
    {
        let home = self.homes[k];
        if home.id == b.id {
            row > plan.rows[k]
        } else {
            dominates(a, home, b) && depth(a, b) >= depth(a, home)
        }
    }

    /// The row reads `list`. A step moves only if its old value is read after it.
    fn note_read(&mut self, a: &Analyses, plan: &Plan, b: Label, row: u32, list: &Regs)
        requires { Room_ list.now }
    {
        for j in 0..list.len {
            let reg = list.regs[j];
            if let Some(k) = number(&plan.numbers, reg) {
                add(&mut self.read[row_of(b)], k);
            }
            if let Some(k) = number(&self.readers, reg) {
                if self.follows(a, plan, k, b, row) {
                    add(&mut self.moving, k);
                    if self.homes[k].id != b.id || row == u32::MAX {
                        add(&mut self.far, k);
                    }
                }
            }
        }
    }

    fn note_reads(&mut self, f: &Func, a: &Analyses, plan: &Plan, b: Label, list: &mut Regs)
        requires { Good f.now × Room_ list.old × (b.id < f.now.nblocks) }
        ensures { Room_ list.new }
    {
        let block = &f.blocks[b.id as usize];
        for row in block.insts.first..block.insts.first + block.insts.len {
            reads(f, &f.insts[row as usize], list);
            self.note_read(a, plan, b, row, list);
        }
        term_reads(f, &block.term, list);
        self.note_read(a, plan, b, u32::MAX, list);
    }

    fn note_call(&mut self, f: &Func, a: &Analyses, b: Label) {
        let block = Label {
            id: b.id % BLOCKS as u32,
        };
        let insts = f.blocks[row_of(b)].insts;
        if let Within::Loop { head } = a.loops.innermost(block) {
            self.calls[row_of(head)] |= run::within(insts, INSTS) && has_call(f, insts);
        }
    }

    /// A step of a loop that calls stays in its block where the reads of its old value end there,
    /// as if the block read the new value. Such a counter is often in a slot, and a load just after
    /// the store waits for it.
    fn keep_near(&mut self, a: &Analyses) {
        for k in 0..LINES {
            let home = Label {
                id: self.homes[k].id % BLOCKS as u32,
            };
            if has(&self.moving, k) && !has(&self.far, k) {
                if let Within::Loop { head } = a.loops.innermost(home) {
                    if self.calls[row_of(head)] {
                        add(&mut self.read[row_of(home)], k);
                    }
                }
            }
        }
    }

    /// A step comes to stand in each block that reads its new value with no such block above.
    fn lay(&mut self, a: &Analyses, plan: &mut Plan) {
        self.done[0] = EMPTY;
        for i in 1..a.graph.norder {
            let block = a.graph.order[i % BLOCKS];
            let (b, above) = (row_of(block), row_of(parent(a, block)));
            for w in 0..WORDS {
                let before = self.done[above][w];
                self.taken_in[b][w] = self.read[b][w] & self.moving[w] & !before;
                self.done[b][w] = before | self.taken_in[b][w];
                plan.stale[b][w] = !before;
                plan.owed[b][w] = plan.owed[above][w] | self.left[above][w];
            }
        }
    }

    /// The check follows the edges of blocks that are not reached too, so these hand on all that
    /// is owed.
    fn excuse_unreached(&self, f: &Func, a: &Analyses, plan: &mut Plan)
        requires { Good f.now }
    {
        for b in 0..f.nblocks {
            if !a.graph.reached[b] {
                plan.stale[b] = EMPTY;
                plan.owed[b] = self.moving;
            }
        }
    }

    /// A place in a loop that does not hold the step counts as too many.
    fn count_places(&mut self, f: &Func, a: &Analyses)
        requires { Good f.now }
    {
        for b in 0..f.nblocks {
            if is_empty(&self.taken_in[b]) {
                continue;
            }
            for k in 0..LINES {
                if has(&self.taken_in[b], k) {
                    let is_held = holds_both(a, Label { id: b as u32 }, self.homes[k]);
                    let more = if is_held { 1 } else { MAX_PLACES + 1 };
                    self.places[k] = self.places[k].saturating_add(more);
                }
            }
        }
    }

    /// Keeps the steps with few places, and returns whether any is left.
    fn choose(&mut self, f: &Func, plan: &mut Plan) -> bool {
        let mut any = false;
        for k in 0..LINES {
            if has(&self.moving, k) && self.places[k] <= MAX_PLACES {
                add(&mut self.left[row_of(self.homes[k])], k);
                any = true;
            } else if k < plan.len {
                remove(&mut self.moving, k);
                if let Some(step) = step_of(&f.insts[plan.rows[k] as usize % INSTS]) {
                    plan.numbers[at(step.new)] = LINES as u32;
                }
            }
        }
        any
    }

    /// The old values among `list` are read until `past`.
    fn note_old(&mut self, list: &Regs, past: u32)
        requires { Room_ list.now }
    {
        for j in 0..list.len {
            if let Some(k) = number(&self.readers, list.regs[j]) {
                self.past[k] = past;
            }
        }
    }

    fn note_past(&mut self, f: &Func, b: Label, list: &mut Regs)
        requires { Good f.now × Room_ list.old × (b.id < f.now.nblocks) }
        ensures { Room_ list.new }
    {
        let block = &f.blocks[b.id as usize];
        self.past = [0; LINES];
        for row in block.insts.first..block.insts.first + block.insts.len {
            reads(f, &f.insts[row as usize], list);
            self.note_old(list, row + 1);
        }
        term_reads(f, &block.term, list);
        self.note_old(list, u32::MAX);
    }

    /// Writes the steps that are due before `row`, which reads `list`.
    fn write_due(&self, f: &Func, out: &mut Func, plan: &Plan, due: &mut Set, row: u32, list: &Regs)
        requires { Sized out.old × Room_ list.now }
        ensures { Sized out.new × RowsGrew out.old out.new }
    {
        let mut asked = EMPTY;
        for j in 0..list.len {
            if let Some(k) = number(&plan.numbers, list.regs[j]) {
                add(&mut asked, k);
            }
        }
        for k in 0..LINES {
            if has(due, k) && (has(&asked, k) || self.past[k] <= row) {
                remove(due, k);
                build::push(out, f.insts[plan.rows[k] as usize % INSTS]);
            }
        }
    }

    /// Writes the steps that are due before the first of the rows, which end the block. None comes
    /// between the halves of a vector: the low half's row takes what the next one asks for.
    fn write_before(
        &self,
        f: &Func,
        out: &mut Func,
        plan: &Plan,
        due: &mut Set,
        rows: Run,
        list: &mut Regs,
    )
        requires {
            Good f.now
            × (rows.first + rows.len ≤ f.now.ninsts)
            × (0 < rows.len)
            × Sized out.old
            × Room_ list.old
        }
        ensures { Sized out.new × RowsGrew out.old out.new × Room_ list.new }
    {
        let row = rows.first as usize;
        let class = class_written(f, row);
        let past = if class == Class::High { 0 } else { rows.first };
        read_by_row(f, row, list);
        self.write_due(f, out, plan, due, past, list);
        if class == Class::Low && rows.len > 1 {
            read_by_row(f, row + 1, list);
            self.write_due(f, out, plan, due, past, list);
        }
    }

    fn rebuild(&mut self, f: &Func, out: &mut Func, plan: &Plan, b: Label, list: &mut Regs)
        requires { Good f.now × Sized out.old × (b.id < f.now.nblocks) × Room_ list.old }
        ensures { Sized out.new × Room_ list.new }
    {
        build::start(out, b);
        let block = &f.blocks[b.id as usize];
        let mut due = self.taken_in[b.id as usize];
        if !is_empty(&due) {
            self.note_past(f, b, list);
        }
        for row in block.insts.first..block.insts.first + block.insts.len {
            let inst = &f.insts[row as usize];
            if !is_empty(&due) {
                let end = block.insts.first + block.insts.len;
                self.write_before(
                    f,
                    out,
                    plan,
                    &mut due,
                    run::from(row as usize, end as usize),
                    list,
                );
            }
            if !moves(plan, inst) {
                copy_row(f, out, row);
            }
        }
        if !is_empty(&due) {
            self.write_due(f, out, plan, &mut due, u32::MAX, list);
        }
        let term = edit::copy_term(f, out, block.term);
        build::end(out, b, term);
    }

    fn search(&mut self, f: &Func, a: &Analyses, roles: &Roles, plan: &mut Plan) -> bool
        requires { Good f.now }
    {
        self.reset(f, plan);
        for b in 0..f.nblocks {
            let insts = f.blocks[b].insts;
            for k in 0..insts.len as usize {
                let inst = &f.insts[(insts.first as usize + k) % INSTS];
                self.note_move(a, roles, Label { id: b as u32 }, inst);
            }
        }
        for level in 0..MAX_DEPTH {
            self.list(f, a, roles, plan, MAX_DEPTH - level);
        }
        if plan.len == 0 {
            return false;
        }
        let mut list = Regs::new();
        for b in 0..f.nblocks {
            if a.graph.reached[b] {
                self.note_reads(f, a, plan, Label { id: b as u32 }, &mut list);
                self.note_call(f, a, Label { id: b as u32 });
            }
        }
        self.keep_near(a);
        self.lay(a, plan);
        self.count_places(f, a);
        if !self.choose(f, plan) {
            return false;
        }
        self.lay(a, plan);
        self.excuse_unreached(f, a, plan);
        true
    }
}

/// Writes the result to `spare` and what `check` reads to `plan`, and returns whether a step moved.
/// The search expects SSA form, and a step that stands in several blocks leaves it.
pub fn sink(
    f: &Func,
    spare: &mut Func,
    a: &Analyses,
    roles: &Roles,
    t: &mut Tables,
    plan: &mut Plan,
) -> bool
    requires { Good f.now × Sized spare.old }
    ensures { Sized spare.new }
{
    if !t.search(f, a, roles, plan) {
        return false;
    }
    edit::begin(f, spare);
    edit::name_blocks(f, spare);
    let mut list = Regs::new();
    for b in 0..f.nblocks {
        t.rebuild(f, spare, plan, Label { id: b as u32 }, &mut list);
    }
    true
}
