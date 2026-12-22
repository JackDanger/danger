// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The two steps that make the blocks of a group twins.

ghost { from Rattle.equation_func.specs.Views use entry_rows };
ghost { from Rattle.mid.specs.Grown use RowsGrew, Sized };
ghost { from Rattle.mid.specs.TheConstants use BLOCKS };
ghost { from Rattle.simplify.specs.Kept use Good };

use crate::branches::ends::shape::{LINES, Line, Shape, WORDS, Word};
use crate::branches::ends::{GROUPS, Group, Tables};
use crate::edit;
use check_reshape::Origin;
use equation_func::Tables as Equations;
use ids::{Class, FnId, Label};
use mid::{Addr, BLOCKS, Base, Func, Index, Inst, Operand, REGS, Reg, Term};
use mid_func::build;
use mid_func::operand::{imm, reg};
use support::run;

/// In `out`, a copy of the function, puts an empty block in the place of each.
pub fn step_back(out: &mut Func, origins: &mut [Origin], t: &mut Tables)
    requires { Sized out.old × (length origins.old ≡ BLOCKS) }
    ensures { Sized out.new × (length origins.new ≡ BLOCKS) }
{
    for b in 0..t.nblocks.min(BLOCKS) {
        if t.group_at(b).is_none() {
            continue;
        }
        let to = build::label(out);
        let block = Label { id: b as u32 };
        out.blocks[to.id as usize] = out.blocks[b];
        out.blocks[b].insts.len = 0;
        out.blocks[b].term = Term::Jump { to };
        origins[to.id as usize] = Origin::From { block };
        origins[b] = Origin::Inserted;
        t.behind[b] = to;
    }
}

impl Group {
    fn made_reg(&self, by: u32) -> Reg {
        Reg {
            id: self.regs.id.saturating_add(by),
        }
    }

    fn number_reg(&self, nth: usize) -> Reg {
        self.made_reg((LINES + nth % WORDS) as u32)
    }

    fn operand(&self, shape: &Shape, nth: usize) -> Operand {
        let word = shape.words[nth % WORDS];
        match word {
            Word::Made { by } => reg(self.made_reg(by)),
            Word::Outer { reg: outer } => reg(outer),
            Word::Number { .. } if self.changes[nth % WORDS] != 0 => reg(self.number_reg(nth)),
            Word::Number { bits } => imm(bits),
        }
    }
}

fn take_registers(out: &mut Func) -> Reg
    requires { Sized out.old }
    ensures { Sized out.new }
{
    let first = build::fresh(out, Class::Int);
    for counter in 1..LINES + WORDS {
        build::fresh(out, Class::Int);
    }
    first
}

/// The place of the greatest count.
fn most(counts: &[u32; WORDS]) -> usize {
    let mut best = 0;
    for k in 1..WORDS {
        if counts[k] > counts[best % WORDS] {
            best = k;
        }
    }
    best
}

/// The numbers that change most often come first, so that neighbors end alike.
fn set_numbers(out: &mut Func, group: &Group, shape: &Shape)
    requires { Sized out.old }
    ensures { Sized out.new × RowsGrew out.old out.new }
{
    let mut left = group.changes;
    for counter in 0..WORDS {
        let nth = most(&left) % WORDS;
        if left[nth] == 0 {
            return;
        }
        left[nth] = 0;
        let dst = group.number_reg(nth);
        let src = imm(shape.words[nth].bits());
        build::push(out, Inst::Move { dst, src });
    }
}

fn in_area(disp: i32) -> Addr {
    Addr {
        base: Base::Area,
        index: Index::None,
        disp,
    }
}

/// The call reads the words from the `from`th on.
fn write_call(out: &mut Func, group: &Group, shape: &Shape, callee: FnId, from: usize)
    requires { Sized out.old }
    ensures { Sized out.new × RowsGrew out.old out.new }
{
    let first = out.noperands;
    for nth in from..shape.nwords {
        build::push_operand(out, group.operand(shape, nth));
    }
    let call = Inst::Call {
        callee,
        args: run::from(first, out.noperands),
        results: run::EMPTY,
    };
    build::push(out, call);
}

fn write_lines(out: &mut Func, group: &Group, shape: &Shape)
    requires { Sized out.old }
    ensures { Sized out.new × RowsGrew out.old out.new }
{
    let mut stores = 0usize;
    for k in 0..shape.nlines.min(LINES) {
        let dst = group.made_reg(k as u32);
        match shape.lines[k] {
            Line::Symbol { at } => build::push(out, Inst::Address { dst, at }),
            Line::Local { disp } => {
                let addr = in_area(disp);
                build::push(out, Inst::Lea { dst, addr });
            }
            Line::Store { w, disp } => {
                let (addr, src) = (in_area(disp), group.operand(shape, stores));
                build::push(out, Inst::Store { w, addr, src });
                stores = stores.saturating_add(1);
            }
            Line::Call { callee } => write_call(out, group, shape, callee, stores),
        }
    }
}

fn propose_numbers(eq: &mut Equations, group: &Group, shape: &Shape, b: Label)
    requires { (b.id < BLOCKS) × (eq.old.entries.len ≤ entry_rows) }
    ensures { (eq.new.entries.len ≤ entry_rows) × (eq.new.state ≡ eq.old.state) }
{
    check_rename::open(eq, b);
    for nth in 0..WORDS {
        if group.changes[nth] != 0 {
            check_rename::propose_number(eq, b, group.number_reg(nth), shape.words[nth].bits());
        }
    }
}

/// Proposes that each register which crosses blocks keeps its name. False if there was no room.
fn propose_names(f: &Func, t: &Tables, eq: &mut Equations) -> bool
    requires { Sized f.now }
    ensures { (eq.new.entries ≡ eq.old.entries) × (eq.new.state ≡ eq.old.state) }
{
    for r in 0..f.nregs {
        let same = Reg { id: r as u32 };
        if t.crosses[r % REGS] && !check_rename::propose_steady(eq, same, same) {
            return false;
        }
    }
    true
}

/// Writes the block that sets the numbers, and the one behind it.
fn write_pair(out: &mut Func, group: &Group, shape: &Shape, block: Label, behind: Label)
    requires { Sized out.old × (block.id < BLOCKS) × (behind.id < BLOCKS) }
    ensures { Sized out.new }
{
    build::start(out, block);
    set_numbers(out, group, shape);
    build::end(out, block, Term::Jump { to: behind });
    build::start(out, behind);
    write_lines(out, group, shape);
    build::end(out, behind, Term::Stuck);
}

fn write_block(f: &Func, out: &mut Func, t: &Tables, eq: &mut Equations, block: Label)
    requires {
        Good f.now × Sized out.old × (block.id < f.now.nblocks) × (eq.old.entries.len ≤ entry_rows)
    }
    ensures { Sized out.new × (eq.new.entries.len ≤ entry_rows) × (eq.new.state ≡ eq.old.state) }
{
    let b = block.id as usize;
    if let Some(group) = t.group_at(b) {
        let behind = Label {
            id: t.behind[b].id % BLOCKS as u32,
        };
        if let Some(shape) = Shape::of(f, &t.crosses, behind.id as usize) {
            propose_numbers(eq, &group, &shape, behind);
            write_pair(out, &group, &shape, block, behind);
            return;
        }
    }
    build::start(out, block);
    edit::copy_insts(f, out, f.blocks[b].insts);
    let term = edit::copy_term(f, out, f.blocks[b].term);
    build::end(out, block, term);
}

/// Writes `f` to `out` with the numbers set in the empty blocks, and proposes the equations
/// between the two. Returns whether it wrote `out`.
pub fn move_numbers(f: &Func, out: &mut Func, t: &mut Tables, eq: &mut Equations) -> bool
    requires { Good f.now × Sized out.old }
    ensures { Sized out.new × (eq.new.state ≡ eq.old.state) }
{
    check_rename::begin(eq, f.nblocks);
    if !propose_names(f, t, eq) {
        return false;
    }
    edit::begin(f, out);
    edit::name_blocks(f, out);
    for g in 0..t.ngroups.min(GROUPS) {
        if t.groups[g].pays() {
            t.groups[g].regs = take_registers(out);
        }
    }
    for b in 0..t.nblocks.min(f.nblocks) {
        write_block(f, out, t, eq, Label { id: b as u32 });
    }
    true
}
