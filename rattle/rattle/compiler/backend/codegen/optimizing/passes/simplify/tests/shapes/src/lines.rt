// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Short spellings for Mid written by hand, and what a test counts in the result.

use ids::{Class, Label};
use machine::{Size, Width};
use mid::{Addr, BLOCKS, Base, BinOp, Cond, Func, Index, Inst, Operand, Reg, Term, Test};
use mid_flow::dom::Dom;
use mid_flow::graph::Graph;
use mid_flow::loops::{Loops, Within};
use mid_func::build;
use mid_func::operand::reg;
use mid_func::regs::{edge, edges};

/// Starts the entry of a function of `params` words, the registers from 0 on.
pub fn open(f: &mut Func, params: usize) -> Label {
    build::clear(f);
    for _ in 0..params {
        let param = build::fresh(f, Class::Int);
        build::push_result(f, param);
    }
    f.params = support::run::from(0, params);
    let entry = build::label(f);
    build::start(f, entry);
    entry
}

pub fn local(f: &mut Func) -> Reg {
    build::fresh(f, Class::Int)
}

pub fn set(f: &mut Func, dst: Reg, src: Operand) {
    build::push(f, Inst::Move { dst, src });
}

pub fn bin(f: &mut Func, op: BinOp, dst: Reg, lhs: Operand, rhs: Operand) {
    let s = Size::S64;
    build::push(
        f,
        Inst::Bin {
            op,
            s,
            dst,
            lhs,
            rhs,
        },
    );
}

pub fn at(base: Reg, disp: i32) -> Addr {
    Addr {
        base: Base::Reg { reg: base },
        index: Index::None,
        disp,
    }
}

pub fn load(f: &mut Func, w: Width, dst: Reg, addr: Addr) {
    build::push(f, Inst::Load { w, dst, addr });
}

pub fn store(f: &mut Func, w: Width, addr: Addr, src: Operand) {
    build::push(f, Inst::Store { w, addr, src });
}

pub fn copy(f: &mut Func, dst: Addr, src: Addr, len: u32) {
    let apart = false;
    build::push(
        f,
        Inst::Copy {
            dst,
            src,
            len,
            apart,
        },
    );
}

pub fn words(cond: Cond, lhs: Reg, rhs: Operand) -> Test {
    let w = Width::W64;
    let lhs = reg(lhs);
    Test::Int { cond, w, lhs, rhs }
}

pub fn branch(f: &mut Func, from: Label, test: Test, yes: Label, no: Label) {
    build::end(f, from, Term::Branch { test, yes, no });
}

pub fn jump(f: &mut Func, from: Label, to: Label) {
    build::end(f, from, Term::Jump { to });
}

/// Ends the block with a return of the value.
pub fn give(f: &mut Func, from: Label, value: Operand) {
    let first = f.noperands;
    build::push_operand(f, value);
    let values = support::run::from(first, first + 1);
    build::end(f, from, Term::Return { values });
}

/// Ends the block with a return of nothing.
pub fn done(f: &mut Func, from: Label) {
    let values = support::run::from(0, 0);
    build::end(f, from, Term::Return { values });
}

const ON_THE_WAY: u8 = 1;

const PASSED: u8 = 2;

const HEAD: u8 = 4;

fn mark_heads(f: &Func, b: Label, marks: &mut [u8; BLOCKS]) {
    let (yes, no) = match f.blocks[b.id as usize].term {
        Term::Jump { to } => (to, to),
        Term::Branch { yes, no, .. } => (yes, no),
        _ => return,
    };
    marks[b.id as usize] |= ON_THE_WAY;
    for to in [yes, no] {
        let at = to.id as usize;
        if marks[at] & ON_THE_WAY != 0 {
            marks[at] |= HEAD;
        } else if marks[at] & PASSED == 0 {
            mark_heads(f, to, marks);
        }
    }
    marks[b.id as usize] = marks[b.id as usize] & HEAD | PASSED;
}

/// How many blocks an edge leads back to.
pub fn loops(f: &Func) -> u32 {
    let mut marks = [0; BLOCKS];
    mark_heads(f, Label { id: 0 }, &mut marks);
    let mut count = 0;
    for b in 0..f.nblocks {
        count += (marks[b] & HEAD != 0) as u32;
    }
    count
}

/// Whether each edge that goes back in the order goes to a block that dominates its source, so that
/// no cycle has two entries.
pub fn is_reducible(f: &Func, g: &mut Graph, d: &mut Dom) -> bool {
    g.fill(f);
    d.fill(g);
    for i in 0..g.norder {
        let from = g.order[i];
        let term = &f.blocks[from.id as usize].term;
        for nth in 0..edges(term) {
            let to = edge(f, term, nth);
            if g.rank[to.id as usize] as usize <= i && !d.dominates(to, from) {
                return false;
            }
        }
    }
    true
}

/// How many stores stand before the last load.
pub fn stores_before_loads(f: &Func) -> u32 {
    let (mut stores, mut before) = (0, 0);
    for k in 0..f.ninsts {
        match f.insts[k] {
            Inst::Store { .. } => stores += 1,
            Inst::Load { .. } => before = stores,
            _ => {}
        }
    }
    before
}

/// How many branches compare with the number, and whether the entry is one of them.
pub fn tests_of(f: &Func, bits: u64) -> (u32, bool) {
    let mut count = 0;
    let mut at_entry = false;
    for b in 0..f.nblocks {
        if let Term::Branch {
            test:
                Test::Int {
                    rhs: Operand::Imm { bits: number },
                    ..
                },
            ..
        } = f.blocks[b].term
        {
            if number == bits {
                count += 1;
                at_entry |= b == 0;
            }
        }
    }
    (count, at_entry)
}

pub fn switches(f: &Func) -> u32 {
    let mut count = 0;
    for b in 0..f.nblocks {
        if let Term::Switch { .. } = f.blocks[b].term {
            count += 1;
        }
    }
    count
}

pub fn branches(f: &Func) -> u32 {
    let mut count = 0;
    for b in 0..f.nblocks {
        if let Term::Branch { .. } = f.blocks[b].term {
            count += 1;
        }
    }
    count
}

/// How many rows load a word of that width, and how many load any narrower one.
pub fn loads(f: &Func, width: Width) -> (u32, u32) {
    let mut counts = (0, 0);
    for k in 0..f.ninsts {
        if let Inst::Load { w, .. } = f.insts[k] {
            if w == width {
                counts.0 += 1;
            } else {
                counts.1 += 1;
            }
        }
    }
    counts
}

/// How many rows of a loop load at this distance from their base.
pub fn loop_loads(f: &Func, g: &mut Graph, d: &mut Dom, l: &mut Loops, disp: i32) -> u32 {
    g.fill(f);
    d.fill(g);
    l.fill(g, d);
    let mut count = 0;
    for i in 0..g.norder {
        let b = g.order[i];
        if let Within::Loop { .. } = l.innermost(b) {
            let insts = f.blocks[b.id as usize].insts;
            for k in insts.first..insts.first + insts.len {
                if let Inst::Load { addr, .. } = f.insts[k as usize] {
                    count += (addr.disp == disp) as u32;
                }
            }
        }
    }
    count
}

/// How many rows store a word of that width.
pub fn stores(f: &Func, width: Width) -> u32 {
    let mut count = 0;
    for k in 0..f.ninsts {
        if let Inst::Store { w, .. } = f.insts[k] {
            if w == width {
                count += 1;
            }
        }
    }
    count
}

pub fn copies(f: &Func) -> u32 {
    let mut count = 0;
    for k in 0..f.ninsts {
        if let Inst::Copy { .. } = f.insts[k] {
            count += 1;
        }
    }
    count
}

pub fn selects(f: &Func) -> u32 {
    let mut count = 0;
    for k in 0..f.ninsts {
        if let Inst::Select { .. } = f.insts[k] {
            count += 1;
        }
    }
    count
}

/// Whether a row stores the number.
pub fn stores_number(f: &Func, bits: u64) -> bool {
    for k in 0..f.ninsts {
        if let Inst::Store {
            src: Operand::Imm { bits: stored },
            ..
        } = f.insts[k]
        {
            if stored == bits {
                return true;
            }
        }
    }
    false
}
