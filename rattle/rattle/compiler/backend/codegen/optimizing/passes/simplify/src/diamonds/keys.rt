// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The search for the place of the least item, where the item points to its key as a string does.

ghost { from Rattle.mid_flow.types use graph-Graph as Graph };
ghost { from Rattle.simplify.specs.Flattening use Shaped };
ghost { from Rattle.simplify.specs.Kept use Good };

use crate::blocks::rows_of;
use crate::diamonds::picking::{is_taken, origin};
use crate::diamonds::{Diamond, chosen, predicted};
use crate::ssa::roles::Roles;
use ids::Label;
use mid::{BLOCKS, Base, Func, Inst, Operand, Reg, Test};
use mid_flow::graph::{EDGES, Graph};
use mid_flow::loops::{Loops, Within};
use mid_func::operand::reg;

const MAX_FOLLOWED: usize = 24;

/// The registers that come from a place.
#[derive(Clone, Copy)]
struct Followed {
    list: [u32; MAX_FOLLOWED],
    len: usize,
    /// The last two words that were loaded at the place itself.
    pointers: [u32; 2],
    /// Whether a line loads where one of those points.
    loads: bool,
}

impl Followed {
    fn has(&self, x: Operand) -> bool {
        let Operand::Reg { reg: r } = x else {
            return false;
        };
        for k in 0..self.len.min(MAX_FOLLOWED) {
            if self.list[k] == r.id {
                return true;
            }
        }
        false
    }

    /// What the line makes from one of them. A select's test doesn't count.
    fn made_by(&self, inst: Inst) -> Option<Reg> {
        let (dst, one, other) = match inst {
            Inst::Load { dst, addr, .. } => match addr.base {
                Base::Reg { reg: base } => (dst, reg(base), reg(base)),
                Base::Area => return None,
            },
            Inst::Un { dst, src, .. } | Inst::Zext { dst, src, .. } => (dst, reg(src), reg(src)),
            Inst::Bin { dst, lhs, rhs, .. } => (dst, lhs, rhs),
            Inst::Select { dst, yes, no, .. } => (dst, yes, no),
            _ => return None,
        };
        if self.has(one) || self.has(other) {
            Some(dst)
        } else {
            None
        }
    }

    fn note_load(&mut self, inst: Inst) {
        let Inst::Load { dst, addr, .. } = inst else {
            return;
        };
        let Base::Reg { reg: base } = addr.base else {
            return;
        };
        if base.id == self.list[0] {
            self.pointers = [dst.id, self.pointers[0]];
        } else {
            self.loads |= base.id == self.pointers[0] || base.id == self.pointers[1];
        }
    }

    fn add_block(&mut self, f: &Func, b: Label)
        requires { Good f.now }
    {
        let insts = rows_of(f, b);
        for row in insts.first..insts.first + insts.len {
            let inst = f.insts[row as usize];
            if let Some(made) = self.made_by(inst) {
                if self.len < MAX_FOLLOWED && !self.has(reg(made)) {
                    self.list[self.len] = made.id;
                    self.len += 1;
                    self.note_load(inst);
                }
            }
        }
    }
}

/// The block that leads to `b`, if it is the only one. Else `b` itself.
fn only_above(g: &Graph, b: Label) -> Label {
    let ways = g.preds[b.id as usize % BLOCKS];
    if ways.len == 1 {
        g.sources[ways.first as usize % EDGES]
    } else {
        b
    }
}

/// Whether one side alone comes from what the last blocks down to `b` load by way of `place`.
fn tests_key_at(f: &Func, g: &Graph, b: Label, test: Test, place: Reg) -> bool
    requires { Good f.now }
{
    let Test::Int { lhs, rhs, .. } = test else {
        return false;
    };
    let mut found = Followed {
        list: [place.id; MAX_FOLLOWED],
        len: 1,
        pointers: [place.id; 2],
        loads: false,
    };
    let above = only_above(g, b);
    found.add_block(f, only_above(g, above));
    found.add_block(f, above);
    found.add_block(f, b);
    found.loads && found.has(lhs) != found.has(rhs)
}

fn keeps(f: &Func, g: &Graph, d: &Diamond, head: Label, place: Reg, new: Reg) -> bool
    requires { Good f.now × ((g : Graph) × Shaped f.now g d.now) }
{
    is_taken(f, head, place)
        && predicted::source_before(f, rows_of(f, head), origin(f, d, new)).id != place.id
        && tests_key_at(f, g, d.from, d.test, place)
}

/// Whether the branch picks between the place that the last turn handed on and a new one. The place
/// seldom changes, and a select would make each turn wait for the last turn's loads.
pub fn keeps_place(f: &Func, g: &Graph, loops: &Loops, roles: &Roles, d: &Diamond) -> bool
    requires { Good f.now × ((g : Graph) × Shaped f.now g d.now) }
{
    let around = loops.parent_loop[d.from.id as usize];
    let Within::Loop { head } = around else {
        return false;
    };
    for k in 0..d.yes.inputs.len {
        let inst = f.insts[(d.yes.inputs.first + k) as usize];
        if let Inst::Select {
            yes: Operand::Reg { reg: one },
            no: Operand::Reg { reg: other },
            ..
        } = chosen(f, roles, d, inst)
        {
            if keeps(f, g, d, head, one, other) || keeps(f, g, d, head, other, one) {
                return true;
            }
        }
    }
    false
}
