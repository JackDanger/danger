// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which tests wait for a value that their loop carries from turn to turn: a float, or a number
//! that a turn picks, as the place of the greatest item. A select on such a test may feed the next
//! turn and so lengthen each one, where a branch that is well predicted costs nothing.

ghost { from Rattle.mid.specs.Shape use Below as Below_ };
ghost { from Rattle.mid.specs.TheConstants use BLOCKS, REGS };
ghost { from Rattle.mid_func.specs.Filled use Room as Room_, ids_of };
ghost { from Rattle.simplify.specs.Checks.Hoisting use Fit };
ghost { from Rattle.simplify.specs.Kept use Good };
ghost { from Rattle.simplify.specs.View use Analyzed };

use crate::analyses::Analyses;
use crate::blocks::rows_of;
use crate::edit;
use crate::edit::Written;
use crate::ssa::roles::{Role, Roles};
use ids::{Class, Label};
use mid::{BLOCKS, Base, Func, Index, Inst, Operand, REGS, Reg};
use mid_flow::graph::Graph;
use mid_flow::loops::Within;
use mid_func::regs::{Regs, reads, term_reads};

#[derive(Drop)]
pub struct Recurrences {
    /// The register takes one of several values, by a select or at a join. For a phi register of a
    /// loop's head, the value that a turn hands on does.
    pub picked: [bool; REGS],
    /// The loop whose carried value the register is computed from.
    pub of: [Within; REGS],
    /// The test that ends the block waits for such a value. Valid for reached blocks.
    pub waits: [bool; BLOCKS],
}

fn is_in(within: Within, head: Label) -> bool {
    match within {
        Within::None => false,
        Within::Loop { head: own } => own.id == head.id,
    }
}

/// A walk may leave a join with one way in.
fn joins(g: &Graph, b: Label) -> bool {
    g.preds[b.id as usize % BLOCKS].len > 1
}

impl Recurrences {
    /// `head` heads the innermost loop around the line.
    fn note_pick(&mut self, g: &Graph, roles: &Roles, inst: &Inst, head: Label)
        requires { Fit inst.now }
    {
        match *inst {
            Inst::Select { dst, .. } => self.picked[dst.id as usize] = true,
            Inst::Move {
                dst,
                src: Operand::Reg { reg },
            } => match roles.of[dst.id as usize] {
                Role::Value => {
                    self.picked[dst.id as usize] = match roles.of[reg.id as usize] {
                        Role::Phi { block, .. } => joins(g, block) || self.picked[reg.id as usize],
                        Role::Value => false,
                    };
                }
                Role::Phi { block, .. } => {
                    let hands_on = block.id == head.id || !joins(g, block);
                    if hands_on && self.picked[reg.id as usize] {
                        self.picked[dst.id as usize] = true;
                    }
                }
            },
            _ => {}
        }
    }

    fn note_picks(&mut self, f: &Func, g: &Graph, roles: &Roles, b: Label, head: Label)
        requires { Good f.now × (b.id < f.now.nblocks) }
    {
        let insts = f.blocks[b.id as usize].insts;
        for row in insts.first..insts.first + insts.len {
            self.note_pick(g, roles, &f.insts[row as usize], head);
        }
    }

    /// Whether the line, in a loop's head, takes a float or a picked number from the turn before.
    fn takes_carried(&self, f: &Func, roles: &Roles, inst: &Inst) -> bool
        requires { Fit inst.now }
    {
        match *inst {
            Inst::Move {
                dst,
                src: Operand::Reg { reg },
            } => {
                roles.is_phi(reg)
                    && (f.classes[dst.id as usize] == Class::Float || self.picked[reg.id as usize])
            }
            _ => false,
        }
    }

    fn any_carried(&self, list: &Regs, head: Label) -> bool
        requires { Room_ list.now × Below_ REGS (ids_of list.now) }
    {
        for k in 0..list.len {
            if is_in(self.of[list.regs[k].id as usize], head) {
                return true;
            }
        }
        false
    }

    /// A copy in an inner loop waits for what an outer one carries, as a pointer that it steps does.
    fn hand_in(&mut self, inst: &Inst) {
        if let Inst::Move {
            dst,
            src: Operand::Reg { reg },
        } = *inst
        {
            let from = self.of[reg.id as usize % REGS];
            if let Within::Loop { .. } = from {
                self.of[dst.id as usize % REGS] = from;
            }
        }
    }

    /// `head` heads the innermost loop around `b`.
    fn mark_block(&mut self, f: &Func, roles: &Roles, b: Label, head: Label, list: &mut Regs)
        requires { Good f.now × (b.id < f.now.nblocks) × Room_ list.old }
        ensures { Room_ list.new }
    {
        let insts = f.blocks[b.id as usize].insts;
        for row in insts.first..insts.first + insts.len {
            let inst = &f.insts[row as usize];
            if let Written::One { dst } = edit::written_by(inst) {
                reads(f, inst, list);
                if (b.id == head.id && self.takes_carried(f, roles, inst))
                    || self.any_carried(list, head)
                {
                    self.of[dst.id as usize] = Within::Loop { head };
                } else {
                    self.hand_in(inst);
                }
            }
        }
        term_reads(f, &f.blocks[b.id as usize].term, list);
        self.waits[b.id as usize] = self.any_carried(list, head);
    }

    pub fn fill(&mut self, f: &Func, a: &Analyses, roles: &Roles)
        requires { Good f.now × Analyzed a.now f.now }
    {
        for r in 0..f.nregs {
            self.picked[r] = false;
            self.of[r] = Within::None;
        }
        for i in 0..a.graph.norder {
            let b = a.graph.order[i];
            if let Within::Loop { head } = a.loops.innermost(b) {
                self.note_picks(f, &a.graph, roles, b, head);
            }
        }
        let mut list = Regs::new();
        for i in 0..a.graph.norder {
            let b = a.graph.order[i];
            match a.loops.innermost(b) {
                Within::None => self.waits[b.id as usize] = false,
                Within::Loop { head } => self.mark_block(f, roles, b, head, &mut list),
            }
        }
    }

    fn is_of(&self, r: Reg, head: Label) -> bool {
        is_in(self.of[r.id as usize % REGS], head)
    }

    /// Whether the block loads from an address that waits for a value which that loop carries.
    pub fn loads_by(&self, f: &Func, b: Label, head: Label) -> bool
        requires { Good f.now }
    {
        let insts = rows_of(f, b);
        for row in insts.first..insts.first + insts.len {
            if let Inst::Load { addr, .. } = f.insts[row as usize] {
                if let Base::Reg { reg } = addr.base {
                    if self.is_of(reg, head) {
                        return true;
                    }
                }
                if let Index::Scaled { reg, .. } = addr.index {
                    if self.is_of(reg, head) {
                        return true;
                    }
                }
            }
        }
        false
    }

    /// Whether the test that ends the block waits for a value that its loop carries.
    pub fn waits_at(&self, b: Label) -> bool
        requires { b.id < BLOCKS }
    {
        self.waits[b.id as usize]
    }
}
