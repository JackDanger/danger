// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the rules ask of the rows of the function that the walk reads, found once for the walk. The
//! walk's input is in SSA form, so one line writes each register that a line on lanes or a load
//! writes.

ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.mid.specs.TheConstants use INSTS };
ghost { from Rattle.mid_func.specs.Filled use Room as Room_ };
ghost { from Rattle.simplify.specs.Kept use Good };

use crate::ssa::roles::{Role, Roles};
use crate::walk::lanes::beside::{are_alike, row};
use crate::walk::state::Stage;
use ids::Run;
use mid::{BinOp, Func, Inst, REGS, Reg, ThreeOp};
use mid_func::regs;
use mid_func::regs::Regs;

/// Where the mate of a line stands.
#[derive(Clone, Copy)]
pub enum Mate {
    None,
    Above { row: u32 },
    Below { row: u32 },
}

/// How far the last walk wrote its tables. Past that they hold what another function left.
#[derive(Clone, Copy)]
pub struct Extent {
    pub regs: usize,
    pub blocks: usize,
    pub phis: usize,
}

impl Extent {
    pub fn of(f: &Func, out: &Func, roles: &Roles) -> Extent {
        let mut phis = 0;
        for r in 0..f.nregs {
            if let Role::Phi { nth, .. } = roles.of[r % REGS] {
                phis = phis.max(nth as usize + 1);
            }
        }
        Extent {
            regs: out.nregs,
            blocks: f.nblocks,
            phis,
        }
    }
}

#[derive(Drop)]
pub struct Places {
    /// For the register that a line on lanes writes.
    pub mates: [Mate; REGS],
    /// The row of the load or the move that writes the register.
    pub loads: [Option<u32>; REGS],
    /// In a function that divides two words by one: 1 where a product alone reads the register.
    pub reads: [u8; REGS],
    pub walked: Extent,
}

fn divides_long(f: &Func) -> bool
    requires { Good f.now }
{
    for k in 0..f.ninsts {
        let inst = f.insts[k];
        if let Inst::Three {
            op: ThreeOp::Divide { .. },
            ..
        } = inst
        {
            return true;
        }
    }
    false
}

impl Places {
    pub fn mate_of(&self, r: Reg) -> Mate {
        let at = r.id as usize;
        if at < self.mates.len() {
            self.mates[at]
        } else {
            Mate::None
        }
    }

    pub fn load_of(&self, r: Reg) -> Option<u32> {
        let at = r.id as usize;
        if at < self.loads.len() {
            self.loads[at]
        } else {
            None
        }
    }

    /// For the quotient of two words.
    pub fn is_only_multiplied(&self, r: Reg) -> bool {
        self.reads[r.id as usize % REGS] == 1
    }

    fn add_reads(&mut self, list: &Regs, weight: u8)
        requires { Room_ list.now }
    {
        for k in 0..list.len {
            let at = list.regs[k].id as usize % REGS;
            self.reads[at] = self.reads[at].saturating_add(weight);
        }
    }

    /// Two lines on the same words are to be one, with the readers of both.
    fn note_twins(&mut self, first: Inst, second: Inst) {
        if let (
            Inst::Three { dst, a, b, c, .. },
            Inst::Three {
                a: x,
                b: y,
                c: z,
                ..
            },
        ) = (first, second)
        {
            if a.id == x.id && b.id == y.id && c.id == z.id {
                self.reads[dst.id as usize % REGS] = 2;
            }
        }
    }

    /// The rule that asks is one of the last stage.
    pub fn count_reads(&mut self, f: &Func, stage: Stage)
        requires { Good f.now }
    {
        if stage == Stage::Early || !divides_long(f) {
            return;
        }
        for r in 0..f.nregs {
            self.reads[r] = 0;
        }
        let mut list = Regs::new();
        let mut last = Inst::Nop;
        for k in 0..f.ninsts {
            let inst = f.insts[k];
            regs::reads(f, &inst, &mut list);
            let is_product = matches!(inst, Inst::Bin { op: BinOp::Mul, .. });
            self.add_reads(&list, if is_product { 1 } else { 2 });
            if let Inst::Three { .. } = inst {
                self.note_twins(last, inst);
                last = inst;
            }
        }
        for b in 0..f.nblocks {
            regs::term_reads(f, &f.blocks[b].term, &mut list);
            self.add_reads(&list, 2);
        }
    }

    fn set_mate(&mut self, r: Reg, mate: Mate) {
        let at = r.id as usize;
        if at < self.mates.len() {
            self.mates[at] = mate;
        }
    }

    fn set_load(&mut self, r: Reg, load: Option<u32>) {
        let at = r.id as usize;
        if at < self.loads.len() {
            self.loads[at] = load;
        }
    }

    fn fill_block(&mut self, f: &Func, insts: Run)
        requires { Sized f.now × (insts.first + insts.len ≤ INSTS) }
    {
        let mut waiting = Inst::Nop;
        let mut at = 0;
        for k in 0..insts.len {
            let here = insts.first + k;
            let inst = row(f, here as u64);
            if let Inst::Load { dst, .. } | Inst::Move { dst, .. } = inst {
                self.set_load(dst, Some(here));
            }
            if !are_alike(waiting, inst) {
                waiting = inst;
                at = here;
                continue;
            }
            if let (Inst::Lanes { dst: first, .. }, Inst::Lanes { dst: second, .. }) = (
                waiting, inst,
            ) {
                self.set_mate(first, Mate::Below { row: here });
                self.set_mate(second, Mate::Above { row: at });
            }
            waiting = Inst::Nop;
        }
    }

    pub fn fill(&mut self, f: &Func)
        requires { Sized f.now }
    {
        for r in 0..f.nregs {
            let reg = Reg { id: r as u32 };
            self.set_mate(reg, Mate::None);
            self.set_load(reg, None);
        }
        for b in 0..f.nblocks {
            let insts = f.blocks[b].insts;
            if insts.first as usize + insts.len as usize <= mid::INSTS {
                self.fill_block(f, insts);
            }
        }
    }
}
