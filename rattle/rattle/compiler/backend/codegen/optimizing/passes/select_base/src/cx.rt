// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The state of selection, and how Mid's registers are written in Low.

ghost { from Rattle.ids.types use Class };
ghost { use Rattle.mid.specs.Grown as MidGrown };
ghost { from Rattle.mid.specs.TheConstants use REGS };
ghost { from Rattle.mid.types use Reg-Type as MidReg };
ghost { from Rattle.mid_flow.specs.Sets use LiveSized, NumberIn, RowIn };
ghost { from Rattle.select_base.specs.Joints use low_move };
ghost {
  from Rattle.select_base.specs.Views use
    Did, Fine, Mates, OnlyNoted, ReadAt, Ready as Ready_, Refused, RegOk, SameFrame, TablesSized,
    frame_of, live_in, noted_in, noted_of, out as written, point_of, source
};
ghost { from Rattle.selected.specs.Lemmas.Registers use mov_code, mov_x, vreg, vxmm };
ghost { from Rattle.wide_low.types use Inst as LowInst };
ghost { from RattleLemmas.Tests use Passes as T, is_one_of as has_key };
ghost { from native.List use get_or };

use crate::chip::{Chip, Forms};
use crate::live;
use ids::{Class, Label, MAX_WORDS};
use low_func::build;
use machine::{Reg, Vreg};
use mid::REGS;
use mid_flow::graph::Graph;
use mid_flow::live::Live;
use mid_func::regs::Regs;
use refusal::{Outcome, Refusal};
use std::marker::PhantomData;
use wide_low::{Func, Inst, Loc};

/// What the walk over a block has found about a register.
#[derive(Clone, Copy)]
pub enum Seen {
    Never,
    In { block: Label, live: bool },
}

/// The tables that the walk over a block works in, made once and reused for each function.
#[derive(Drop)]
pub struct Tables {
    pub graph: Graph,
    pub flow: Live,
    pub seen: [Seen; REGS],
    /// The registers that the code for the current instruction reads.
    pub reads: [mid::Reg; READS],
    pub nreads: usize,
    /// `reads` ran out of room, so the pass refuses the function.
    pub full: bool,
    pub list: Regs,
    /// A float that a loop wants in both halves goes by `moved_in_twice`, and a short lane is
    /// repeated from memory. It steers choices alone.
    pub spreads_floats: bool,
}

/// A call or a return reads the most, and `mid_func::shape::fits` bounds those by `MAX_WORDS`.
/// The rest is slack.
const READS: usize = MAX_WORDS + 16;

impl Tables {
    /// Whether the register's value is dead after the current instruction.
    pub fn dies(&self, block: Label, r: mid::Reg) -> bool
        requires {
            TablesSized self.now
            × (r.id < REGS)
            × LiveSized self.now.flow
            × RowIn self.now.flow self.now.graph block.id
            × NumberIn self.now.flow self.now.graph r.id
        }
        ensures { result ≡ not (live_in self.now block.id r.id) }
    {
        !live::is_live(self, block, r)
    }

    fn note_read(&mut self, r: mid::Reg)
        requires { TablesSized self.old × (self.old.nreads ≤ 272) }
        ensures {
            TablesSized self.new
            × (self.new.nreads ≤ 272)
            × OnlyNoted self.old self.new r.id
            × (self.new.full ≡ false → T (has_key (noted_in self.new) r.id))
        }
    {
        if self.nreads == READS {
            self.full = true;
            return;
        }
        self.reads[self.nreads] = r;
        self.nreads += 1;
    }
}

pub struct Cx<'a, S, Op, Cond> {
    pub f: &'a mid::Func,
    pub out: &'a mut Func<Op, Cond>,
    pub s: &'a mut Tables,
    pub block: Label,
    /// How many loops the block is nested in. It steers choices, and no proof rests on it.
    pub depth: u8,
    /// The rows of `f.insts` where the block starts and of the current instruction, which is the
    /// block's end for its terminator.
    pub first: u32,
    pub at: u32,
    /// The virtual registers from this number on hold the entry values of the callee-saved ones.
    pub kept: u32,
    pub outcome: Outcome,
    pub chip: PhantomData<S>,
}

/// A derive would bound every parameter.
impl<'a, level m, S, Op, Cond> Drop<m> for Cx<'a, S, Op, Cond> {
    ghost dropped = { λ it. Lift {0, m} ((it.out.new ≡ it.out.old) × (it.s.new ≡ it.s.old)) };

    fn drop(&mut self);
}

pub type CxOf<'a, S: Forms> = Cx<'a, S, S::Op, S::Cond>;

impl<S: Chip<Op = Op, Cond = Cond>, Op: Copy, Cond: Copy> Cx<'_, S, Op, Cond> {
    pub fn refuse(&mut self, why: Refusal)
        requires ready { Ready_ S-Chip.chip self.old }
        ensures { Ready_ S-Chip.chip self.new × SameFrame self.old self.new × Refused self.new }
    {
        if let Outcome::Ok = self.outcome {
            let detail = self.at as u64;
            self.outcome = Outcome::Refused { why, detail };
        }
    }

    pub fn op(&mut self, op: S::Op)
        requires ready { Ready_ S-Chip.chip self.old }
        ensures { Did S-Chip.chip self.old self.new (LowInst.Op op ∷ []) }
    {
        build::push_op(self.out, op);
    }

    pub fn fresh(&mut self) -> Reg
        requires ready { Ready_ S-Chip.chip self.old }
        ensures {
            Did S-Chip.chip self.old self.new []
            × (Fine self.new
                → (result.n ≡ (written self.old).nregs) × (result.n < (written self.new).nregs))
        }
    {
        build::fresh(self.out)
    }

    pub fn fresh_xmm(&mut self) -> Vreg
        requires ready { Ready_ S-Chip.chip self.old }
        ensures {
            Did S-Chip.chip self.old self.new []
            × (Fine self.new
                → (result.n ≡ (written self.old).nxmms) × (result.n < (written self.new).nxmms))
        }
    {
        build::fresh_xmm(self.out)
    }

    pub fn move_loc(&mut self, dst: Loc, src: Loc)
        requires ready { Ready_ S-Chip.chip self.old }
        ensures { Did S-Chip.chip self.old self.new (low_move dst src ∷ []) }
    {
        build::push(self.out, Inst::Move { dst, src });
    }

    pub fn move_gpr(&mut self, dst: Reg, src: Reg)
        requires ready { Ready_ S-Chip.chip self.old }
        ensures { Did S-Chip.chip self.old self.new (mov_code dst src) }
    {
        if dst.n != src.n {
            self.move_loc(Loc::Gpr { reg: dst }, Loc::Gpr { reg: src });
        }
    }

    pub fn move_xmm(&mut self, dst: Vreg, src: Vreg)
        requires ready { Ready_ S-Chip.chip self.old }
        ensures { Did S-Chip.chip self.old self.new (mov_x dst src) }
    {
        if dst.n != src.n {
            self.move_loc(Loc::Xmm { xmm: dst }, Loc::Xmm { xmm: src });
        }
    }

    pub fn havoc(&mut self, dst: Loc)
        requires ready { Ready_ S-Chip.chip self.old }
        ensures { Did S-Chip.chip self.old self.new (LowInst.Havoc dst ∷ []) }
    {
        build::push(self.out, Inst::Havoc { dst });
    }

    pub fn address(&mut self, dst: Reg, at: u32)
        requires ready { Ready_ S-Chip.chip self.old }
        ensures { Did S-Chip.chip self.old self.new (LowInst.Address dst at ∷ []) }
    {
        build::push(self.out, Inst::Address { dst, at });
    }

    /// The virtual register for `r`, as a destination.
    pub fn def_gpr(&mut self, r: mid::Reg) -> Reg
        requires ready_reg { Ready_ S-Chip.chip self.old × RegOk self.old r }
        ensures {
            Did S-Chip.chip self.old self.new []
            × (Fine self.new
                → (result ≡ vreg S-Chip.target r) × ((frame_of S-Chip.chip self.old).class r.id ≡ Class.Int))
        }
    {
        if class(self.f, r) != Class::Int {
            self.refuse(Refusal::Internal);
        }
        let n = vreg_number::<S>(r);
        Reg { n }
    }

    pub fn def_xmm(&mut self, r: mid::Reg) -> Vreg
        requires ready_reg { Ready_ S-Chip.chip self.old × RegOk self.old r }
        ensures {
            Did S-Chip.chip self.old self.new []
            × (Fine self.new
                → (result ≡ vxmm S-Chip.target r)
                  × ((frame_of S-Chip.chip self.old).class r.id ≡ Class.Float))
        }
    {
        if class(self.f, r) != Class::Float {
            self.refuse(Refusal::Internal);
        }
        let n = vreg_number::<S>(r);
        Vreg { n }
    }

    /// The virtual register for `r`, as a source: `r` becomes live before the current instruction.
    pub fn use_gpr(&mut self, r: mid::Reg) -> Reg
        requires ready_reg_read {
            Ready_ S-Chip.chip self.old × RegOk self.old r × ReadAt (point_of self.old) r.id
        }
        ensures {
            Did S-Chip.chip self.old self.new []
            × (Fine self.new
                → T (has_key (noted_of self.new) r.id)
                  × (result ≡ vreg S-Chip.target r)
                  × ((frame_of S-Chip.chip self.old).class r.id ≡ Class.Int))
        }
    {
        self.s.note_read(r);
        self.def_gpr(r)
    }

    pub fn use_xmm(&mut self, r: mid::Reg) -> Vreg
        requires ready_reg_read {
            Ready_ S-Chip.chip self.old × RegOk self.old r × ReadAt (point_of self.old) r.id
        }
        ensures {
            Did S-Chip.chip self.old self.new []
            × (Fine self.new
                → T (has_key (noted_of self.new) r.id)
                  × (result ≡ vxmm S-Chip.target r)
                  × ((frame_of S-Chip.chip self.old).class r.id ≡ Class.Float))
        }
    {
        self.s.note_read(r);
        self.def_xmm(r)
    }

    /// The virtual register whose words are `low` and `high`, as a destination.
    pub fn def_pair(&mut self, low: mid::Reg, high: mid::Reg) -> Vreg
        requires ready_regs { Ready_ S-Chip.chip self.old × RegOk self.old low × RegOk self.old high }
        ensures {
            Did S-Chip.chip self.old self.new []
            × (Fine self.new → (result ≡ vxmm S-Chip.target low) × Mates (source self.old) low high)
        }
    {
        if !are_mates(self.f, low, high) {
            self.refuse(Refusal::Internal);
        }
        let n = vreg_number::<S>(low);
        Vreg { n }
    }

    /// The virtual register whose words are `low` and `high`, as a source.
    pub fn use_pair(&mut self, low: mid::Reg, high: mid::Reg) -> Vreg
        requires ready_regs_read {
            Ready_ S-Chip.chip self.old
            × RegOk self.old low
            × RegOk self.old high
            × ReadAt (point_of self.old) low.id
            × ReadAt (point_of self.old) high.id
        }
        ensures {
            Did S-Chip.chip self.old self.new []
            × (Fine self.new
                → T (has_key (noted_of self.new) low.id)
                  × T (has_key (noted_of self.new) high.id)
                  × (result ≡ vxmm S-Chip.target low)
                  × Mates (source self.old) low high)
        }
    {
        self.s.note_read(low);
        self.s.note_read(high);
        self.def_pair(low, high)
    }

    /// The virtual register whose low word is `r`, as a source.
    pub fn use_low(&mut self, r: mid::Reg) -> Vreg
        requires ready_reg_read {
            Ready_ S-Chip.chip self.old × RegOk self.old r × ReadAt (point_of self.old) r.id
        }
        ensures {
            Did S-Chip.chip self.old self.new []
            × (Fine self.new
                → T (has_key (noted_of self.new) r.id)
                  × (result ≡ vxmm S-Chip.target r)
                  × ((frame_of S-Chip.chip self.old).class r.id ≡ Class.Low))
        }
    {
        self.s.note_read(r);
        if class(self.f, r) != Class::Low {
            self.refuse(Refusal::Internal);
        }
        let n = vreg_number::<S>(r);
        Vreg { n }
    }

    /// The virtual register whose high word is `r`, as a source.
    pub fn use_high(&mut self, r: mid::Reg) -> Vreg
        requires ready_reg_read {
            Ready_ S-Chip.chip self.old × RegOk self.old r × ReadAt (point_of self.old) r.id
        }
        ensures {
            Did S-Chip.chip self.old self.new []
            × (Fine self.new
                → T (has_key (noted_of self.new) r.id)
                  × (low : MidReg) × (result ≡ vxmm S-Chip.target low)
                  × Mates (source self.old) low r)
        }
    {
        self.s.note_read(r);
        // Register 0 has none before it, and `def_pair` refuses it.
        let low = mid::Reg {
            id: if r.id == 0 { 0 } else { r.id - 1 },
        };
        self.def_pair(low, r)
    }
}

/// Whether the registers are the two words of one vector register.
pub fn are_mates(f: &mid::Func, low: mid::Reg, high: mid::Reg) -> bool
    requires { MidGrown.Sized f.now × (low.id < REGS) × (high.id < REGS) }
    ensures { T result → Mates f.now low high }
{
    high.id == low.id + 1 && class(f, low) == Class::Low && class(f, high) == Class::High
}

pub fn class(f: &mid::Func, r: mid::Reg) -> Class
    requires { MidGrown.Sized f.now × (r.id < REGS) }
    ensures { result ≡ get_or f.now.classes r.id Class.Int }
{
    f.classes[r.id as usize]
}

/// The number of the virtual register, of either class, that represents `r`.
pub fn vreg_number<S: Chip>(r: mid::Reg) -> u32
    requires { r.id < REGS }
    ensures { result ≡ S-Chip.target.first + r.id }
{
    S::first_virtual() + r.id
}
