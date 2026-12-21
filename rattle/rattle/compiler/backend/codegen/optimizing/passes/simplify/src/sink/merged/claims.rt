// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which claims stand at a row of the target. A claim stands if a row above made it, or the block
//! starts with it, and no row since has ended it.

ghost { from Rattle.mid.specs.Shape use Below as Below_ };
ghost { from Rattle.mid.specs.TheConstants use REGS };
ghost { from Rattle.mid_func.specs.Filled use Room as Room_, ids_of };
ghost { from Rattle.simplify.specs.Kept use Good };
ghost {
  from Rattle.simplify.specs.Checks.Sharing use
    FactOf, Fits, InRegs, LeftSince, LowOf, MadeAt, Marked, MayStand, PartsLeft, Ready as Ready_,
    SeenFit, Standing, StandsHere, Tracks, WrittenIs, mark_of
};
ghost { from Rattle.simplify.specs.Variants use a_role_kept };
ghost { from Rattle.simplify.types use sink-merged-facts-Role as Role };
ghost { from Rattle.simplify_theory.specs.Uses use All };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::sink::check::is_quiet;
use crate::sink::merged::facts::{CROSSING, Fact, LANES, Plan, Role};
use crate::sink::packs::check::only_reads;
use mid::{Func, Inst, Operand, REGS, Reg};
use mid_func::regs::{Regs, reads, writes};

/// A row of a block of the target. The source's registers are below `n`.
#[derive(Clone, Copy)]
pub struct At {
    pub block: usize,
    pub first: usize,
    pub row: usize,
    pub n: usize,
}

/// The rows from which on nothing was written.
#[derive(Drop)]
pub struct Seen {
    pub regs: [u32; REGS],
    pub memory: usize,
}

/// What the check reads at a row.
#[derive(Drop)]
pub struct Here<'a> {
    pub g: &'a Func,
    pub plan: &'a Plan,
    pub seen: &'a Seen,
    pub at: At,
}

impl Seen {
    pub fn clear(&mut self, nregs: usize)
        requires { SeenFit self.old × (nregs ≤ REGS) }
        ensures { SeenFit self.new }
    {
        for r in 0..nregs {
            self.regs[r] = 0;
        }
        self.memory = 0;
    }

    fn mark(&mut self, list: &Regs, next: u32)
        requires { SeenFit self.old × Room_ list.now × Below_ REGS (ids_of list.now) }
        ensures { SeenFit self.new × Marked self.old self.new (ids_of list.now) next }
    {
        for k in 0..list.len {
            self.regs[list.regs[k].id as usize] = next;
        }
    }

    /// Goes past the row.
    pub fn pass(&mut self, g: &Func, plan: &Plan, at: At, list: &mut Regs)
        requires {
            Good g.now
            × Room_ list.old
            × (at.first ≤ at.row)
            × (at.row < g.now.ninsts)
            × Tracks g.now plan.now self.old at.first at.row
            × WrittenIs g.now plan.now at.row
        }
        ensures { Room_ list.new × Tracks g.now plan.now self.new at.first (at.row + 1) }
    {
        if let Role::Taken = plan.roles[at.row] {
            return;
        }
        let inst = &g.insts[at.row];
        writes(g, inst, list);
        self.mark(list, at.row as u32 + 1);
        if !only_reads(inst) {
            self.memory = at.row + 1;
        }
    }

    fn since(&self, r: Reg) -> usize
        requires { SeenFit self.now × (r.id < REGS) }
        ensures { result ≡ mark_of self.now r.id }
    {
        self.regs[r.id as usize] as usize
    }

    fn are_left(&self, list: &Regs, since: usize) -> bool
        requires { SeenFit self.now × Room_ list.now × Below_ REGS (ids_of list.now) }
        ensures { T result → All (LeftSince self.now since) (ids_of list.now) }
    {
        for k in 0..list.len {
            if self.since(list.regs[k]) > since {
                return false;
            }
        }
        true
    }

    fn parts_are_left(&self, it: &Fact, n: usize, since: usize) -> bool
        requires { SeenFit self.now × Fits it.now n }
        ensures { T result → PartsLeft self.now it.now since 8 }
    {
        for k in 0..LANES {
            if let Operand::Reg { reg } = it.parts[k] {
                if self.since(reg) > since {
                    return false;
                }
            }
        }
        true
    }
}

fn may_stand(inst: Inst, r: Reg) -> bool
    ensures { T result → MayStand inst r.id }
{
    match inst {
        Inst::Bin { dst, .. }
        | Inst::Un { dst, .. }
        | Inst::Move { dst, .. }
        | Inst::Zext { dst, .. }
        | Inst::Select { dst, .. }
        | Inst::Load { dst, .. }
        | Inst::FloatBin { dst, .. }
        | Inst::Lanes { dst, .. } => dst.id == r.id,
        _ => false,
    }
}

fn was_run(role: Role) -> bool
    ensures { T result → (role ≡ a_role_kept) ⊎ (role ≡ Role.Scratch) }
{
    match role {
        Role::Kept | Role::Scratch => true,
        _ => false,
    }
}

impl Here<'_> {
    /// The line that gave the operand its word, and would give it again.
    pub fn line_of(&self, a: Operand, list: &mut Regs) -> Option<Inst>
        requires { Ready_ self.now × InRegs a × Room_ list.old }
        ensures { Room_ list.new × IfSome result (Standing self.now a) }
    {
        let Operand::Reg { reg: r } = a else {
            return None;
        };
        let next = self.seen.since(r);
        if next <= self.at.first || next > self.at.row {
            return None;
        }
        let row = next - 1;
        let inst = self.g.insts[row];
        if !was_run(self.plan.roles[row]) || !may_stand(inst, r) {
            return None;
        }
        if !is_quiet(&inst) && self.seen.memory > next {
            return None;
        }
        reads(self.g, &inst, list);
        if self.seen.are_left(list, row) {
            Some(inst)
        } else {
            None
        }
    }

    fn makes(&self, row: usize, nth: usize) -> bool
        requires { Ready_ self.now × (row < self.now.at.row) }
        ensures { T result → MadeAt self.now row nth }
    {
        match self.plan.roles[row] {
            Role::Makes { fact } => fact as usize == nth,
            _ => false,
        }
    }

    /// The fact of that number, if it stands.
    pub fn standing(&self, nth: usize) -> Option<Fact>
        requires { Ready_ self.now }
        ensures { IfSome result (StandsHere self.now nth) }
    {
        let it = self.plan.fact(nth, self.at.n)?;
        let next = self.seen.since(it.word);
        if next > self.at.row {
            return None;
        }
        if next > self.at.first {
            if self.makes(next - 1, nth) && self.seen.parts_are_left(&it, self.at.n, next) {
                return Some(it);
            }
            return None;
        }
        if nth >= CROSSING || !self.plan.starts_with(self.at.block, nth) {
            return None;
        }
        if self.seen.parts_are_left(&it, self.at.n, self.at.first) {
            Some(it)
        } else {
            None
        }
    }

    /// The number of the fact that may stand of the word.
    fn fact_for(&self, word: Reg) -> usize
        requires { Ready_ self.now × (word.id < REGS) }
    {
        let next = self.seen.since(word);
        if next > self.at.first && next <= self.at.row {
            if let Role::Makes { fact } = self.plan.roles[next - 1] {
                return fact as usize;
            }
        }
        (word.id as usize).wrapping_sub(self.at.n)
    }

    pub fn low_fact_of(&self, word: Reg) -> Option<Fact>
        requires { Ready_ self.now × (word.id < REGS) }
        ensures { IfSome result (LowOf self.now word) }
    {
        let it = self.standing(self.fact_for(word))?;
        if !it.is_low {
            return None;
        }
        if it.word.id == word.id {
            Some(it)
        } else {
            None
        }
    }

    pub fn fact_of(&self, word: Reg) -> Option<Fact>
        requires { Ready_ self.now × (word.id < REGS) }
        ensures { IfSome result (FactOf self.now word) }
    {
        let it = self.standing(self.fact_for(word))?;
        if it.is_low {
            return None;
        }
        if it.word.id == word.id {
            Some(it)
        } else {
            None
        }
    }
}
