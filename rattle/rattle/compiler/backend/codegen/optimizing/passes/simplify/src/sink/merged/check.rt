// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Checks a function against its source after lines on words were added.

ghost { from Rattle.mid.specs.Graph use graph };
ghost { from Rattle.mid.specs.TheConstants use BLOCKS };
ghost { from Rattle.mid_func.specs.Filled use Room as Room_ };
ghost { from Rattle.packs_theory.specs.Merged use Merged };
ghost { from Rattle.simplify.specs.Kept use Good };
ghost {
  from Rattle.simplify.specs.Checks.Sharing use
    AllStand, Handed, HandsOn, MergedAt, Ready as Ready_, RowHolds, Scratch, SeenFit
};
ghost { from RattleLemmas.Tests use Passes as T };

use crate::motion::hoist_check::same_term;
use crate::sink::merged::claims::{At, Here, Seen};
use crate::sink::merged::facts::{CROSSING, Plan, Role};
use check_reshape::equal;
use mid::{Func, Inst};
use mid_func::regs::{Regs, edge, edges};

/// A line that can't fail, on a register of the target's own.
fn is_scratch(inst: Inst, n: usize) -> bool
    ensures { T result → Scratch inst n }
{
    match inst {
        Inst::Bin { dst, .. } => dst.id as usize >= n,
        Inst::Lanes { dst, .. } => dst.id as usize >= n,
        _ => false,
    }
}

impl Here<'_> {
    fn is_handed(&self, next: usize, fact: usize) -> bool
        requires { Ready_ self.now × (next < BLOCKS) × (fact < 64) }
        ensures { T result → Handed self.now next fact }
    {
        if !self.plan.starts_with(next, fact) {
            return true;
        }
        match self.standing(fact) {
            Some(_) => true,
            None => false,
        }
    }

    /// Whether the facts that block `next` starts with stand here.
    fn all_stand(&self, next: usize) -> bool
        requires { Ready_ self.now × (next < BLOCKS) }
        ensures { T result → AllStand self.now next 64 }
    {
        for fact in 0..CROSSING {
            if !self.is_handed(next, fact) {
                return false;
            }
        }
        true
    }

    fn hands_on(&self) -> bool
        requires { Ready_ self.now × (self.now.at.block < self.now.g.now.nblocks) }
        ensures { T result → HandsOn self.now }
    {
        let term = &self.g.blocks[self.at.block].term;
        for nth in 0..edges(term) {
            if !self.all_stand(edge(self.g, term, nth).id as usize) {
                return false;
            }
        }
        true
    }

    /// How many rows of the source from `x` on the row stands for, if it holds.
    fn row_holds(&self, f: &Func, x: usize, end: usize, list: &mut Regs) -> Option<usize>
        requires {
            Ready_ self.now
            × Good f.now
            × (self.now.at.row < self.now.g.now.ninsts)
            × (end ≤ f.now.ninsts)
            × Room_ list.old
        }
        ensures { Room_ list.new × RowHolds self.now f.now x end result }
    {
        let holds = match self.plan.roles[self.at.row] {
            Role::Kept => {
                if x >= end {
                    return None;
                }
                if equal::inst(f, self.g, x, self.at.row) || self.stores_part(f, x, list) {
                    return Some(1);
                }
                return None;
            }
            Role::Scratch => is_scratch(self.g.insts[self.at.row], self.at.n),
            Role::Taken => self.takes(list),
            Role::Makes { fact } => self.makes_word(fact as usize, list),
        };
        if holds { Some(0) } else { None }
    }
}

fn block_holds(f: &Func, g: &Func, plan: &Plan, seen: &mut Seen, b: usize, list: &mut Regs) -> bool
    requires {
        Good f.now
        × Good g.now
        × SeenFit seen.old
        × Room_ list.old
        × (b < f.now.nblocks)
        × (b < g.now.nblocks)
    }
    ensures { SeenFit seen.new × Room_ list.new × (T result → MergedAt f.now g.now plan.now b) }
{
    let (code, code2) = (&f.blocks[b], &g.blocks[b]);
    if !same_term(f, g, &code.term, &code2.term) {
        return false;
    }
    let mut x = code.insts.first as usize;
    let end = x + code.insts.len as usize;
    let first = code2.insts.first as usize;
    let last = first + code2.insts.len as usize;
    let (block, n) = (b, f.nregs);
    for row in first..last {
        let at = At {
            block,
            first,
            row,
            n,
        };
        let here = Here { g, plan, seen, at };
        let Some(rows) = here.row_holds(f, x, end, list) else {
            return false;
        };
        x += rows;
        seen.pass(g, plan, at, list);
    }
    let at = At {
        block,
        first,
        row: last,
        n,
    };
    let here = Here { g, plan, seen, at };
    x == end && here.hands_on()
}

/// Whether `g` is `f` with lines on words added.
pub fn holds(f: &Func, g: &Func, plan: &Plan, seen: &mut Seen) -> bool
    requires { Good f.now × Good g.now }
    ensures { T result → Merged (graph f.now) (graph g.now) }
{
    let mut list = Regs::new();
    if f.nblocks != g.nblocks
        || f.area != g.area
        || plan.at[0] != 0
        || !equal::results(f, g, f.params, g.params)
    {
        return false;
    }
    seen.clear(g.nregs);
    for b in 0..f.nblocks {
        if !block_holds(f, g, plan, seen, b, &mut list) {
            return false;
        }
    }
    true
}
