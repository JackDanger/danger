// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Drops the loops that do nothing: no line has an effect, every way out leads to one block,
//! nothing outside reads a register that the loop writes, and the loop surely ends. Each block of
//! such a loop becomes a jump to that block. The loops are found by a search, and `holds` decides.

ghost { from Rattle.idle_theory.specs.Idled use Idled };
ghost {
  from Rattle.loops.specs.Idling use
    AllEnd, AllPass, Asked, Checked, IsBlock, MayGo, MayStay, Silent, Sizes, code_of, id_of,
    spent_at
};
ghost { from Rattle.mid.specs.Graph use graph };
ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.mid.specs.Shape use Below, Shaped };
ghost { from Rattle.mid.specs.TheConstants use BLOCKS, REGS };
ghost { from Rattle.mid_flow.specs.Flow use Flowing };
ghost { from Rattle.mid_func.specs.Filled use ids_of };
ghost { from Rattle.simplify_theory.specs.Uses use All };
ghost { from RattleLemmas.Tests use Passes as T };
ghost { from std.Option use some };

use crate::counted::surely_leaves;
use ids::Label;
use mid::{BLOCKS, Block, Func, Inst, REGS, Term, UnOp};
use mid_flow::graph::Graph;
use mid_flow::loops::{Loops, Within};
use mid_func::regs;
use mid_func::regs::Regs;
use support::run;

/// What the search has seen of the ways out of a loop.
#[derive(Clone, Copy)]
pub enum Fate {
    Unseen,
    Leaves { to: Label },
    /// It leaves for one block, and surely does.
    Ends { to: Label },
    Stays,
}

#[derive(Drop)]
pub struct Tables {
    /// By the loop's head.
    pub fates: [Fate; BLOCKS],
    /// The head of the loop that writes the register.
    pub writers: [Option<Label>; REGS],
    /// Where a block of an idle loop jumps.
    pub exits: [Option<Label>; BLOCKS],
    /// The block whose test ends the loop of an idle block.
    pub tests: [Label; BLOCKS],
    /// The registers that idle loops write.
    pub spent: [bool; REGS],
    pub list: Regs,
}

fn head_of(g: &Graph, l: &Loops, b: Label) -> Option<Label>
    requires { b.id < BLOCKS }
{
    if !g.reached[b.id as usize] {
        return None;
    }
    match l.innermost(b) {
        Within::None => None,
        Within::Loop { head } => Some(head),
    }
}

fn is(a: Option<Label>, b: Label) -> bool
    ensures { T result → id_of a ≡ some b.id }
{
    match a {
        Some(label) => label.id == b.id,
        None => false,
    }
}

/// Whether the line does no more than set a register. A division may trap, and a prefetch is
/// wanted.
fn is_quiet(inst: &Inst) -> bool
    ensures { T result → Silent inst.now }
{
    match *inst {
        Inst::Div { .. }
        | Inst::Un {
            op: UnOp::Prefetch,
            ..
        } => false,
        _ => !regs::writes_memory(inst),
    }
}

impl Tables {
    fn keep(&mut self, head: Label)
        ensures { self.new.list ≡ self.old.list }
    {
        self.fates[head.id as usize % BLOCKS] = Fate::Stays;
    }

    fn note_exit(&mut self, head: Label, to: Label)
        ensures { self.new.list ≡ self.old.list }
    {
        let fate = &mut self.fates[head.id as usize % BLOCKS];
        *fate = match *fate {
            Fate::Unseen => Fate::Leaves { to },
            Fate::Leaves { to: first } if first.id == to.id => Fate::Leaves { to },
            _ => Fate::Stays,
        };
    }

    fn is_kept(&self, head: Label) -> bool {
        match self.fates[head.id as usize % BLOCKS] {
            Fate::Stays => true,
            Fate::Unseen | Fate::Leaves { .. } | Fate::Ends { .. } => false,
        }
    }

    /// Notes what the block of the loop does, and where it may leave the loop. A loop that is kept
    /// stays so, whatever its other lines do.
    fn note_block(&mut self, f: &Func, l: &Loops, b: Label, head: Label)
        requires { Sized f.now × Shaped f.now × (b.id < f.now.nblocks) }
        ensures { self.new.list ≡ self.old.list }
    {
        if self.is_kept(head) {
            return;
        }
        let block = &f.blocks[b.id as usize];
        for row in block.insts.first..block.insts.first + block.insts.len {
            if !is_quiet(&f.insts[row as usize]) {
                self.keep(head);
                return;
            }
        }
        for k in 0..regs::edges(&block.term) {
            let to = regs::edge(f, &block.term, k);
            if !l.is_in(head, to) {
                self.note_exit(head, to);
                if l.depth[to.id as usize] >= l.depth[head.id as usize % BLOCKS] {
                    self.keep(head);
                }
            }
        }
    }

    /// Notes the loop as the writer of what its block writes. Two loops that write one register
    /// stay.
    fn note_writes(&mut self, f: &Func, b: Label, head: Label)
        requires { Sizes self.old × Sized f.now × Shaped f.now × (b.id < f.now.nblocks) }
        ensures { Sizes self.new }
    {
        let insts = f.blocks[b.id as usize].insts;
        for row in insts.first..insts.first + insts.len {
            regs::writes(f, &f.insts[row as usize], &mut self.list);
            for k in 0..self.list.len {
                let r = self.list.regs[k].id as usize;
                if let Some(other) = self.writers[r] {
                    if other.id != head.id {
                        self.keep(other);
                        self.keep(head);
                    }
                }
                self.writers[r] = Some(head);
            }
        }
    }

    /// Keeps each loop, but for the reader's own, that writes a listed register.
    fn keep_writers(&mut self, own: Option<Label>)
        requires { Sizes self.old × Below REGS (ids_of self.old.list) }
        ensures { self.new.list ≡ self.old.list }
    {
        for k in 0..self.list.len {
            if let Some(writer) = self.writers[self.list.regs[k].id as usize] {
                if !is(own, writer) {
                    self.keep(writer);
                }
            }
        }
    }

    fn note_reads(&mut self, f: &Func, b: Label, own: Option<Label>)
        requires { Sizes self.old × Sized f.now × Shaped f.now × (b.id < f.now.nblocks) }
        ensures { Sizes self.new }
    {
        let block = &f.blocks[b.id as usize];
        for row in block.insts.first..block.insts.first + block.insts.len {
            regs::reads(f, &f.insts[row as usize], &mut self.list);
            self.keep_writers(own);
        }
        regs::term_reads(f, &block.term, &mut self.list);
        self.keep_writers(own);
    }

    fn exit_of(&self, head: Option<Label>) -> Option<Label> {
        match self.fates[head?.id as usize % BLOCKS] {
            Fate::Ends { to } => Some(to),
            Fate::Unseen | Fate::Leaves { .. } | Fate::Stays => None,
        }
    }

    fn has_idle(&self, f: &Func) -> bool
        requires { Sized f.now }
    {
        for b in 0..f.nblocks {
            if let Fate::Ends { .. } = self.fates[b] {
                return true;
            }
        }
        false
    }

    /// Marks each loop with one way out that has a test that surely leaves.
    fn note_ends(&mut self, f: &Func, g: &Graph, l: &Loops)
        requires { Sized f.now × Shaped f.now }
        ensures { self.new.list ≡ self.old.list }
    {
        let mut list = Regs::new();
        for b in 0..f.nblocks {
            let block = Label { id: b as u32 };
            if let Some(head) = head_of(g, l, block) {
                let fate = &mut self.fates[head.id as usize % BLOCKS];
                if let Fate::Leaves { to } = *fate {
                    if surely_leaves(f, block, to, block, &mut list) {
                        *fate = Fate::Ends { to };
                        self.tests[head.id as usize % BLOCKS] = block;
                    }
                }
            }
        }
    }

    /// Fills `exits` and `spent`, and returns whether it found a loop.
    pub fn search(&mut self, f: &Func, g: &Graph, l: &Loops) -> bool
        requires { Sizes self.old × Sized f.now × Shaped f.now × Flowing f.now g.now }
        ensures { Sizes self.new }
    {
        for b in 0..f.nblocks {
            self.fates[b] = Fate::Unseen;
        }
        for b in 0..f.nblocks {
            let block = Label { id: b as u32 };
            if let Some(head) = head_of(g, l, block) {
                self.note_block(f, l, block, head);
            }
        }
        self.note_ends(f, g, l);
        if !self.has_idle(f) {
            return false;
        }
        for r in 0..f.nregs {
            self.writers[r] = None;
        }
        for b in 0..f.nblocks {
            let block = Label { id: b as u32 };
            let head = head_of(g, l, block);
            if let Some(_) = self.exit_of(head) {
                if let Some(own) = head {
                    self.note_writes(f, block, own);
                }
            }
        }
        for b in 0..f.nblocks {
            let block = Label { id: b as u32 };
            self.note_reads(f, block, head_of(g, l, block));
        }
        for b in 0..f.nblocks {
            let head = head_of(g, l, Label { id: b as u32 });
            self.exits[b] = self.exit_of(head);
            if let Some(own) = head {
                self.tests[b] = self.tests[own.id as usize % BLOCKS];
            }
        }
        for r in 0..f.nregs {
            self.spent[r] = match self.exit_of(self.writers[r]) {
                Some(_) => true,
                None => false,
            };
        }
        self.has_idle(f)
    }

    /// Whether each listed register is spent, or none is.
    fn all_listed(&self, spent: bool) -> bool
        requires { Sizes self.now × Below REGS (ids_of self.now.list) }
        ensures { T result → All (λ x. spent_at self.now x ≡ spent) (ids_of self.now.list) }
    {
        for k in 0..self.list.len {
            if self.spent[self.list.regs[k].id as usize] != spent {
                return false;
            }
        }
        true
    }

    /// Whether the block reads no spent register.
    fn may_stay(&mut self, f: &Func, block: &Block) -> bool
        requires { Sizes self.old × Sized f.now × Shaped f.now × IsBlock f.now block.now }
        ensures {
            Asked self.old self.new × (T result → MayStay self.new (code_of f.now block.now))
        }
    {
        for row in block.insts.first..block.insts.first + block.insts.len {
            regs::reads(f, &f.insts[row as usize], &mut self.list);
            if !self.all_listed(false) {
                return false;
            }
        }
        regs::term_reads(f, &block.term, &mut self.list);
        self.all_listed(false)
    }

    /// Whether the block only writes spent registers, and goes on to `exit` or stays idle.
    fn may_go(&mut self, f: &Func, block: &Block, exit: Label) -> bool
        requires { Sizes self.old × Sized f.now × Shaped f.now × IsBlock f.now block.now }
        ensures {
            Asked self.old self.new × (T result → MayGo self.new (code_of f.now block.now) exit.id)
        }
    {
        for row in block.insts.first..block.insts.first + block.insts.len {
            let inst = &f.insts[row as usize];
            regs::writes(f, inst, &mut self.list);
            if !is_quiet(inst) || !self.all_listed(true) {
                return false;
            }
        }
        if let Term::Return { .. } = block.term {
            return false;
        }
        for k in 0..regs::edges(&block.term) {
            let to = regs::edge(f, &block.term, k);
            if to.id != exit.id && !is(self.exits[to.id as usize], exit) {
                return false;
            }
        }
        true
    }

    /// Whether the loops that the search found do nothing.
    fn all_pass(&mut self, f: &Func) -> bool
        requires { Sizes self.old × Sized f.now × Shaped f.now }
        ensures { Sizes self.new × (T result → AllPass f.now self.new) }
    {
        for b in 0..f.nblocks {
            let passes = match self.exits[b] {
                Some(exit) => {
                    0 < exit.id
                        && (exit.id as usize) < f.nblocks
                        && self.may_go(f, &f.blocks[b], exit)
                }
                None => self.may_stay(f, &f.blocks[b]),
            };
            if !passes {
                return false;
            }
        }
        true
    }

    /// Whether they end.
    fn all_end(&mut self, f: &Func) -> bool
        requires { Sizes self.old × Sized f.now × Shaped f.now }
        ensures { Asked self.old self.new × (T result → AllEnd f.now self.new) }
    {
        for b in 0..f.nblocks {
            if let Some(exit) = self.exits[b] {
                let block = Label { id: b as u32 };
                if !surely_leaves(f, block, exit, self.tests[b], &mut self.list) {
                    return false;
                }
            }
        }
        true
    }

    /// Whether what the search found may be dropped.
    pub fn holds(&mut self, f: &Func) -> bool
        requires { Sizes self.old × Sized f.now × Shaped f.now }
        ensures { Sizes self.new × (T result → Checked f.now self.new) }
    {
        self.all_pass(f) && self.all_end(f)
    }

    /// Makes each block of an idle loop a jump to the loop's exit.
    pub fn drop_loops(&self, f: &mut Func)
        requires { Sized f.old × Shaped f.old × Checked f.old self.now }
        ensures { Sized f.new × Shaped f.new × Idled (graph f.old) (graph f.new) }
    {
        for b in 0..f.nblocks {
            if let Some(to) = self.exits[b] {
                f.blocks[b].insts = run::EMPTY;
                f.blocks[b].term = Term::Jump { to };
            }
        }
    }
}
