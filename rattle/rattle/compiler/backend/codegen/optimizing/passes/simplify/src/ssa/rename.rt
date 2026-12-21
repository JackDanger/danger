// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Places the phis, and gives each write a name of its own.

ghost { from Rattle.equation_func.specs.Views use Opened, StateOk, entry_rows };
ghost { from Rattle.mid.specs.Grown use IsOpen, RowsGrew };
ghost { from Rattle.mid.specs.Shape use Within as Within_ };
ghost { from Rattle.mid.specs.TheConstants use BLOCKS, REGS };
ghost { from Rattle.mid.types use Func, Inst };
ghost { from Rattle.mid_flow.specs.Entries use EntriesFound };
ghost { from Rattle.mid_flow.specs.Tree use InOrder };
ghost { from Rattle.mid_func.specs.Fits use InstFits };
ghost { from Rattle.simplify.specs.Kept use Good };
ghost { from Rattle.simplify.specs.Bounds.Ssa use Named, Renaming, ResultsBelow };
ghost { from Rattle.simplify.specs.View use Analyzed };

use crate::analyses::Analyses;
use crate::edit;
use crate::edit::Written;
use crate::link::Link;
use crate::ssa::roles::{PHIS, Role, Roles};
use crate::ssa::{Phi, Tables, Undo, steady};
use equation_func::Tables as Equations;
use ids::{ENTRY, Label, Run};
use mid::{Func, Inst, Operand, REGS, Reg};
use mid_flow::live::Live;
use mid_func::build;
use mid_func::regs::{edge, edges};
use support::bitset::Next;

#[derive(Drop)]
pub struct Renamer<'a> {
    pub f: &'a Func,
    pub out: &'a mut Func,
    pub analyses: &'a Analyses,
    pub t: &'a mut Tables,
    pub roles: &'a mut Roles,
}

impl Renamer<'_> {
    /// Places a phi in each block of the iterated frontier of `old`'s writers where `old` is live.
    pub fn place_phis(&mut self, old: Reg, number: usize)
        requires {
            Renaming self.old.f.now self.old.out.old self.old.analyses.now self.old.t.old
              self.old.roles.old
            × (old.id < self.old.f.now.nregs)
            × (number < self.old.analyses.now.live.count)
        }
        ensures {
            Renaming self.new.f.now self.new.out.old self.new.analyses.now self.new.t.old
              self.new.roles.old
            × (self.new.f.now ≡ self.old.f.now)
            × (self.new.out.new ≡ self.old.out.new)
            × (self.new.roles.new ≡ self.old.roles.new)
            × (self.new.t.new ≡ self.old.t.new)
            × (self.new.analyses.now ≡ self.old.analyses.now)
        }
    {
        let mut n = 0;
        let mut link = self.t.writers[number];
        while let Link::Row { row } = link {
            let block = self.t.listed[row as usize].block;
            if self.t.queued[block.id as usize].set_mark(old.id) {
                self.t.queue[n] = block;
                n += 1;
            }
            link = self.t.listed[row as usize].next;
        }
        while n > 0 {
            n -= 1;
            link = self.t.frontier[self.t.queue[n].id as usize];
            while let Link::Row { row } = link {
                let block = self.t.listed[row as usize].block;
                link = self.t.listed[row as usize].next;
                if self.analyses.graph.reached[block.id as usize]
                    && self
                        .analyses
                        .live
                        .is_live_in(&self.analyses.graph, block, number as u32)
                    && self.t.has_phi[block.id as usize].set_mark(old.id)
                {
                    self.add_phi(block, old);
                    if self.t.queued[block.id as usize].set_mark(old.id) {
                        self.t.queue[n] = block;
                        n += 1;
                    }
                }
            }
        }
    }

    fn add_phi(&mut self, block: Label, old: Reg)
        requires {
            Renaming self.old.f.now self.old.out.old self.old.analyses.now self.old.t.old
              self.old.roles.old
            × (block.id < self.old.f.now.nblocks)
            × (old.id < self.old.f.now.nregs)
        }
        ensures {
            Renaming self.new.f.now self.new.out.old self.new.analyses.now self.new.t.old
              self.new.roles.old
            × (self.new.f.now ≡ self.old.f.now)
            × (self.new.out.new ≡ self.old.out.new)
            × (self.new.roles.new ≡ self.old.roles.new)
            × (self.new.t.old.nlisted ≡ self.old.t.old.nlisted)
            × (self.new.t.old.listed ≡ self.old.t.old.listed)
            × (self.new.t.old.frontier ≡ self.old.t.old.frontier)
            × (self.new.t.old.queued ≡ self.old.t.old.queued)
            × (self.new.t.old.queue ≡ self.old.t.old.queue)
            × (self.new.t.new ≡ self.old.t.new)
            × (self.new.analyses.now ≡ self.old.analyses.now)
        }
    {
        let class = self.f.classes[old.id as usize];
        let reg = build::fresh(self.out, class);
        if self.t.nphis == PHIS {
            self.t.full = true;
            return;
        }
        let next = self.t.phis_of[block.id as usize];
        self.t.phis[self.t.nphis] = Phi { next, old, reg };
        self.t.phis_of[block.id as usize] = Link::Row {
            row: self.t.nphis as u32,
        };
        self.t.nphis += 1;
    }

    /// Returns a new register, which is `old`'s name from here on.
    fn fresh_name(&mut self, old: Reg) -> Reg
        requires {
            Renaming self.old.f.now self.old.out.old self.old.analyses.now self.old.t.old
              self.old.roles.old
            × (old.id < self.old.f.now.nregs)
        }
        ensures {
            Renaming self.new.f.now self.new.out.old self.new.analyses.now self.new.t.old
              self.new.roles.old
            × (self.new.f.now ≡ self.old.f.now)
            × (self.new.out.old.nresults ≡ self.old.out.old.nresults)
            × (self.new.t.old.nphis ≡ self.old.t.old.nphis)
            × (self.new.analyses.now ≡ self.old.analyses.now)
            × (self.new.out.new ≡ self.old.out.new)
            × (self.new.roles.new ≡ self.old.roles.new)
            × (self.new.t.new ≡ self.old.t.new)
            × RowsGrew self.old.out.old self.new.out.old
        }
    {
        let class = self.f.classes[old.id as usize];
        let new = build::fresh(self.out, class);
        self.roles.of[new.id as usize] = Role::Value;
        self.t
            .set_name(old, new, self.analyses.live.crosses[old.id as usize]);
        new
    }

    fn fresh_names(&mut self, results: Run) -> Run
        requires {
            Renaming self.old.f.now self.old.out.old self.old.analyses.now self.old.t.old
              self.old.roles.old
            × Within_ results self.old.f.now.nresults
            × ResultsBelow self.old.f.now results
        }
        ensures {
            Renaming self.new.f.now self.new.out.old self.new.analyses.now self.new.t.old
              self.new.roles.old
            × (self.new.f.now ≡ self.old.f.now)
            × (self.new.out.new ≡ self.old.out.new)
            × (self.new.roles.new ≡ self.old.roles.new)
            × (self.new.t.new ≡ self.old.t.new)
            × (self.new.analyses.now ≡ self.old.analyses.now)
            × RowsGrew self.old.out.old self.new.out.old
        }
    {
        let first = self.out.nresults;
        for k in 0..results.len {
            let old = self.f.results[(results.first + k) as usize];
            let new = self.fresh_name(old);
            build::push_result(self.out, new);
        }
        support::run::from(first, self.out.nresults)
    }

    /// A register that is live at the function's entry holds one arbitrary value for all its reads.
    /// Parameters get a havoc too, which is dead once they are named.
    fn havoc_live_in(&mut self)
        requires {
            Renaming self.old.f.now self.old.out.old self.old.analyses.now self.old.t.old
              self.old.roles.old
        }
        ensures {
            Renaming self.new.f.now self.new.out.old self.new.analyses.now self.new.t.old
              self.new.roles.old
            × (self.new.f.now ≡ self.old.f.now)
            × (self.new.analyses.now ≡ self.old.analyses.now)
            × (self.new.out.new ≡ self.old.out.new)
            × (self.new.roles.new ≡ self.old.roles.new)
            × (self.new.t.new ≡ self.old.t.new)
            × RowsGrew self.old.out.old self.new.out.old
        }
    {
        let mut from = 0;
        while let Next::Member { x } = self
            .analyses
            .live
            .next_live_in(&self.analyses.graph, ENTRY, from)
        {
            let old = self.analyses.live.numbered[x as usize];
            let dst = self.fresh_name(old);
            self.t.steady.is_alone[x as usize] = false;
            build::push(self.out, Inst::Havoc { dst });
            from = x + 1;
        }
    }

    /// Gives each register the name that it has at the start of the block.
    pub fn enter_block(&mut self, b: Label)
        requires {
            Renaming self.old.f.now self.old.out.old self.old.analyses.now self.old.t.old
              self.old.roles.old
            × InOrder self.old.analyses.now.graph b.id
        }
        ensures {
            Renaming self.new.f.now self.new.out.old self.new.analyses.now self.new.t.old
              self.new.roles.old
            × (self.new.f.now ≡ self.old.f.now)
            × (self.new.analyses.now ≡ self.old.analyses.now)
            × (self.new.out.new ≡ self.old.out.new)
            × (self.new.roles.new ≡ self.old.roles.new)
            × (self.new.t.new ≡ self.old.t.new)
            × IsOpen self.new.out.old b.id
        }
    {
        let depth = self.analyses.dom.depth[b.id as usize] as usize;
        build::start(self.out, b);
        if depth == 0 {
            self.havoc_live_in();
        } else {
            while self.t.nlog > self.t.log_at_depth[depth - 1] {
                self.t.nlog -= 1;
                let Undo { old, was } = self.t.log[self.t.nlog];
                self.t.names[old.id as usize] = was;
            }
        }
        let mut link = self.t.phis_of[b.id as usize];
        while let Link::Row { row } = link {
            let phi = self.t.phis[row as usize];
            self.t.set_name(phi.old, phi.reg, true);
            link = phi.next;
        }
    }

    /// Proposes the names at the start of the block, which made the registers from `made` on.
    pub fn propose_entry(&mut self, eq: &mut Equations, b: Label, made: usize) -> steady::Start
        requires {
            Renaming self.old.f.now self.old.out.old self.old.analyses.now self.old.t.old
              self.old.roles.old
            × InOrder self.old.analyses.now.graph b.id
            × StateOk eq.old.state
            × (eq.old.entries.len ≤ entry_rows)
        }
        ensures {
            Renaming self.new.f.now self.new.out.old self.new.analyses.now self.new.t.old
              self.new.roles.old
            × (self.new.f.now ≡ self.old.f.now)
            × (self.new.analyses.now ≡ self.old.analyses.now)
            × (self.new.out.new ≡ self.old.out.new)
            × (self.new.roles.new ≡ self.old.roles.new)
            × (self.new.t.new ≡ self.old.t.new)
            × StateOk eq.new.state
            × (eq.new.entries.len ≤ entry_rows)
            × (self.new.out.old ≡ self.old.out.old)
        }
    {
        let is_entry = b.id == ENTRY.id;
        let live = &self.analyses.live;
        if is_entry {
            self.t.steady.clear(live);
            self.t.steady.pass_params(self.f, live);
        }
        propose_names(self.analyses, self.t, eq, b);
        // The other blocks need the parameters' names until they are proposed as steady.
        if is_entry {
            self.t.steady.clear(live);
        }
        steady::Start {
            logged: self.t.nlog,
            made,
            is_entry,
        }
    }

    fn read_phis(&mut self, block: Label)
        requires {
            Renaming self.old.f.now self.old.out.old self.old.analyses.now self.old.t.old
              self.old.roles.old
            × (block.id < self.old.f.now.nblocks)
        }
        ensures {
            Renaming self.new.f.now self.new.out.old self.new.analyses.now self.new.t.old
              self.new.roles.old
            × (self.new.f.now ≡ self.old.f.now)
            × (self.new.out.new ≡ self.old.out.new)
            × (self.new.roles.new ≡ self.old.roles.new)
            × (self.new.t.new ≡ self.old.t.new)
            × (self.new.analyses.now ≡ self.old.analyses.now)
            × RowsGrew self.old.out.old self.new.out.old
        }
    {
        let mut link = self.t.phis_of[block.id as usize];
        while let Link::Row { row: nth } = link {
            let phi = self.t.phis[nth as usize];
            let result = self.fresh_name(phi.old);
            self.roles.of[phi.reg.id as usize] = Role::Phi { block, result, nth };
            let src = Operand::Reg { reg: phi.reg };
            build::push(self.out, Inst::Move { dst: result, src });
            link = phi.next;
        }
    }

    pub fn rename_block(&mut self, b: Label)
        requires {
            Renaming self.old.f.now self.old.out.old self.old.analyses.now self.old.t.old
              self.old.roles.old
            × InOrder self.old.analyses.now.graph b.id
            × IsOpen self.old.out.old b.id
        }
        ensures {
            Renaming self.new.f.now self.new.out.old self.new.analyses.now self.new.t.old
              self.new.roles.old
            × (self.new.f.now ≡ self.old.f.now)
            × (self.new.out.new ≡ self.old.out.new)
            × (self.new.roles.new ≡ self.old.roles.new)
            × (self.new.t.new ≡ self.old.t.new)
            × (self.new.analyses.now ≡ self.old.analyses.now)
        }
    {
        let depth = self.analyses.dom.depth[b.id as usize] as usize;
        if b.id == ENTRY.id {
            let params = self.f.params;
            self.out.params = self.fresh_names(params);
        }
        self.read_phis(b);
        let block = self.f.blocks[b.id as usize];
        for k in 0..block.insts.len {
            let f = self.f;
            self.rename_inst(&f.insts[(block.insts.first + k) as usize]);
        }
        for k in 0..edges(&block.term) {
            let to = edge(self.f, &block.term, k);
            self.write_phi_inputs(b, to);
        }
        let term = edit::renamed_term(self.f, self.out, &self.t.names, block.term);
        build::end(self.out, b, term);
        self.t.log_at_depth[depth] = self.t.nlog;
    }

    /// A move within a class is dropped: its destination takes the name of its source. One that has
    /// no rows of liveness needs a name of its own, for the check to be told once.
    fn rename_move(&mut self, dst: Reg, src: Operand)
        requires {
            Renaming self.old.f.now self.old.out.old self.old.analyses.now self.old.t.old
              self.old.roles.old
            × InstFits self.old.f.now (Inst.Move dst src)
        }
        ensures {
            Renaming self.new.f.now self.new.out.old self.new.analyses.now self.new.t.old
              self.new.roles.old
            × (self.new.f.now ≡ self.old.f.now)
            × (self.new.out.new ≡ self.old.out.new)
            × (self.new.roles.new ≡ self.old.roles.new)
            × (self.new.t.new ≡ self.old.t.new)
            × (self.new.analyses.now ≡ self.old.analyses.now)
            × RowsGrew self.old.out.old self.new.out.old
        }
    {
        if let Operand::Reg { reg } = src {
            if self.f.classes[dst.id as usize] == self.f.classes[reg.id as usize]
                && !self.analyses.live.is_left_out(dst)
            {
                let new = self.t.names[reg.id as usize];
                self.t
                    .set_name(dst, new, self.analyses.live.crosses[dst.id as usize]);
                return;
            }
        }
        let src = edit::renamed_operand(&self.t.names, src);
        let dst = self.fresh_name(dst);
        build::push(self.out, Inst::Move { dst, src });
    }

    /// Writes the commonest lines straight from their parts.
    fn rename_inst(&mut self, inst: &Inst)
        requires {
            Renaming self.old.f.now self.old.out.old self.old.analyses.now self.old.t.old
              self.old.roles.old
            × InstFits self.old.f.now inst.now
        }
        ensures {
            Renaming self.new.f.now self.new.out.old self.new.analyses.now self.new.t.old
              self.new.roles.old
            × (self.new.f.now ≡ self.old.f.now)
            × (self.new.out.new ≡ self.old.out.new)
            × (self.new.roles.new ≡ self.old.roles.new)
            × (self.new.t.new ≡ self.old.t.new)
            × (self.new.analyses.now ≡ self.old.analyses.now)
            × RowsGrew self.old.out.old self.new.out.old
        }
    {
        match *inst {
            Inst::Move { dst, src } => self.rename_move(dst, src),
            Inst::Bin {
                op,
                s,
                dst,
                lhs,
                rhs,
            } => {
                let lhs = edit::renamed_operand(&self.t.names, lhs);
                let rhs = edit::renamed_operand(&self.t.names, rhs);
                let dst = self.fresh_name(dst);
                build::push(
                    self.out,
                    Inst::Bin {
                        op,
                        s,
                        dst,
                        lhs,
                        rhs,
                    },
                );
            }
            Inst::Havoc { dst } => {
                let dst = self.fresh_name(dst);
                build::push(self.out, Inst::Havoc { dst });
            }
            Inst::Zext { from, dst, src } => {
                let src = self.t.names[src.id as usize];
                let dst = self.fresh_name(dst);
                build::push(self.out, Inst::Zext { from, dst, src });
            }
            Inst::Load { w, dst, addr } => {
                let addr = edit::renamed_addr(&self.t.names, addr);
                let dst = self.fresh_name(dst);
                build::push(self.out, Inst::Load { w, dst, addr });
            }
            Inst::Lea { dst, addr } => {
                let addr = edit::renamed_addr(&self.t.names, addr);
                let dst = self.fresh_name(dst);
                build::push(self.out, Inst::Lea { dst, addr });
            }
            Inst::Store { w, addr, src } => {
                let addr = edit::renamed_addr(&self.t.names, addr);
                let src = edit::renamed_operand(&self.t.names, src);
                build::push(self.out, Inst::Store { w, addr, src });
            }
            _ => self.rename_other(*inst),
        }
    }

    fn rename_other(&mut self, inst: Inst)
        requires {
            Renaming self.old.f.now self.old.out.old self.old.analyses.now self.old.t.old
              self.old.roles.old
            × InstFits self.old.f.now inst
        }
        ensures {
            Renaming self.new.f.now self.new.out.old self.new.analyses.now self.new.t.old
              self.new.roles.old
            × (self.new.f.now ≡ self.old.f.now)
            × (self.new.out.new ≡ self.old.out.new)
            × (self.new.roles.new ≡ self.old.roles.new)
            × (self.new.t.new ≡ self.old.t.new)
            × (self.new.analyses.now ≡ self.old.analyses.now)
            × RowsGrew self.old.out.old self.new.out.old
        }
    {
        let mut renamed = edit::with_reads_renamed(self.f, self.out, &self.t.names, inst);
        if let Inst::Call { results, .. } = &mut renamed {
            *results = self.fresh_names(*results);
        } else if let Written::One { dst } = edit::written_by(&renamed) {
            let new = self.fresh_name(dst);
            renamed = edit::with_dst(renamed, new);
        }
        build::push(self.out, renamed);
    }

    fn write_phi_inputs(&mut self, from: Label, to: Label)
        requires {
            Renaming self.old.f.now self.old.out.old self.old.analyses.now self.old.t.old
              self.old.roles.old
            × (to.id < self.old.f.now.nblocks)
        }
        ensures {
            Renaming self.new.f.now self.new.out.old self.new.analyses.now self.new.t.old
              self.new.roles.old
            × (self.new.f.now ≡ self.old.f.now)
            × (self.new.out.new ≡ self.old.out.new)
            × (self.new.roles.new ≡ self.old.roles.new)
            × (self.new.t.new ≡ self.old.t.new)
            × (self.new.analyses.now ≡ self.old.analyses.now)
            × RowsGrew self.old.out.old self.new.out.old
        }
    {
        if !self.t.fed[to.id as usize].set_mark(from.id) {
            return;
        }
        let mut link = self.t.phis_of[to.id as usize];
        while let Link::Row { row } = link {
            let phi = self.t.phis[row as usize];
            let src = Operand::Reg {
                reg: self.t.names[phi.old.id as usize],
            };
            build::push(self.out, Inst::Move { dst: phi.reg, src });
            link = phi.next;
        }
    }
}

/// Proposes the names of the live registers whose number is `first` above a bit of the word.
fn propose_word(live: &Live, t: &Tables, eq: &mut Equations, b: Label, first: usize, word: u64)
    requires {
        Named live.now REGS × (b.id < BLOCKS) × Opened eq.old.entries b.id × (first ≤ 2 ^ 32)
    }
    ensures { Opened eq.new.entries b.id × (eq.new.state ≡ eq.old.state) }
{
    let mut left = word;
    while left != 0 {
        let x = first + u64::trailing_zeros(left) as usize;
        left &= left - 1;
        if x < live.count {
            let old = live.numbered[x];
            check_rename::propose(eq, b, old, t.names[old.id as usize]);
        }
    }
}

pub fn propose_names(a: &Analyses, t: &Tables, eq: &mut Equations, b: Label)
    requires {
        ((f : Func) × Good f × Analyzed a.now f × EntriesFound a.now.live a.now.graph f)
        × InOrder a.now.graph b.id
        × StateOk eq.old.state
        × (eq.old.entries.len ≤ entry_rows)
    }
    ensures { StateOk eq.new.state × (eq.new.entries.len ≤ entry_rows) }
{
    check_rename::open(eq, b);
    let mut link = a.live.first_row(&a.graph, b);
    while link != 0 {
        let row = a.live.entries.row(link);
        let word = row.word as usize;
        propose_word(
            &a.live,
            t,
            eq,
            b,
            word * 64,
            row.bits & !t.steady.told(word),
        );
        link = row.next;
    }
}
