// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A chain of tests of one register, or a switch on it, that only picks values. Each value is
//! computed from the register above the tests, and each arm then passes that on, so that the tests
//! decide nothing and `tidy` drops them. `chain`, `arms` and `table` propose the computation, and
//! `agrees` decides whether it is used. `orders` proposes in the same way for a comparison that
//! answers less, equal or greater, which `region` and `uses` find.

ghost { from Rattle.simplify.specs.Kept use Good };
ghost { from Rattle.simplify.specs.TheConstants use walk-deciding-lookup-HINTS as HINTS };
ghost {
  from Rattle.simplify.specs.Walk.Lookup use
    ChainFits, HereReads, LookKept, LookOk, Proposed, Proposes, ReadsHere, SharedIn, ShiftHere,
    TurnedIs
};
ghost { from Rattle.simplify.specs.Walk.Told use Live, WalkOk, out_of };
ghost { from RattleLemmas.Tests use Passes as T };

pub mod agrees;
mod arms;
pub mod chain;
mod orders;
mod region;
mod table;
pub mod uses;

use crate::link::Link;
use crate::ssa::roles::{PHIS, Role};
use crate::values::known;
use crate::walk::deciding::keys;
use crate::walk::state;
use crate::walk::state::Walk;
use crate::walk::tables::phis;
use crate::walk::tables::values::Values;
use arms::Shared;
use chain::{Chain, KEYS};
use ids::{Class, Label};
use mid::{Func, Inst, Operand, REGS, Reg, Term};
use mid_flow::dom::Dom;
use mid_func::operand::{reg, same};
use table::Form;

const HINTS: usize = wide_limits::PICKED_VALUES;

/// A phi has one mark at most.
const MARKS: usize = PHIS;

/// `picked` is computed from `key`, and is one constant from `end` up. `value` is computed from it.
#[derive(Clone, Copy)]
pub struct Hint {
    pub key: Reg,
    pub end: u64,
    pub picked: Operand,
    pub value: Operand,
    /// Where the log holds `key`, and then `value`, as long as they are in scope.
    pub at: usize,
}

/// The phi numbered `nth` is thought to take the value of a hint.
#[derive(Clone, Copy)]
pub struct Mark {
    pub nth: u32,
    pub hint: u32,
}

#[derive(Drop)]
pub struct Tables {
    /// The next walk makes proposals.
    pub is_wanted: bool,
    /// The first threading has looked for chains of tests. Later ones seldom find one, so they do
    /// not look.
    pub was_tried: bool,
    /// The next walk also copies a block where the block after its test only tests a value that the
    /// copy makes known.
    pub looks_on: bool,
    pub hints: [Hint; HINTS],
    pub nhints: usize,
    pub marks: [Mark; MARKS],
    pub nmarks: usize,
    /// Hash tables with one row for each slot, where a number is its own hash. A row counts only if
    /// it is in use and has the number. The first finds a phi's mark, and the second the first hint
    /// whose value is its own key.
    pub mark_of: [u32; PHIS],
    pub answer_of: [u32; REGS],
    /// For each key of the chain in hand, the block that its tests lead to, and what it picks.
    pub arms: [Label; KEYS],
    pub values: [u64; KEYS],
}

impl Tables {
    pub fn clear(&mut self)
        ensures { LookOk self.new }
    {
        self.nhints = 0;
        self.nmarks = 0;
    }

    /// The row of the hint for this phi.
    fn marked(&self, nth: u32) -> Option<u32>
        requires { LookOk self.now }
    {
        let row = self.mark_of[nth as usize % PHIS] as usize;
        if row < self.nmarks && self.marks[row].nth == nth {
            Some(self.marks[row].hint)
        } else {
            None
        }
    }

    fn value_for(&self, nth: u32) -> Option<Operand>
        requires { LookOk self.now }
    {
        let row = self.marked(nth)?;
        Some(self.hints[row as usize % HINTS].value)
    }

    /// Whether `orders` proposed the value, whose hint is its own key.
    fn is_answer(&self, value: Operand) -> bool
        requires { LookOk self.now }
    {
        let Operand::Reg { reg: key } = value else {
            return false;
        };
        let row = self.answer_of[key.id as usize % REGS] as usize;
        row < self.nhints && self.hints[row].key.id == key.id && same(self.hints[row].value, value)
    }

    /// Adds the hint that the latest marks name.
    fn push(&mut self, hint: Hint)
        requires { LookOk self.old × (self.old.nhints < HINTS) }
        ensures { LookOk self.new × (self.new.arms ≡ self.old.arms) }
    {
        if same(reg(hint.key), hint.value) && !self.is_answer(hint.value) {
            self.answer_of[hint.key.id as usize % REGS] = self.nhints as u32;
        }
        self.hints[self.nhints] = hint;
        self.nhints += 1;
    }

    /// Marks the phi with the next hint.
    fn mark(&mut self, nth: u32)
        requires { LookOk self.old }
        ensures { LookKept self.old self.new }
    {
        if let None = self.marked(nth) {
            if self.nmarks < MARKS {
                let hint = self.nhints as u32;
                self.marks[self.nmarks] = Mark { nth, hint };
                self.mark_of[nth as usize % PHIS] = self.nmarks as u32;
                self.nmarks += 1;
            }
        }
    }
}

/// Whether the proposals are only tried, or written.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Pass {
    Try,
    Write,
}

/// Whether what the arms shift is written above the end of this block, so that it can be read here.
fn is_here(f: &Func, v: &Values, dom: &Dom, block: Label, shared: Shared) -> bool
    requires { HereReads f.now v.now dom.now block }
    ensures { T result → ShiftHere f.now v.now dom.now block shared × SharedIn f.now shared }
{
    let Shared::Shift { lhs, .. } = shared else {
        return true;
    };
    if lhs.id as usize >= f.nregs {
        return false;
    }
    let named = v.names[lhs.id as usize];
    if !phis::is_above(dom, v, f.nregs, block, reg(named)) {
        return false;
    }
    let link = v.writer[named.id as usize];
    let Link::Row { .. } = link else {
        return false;
    };
    true
}

fn propose_for(w: &mut Walk, look: &mut Tables, c: &Chain, phi: Reg, nth: u32, pass: Pass) -> bool
    requires {
        WalkOk w.old
        × Good w.old.f.now
        × LookOk look.old
        × ChainFits w.old.f.now (out_of w.old) look.old c.now
        × (phi.id < w.old.f.now.nregs)
    }
    ensures { Proposed w.old w.new c.now.key × LookOk look.new × (look.new.arms ≡ look.old.arms) }
{
    if let Some(_) = look.marked(nth) {
        return false;
    }
    if w.f.classes[phi.id as usize] != Class::Int {
        return false;
    }
    if look.nhints == HINTS {
        return false;
    }
    let shared = arms::shared_by(w.f, w.roles, look, c, phi);
    if !is_here(w.f, &w.t.values, &w.analyses.dom, w.block, shared) {
        return false;
    }
    if !arms::fill_values(w.f, w.roles, look, c, phi, shared, pass) {
        return false;
    }
    let mut form = Form::new();
    if !form.fit(&look.values, c) {
        return false;
    }
    let Pass::Write = pass else {
        return true;
    };
    let picked = table::emit(w, c, &form);
    let value = table::apply(w, shared, picked);
    let at = w.t.values.nlog;
    w.keep(reg(c.key));
    w.keep(value);
    look.mark(nth);
    look.push(Hint {
        key: c.key,
        end: form.end,
        picked,
        value,
        at,
    });
    true
}

#[derive(Drop, PartialEq, Eq)]
enum Row {
    Other,
    Phi,
    Failed,
}

/// Proposes for the phi that the row moves, if it moves one.
fn propose_row(w: &mut Walk, look: &mut Tables, c: &Chain, k: u32, pass: Pass) -> Row
    requires {
        WalkOk w.old
        × Good w.old.f.now
        × LookOk look.old
        × ChainFits w.old.f.now (out_of w.old) look.old c.now
        × (k < w.old.f.now.ninsts)
    }
    ensures { Proposed w.old w.new c.now.key × LookOk look.new × (look.new.arms ≡ look.old.arms) }
{
    let inst = w.f.insts[k as usize];
    let Inst::Move { src, .. } = inst else {
        return Row::Other;
    };
    let Operand::Reg { reg: phi } = src else {
        return Row::Other;
    };
    let role = w.roles.of[phi.id as usize];
    let Role::Phi { nth, .. } = role else {
        return Row::Other;
    };
    if !propose_for(w, look, c, phi, nth, pass) {
        return Row::Failed;
    }
    Row::Phi
}

/// Returns whether the chain's merge has phis, and each has a proposal.
fn propose_all(w: &mut Walk, look: &mut Tables, c: &Chain, pass: Pass) -> bool
    requires {
        WalkOk w.old
        × Good w.old.f.now
        × LookOk look.old
        × ChainFits w.old.f.now (out_of w.old) look.old c.now
    }
    ensures { Proposed w.old w.new c.now.key × LookOk look.new × (look.new.arms ≡ look.old.arms) }
{
    let insts = w.f.blocks[c.merge.id as usize].insts;
    let mut any = false;
    for k in insts.first..insts.first + insts.len {
        match propose_row(w, look, c, k, pass) {
            Row::Other => {}
            Row::Phi => any = true,
            Row::Failed => return false,
        }
    }
    any
}

fn propose_chain(w: &mut Walk, look: &mut Tables, c: &Chain)
    requires {
        WalkOk w.old
        × Good w.old.f.now
        × LookOk look.old
        × ChainFits w.old.f.now (out_of w.old) look.old c.now
    }
    ensures { Proposed w.old w.new c.now.key × LookOk look.new }
{
    if !propose_all(w, look, c, Pass::Try) {
        return;
    }
    propose_all(w, look, c, Pass::Write);
}

/// Notes the number that the block's switch is on, where a select of numbers gave it and its test
/// is decided here.
fn settle_key(w: &mut Walk)
    requires { WalkOk w.old × Good w.old.f.now }
    ensures { Proposes w.old w.new × (w.new.f ≡ w.old.f) }
{
    let term = w.f.blocks[w.block.id as usize].term;
    let Term::Switch { on, .. } = term else {
        return;
    };
    let key = reg(w.t.values.names[on.id as usize]);
    let found = agrees::settled(w.out, w.t, &w.analyses.dom, w.block, key);
    if let Operand::Imm { bits } = found {
        w.narrow(key, known::exactly(bits));
    }
}

/// At the end of a block, settles what it tests, and computes what the tests below it pick.
#[inline(always)]
pub fn propose(w: &mut Walk, look: &mut Tables)
    requires { WalkOk w.old × Good w.old.f.now × LookOk look.old }
    ensures { Proposes w.old w.new × LookOk look.new }
{
    settle_key(w);
    propose_picks(w, look);
}

#[inline(always)]
fn propose_picks(w: &mut Walk, look: &mut Tables)
    requires { WalkOk w.old × Good w.old.f.now × LookOk look.old }
    ensures { Proposes w.old w.new × LookOk look.new }
{
    if !look.is_wanted {
        return;
    }
    if let Some(merge) = orders::merge_below(w, look) {
        return orders::propose(w, look, merge);
    }
    let Some(source) = chain::tested_by(&w.f.blocks[w.block.id as usize].term) else {
        return;
    };
    let key = w.t.values.names[source.id as usize];
    let k = w.t.values.known_of(reg(key));
    if keys::starts_chain(w.out, &w.t.values, key) {
        return;
    }
    let Some(chain) = chain::below(w.f, w.analyses, w.block, look, key, k) else {
        return;
    };
    propose_chain(w, look, &chain);
}

/// The input of a phi: the value computed above, where that is the same here, or the side that a
/// select takes here.
pub fn phi_input(
    out: &Func,
    t: &state::Tables,
    dom: &Dom,
    block: Label,
    look: &Tables,
    term: &Term,
    nth: u32,
    input: Operand,
) -> Operand
    requires { ReadsHere out.now t.now dom.now block × LookOk look.now × Live out.now input }
    ensures { TurnedIs out.now t.now dom.now block input result }
{
    let Term::Jump { .. } = *term else {
        return input;
    };
    let Some(row) = look.marked(nth) else {
        return agrees::settled(out, t, dom, block, input);
    };
    if row as usize >= look.nhints {
        return input;
    }
    let hint = look.hints[row as usize];
    if !agrees::stands(out, &t.values, &hint) {
        return input;
    }
    if !agrees::holds(out, t, dom, block, &hint, input) {
        return input;
    }
    hint.value
}
