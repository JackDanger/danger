// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A ladder of tests of one register for numbers becomes a switch at each rung, over the rungs
//! below it. A way back to the ladder from an arm knows the number, so the next walk decides it.

ghost { from Rattle.ids.specs.Rows use rows };
ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.mid.specs.Shape use Within as Within_ };
ghost { from Rattle.mid.specs.TheConstants use BLOCKS, LISTS };
ghost { from Rattle.mid_flow.specs.Flow use Flowing };
ghost { from Rattle.mid_flow.specs.Tree use InOrder };
ghost { from Rattle.mid_func.specs.Copied use Pushed_cases, up_to };
ghost { from Rattle.simplify.specs.Kept use Good, Kept as Kept_ };
ghost { from Rattle.simplify.specs.Laddering use RestOf, RungOf, RungsIn, others_of };
ghost { from Rattle.simplify.specs.TheConstants use branches-ladders-MIN_RUNGS as MIN_RUNGS };
ghost { from Rattle.simplify.specs.View use Analyzed };
ghost { from RattleLemmas.Options use IfSome };

use crate::analyses::Analyses;
use crate::blocks::all_nops;
use crate::branches::spans;
use expand::switch;
use ids::{Case, Label, Run};
use machine::Width;
use mid::{Cond, Func, Inst, LISTS, Operand, Otherwise, Reg, Term, Test};
use mid_flow::graph::Graph;
use mid_func::build;
use support::{run, word};

/// A shorter ladder stays.
pub const MIN_RUNGS: usize = 12;

/// The same, once no walk follows.
pub const MIN_LATE_RUNGS: usize = 3;

/// The most rungs joined at once. Each rung copies the cases below it, so a ladder of more than a
/// few hundred rungs fills the table of cases and is joined in part.
const RUNGS: usize = 128;

/// The most jumps that a rung may stand behind.
const MAX_JUMPS: u32 = 3;

/// A test whether the register holds the key.
#[derive(Clone, Copy)]
struct Rung {
    on: Reg,
    key: u64,
    yes: Label,
    no: Label,
}

fn rung_of(term: Term) -> Option<Rung>
    ensures { RungOf term result }
{
    let Term::Branch {
        test: Test::Int {
            cond,
            w: Width::W64,
            lhs: Operand::Reg { reg: on },
            rhs: Operand::Imm { bits: key },
        },
        yes,
        no,
    } = term
    else {
        return None;
    };
    match cond {
        Cond::Eq => Some(Rung { on, key, yes, no }),
        Cond::Ne => Some(Rung {
            on,
            key,
            yes: no,
            no: yes,
        }),
        _ => None,
    }
}

/// Whether the lines only compute a value, so that sinking them may empty the block.
fn only_cheap(f: &Func, insts: Run) -> bool
    requires { Good f.now × Within_ insts f.now.ninsts }
{
    for k in insts.first..insts.first + insts.len {
        match f.insts[k as usize] {
            Inst::Nop | Inst::Move { .. } | Inst::Set { .. } | Inst::Address { .. } => {}
            _ => return false,
        }
    }
    true
}

/// Where `from` comes to, past jumps from blocks that may be emptied.
fn past_jumps(f: &Func, from: Label) -> Label
    requires { Good f.now × (from.id < f.now.nblocks) }
    ensures { result.id < f.now.nblocks }
{
    let mut at = from;
    for counter in 0..MAX_JUMPS {
        let block = f.blocks[at.id as usize];
        match block.term {
            Term::Jump { to } if only_cheap(f, block.insts) => at = to,
            _ => return at,
        }
    }
    at
}

/// Whether some ladder is long enough, once its rungs are emptied.
pub fn is_likely(f: &Func, g: &Graph) -> bool
    requires { Good f.now × Flowing f.now g.now }
{
    for i in 0..g.norder {
        let Some(top) = rung_of(f.blocks[g.order[i].id as usize].term) else {
            continue;
        };
        let mut at = top;
        let mut count = 1;
        while count < MIN_RUNGS {
            let block = f.blocks[past_jumps(f, at.no).id as usize];
            match rung_of(block.term) {
                Some(next) if next.on.id == top.on.id && only_cheap(f, block.insts) => at = next,
                _ => break,
            }
            count += 1;
        }
        if count == MIN_RUNGS {
            return true;
        }
    }
    false
}

/// A test of a register for a number, at any width, and where a miss goes.
#[derive(Clone, Copy)]
struct Asked {
    on: Reg,
    miss: Label,
}

fn asked(f: &Func, b: Label) -> Option<Asked>
    requires { Good f.now × (b.id < f.now.nblocks) }
    ensures { IfSome result λ found. found.miss.id < f.now.nblocks }
{
    let term = f.blocks[b.id as usize].term;
    let Term::Branch { test, yes, no } = term else {
        return None;
    };
    let Test::Int {
        cond,
        lhs: Operand::Reg { reg: on },
        rhs: Operand::Imm { .. },
        ..
    } = test
    else {
        return None;
    };
    match cond {
        Cond::Eq => Some(Asked { on, miss: no }),
        Cond::Ne => Some(Asked { on, miss: yes }),
        _ => None,
    }
}

/// Whether the block's test is one of at least `least` in a row of one register.
pub fn is_in_ladder(f: &Func, a: &Analyses, b: Label, least: usize) -> bool
    requires { Good f.now × Analyzed a.now f.now × InOrder a.now.graph b.id }
{
    let Some(first) = asked(f, b) else {
        return false;
    };
    let mut count = 1;
    let mut miss = first.miss;
    'below: while count < least {
        match asked(f, past_jumps(f, miss)) {
            Some(next) if next.on.id == first.on.id => miss = next.miss,
            _ => break,
        }
        count += 1;
    }
    let mut at = b;
    'above: while count < least && a.graph.rank[at.id as usize] > 0 {
        let above = a.dom.idom[at.id as usize];
        match asked(f, above) {
            Some(last) if last.on.id == first.on.id && past_jumps(f, last.miss).id == at.id => {
                at = above
            }
            _ => break,
        }
        count += 1;
    }
    count >= least
}

/// What the switch of a rung takes from the block below it.
#[derive(Clone, Copy)]
struct Rest {
    cases: Run,
    otherwise: Otherwise,
}

/// A switch below the rung hands on its cases, if it does nothing else. Any other block is where a
/// miss goes.
fn rest_of(f: &Func, r: Rung) -> Rest
    requires { Good f.now × (r.no.id < f.now.nblocks) }
    ensures { RestOf f.now r result }
{
    let below = f.blocks[r.no.id as usize];
    match below.term {
        Term::Switch {
            on,
            cases,
            otherwise,
        } if on.id == r.on.id && cases.len as usize <= RUNGS && all_nops(f, below.insts) => {
            Rest { cases, otherwise }
        }
        _ => Rest {
            cases: run::EMPTY,
            otherwise: Otherwise::Goto { to: r.no },
        },
    }
}

/// Pushes the case, and after it those of the run that have another key.
fn push_over(f: &mut Func, top: Case, cases: Run)
    requires {
        Sized f.old
        × (f.old.full ≡ false)
        × Within_ cases f.old.ncases
        × (f.old.ncases + cases.len < LISTS)
    }
    ensures {
        Pushed_cases f.old f.new
          (up_to f.old.ncases f.new.ncases)
          (top ∷ others_of top.key (rows f.old.cases cases))
        × (f.new.full ≡ false)
        × (f.new.ncases ≤ f.old.ncases + cases.len + 1)
    }
{
    build::push_case(f, top);
    for k in 0..cases.len {
        let case = f.cases[(cases.first + k) as usize];
        if case.key != top.key {
            build::push_case(f, case);
        }
    }
}

/// Makes a switch of the block's test, which takes in the switch of an empty block below it.
/// Returns whether it did.
fn join(f: &mut Func, b: Label) -> bool
    requires { Good f.old × (b.id < f.old.nblocks) }
    ensures {
        Kept_ f.old f.new × (f.new.nblocks ≡ f.old.nblocks) × (result ≡ false → f.new ≡ f.old)
    }
{
    let Some(r) = rung_of(f.blocks[b.id as usize].term) else {
        return false;
    };
    if f.ncases + RUNGS + 1 >= LISTS {
        return false;
    }
    let rest = rest_of(f, r);
    let first = f.ncases;
    let top = Case {
        key: r.key,
        to: r.yes,
    };
    push_over(f, top, rest.cases);
    f.blocks[b.id as usize].term = Term::Switch {
        on: r.on,
        cases: run::from(first, f.ncases),
        otherwise: rest.otherwise,
    };
    true
}

/// The keys of a short ladder, each with the block that it leads to.
#[derive(Clone, Copy)]
struct Keys {
    cases: [Case; MIN_RUNGS],
    len: usize,
}

impl Keys {
    /// Whether no earlier key leads to the block of this one.
    fn opens_way(&self, k: usize) -> bool
        requires { k < MIN_RUNGS }
    {
        for j in 0..k {
            if self.cases[j].to.id == self.cases[k].to.id {
                return false;
            }
        }
        true
    }

    /// Whether the key below this one leads to the same block.
    fn goes_on(&self, k: usize) -> bool
        requires { (k < MIN_RUNGS) × (self.now.len ≤ MIN_RUNGS) }
    {
        let case = self.cases[k];
        for j in 0..self.len {
            if self.cases[j].to.id == case.to.id && word::add(self.cases[j].key, 1) == case.key {
                return true;
            }
        }
        false
    }

    /// Whether a switch of the keys takes fewer tests than a ladder.
    fn pay(&self) -> bool
        requires { self.now.len ≤ MIN_RUNGS }
    {
        let (mut ways, mut spans) = (0usize, 0u32);
        let (mut least, mut most) = (u64::MAX, 0);
        for k in 0..self.len {
            ways = ways.saturating_add(self.opens_way(k) as usize);
            spans = spans.saturating_add(!self.goes_on(k) as u32);
            least = least.min(self.cases[k].key);
            most = most.max(self.cases[k].key);
        }
        let width = most.saturating_sub(least);
        switch::needs_no_search(ways, spans, width) || spans as usize <= self.len / 2
    }
}

/// Whether the listed rungs are better as a switch, where no walk follows.
fn pays_late(f: &Func, rungs: &[Label; RUNGS], count: usize) -> bool
    requires { Good f.now × RungsIn rungs.now count f.now.nblocks }
{
    if count < MIN_LATE_RUNGS || count >= MIN_RUNGS {
        return count >= MIN_RUNGS;
    }
    let none = Case {
        key: 0,
        to: rungs[0],
    };
    let mut cases = [none; MIN_RUNGS];
    for k in 0..count {
        if let Some(r) = rung_of(f.blocks[rungs[k].id as usize].term) {
            cases[k] = Case {
                key: r.key,
                to: r.yes,
            };
        }
    }
    Keys { cases, len: count }.pay()
}

/// When ladders are joined.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Joining {
    /// A walk follows, which decides the ways back to a long ladder.
    Early,
    Late,
}

fn pays(f: &Func, rungs: &[Label; RUNGS], count: usize, when: Joining) -> bool
    requires { Good f.now × RungsIn rungs.now count f.now.nblocks }
{
    match when {
        Joining::Early => count >= MIN_RUNGS,
        Joining::Late => pays_late(f, rungs, count),
    }
}

/// Where no walk follows, a rung with another way in would stay as a switch of its own.
fn may_join(g: &Graph, rung: Label, when: Joining) -> bool
    requires { rung.id < BLOCKS }
{
    match when {
        Joining::Early => true,
        Joining::Late => g.npreds(rung) == 1,
    }
}

/// Joins each ladder from its lowest rung up. Returns whether it joined any.
pub fn join_all(f: &mut Func, g: &Graph, when: Joining) -> bool
    requires { Good f.old × Flowing f.old g.now }
    ensures { Kept_ f.old f.new × (result ≡ false → f.new ≡ f.old) }
{
    let mut joined = false;
    let mut rungs = [Label { id: 0 }; RUNGS];
    for i in 0..g.norder {
        let b = g.order[i];
        let Some(top) = rung_of(f.blocks[b.id as usize].term) else {
            continue;
        };
        rungs[0] = b;
        let mut count = 1;
        let mut at = top;
        while count < RUNGS {
            let block = f.blocks[at.no.id as usize];
            match rung_of(block.term) {
                Some(next)
                    if next.on.id == top.on.id
                        && all_nops(f, block.insts)
                        && may_join(g, at.no, when) => {
                    rungs[count] = at.no;
                    at = next;
                }
                _ => break,
            }
            count += 1;
        }
        if pays(f, &rungs, count, when) {
            while count > 0 {
                count -= 1;
                if join(f, rungs[count]) {
                    joined = true;
                }
            }
        }
    }
    joined
}
