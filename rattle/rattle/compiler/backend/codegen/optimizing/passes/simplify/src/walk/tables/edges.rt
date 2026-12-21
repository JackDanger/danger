// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the walk knows at the start of a block, from the incoming edges it has seen.

ghost { from Rattle.mid.specs.Edges use Edged, edge_at, edge_count };
ghost { from Rattle.mid.specs.Graph use end_of, switch };
ghost { from Rattle.mid.specs.TheConstants use BLOCKS, LISTS };
ghost {
  from Rattle.simplify.specs.Walk.Between use
    CanName, EdgesRead, EdgesReset, EnterReady, EntersBlock, Framed, GoesTo, Homed, LeftRows,
    Onward, Over, PassRoomy, PassedRows, Roomy, SteadyAt, Towards, cases_of
};
ghost { from Rattle.simplify.specs.Walk.Told use Logged, WalkOk, out_of };
ghost { from Rattle.simplify.specs.Walk.Trying use EdgesBelow, TermRead };
ghost { from Rattle.simplify.specs.Walk.Values use still_at };
ghost { from RattleLemmas.Tests use Passes as T };
ghost { from std.Option use some };

use crate::analyses::Analyses;
use crate::values::known;
use crate::walk::deciding::conditions::{assume, narrow_by};
use crate::walk::memory::Version;
use crate::walk::state::Walk;
use crate::walk::{memory, state};
use ids::{ENTRY, Label, Run};
use mid::{BLOCKS, Func, Otherwise, Reg, Term};
use mid_func::operand::reg;
use mid_func::regs::{edge, edges};

#[derive(Clone, Copy)]
pub struct Entered {
    /// The incoming edges whose source has been walked, and those that the walk kept.
    pub passed: u64,
    pub kept: u64,
    /// The source and the memory version of the first kept edge.
    pub from: Label,
    pub version: Version,
    /// Another kept edge has a different memory version.
    pub mixed: bool,
}

const NEVER: Entered = Entered {
    passed: 0,
    kept: 0,
    from: Label { id: 0 },
    version: Version {
        home: Label { id: 0 },
        nth: 0,
        rows: 0,
    },
    mixed: false,
};

#[derive(Drop)]
pub struct Tables {
    pub entered: [Entered; BLOCKS],
    pub walked: [bool; BLOCKS],
    /// The current block has an incoming edge whose source has not been walked.
    pub open: bool,
}

pub fn reset(w: &mut Walk)
    requires { WalkOk w.old }
    ensures { WalkOk w.new × EdgesReset w.old w.new }
{
    for b in 0..w.f.nblocks {
        w.t.edges.entered[b] = NEVER;
        w.t.edges.walked[b] = false;
    }
}

pub fn goes_to(f: &Func, term: &Term, to: Label) -> bool
    requires { EdgesRead term.now }
    ensures { GoesTo f.now term.now to result }
{
    for k in 0..edges(term) {
        if edge(f, term, k).id == to.id {
            return true;
        }
    }
    false
}

/// Counts the original edges out of the current block.
pub fn pass(w: &mut Walk)
    requires { WalkOk w.old × Edged w.old.f.now × PassRoomy w.old }
    ensures { WalkOk w.new × PassedRows w.old w.new }
{
    let term = &w.f.blocks[w.block.id as usize].term;
    for k in 0..edges(term) {
        w.t.edges.entered[edge(w.f, term, k).id as usize].passed += 1;
    }
}

/// Records the edges that the rewritten terminator keeps.
pub fn leave(w: &mut Walk, term: &Term)
    requires {
        WalkOk w.old
        × EdgesRead term.now
        × EdgesBelow w.old.f.now (out_of w.old) term.now
        × Roomy w.old
        × (edge_count term.now ≤ LISTS + 1)
    }
    ensures { WalkOk w.new × LeftRows w.old w.new term.now }
{
    for k in 0..edges(term) {
        let entered = &mut w.t.edges.entered[edge(w.out, term, k).id as usize];
        if entered.kept == 0 {
            entered.from = w.block;
            entered.version = w.version;
        }
        entered.mixed = entered.mixed || entered.version.nth != w.version.nth;
        entered.kept += 1;
    }
}

/// Whether each way back to a loop that is claimed to write nothing has the memory that its head
/// kept.
pub fn keep_memory(out: &Func, t: &state::Tables, a: &Analyses, now: u64, term: &Term) -> bool
    requires {
        EdgesRead term.now
        × ((k : ℕ) → k < edge_count term.now → Homed t.now.edges (edge_at out.now term.now k))
    }
    ensures {
        T result
        → (k : ℕ) → k < edge_count term.now
        → SteadyAt t.now.edges a.now now (edge_at out.now term.now k)
    }
{
    for k in 0..edges(term) {
        if !keeps_at(&t.edges, a, now, edge(out, term, k)) {
            return false;
        }
    }
    true
}

fn keeps_at(t: &Tables, a: &Analyses, now: u64, to: Label) -> bool
    requires { Homed t.now to.id }
    ensures { T result → SteadyAt t.now a.now now to.id }
{
    let row = to.id as usize;
    let entered = t.entered[row];
    if !t.walked[row] || !a.still[row] || entered.mixed {
        return true;
    }
    if !is_over(a, entered.version.home, to) {
        return true;
    }
    entered.version.nth == now
}

/// False only if `above` does not dominate `below`. A head keeps a memory only from a block above
/// it.
pub fn is_over(a: &Analyses, above: Label, below: Label) -> bool
    requires { (above.id < BLOCKS) × (below.id < BLOCKS) }
    ensures { result ≡ false → ¬ Over a.now above.id below.id }
{
    let first = a.dom.first[above.id as usize] as u64;
    let at = a.dom.first[below.id as usize] as u64;
    first <= at && at < first + a.dom.size[above.id as usize] as u64
}

/// Whether an edge still to come may bring another memory.
fn may_change(is_open: bool, a: &Analyses, b: Label) -> bool
    requires { b.id < BLOCKS }
    ensures { result ≡ false → is_open ≡ true → still_at a.now b.id ≡ true }
{
    is_open && !a.still[b.id as usize]
}

/// Sets up the facts at the start of the current block, and returns whether it is reachable.
pub fn enter(w: &mut Walk) -> bool
    requires { WalkOk w.old × EnterReady w.old × CanName w.old 1 }
    ensures {
        WalkOk w.new × EntersBlock w.old w.new result × Framed w.old w.new × Onward w.old w.new
    }
{
    let b = w.block;
    let entered = w.t.edges.entered[b.id as usize];
    w.t.edges.open = entered.passed < w.analyses.graph.npreds(b) as u64;
    w.t.edges.walked[b.id as usize] = true;
    let parent = w.analyses.dom.idom[b.id as usize];
    if b.id != ENTRY.id && entered.kept == 0 {
        return false;
    }
    if b.id == ENTRY.id
        || entered.mixed
        || may_change(w.t.edges.open, w.analyses, b)
        || !w.analyses.dom.dominates(entered.version.home, b)
    {
        memory::forget(w);
    } else {
        w.version = entered.version;
    }
    if entered.kept == 1 && entered.from.id == parent.id {
        let term = w.out.blocks[entered.from.id as usize].term;
        match term {
            // An outcome is known only where the two ends differ.
            Term::Branch { test, yes, no } => {
                if yes.id != no.id {
                    assume(w, test, yes.id == b.id)
                }
            }
            _ => narrow_towards(w, &term, b),
        }
    }
    true
}

/// Narrows the facts to what holds on the edge to `to`.
pub fn narrow_towards(w: &mut Walk, term: &Term, to: Label)
    requires { WalkOk w.old × TermRead (out_of w.old) term.now }
    ensures {
        WalkOk w.new
        × Logged w.old w.new
        × Towards w.old w.new (end_of (out_of w.old) term.now) to.id
    }
{
    match *term {
        Term::Branch { test, yes, no } => {
            if yes.id != no.id {
                narrow_by(w, test, yes.id == to.id)
            }
        }
        Term::Switch {
            on,
            cases,
            otherwise,
        } => {
            if let Otherwise::Goto { to: rest } = otherwise {
                if rest.id == to.id {
                    return narrow_past_cases(w, on, cases, to);
                }
            }
            narrow_to_cases(w, on, cases, to);
        }
        Term::Jump { .. } | Term::Return { .. } | Term::Stuck => {}
    }
}

/// On the default's edge the key is none of the cases, so the least value rises past each that has
/// one. Nothing is narrowed where a case leads to the same block.
fn narrow_past_cases(w: &mut Walk, on: Reg, cases: Run, to: Label)
    requires {
        WalkOk w.old
        × (on.id < (out_of w.old).nregs)
        × (cases.first + cases.len ≤ length (out_of w.old).cases)
    }
    ensures {
        WalkOk w.new
        × Logged w.old w.new
        × Towards w.old w.new (switch on.id (cases_of (out_of w.old) cases) (some to.id)) to.id
    }
{
    let k = w.t.values.known_of(reg(on));
    let mut least = k.lo;
    for n in 0..cases.len {
        let case = w.out.cases[(cases.first + n) as usize];
        if case.to.id == to.id {
            return;
        }
        least = past_key(least, case.key);
    }
    w.narrow(reg(on), known::range(least, u64::MAX));
}

/// The least value left once `key` is ruled out.
fn past_key(least: u64, key: u64) -> u64
    ensures { (result ≡ least) ⊎ ((key ≡ least) × (result ≡ least + 1)) }
{
    if key != least {
        return least;
    }
    if least == u64::MAX {
        return least;
    }
    least + 1
}

/// Each arm reads all cases, so the arms of a longer switch learn nothing of the key.
const MAX_CASES: u32 = 2048;

fn narrow_to_cases(w: &mut Walk, on: Reg, cases: Run, to: Label)
    requires {
        WalkOk w.old
        × (on.id < (out_of w.old).nregs)
        × (cases.first + cases.len ≤ length (out_of w.old).cases)
    }
    ensures {
        WalkOk w.new
        × Logged w.old w.new
        × ((o : Option ℕ)
            → ¬ (o ≡ some to.id)
            → Towards w.old w.new (switch on.id (cases_of (out_of w.old) cases) o) to.id)
    }
{
    if cases.len > MAX_CASES {
        return;
    }
    let mut lo = u64::MAX;
    let mut hi = 0;
    for k in 0..cases.len {
        let case = w.out.cases[(cases.first + k) as usize];
        if case.to.id == to.id {
            lo = u64::min(lo, case.key);
            hi = u64::max(hi, case.key);
        }
    }
    if lo <= hi {
        w.narrow(reg(on), known::range(lo, hi));
    }
}
