// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The value of a phi, once all edges into its block have been walked. At a loop head it is what
//! was claimed.

ghost { from Rattle.mid.specs.Shape use TermRuns, Within as Within_ };
ghost { from Rattle.mid.specs.TheConstants use REGS };
ghost { from Rattle.simplify.specs.Checks.Forming use PhisNumbered };
ghost { from Rattle.simplify.specs.Kept use Good };
ghost { from Rattle.simplify.specs.Bounds.Sizes use PhisSized };
ghost { from Rattle.simplify.specs.TheConstants use ssa-roles-PHIS as PHIS };
ghost {
  from Rattle.simplify.specs.Walk.Between use
    AsClaimed, EdgesRead, Framed, Homed, InputsOk, IsAbove, Merged, PhiRead, PhisCleared, Steady,
    Unseen, Whole, WritesInputs, WritesPhis
};
ghost { from Rattle.simplify.specs.Walk.Known use Ordered, k_of };
ghost { from Rattle.simplify.specs.Walk.Lookup use LookOk };
ghost { from Rattle.simplify.specs.Walk.PhiWrites use Bars, ReadsAlike, WroteLine };
ghost {
  from Rattle.simplify.specs.Walk.Told use
    LastCleared, Live, Spanned, WalkOk, out_of, roles_of, tables_of
};
ghost { from Rattle.simplify.specs.Walk.Trying use EdgesBelow, TermRead };
ghost { from Rattle.simplify.specs.Walk.Values use home_at };

use crate::analyses::Analyses;
use crate::edit::renamed_operand;
use crate::ssa::roles::{PHIS, Role, Roles};
use crate::values::known;
use crate::values::known::Known;
use crate::walk::deciding::lookup;
use crate::walk::state::Walk;
use crate::walk::tables::edges;
use crate::walk::tables::values::{Values, def, resolved};
use ids::{Label, Run};
use mid::{BLOCKS, Func, Inst, Operand, REGS, Reg, Term};
use mid_flow::dom::Dom;
use mid_func::build;
use mid_func::operand::{imm, is_imm, reg, same};

#[derive(Clone, Copy)]
pub enum Inputs {
    None,
    Same { value: Operand, known: Known },
    Differs { known: Known },
}

#[derive(Drop)]
pub struct Tables {
    pub inputs: [Inputs; PHIS],
    /// The most recent input.
    pub last: [Operand; PHIS],
    /// The inputs from blocks that are walked after the phi's own.
    pub later: [Inputs; PHIS],
}

impl Tables {
    /// An earlier walk's inputs name another function's registers.
    pub fn forget_last(&mut self, f: &Func, roles: &Roles)
        requires {
            PhisSized self.old
            × (f.now.nregs ≤ REGS)
            × (length roles.now.of ≡ REGS)
            × PhisNumbered f.now roles.now
        }
        ensures { PhisSized self.new × LastCleared roles.now self.new.last f.now.nregs }
    {
        for r in 0..f.nregs {
            if let Role::Phi { nth, .. } = roles.of[r] {
                self.last[nth as usize] = imm(0);
            }
        }
    }

    /// What the last walk found of all the phi's inputs.
    pub fn found(&self, nth: u32) -> Known {
        self.inputs[nth as usize % PHIS].known()
    }

    /// What it found of the inputs that come round the loop.
    pub fn found_later(&self, nth: u32) -> Known {
        self.later[nth as usize % PHIS].known()
    }

    /// Whether the last walk met an input that the claim does not cover.
    pub fn passes(&self, nth: u32, claim: Known) -> bool {
        let inputs = self.inputs[nth as usize % PHIS];
        match inputs {
            Inputs::None => false,
            Inputs::Same { known, .. } | Inputs::Differs { known } => !known.within(claim),
        }
    }

    /// Whether the last walk found one number on every way round the loop, and not on the way in.
    pub fn settles(&self, nth: u32) -> bool {
        let later = self.later[nth as usize % PHIS].known();
        let all = self.found(nth);
        later.lo == later.hi && all.lo != all.hi
    }
}

pub fn reset(w: &mut Walk)
    requires { WalkOk w.old × PhisNumbered w.old.f.now (roles_of w.old) }
    ensures { WalkOk w.new × PhisCleared w.old w.new }
{
    for r in 0..w.f.nregs {
        if let Role::Phi { nth, .. } = w.roles.of[r] {
            w.t.phis.inputs[nth as usize] = Inputs::None;
            w.t.phis.later[nth as usize] = Inputs::None;
        }
    }
}

/// Whether the value is one of the first `nregs` registers, written in a dominator of `at`.
pub fn is_above(dom: &Dom, v: &Values, nregs: usize, at: Label, value: Operand) -> bool
    requires {
        (nregs ≤ REGS)
        × Spanned dom.now at
        × ((r : ℕ) → r < nregs → Spanned dom.now (home_at v.now r))
    }
    ensures { IsAbove dom.now v.now nregs at value result }
{
    match value {
        Operand::Reg { reg } => {
            (reg.id as usize) < nregs && dom.dominates(v.home[reg.id as usize], at)
        }
        Operand::Imm { .. } => false,
    }
}

/// What is known of a phi whose inputs are not at hand.
fn unseen(a: &Analyses, is_open: bool, block: Label, nth: u32) -> Known
    requires { nth < PHIS }
    ensures { Ordered (k_of result) × Unseen a.now is_open block nth result }
{
    if is_open && block.id != 0 {
        a.claim(nth)
    } else {
        known::ANY
    }
}

/// A move to the other file of registers would stand among the reads of phis.
fn needs_no_move(out: &Func, res: Reg, value: Operand) -> bool {
    let class = |reg: Reg| out.classes[reg.id as usize % REGS];
    match value {
        Operand::Reg { reg } => class(reg) == class(res),
        Operand::Imm { .. } => false,
    }
}

/// Returns the value of the phi's result.
pub fn read(w: &mut Walk, res: Reg, phi: Reg, nth: u32) -> Operand
    requires {
        WalkOk w.old
        × (nth < PHIS)
        × (res.id < (out_of w.old).nregs)
        × (phi.id < (out_of w.old).nregs)
    }
    ensures {
        WalkOk w.new
        × Framed w.old w.new
        × PhiRead w.old w.new res phi nth result
        × Live (out_of w.new) result
        × ((out_of w.old).nregs ≤ (out_of w.new).nregs)
        × Steady w.old w.new
    }
{
    let inputs = if w.t.edges.open {
        Inputs::None
    } else {
        w.t.phis.inputs[nth as usize]
    };
    let k = match inputs {
        Inputs::None => unseen(w.analyses, w.t.edges.open, w.block, nth),
        Inputs::Same { value, known } => {
            if needs_no_move(w.out, res, value)
                && is_above(&w.analyses.dom, &w.t.values, w.out.nregs, w.block, value)
            {
                return value;
            }
            known
        }
        Inputs::Differs { known } => known,
    };
    let src = reg(phi);
    w.define(Inst::Move { dst: res, src }, res, k)
}

/// Writes the phi inputs of the successors that the rewritten terminator keeps, and gives up the
/// walk's output if memory is not as a loop's head was claimed to keep it.
pub fn write_all(w: &mut Walk, look: &lookup::Tables, term: &Term)
    requires {
        WalkOk w.old
        × Good w.old.f.now
        × EdgesRead term.now
        × (Whole w.old → TermRead (out_of w.old) term.now)
        × EdgesBelow w.old.f.now (out_of w.old) term.now
        × TermRuns (out_of w.old) term.now
        × LookOk look.now
        × ((l : ℕ) → l < w.old.f.now.nblocks → Homed (tables_of w.old).edges l)
    }
    ensures {
        WalkOk w.new
        × Framed w.old w.new
        × WritesPhis w.old w.new term.now
        × Steady w.old w.new
        × (Whole w.new → TermRead (out_of w.new) term.now)
        × (Whole w.new → EdgesBelow w.new.f.now (out_of w.new) term.now)
        × TermRuns (out_of w.new) term.now
    }
{
    write_inputs(w, look, term);
    if !w.out.full && !edges::keep_memory(w.out, w.t, w.analyses, w.version.nth, term) {
        w.t.claim_failed = true;
        w.out.full = true;
    }
}

/// The first of the moves to phi registers that end a block of SSA form, or of the `Nop`s among
/// them.
fn first_input(f: &Func, roles: &Roles, insts: Run) -> u32
    requires { Good f.now × Within_ insts f.now.ninsts }
    ensures {
        (result ≤ insts.len) × (0 < result → Bars f.now roles.now (insts.first + (result - 1)))
    }
{
    let mut k = insts.len;
    while k > 0 {
        match f.insts[(insts.first + (k - 1)) as usize] {
            Inst::Nop => {}
            Inst::Move { dst, .. } => {
                if !roles.is_phi(dst) {
                    return k;
                }
            }
            _ => return k,
        }
        k -= 1;
    }
    0
}

fn write_inputs(w: &mut Walk, look: &lookup::Tables, term: &Term)
    requires {
        WalkOk w.old
        × Good w.old.f.now
        × EdgesRead term.now
        × (Whole w.old → TermRead (out_of w.old) term.now)
        × EdgesBelow w.old.f.now (out_of w.old) term.now
        × TermRuns (out_of w.old) term.now
        × LookOk look.now
    }
    ensures {
        WalkOk w.new
        × Framed w.old w.new
        × WritesInputs w.old w.new term.now
        × Steady w.old w.new
        × (Whole w.new → TermRead (out_of w.new) term.now)
        × (Whole w.new → EdgesBelow w.new.f.now (out_of w.new) term.now)
        × TermRuns (out_of w.new) term.now
    }
{
    let insts = w.f.blocks[w.block.id as usize].insts;
    let mut k = first_input(w.f, w.roles, insts);
    while k < insts.len && !w.out.full {
        if let Inst::Move { dst, src } = w.f.insts[(insts.first + k) as usize] {
            write(w, look, term, dst, src);
        }
        k += 1;
    }
}

/// Whether the edge to the block enters a loop.
fn enters_loop(a: &Analyses, ways: &edges::Tables, to: Label) -> bool {
    let b = to.id as usize % BLOCKS;
    a.loops.is_head[b] && !ways.walked[b]
}

/// Whether the operand is a phi register to which each way so far gave the same number.
fn takes_one_number(w: &Walk, a: Operand) -> bool {
    let Operand::Reg { reg: phi } = a else {
        return false;
    };
    let Role::Phi { nth, .. } = w.roles.of[phi.id as usize % REGS] else {
        return false;
    };
    match w.t.phis.inputs[nth as usize % PHIS] {
        Inputs::Same { value, .. } => is_imm(value),
        Inputs::None | Inputs::Differs { .. } => false,
    }
}

/// The input, as a number where a move of one wrote it, or a join of one number. A loop also starts
/// from a number that is only known, so that unrolling can count its turns.
fn input_for(w: &Walk, to: Label, named: Operand) -> Operand
    requires { WalkOk w.now × Live (out_of w.now) named }
    ensures { ReadsAlike w.now named result }
{
    match def(w.out, &w.t.values, named) {
        Inst::Move {
            src: Operand::Imm { bits },
            ..
        } => imm(bits),
        Inst::Move { src, .. }
            if enters_loop(w.analyses, &w.t.edges, to) || takes_one_number(w, src) => resolved(
            w.out,
            &w.t.values,
            named,
        ),
        _ => named,
    }
}

fn write(w: &mut Walk, look: &lookup::Tables, term: &Term, phi: Reg, src: Operand)
    requires {
        WalkOk w.old
        × EdgesRead term.now
        × TermRead (out_of w.old) term.now
        × EdgesBelow w.old.f.now (out_of w.old) term.now
        × TermRuns (out_of w.old) term.now
        × (phi.id < w.old.f.now.nregs)
        × Live w.old.f.now src
        × LookOk look.now
    }
    ensures {
        WalkOk w.new
        × Framed w.old w.new
        × WroteLine w.old w.new term.now phi src
        × (Whole w.new → TermRead (out_of w.new) term.now)
        × Steady w.old w.new
        × (Whole w.new → EdgesBelow w.new.f.now (out_of w.new) term.now)
        × TermRuns (out_of w.new) term.now
    }
{
    let Role::Phi { block, nth, .. } = w.roles.of[phi.id as usize] else {
        return;
    };
    if !edges::goes_to(w.out, term, block) {
        return;
    }
    let named = renamed_operand(&w.t.values.names, src);
    let given = input_for(w, block, named);
    let value = lookup::phi_input(w.out, w.t, &w.analyses.dom, w.block, look, term, nth, given);
    let mark = w.t.values.nlog;
    edges::narrow_towards(w, term, block);
    let k = w.t.values.known_of(value);
    w.undo_to(mark);
    w.t.phis.last[nth as usize] = value;
    w.t.phis.inputs[nth as usize] = w.t.phis.inputs[nth as usize].with_input(value, k);
    let later = w.t.phis.later[nth as usize];
    w.t.phis.later[nth as usize] = if w.t.edges.walked[block.id as usize] {
        later.with_input(value, k)
    } else {
        later
    };
    build::push(
        w.out,
        Inst::Move {
            dst: phi,
            src: value,
        },
    );
    hold_to_claim(w, nth, k);
}

/// Gives up the walk's output if the input is not shown to be as claimed.
fn hold_to_claim(w: &mut Walk, nth: u32, k: Known)
    requires { WalkOk w.old × (nth < PHIS) }
    ensures {
        WalkOk w.new
        × Framed w.old w.new
        × Steady w.old w.new
        × ((out_of w.new).ncases ≡ (out_of w.old).ncases)
        × ((out_of w.new).noperands ≡ (out_of w.old).noperands)
        × AsClaimed w.old w.new nth k
    }
{
    if !k.within(w.analyses.claim(nth)) {
        w.t.claim_failed = true;
        w.out.full = true;
    }
}

impl Inputs {
    fn known(self) -> Known {
        match self {
            Inputs::None => known::ANY,
            Inputs::Same { known, .. } => known,
            Inputs::Differs { known } => known,
        }
    }

    fn with_input(self, value: Operand, k: Known) -> Inputs
        requires { InputsOk self × Ordered (k_of k) }
        ensures { Merged self value k result × InputsOk result }
    {
        match self {
            Inputs::None => Inputs::Same { value, known: k },
            Inputs::Same {
                value: first,
                known: was,
            } => {
                let known = was.join(k);
                if same(first, value) {
                    Inputs::Same { value, known }
                } else {
                    Inputs::Differs { known }
                }
            }
            Inputs::Differs { known: was } => Inputs::Differs { known: was.join(k) },
        }
    }
}
