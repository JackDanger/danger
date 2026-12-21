// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The pass's preconditions: every location has room in the frame, every move exists, nothing
//! writes `rsp`, and each call's arguments go where this frame can put them.

ghost { from Rattle.ids.specs.Rows use rows };
ghost { from Rattle.ids.specs.TheConstants use ATS };
ghost { from Rattle.low_func.specs.Named use SignatureFits, WordsFit, locs_of };
ghost { from Rattle.wide_low.specs.Grown use Sized };
ghost {
  from Rattle.x64_layout.specs.Fits use
    Fits, InstOk, LocHas, MoveOk, NotRax, NotRsp, RunFits, SignatureTravels, is_register, is_vector,
    row_at
};
ghost { from Rattle.x64_layout.specs.View use EndFits };
ghost { from Rattle.x64_layout_theory.specs.Laid use Each };
ghost { from RattleLemmas.Tests use Passes as T };

use block_order::graph;
use ids::{At, Run, STACK_WORDS, Signature, Signatures};
use ids_func::stack_words;
use low_func::regs::Locs;
use low_func::target::Machine;
use low_func::{regs, shape};
use support::run;
use wide_low::Loc;
use wide_x64_low::{Block, FIRST_VIRTUAL, Func, Inst, Term};
use x64::{RAX, RSP};
use x64_machine::X64;

fn registers_fit(sigs: &Signatures, ats: Run) -> bool
    requires { ats.first + ats.len ≤ ATS }
    ensures { T result → RunFits sigs.now ats }
{
    for k in 0..ats.len {
        let fits = match sigs.ats[(ats.first + k) as usize] {
            At::Gpr { n } => (n as u32) < FIRST_VIRTUAL && n as u32 != RSP.n,
            At::Xmm { n } => (n as u32) < FIRST_VIRTUAL,
            At::Stack { nth } => (nth as usize) < STACK_WORDS,
        };
        if !fits {
            return false;
        }
    }
    true
}

fn places_fit(sigs: &Signatures, signature: Signature) -> bool
    requires { WordsFit signature.params × WordsFit signature.results }
    ensures { T result → SignatureTravels sigs.now signature }
{
    registers_fit(sigs, signature.params)
        && registers_fit(sigs, signature.results)
        && counts_in_rax(sigs, signature)
        && stack_words(sigs, signature.results) == 0
}

/// Code in line needs no count.
fn counts_in_rax(sigs: &Signatures, signature: Signature) -> bool
    requires { WordsFit signature.params }
    ensures {
        T result → signature.in_line ≡ false → Each NotRax (rows sigs.now.ats signature.params)
    }
{
    signature.in_line || leaves_rax(sigs, signature.params)
}

/// `rax` carries no argument, since the prologue uses it and it is set before a call.
fn leaves_rax(sigs: &Signatures, ats: Run) -> bool
    requires { ats.first + ats.len ≤ ATS }
    ensures { T result → Each NotRax (rows sigs.now.ats ats) }
{
    for k in 0..ats.len {
        if let At::Gpr { n } = sigs.ats[(ats.first + k) as usize] {
            if n as u32 == RAX.n {
                return false;
            }
        }
    }
    true
}

fn has_room(f: &Func, incoming: u32, loc: Loc) -> bool
    ensures { T result → LocHas f.now incoming loc }
{
    match loc {
        Loc::Gpr { reg } => reg.n < f.nregs,
        Loc::Xmm { xmm } => xmm.n < f.nxmms,
        Loc::In { nth } => nth < incoming,
        Loc::Out { nth } => nth < f.outgoing,
    }
}

fn all_have_room(f: &Func, incoming: u32, locs: &Locs) -> bool
    requires { locs.now.len ≤ 272 }
    ensures { T result → Each (LocHas f.now incoming) (locs_of locs.now) }
{
    for k in 0..locs.len {
        if !has_room(f, incoming, locs.locs[k]) {
            return false;
        }
    }
    true
}

fn names_rsp(locs: &Locs) -> bool
    requires { locs.now.len ≤ 272 }
    ensures { ¬ (T result) → Each NotRsp (locs_of locs.now) }
{
    for k in 0..locs.len {
        if let Loc::Gpr { reg } = locs.locs[k] {
            if reg.n == RSP.n {
                return true;
            }
        }
    }
    false
}

fn is_vector(loc: Loc) -> bool
    ensures { result ≡ is_vector loc }
{
    match loc {
        Loc::Xmm { .. } => true,
        Loc::Gpr { .. } | Loc::In { .. } | Loc::Out { .. } => false,
    }
}

fn is_register(loc: Loc) -> bool
    ensures { result ≡ is_register loc }
{
    match loc {
        Loc::Gpr { reg } => reg.n < FIRST_VIRTUAL,
        Loc::Xmm { xmm } => xmm.n < FIRST_VIRTUAL,
        Loc::In { .. } | Loc::Out { .. } => false,
    }
}

/// The processor moves within one register file, and between a register and memory.
fn move_exists(dst: Loc, src: Loc) -> bool
    ensures { T result → MoveOk dst src }
{
    is_vector(dst) == is_vector(src) && (is_register(dst) || is_register(src))
}

fn inst_fits(f: &Func, sigs: &Signatures, incoming: u32, inst: &Inst, locs: &mut Locs) -> bool
    ensures { T result → InstOk f.now sigs.now incoming inst.now }
{
    if let Inst::Call { callee } = *inst {
        if !shape::signature_fits(sigs, callee) {
            return false;
        }
        let signature = sigs.of[callee.id as usize];
        return places_fit(sigs, signature) && stack_words(sigs, signature.params) <= f.outgoing;
    }
    if let Inst::Move { dst, src } = *inst {
        if !graph::is_self_move(dst, src) && !move_exists(dst, src) {
            return false;
        }
    }
    regs::reads::<X64>(sigs, inst, locs);
    if !all_have_room(f, incoming, locs) {
        return false;
    }
    regs::writes::<X64>(sigs, inst, locs);
    all_have_room(f, incoming, locs) && !names_rsp(locs)
}

/// The dispatch of a table writes `base` before it reads `index`, and reads `base` after it writes
/// `target`.
fn block_fits(f: &Func, block: &Block, locs: &mut Locs) -> bool
    requires { Sized f.now }
    ensures {
        T result
        → (block.now.insts.first + block.now.insts.len ≤ f.now.ninsts)
          × EndFits f.now block.now.term
    }
{
    if let Term::Table {
        index,
        base,
        target,
        cases,
    } = block.term
    {
        regs::term_writes(&block.term, locs);
        if base.n == index.n
            || base.n == target.n
            || names_rsp(locs)
            || !run::within(cases, f.ncases)
        {
            return false;
        }
    }
    run::within(block.insts, f.ninsts) && shape::edges_fit(f, &block.term)
}

/// The function's own signature, on which a frame rests.
pub fn own_fits(f: &Func, sigs: &Signatures) -> bool
    ensures {
        T result
        → SignatureFits sigs.now f.now.id × SignatureTravels sigs.now (row_at sigs.now f.now.id.id)
    }
{
    shape::signature_fits(sigs, f.id) && places_fit(sigs, sigs.of[f.id.id as usize])
}

pub fn fits(f: &Func, sigs: &Signatures, locs: &mut Locs) -> bool
    requires { Sized f.now }
    ensures { T result → Fits f.now sigs.now }
{
    if f.full || f.nblocks == 0 || f.nregs < FIRST_VIRTUAL || f.nxmms < FIRST_VIRTUAL {
        return false;
    }
    if !own_fits(f, sigs) || (f.area > 0 && f.outgoing % 2 == 1) {
        return false;
    }
    if !leaves_rax(sigs, sigs.of[f.id.id as usize].params) {
        return false;
    }
    let incoming = stack_words(sigs, sigs.of[f.id.id as usize].params);
    for i in 0..f.ninsts {
        if !inst_fits(f, sigs, incoming, &f.insts[i], locs) {
            return false;
        }
    }
    for b in 0..f.nblocks {
        if !block_fits(f, &f.blocks[b], locs) {
            return false;
        }
    }
    true
}
