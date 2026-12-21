// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a call and a return read and write, which is the same before and after allocation.

ghost { from Rattle.abi_theory.specs.Signed use places_at };
ghost { from Rattle.alloc_theory.specs.Names use both };
ghost {
  from Rattle.check_alloc.specs.Walked use
    Answered, Clobbered, Did, Ending, Pairs_up, Plain, PlainParam, PlainResult, ReadsAll,
    Ready as Ready_, loc_of
};
ghost { from Rattle.equation_func.types use equations-Entries as Entries };
ghost { from Rattle.ids.specs.TheConstants use ATS };
ghost { from Rattle.wide_low.specs.Graph use ret };
ghost { from Rattle.wide_low.specs.Meaning use keeps };
ghost { from Rattle.wide_low.types use Inst };

use equation::Pair;
use equation_func::state::State;
use ids::{ATS, At, FNS, FnId, Run, Signatures};
use low_func::regs;
use low_func::regs::InLineResult;
use low_func::target::Machine;
use machine::{Reg, Vreg};
use support::run;
use wide_low::Loc;

fn both(loc: Loc) -> Pair
    ensures { result ≡ both loc }
{
    Pair {
        before: loc,
        after: loc,
    }
}

/// Where a caller has the word.
fn loc(at: At) -> Loc
    ensures { result ≡ loc_of at }
{
    match at {
        At::Gpr { n } => Loc::Gpr {
            reg: Reg { n: n as u32 },
        },
        At::Xmm { n } => Loc::Xmm {
            xmm: Vreg { n: n as u32 },
        },
        At::Stack { nth } => Loc::Out { nth },
    }
}

fn is_clobbered<M: Machine>(n: u32) -> bool
    ensures { result ≡ not (keeps M-Machine.target n) }
{
    n < M::first_virtual() && n != M::stack_pointer().n && !M::is_kept(n)
}

fn is_plain_param<M: Machine>(at: At) -> bool
    ensures { result ≡ true → PlainParam M-Machine.target at }
{
    match at {
        At::Gpr { n } | At::Xmm { n } => (n as u32) < M::first_virtual(),
        At::Stack { .. } => true,
    }
}

fn is_plain_result<M: Machine>(at: At) -> bool
    ensures { result ≡ true → PlainResult M-Machine.target at }
{
    match at {
        At::Gpr { n } => is_clobbered::<M>(n as u32),
        At::Xmm { n } => (n as u32) < M::first_virtual(),
        At::Stack { .. } => false,
    }
}

/// Whether parameters travel in the processor's registers or on the stack, and results in
/// registers that a callee need not keep.
pub fn is_plain<M: Machine>(sigs: &Signatures, id: FnId) -> bool
    ensures { result ≡ true → Plain M-Machine.target sigs.now id.id }
{
    if id.id as usize >= FNS {
        return false;
    }
    let sig = sigs.of[id.id as usize];
    if !run::within(sig.params, ATS) || !run::within(sig.results, ATS) {
        return false;
    }
    let mut plain = true;
    for k in 0..sig.params.len {
        plain &= is_plain_param::<M>(sigs.ats[(sig.params.first + k) as usize]);
    }
    for k in 0..sig.results.len {
        plain &= is_plain_result::<M>(sigs.ats[(sig.results.first + k) as usize]);
    }
    plain
}

fn read_all(st: &mut State, sigs: &Signatures, run: Run)
    requires { Ready_ st.old × (run.first + run.len ≤ ATS) }
    ensures { Did st.old st.new (ReadsAll st.old st.new sigs.now run run.len) }
{
    for k in 0..run.len {
        st.read(both(loc(sigs.ats[(run.first + k) as usize])));
    }
}

/// The results are among what is written here.
fn clobber<M: Machine>(st: &mut State)
    requires { Ready_ st.old }
    ensures { Did st.old st.new (Clobbered M-Machine.target st.old st.new) }
{
    for n in 0..M::first_virtual() {
        if is_clobbered::<M>(n) {
            st.write(both(Loc::Gpr { reg: Reg { n } }));
        }
        st.write(both(Loc::Xmm { xmm: Vreg { n } }));
    }
    for nth in 0..st.after.limits.outs {
        st.write(both(Loc::Out { nth }));
    }
}

/// A call that is written in line answers in one general register, or not at all.
fn write_result(st: &mut State, sigs: &Signatures, results: Run)
    requires { Ready_ st.old × (results.first + results.len ≤ ATS) }
    ensures { Did st.old st.new (Answered st.old st.new sigs.now results) }
{
    match regs::in_line_result(sigs, results) {
        InLineResult::Nothing => {}
        InLineResult::General { reg } => st.write(both(Loc::Gpr { reg })),
        InLineResult::Other => st.differ = true,
    }
}

pub fn call<M: Machine>(st: &mut State, sigs: &Signatures, callee: FnId)
    requires { Ready_ st.old }
    ensures {
        Did st.old st.new (
          Pairs_up M-Machine.target
            (places_at sigs.now)
            st.old st.new
            (Inst.Call callee)
            (Inst.Call callee))
    }
{
    if !is_plain::<M>(sigs, callee) {
        st.differ = true;
        return;
    }
    let sig = sigs.of[callee.id as usize];
    read_all(st, sigs, sig.params);
    if sig.in_line {
        write_result(st, sigs, sig.results);
    } else {
        clobber::<M>(st);
    }
}

/// The return of a plain function.
pub fn ret<M: Machine>(st: &mut State, sigs: &Signatures, id: FnId)
    requires { Ready_ st.old × Plain M-Machine.target sigs.now id.id }
    ensures {
        Did st.old st.new
          (λ here. (t : Entries) → Ending M-Machine.target sigs.now t id.id st.old ret ret here)
    }
{
    read_all(st, sigs, sigs.of[id.id as usize].results);
    let kept = M::kept();
    for k in 0..kept.len() {
        st.read(both(Loc::Gpr {
            reg: Reg { n: kept[k] },
        }));
    }
}
