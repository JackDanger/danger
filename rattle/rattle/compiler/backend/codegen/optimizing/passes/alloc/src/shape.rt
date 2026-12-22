// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The pass's preconditions: what keeps each of its tables' indices in bounds.

ghost { from Rattle.register_alloc.specs.Input use Calls, Counted, Shaped, TermFits };
ghost { from Rattle.wide_low.specs.Edges use CasesFit };

use crate::order::EDGES;
use ids::Signatures;
use low_func::target::{FuncOf, Machine};
use low_func::{regs, rows, shape};
use support::run;
use wide_low::{BLOCKS, CASES, Func, INSTS, Term};

fn cases_fit<O, C>(f: &Func<O, C>, term: &Term<C>) -> bool
    requires { Counted f.now }
    ensures { result ≡ true → CasesFit term.now }
{
    match *term {
        Term::Table { cases, .. } => run::within(cases, f.ncases),
        Term::Jmp { .. } | Term::Jcc { .. } | Term::JccEither { .. } | Term::Ret | Term::Trap => {
            true
        }
    }
}

fn term_fits<O, C>(f: &Func<O, C>, term: &Term<C>) -> bool
    requires { Counted f.now }
    ensures { result ≡ true → TermFits f.now term.now }
{
    cases_fit(f, term) && shape::edges_fit(f, term)
}

/// The blocks' instructions are in order in their table, and the edges have room in theirs.
fn blocks_fit<O, C>(f: &Func<O, C>) -> bool
    requires { Counted f.now }
    ensures { result ≡ true → Shaped f.now }
{
    let mut end = 0;
    let mut edges = 0;
    for b in 0..f.nblocks {
        let block = rows::block(f, b);
        if block.insts.first < end
            || !run::within(block.insts, f.ninsts)
            || !term_fits(f, &block.term)
        {
            return false;
        }
        end = block.insts.first + block.insts.len;
        edges += regs::edges(&block.term) as usize;
    }
    edges <= EDGES
}

pub fn fits<M: Machine>(f: &FuncOf<M>, sigs: &Signatures) -> bool
    ensures { result ≡ true → Shaped f.now × Calls sigs.now f.now }
{
    if f.ninsts > INSTS
        || f.nblocks > BLOCKS
        || f.ncases > CASES
        || f.nregs < M::first_virtual()
        || f.nxmms < M::first_virtual()
        || !shape::signature_fits(sigs, f.id)
    {
        return false;
    }
    for i in 0..f.ninsts {
        if !shape::inst_fits(sigs, rows::inst(f, i)) {
            return false;
        }
    }
    blocks_fit(f)
}
