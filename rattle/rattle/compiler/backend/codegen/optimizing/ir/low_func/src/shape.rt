// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Whether a function's calls fit what `regs` asks of them.

ghost { from Rattle.low_func.specs.Named use CallFits, SignatureFits, WordsFit };
ghost { from Rattle.wide_low.specs.Edges use CasesFit, edge_at, edge_count };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::regs;
use ids::{ATS, FNS, FnId, Run, Signatures};
use support::run;
use wide_low::{Func, Inst, Term};

const MAX_WORDS: u32 = ids::MAX_WORDS as u32;

fn run_fits(run: Run) -> bool
    ensures { result ≡ true → WordsFit run }
{
    run.len <= MAX_WORDS && run::within(run, ATS)
}

pub fn signature_fits(sigs: &Signatures, id: FnId) -> bool
    ensures { result ≡ true → SignatureFits sigs.now id }
{
    if id.id as usize >= FNS {
        return false;
    }
    let signature = &sigs.of[id.id as usize];
    run_fits(signature.params) && run_fits(signature.results)
}

pub fn inst_fits<O>(sigs: &Signatures, inst: &Inst<O>) -> bool
    ensures { result ≡ true → CallFits sigs.now inst.now }
{
    match *inst {
        Inst::Call { callee } => signature_fits(sigs, callee),
        Inst::Nop
        | Inst::Op { .. }
        | Inst::Move { .. }
        | Inst::Havoc { .. }
        | Inst::Address { .. } => true,
    }
}

/// Whether each edge of `term` goes to a block of `f`.
pub fn edges_fit<O, C>(f: &Func<O, C>, term: &Term<C>) -> bool
    requires { CasesFit term.now }
    ensures {
        T result → (k : ℕ) → k < edge_count term.now → (edge_at f.now term.now k).id < f.now.nblocks
    }
{
    for k in 0..regs::edges(term) {
        if regs::edge(f, term, k).id as usize >= f.nblocks {
            return false;
        }
    }
    true
}
