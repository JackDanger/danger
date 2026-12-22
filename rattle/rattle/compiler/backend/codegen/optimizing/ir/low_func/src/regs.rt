// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The locations that an instruction reads and writes, and the successors of a block.

ghost { from Rattle.ids.specs.Rows use rows };
ghost { from Rattle.ids.specs.TheConstants use ATS };
ghost {
  from Rattle.low_func.specs.Named use
    AnswersIn, CallFits, Grew, SignatureFits, end_writes_of, locs_of, reads_of, word_loc, words_of,
    writes_of
};
ghost { from Rattle.wide_low.specs.Edges use CasesFit, edge_at, edge_count };
ghost { from Rattle.wide_low.types use Loc as Loc__ };

use crate::target::{FuncOf, Machine};
use ids::{At, FNS, Label, Run, Signatures};
use machine::{Reg, Vreg};
use wide_low::{Func, Inst, Loc, Term};

/// Room for a signature's words, at most `ids::MAX_WORDS`, and the registers that a callee saves.
pub const MAX_LOCS: usize = 272;

/// A buffer that each function below overwrites. A location may appear twice.
#[derive(Drop)]
pub struct Locs {
    pub locs: [Loc; MAX_LOCS],
    pub len: usize,
}

impl Locs {
    pub fn new() -> Locs {
        Locs {
            locs: [Loc::In { nth: 0 }; MAX_LOCS],
            len: 0,
        }
    }

    pub fn put(&mut self, loc: Loc)
        requires { self.old.len < 272 }
        ensures len { self.new.len ≡ self.old.len + 1 }
        ensures grew { Grew self.old self.new (loc ∷ []) }
    {
        self.locs[self.len] = loc;
        self.len += 1;
    }

    pub fn gpr(&mut self, reg: Reg)
        requires { self.old.len < 272 }
        ensures len { self.new.len ≡ self.old.len + 1 }
        ensures grew { Grew self.old self.new (Loc__.Gpr reg ∷ []) }
    {
        self.put(Loc::Gpr { reg });
    }

    pub fn vector(&mut self, xmm: Vreg)
        requires { self.old.len < 272 }
        ensures len { self.new.len ≡ self.old.len + 1 }
        ensures grew { Grew self.old self.new (Loc__.Xmm xmm ∷ []) }
    {
        self.put(Loc::Xmm { xmm });
    }
}

/// A stack word is an outgoing argument: no result travels on the stack.
fn word(at: At, out: &mut Locs)
    requires { out.old.len < 272 }
    ensures len { out.new.len ≡ out.old.len + 1 }
    ensures grew { Grew out.old out.new (word_loc at ∷ []) }
{
    match at {
        At::Gpr { n } => out.gpr(Reg { n: n as u32 }),
        At::Xmm { n } => out.vector(Vreg { n: n as u32 }),
        At::Stack { nth } => out.put(Loc::Out { nth }),
    }
}

fn words(sigs: &Signatures, run: Run, out: &mut Locs)
    requires { (run.first + run.len ≤ ATS) × (out.old.len + run.len ≤ 272) }
    ensures len { out.new.len ≡ out.old.len + run.len }
    ensures grew { Grew out.old out.new (words_of sigs.now run) }
{
    for k in 0..run.len {
        word(sigs.ats[(run.first + k) as usize], out);
    }
}

pub fn reads<M: Machine>(sigs: &Signatures, inst: &Inst<M::Op>, out: &mut Locs)
    requires { CallFits sigs.now inst.now }
    ensures len_bound { out.new.len ≤ 272 }
    ensures after { locs_of out.new ≡ reads_of M-Machine.op_reads sigs.now inst.now }
{
    out.len = 0;
    match *inst {
        Inst::Nop | Inst::Havoc { .. } | Inst::Address { .. } => {}
        Inst::Op { op } => M::reads(op, out),
        Inst::Move { src, .. } => out.put(src),
        Inst::Call { callee } => words(sigs, sigs.of[callee.id as usize].params, out),
    }
}

/// Whether the instruction is a call that changes every caller-saved register.
pub fn clobbers<O>(sigs: &Signatures, inst: &Inst<O>) -> bool {
    match *inst {
        Inst::Call { callee } => !sigs.of[callee.id as usize % FNS].in_line,
        Inst::Nop
        | Inst::Op { .. }
        | Inst::Move { .. }
        | Inst::Havoc { .. }
        | Inst::Address { .. } => false,
    }
}

/// Where a call that is written in line answers.
#[derive(Clone, Copy)]
pub enum InLineResult {
    Nothing,
    General { reg: Reg },
    /// In places that such a call can't have.
    Other,
}

pub fn in_line_result(sigs: &Signatures, results: Run) -> InLineResult
    requires { results.first + results.len ≤ ATS }
    ensures { AnswersIn (rows sigs.now.ats results) result }
{
    if results.len == 0 {
        return InLineResult::Nothing;
    }
    if results.len > 1 {
        return InLineResult::Other;
    }
    match sigs.ats[results.first as usize] {
        At::Gpr { n } => InLineResult::General {
            reg: Reg { n: n as u32 },
        },
        At::Xmm { .. } | At::Stack { .. } => InLineResult::Other,
    }
}

/// For a call, only its results. Unless it is in line, it also clobbers the caller-saved registers.
pub fn writes<M: Machine>(sigs: &Signatures, inst: &Inst<M::Op>, out: &mut Locs)
    requires { CallFits sigs.now inst.now }
    ensures len_bound { out.new.len ≤ 272 }
    ensures after { locs_of out.new ≡ writes_of M-Machine.op_writes sigs.now inst.now }
{
    out.len = 0;
    match *inst {
        Inst::Nop => {}
        Inst::Op { op } => M::writes(op, out),
        Inst::Move { dst, .. } | Inst::Havoc { dst } => out.put(dst),
        Inst::Address { dst, .. } => out.gpr(dst),
        Inst::Call { callee } => words(sigs, sigs.of[callee.id as usize].results, out),
    }
}

pub fn term_reads<M: Machine>(
    sigs: &Signatures,
    f: &FuncOf<M>,
    term: &Term<M::Cond>,
    out: &mut Locs,
)
    requires { SignatureFits sigs.now f.now.id }
    ensures { out.new.len ≤ 272 }
{
    out.len = 0;
    match *term {
        Term::Jmp { .. } | Term::Jcc { .. } | Term::JccEither { .. } | Term::Trap => {}
        Term::Table { index, .. } => out.gpr(index),
        Term::Ret => {
            words(sigs, sigs.of[f.id.id as usize].results, out);
            let kept = M::kept();
            for k in 0..kept.len() {
                out.gpr(Reg { n: kept[k] });
            }
        }
    }
}

pub fn term_writes<C>(term: &Term<C>, out: &mut Locs)
    ensures len_bound { out.new.len ≤ 272 }
    ensures after { locs_of out.new ≡ end_writes_of term.now }
{
    out.len = 0;
    if let Term::Table { base, target, .. } = *term {
        out.gpr(base);
        out.gpr(target);
    }
}

/// The number of successors.
pub fn edges<C>(term: &Term<C>) -> u32
    ensures { result ≡ edge_count term.now }
{
    match *term {
        Term::Ret | Term::Trap => 0,
        Term::Jmp { .. } => 1,
        Term::Jcc { .. } | Term::JccEither { .. } => 2,
        Term::Table { cases, .. } => cases.len,
    }
}

/// The nth successor, for n below `edges`.
pub fn edge<O, C>(f: &Func<O, C>, term: &Term<C>, nth: u32) -> Label
    requires { (nth < edge_count term.now) × CasesFit term.now }
    ensures { result ≡ edge_at f.now term.now nth }
{
    match *term {
        Term::Ret | Term::Trap => unreachable!(),
        Term::Jmp { to } => to,
        Term::Jcc { yes, no, .. } | Term::JccEither { yes, no, .. } => if nth == 0 {
            yes
        } else {
            no
        },
        Term::Table { cases, .. } => f.cases[(cases.first + nth) as usize].to,
    }
}
