// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the open locals that borrow rely on. The pass declines a function where that isn't shown.

ghost { from Prim.Native.Nat use suc };
ghost { from Rattle.mir.specs.Bodies use statement_of };
ghost { from Rattle.mir.specs.Meaning use rvalue_of };
ghost { use Rattle.o3_tracking.specs.Admitting };
ghost { from Rattle.o3_tracking.specs.Assigning use AreBeside };
ghost { from Rattle.o3_tracking.specs.Shared.Borrowing use Forgets, Lends, Outlasts };
ghost { from Rattle.o3_tracking.specs.Shared.Loans use AreAmong, AreHidden, AreOfOthers, buffer };
ghost { from Rattle.to_mid.specs.Internal.Existing use borrowers };
ghost { from Rattle.to_mid.specs.Internal.Shared.Lending use Meets, loan_of, loans_of, source_of };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use IsFalse, IsTrue };
ghost { from RattleTables.Table use IsIn };

use mir::{Local, Rvalue, Statement};

/// Whose bytes a value lies in.
#[derive(Clone, Copy)]
pub enum Source {
    /// Memory that MIR can reach.
    Memory,
    /// A caller's frame. It has the arguments and the result's place, which may overlap.
    Caller,
    Buffer(Local),
}

/// The local's register points to its value.
#[derive(Clone, Copy)]
pub struct Loan {
    pub local: Local,
    pub source: Source,
    /// It is all of an argument or of a buffer, and so it is padded.
    pub is_whole: bool,
}

/// What a use of a value asks of where it is.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Need {
    Bytes,
    /// A callee is given only private and padded bytes.
    Argument,
}

impl Source {
    pub fn is_same(self, other: Source) -> bool
        ensures { IsTrue result ↔ (source_of self ≡ source_of other) }
    {
        match (self, other) {
            (Source::Memory, Source::Memory) | (Source::Caller, Source::Caller) => true,
            (Source::Buffer(lender), Source::Buffer(same)) => lender == same,
            _ => false,
        }
    }
}

impl Loan {
    pub fn of_buffer(local: Local) -> Loan
        ensures {
            loan_of result ≡ record { local = local; source = buffer local; is_whole = true }
        }
    {
        Loan {
            local,
            source: Source::Buffer(local),
            is_whole: true,
        }
    }

    /// The other local gets this value, or a part of it.
    pub fn passed_to(self, local: Local, is_whole: bool) -> Loan
        ensures { result ≡ record self { local = local; is_whole = self.is_whole && is_whole } }
    {
        Loan {
            local,
            source: self.source,
            is_whole: self.is_whole && is_whole,
        }
    }

    pub fn meets(self, need: Need) -> bool
        ensures { IsTrue result → Meets self need }
    {
        match need {
            Need::Bytes => true,
            Need::Argument => self.is_whole && !self.source.is_same(Source::Memory),
        }
    }

    /// A local's buffer changes whenever the local does.
    fn ends_with(self, changed: Source) -> bool
        ensures { IsFalse result → Outlasts (loan_of self) (source_of changed) }
    {
        self.source.is_same(changed) || changed.is_same(Source::Buffer(self.local))
    }
}

pub fn find(loans: &[Loan], local: Local) -> Option<Loan>
    ensures { IfSome result (λ it. (it.local ≡ local) × IsIn (loan_of it) (loans_of loans.now)) }
{
    for &loan in loans {
        if loan.local == local {
            return Some(loan);
        }
    }
    None
}

pub fn lack(loans: &[Loan], local: Local) -> bool
    ensures { IsTrue result → AreOfOthers (loans_of loans.now) local }
{
    for &loan in loans {
        if loan.local == local {
            return false;
        }
    }
    true
}

pub fn are_hidden(loans: &[Loan]) -> bool
    ensures { IsTrue result → AreHidden (loans_of loans.now) }
{
    for &loan in loans {
        if loan.source.is_same(Source::Memory) {
            return false;
        }
    }
    true
}

pub fn forget(loans: &mut Vec<Loan>, changed: Source)
    ensures value {
        Forgets (loans_of loans.old) (loans_of loans.new) (source_of changed)
    }
    ensures named { borrowers loans.new ≤ borrowers loans.old }
{
    let mut kept = Vec::new();
    for &loan in loans.iter() {
        if !loan.ends_with(changed) {
            kept.push(loan);
        }
    }
    *loans = kept;
}

/// The local's old value is no longer needed.
pub fn release(loans: &mut Vec<Loan>, local: Local)
    ensures value { AreBeside (loans_of loans.old) (loans_of loans.new) local }
    ensures named { borrowers loans.new ≤ borrowers loans.old }
{
    let mut kept = Vec::new();
    for &loan in loans.iter() {
        if loan.local != local {
            kept.push(loan);
        }
    }
    *loans = kept;
}

/// The local has just been assigned.
pub fn lend(loans: &mut Vec<Loan>, loan: Loan)
    ensures value { Lends (loans_of loans.old) (loans_of loans.new) (loan_of loan) }
    ensures named { borrowers loans.new ≤ max (borrowers loans.old) (suc loan.local) }
{
    forget(loans, Source::Buffer(loan.local));
    loans.push(loan);
}

pub fn covers(loans: &[Loan], wanted: &[Loan]) -> bool
    ensures { IsTrue result → AreAmong (loans_of wanted.now) (loans_of loans.now) }
{
    for &loan in wanted {
        if !has(loans, loan) {
            return false;
        }
    }
    true
}

fn has(loans: &[Loan], loan: Loan) -> bool
    ensures { IsTrue result → IsIn (loan_of loan) (loans_of loans.now) }
{
    match find(loans, loan.local) {
        Some(found) => found.is_whole == loan.is_whole && found.source.is_same(loan.source),
        None => false,
    }
}

pub fn copy(loans: &[Loan]) -> Vec<Loan>
    ensures { result ≡ loans.now }
{
    let mut copied = Vec::new();
    copied.extend_from_slice(loans);
    copied
}

/// Whether its code may change memory that MIR sees, or let another thread do so.
pub fn is_looked_up(rvalue: &Rvalue<'_>) -> bool
    ensures { result ≡ Admitting.is_looked_up (rvalue_of rvalue.now) }
{
    matches!(
        rvalue,
        Rvalue::SizeOf(..)
            | Rvalue::AlignOf(..)
            | Rvalue::SizeFrom(..)
            | Rvalue::AlignFrom(..)
            | Rvalue::ConstValue(..)
            | Rvalue::IsSame(..)
            | Rvalue::FunctionPointer(..)
            | Rvalue::CFunctionPointer(..)
            | Rvalue::TablePointer(..)
            | Rvalue::StaticPointer(..)
            | Rvalue::ThreadLocalPointer(..)
            | Rvalue::Intrinsic(..)
    )
}

pub fn is_loud(statement: &Statement<'_>) -> bool
    ensures { result ≡ Admitting.is_loud (statement_of statement.now) }
{
    match statement {
        Statement::Assign(_, rvalue) => is_looked_up(rvalue),
        Statement::Exit(_)
        | Statement::Return(_)
        | Statement::Label(_)
        | Statement::Abort(_)
        | Statement::Unreachable => false,
        _ => true,
    }
}
