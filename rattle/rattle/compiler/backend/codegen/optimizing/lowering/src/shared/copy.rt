// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Reads and writes values whose size is in a table.

ghost { from Prim.Native.Nat use suc };
ghost { from Rattle.mir.types use rvalue-Operand as Operand };
ghost { from Rattle.o3_tracking.specs.Shared.Open use own_loan };
ghost { from Rattle.to_mid.specs.Internal.Code use Writes };
ghost {
  from Rattle.to_mid.specs.Internal.Existing use
    Calls, Grows, Has, HasAddress, HasRegister, HoldsFrame, IsSet as IsSet_, IsSound, Knows, Stays,
    named_by
};
ghost {
  from Rattle.to_mid.specs.Internal.Shared.Copies use
    CopiesIn, Defining, Delivering, IsElsewhere, Measures, MovesAddress, Sources
};
ghost {
  from Rattle.to_mid.specs.Internal.Shared.Copying use
    Attempts, CallsCopy, CopiesOpen, CopiesTwoWords, words
};
ghost { from Rattle.to_mid.specs.Internal.Shared.Hints use Takes };
ghost { from Rattle.to_mid.specs.Internal.Shared.Lending use loan_of, source_of };
ghost { from Rattle.to_mid.specs.Internal.Shared.Open use is_fixed };
ghost {
  from Rattle.to_mid.specs.Internal.Shared.Routing use
    IsLoose, IsOpen, IsOpenLocal, MayBorrow, SameBorrowing
};
ghost { from Rattle.to_mid.types use shared-Shared as Shared };
ghost { from RattleLemmas.Tests use IsTrue };

use super::hints::{Hint, Hints};
use super::{Shared, closed, frame};
use crate::builder::{Builder, Word, number, test, word};
use crate::call::words;
use crate::function::Lowering;
use crate::loans::{Loan, Need, Source};
use crate::place::address;
use crate::{Declined, generic, loans, value};
use ids::{Class, Label};
use machine::Width;
use mid::{Addr, BinOp, Cond, Reg};
use mir::{Local, Operand, TermIndex};
use o3_graph::Target;
use object::{Runtime, Symbol};
use tables::SIZE;

/// The commonest sizes are copied in line. The two may overlap.
pub(super) fn copy_open<level l>(out: &mut Builder, to: Addr, from: Addr, size: Word)
where
    l >= 1,
    logic l
    requires {
        HasAddress out.old to × HasAddress out.old from × Has out.old size × IsSound out.old
    }
    ensures value { CopiesOpen out.old out.new to from size }
    ensures exists { Calls out.old out.new }
{
    let (destination, source) = (address::pointer(out, to), address::pointer(out, from));
    let done = out.new_label();
    copy_if_two_words(out, destination, source, size, done);
    call_copy(out, destination, source, size);
    out.bind(done);
}

fn call_copy(out: &mut Builder, destination: Word, source: Word, size: Word)
    requires { Has out.old destination × Has out.old source × Has out.old size × IsSound out.old }
    ensures value { Writes out.old out.new (CallsCopy (words destination source size)) }
    ensures exists { Calls out.old out.new }
{
    words::call_for_effect(
        out,
        Target::Symbol(Symbol::Runtime(Runtime::Copy)),
        &[destination, source, size],
    );
}

/// From 8 to 16 bytes, as the first word and the last.
fn copy_if_two_words<level l>(
    out: &mut Builder,
    destination: Word,
    source: Word,
    size: Word,
    done: Label,
)
where
    l >= 1,
    logic l
    requires { Has out.old destination × Has out.old source × Has out.old size × IsSound out.old }
    ensures value {
        Attempts out.old out.new (words destination source size) done (λ _. Unit) λ _. Unit
    }
    ensures exists { Grows out.old out.new }
{
    let last = out.whole(BinOp::Sub, size, number(8));
    let other = out.skip_unless(test(Cond::Ule, Width::W64, last, number(8)));
    copy_two_words(out, destination, source, last);
    out.jump(done);
    out.bind(other);
}

fn copy_two_words(out: &mut Builder, destination: Word, source: Word, last: Word)
    requires { Has out.old destination × Has out.old source × Has out.old last }
    ensures value { CopiesTwoWords out.old out.new destination source last }
    ensures exists { Grows out.old out.new }
{
    let (to, from) = (address::at(out, destination), address::at(out, source));
    let (to_last, from_last) = (
        address::index(out, to, last, 1),
        address::index(out, from, last, 1),
    );

    let low = out.load(Class::Int, Width::W64, from);
    let high = out.load(Class::Int, Width::W64, from_last);
    out.store(Width::W64, to_last, high);
    out.store(Width::W64, to, low);
}

/// Starts a definition of a local, which may be open.
pub(super) fn begin_definition(
    pass: &Lowering<'_>,
    shared: &mut Shared,
    hints: &mut Hints,
    hint: Hint,
    local: Local,
)
    requires {
        IsSet_ pass.now
        × HoldsFrame pass.now shared.old
        × Knows pass.now (suc local)
        × (local < length hints.old.last_reads)
    }
    ensures exists { HoldsFrame pass.now shared.new × Takes hints.old hints.new 0 }
    ensures value {
        shared.new ≡ record shared.old {
          returning = shared.new.returning;
          is_borrowing = shared.new.is_borrowing;
        }
    }
    ensures begun { MayBorrow pass.now shared.new local }
{
    shared.is_borrowing = false;
    if !shared.is_open(pass, Operand::Copy(local)) {
        return;
    }
    hints.begin_definition(local, hint);
    if hint.borrows && hint.is_result {
        shared.returning = Some(loans::copy(&pass.loans));
    }
    shared.is_borrowing = hint.borrows && !shared.is_fixed(local);
}

/// The local's value has been built in its buffer.
pub(super) fn end_definition<level l>(
    pass: &mut Lowering<'_>,
    shared: &Shared,
    local: Local,
    buffer: Addr,
)
where
    l >= 1,
    logic l
    requires {
        IsSet_ pass.old
        × HoldsFrame pass.old shared.now
        × HasAddress pass.old.out buffer
        × Knows pass.old (suc local)
    }
    ensures value { Defining pass.old pass.new shared.now shared.now (own_loan local) buffer }
    ensures exists { Stays pass.old pass.new }
{
    if shared.is_fixed(local) {
        return loans::forget(&mut pass.loans, Source::Buffer(local));
    }
    point(pass, Loan::of_buffer(local), buffer);
}

/// For a local that isn't fixed.
pub(super) fn point<level l>(pass: &mut Lowering<'_>, loan: Loan, value: Addr)
where
    l >= 1,
    logic l
    requires { IsSet_ pass.old × HasAddress pass.old.out value × Knows pass.old (suc loan.local) }
    ensures value {
        (shared : Shared)
        → is_fixed shared loan.local ≡ false
        → Defining pass.old pass.new shared shared (loan_of loan) value
    }
    ensures exists { Stays pass.old pass.new }
{
    move_address(&mut pass.out, Reg { id: loan.local }, value);
    loans::lend(&mut pass.loans, loan);
}

pub(super) fn move_address(out: &mut Builder, register: Reg, value: Addr)
    requires { HasRegister out.old register × HasAddress out.old value }
    ensures value { MovesAddress out.old out.new register value }
    ensures exists { Grows out.old out.new }
{
    let pointer = address::pointer(out, value);
    out.set(register, pointer);
}

/// For the type of a local.
pub(super) fn size_of_term<level l>(pass: &mut Lowering<'_>, term: TermIndex) -> Word
where
    l >= 1,
    logic l
    requires { IsSet_ pass.old }
    ensures value { Measures pass.old pass.new term result }
    ensures exists { Stays pass.old pass.new × Has pass.new.out result }
{
    let table = generic::term_table(pass, term);
    generic::load_slot(&mut pass.out, table, SIZE)
}

/// Where an open local's value is.
pub(super) fn source<level l>(
    pass: &mut Lowering<'_>,
    shared: &mut Shared,
    local: Local,
    need: Need,
) -> (Addr, Loan)
where
    l >= 1,
    logic l
    requires exist { IsSet_ pass.old × HoldsFrame pass.old shared.old × Knows pass.old (suc local) }
    requires open { IsOpenLocal pass.old shared.old local }
    ensures value {
        Sources pass.old pass.new shared.old shared.new (Operand.Copy local) need result.0 result.1
    }
    ensures exists {
        Stays pass.old pass.new × HoldsFrame pass.new shared.new × HasAddress pass.new.out result.0
    }
    ensures same { SameBorrowing shared.old shared.new }
{
    if shared.is_fixed(local) {
        return (frame::buffer(pass, shared, local), Loan::of_buffer(local));
    }

    let pointer = word(Reg { id: local });
    let address = address::at(&mut pass.out, pointer);
    match loans::find(&pass.loans, local) {
        Some(loan) if loan.meets(need) => (address, loan),
        _ => {
            pass.out.declined = Some(Declined::Borrow);
            (address, Loan::of_buffer(local))
        }
    }
}

/// Defines the open local that may take this loan.
pub(super) fn read<level l>(pass: &mut Lowering<'_>, shared: &mut Shared, from: Addr, offer: Loan)
where
    l >= 1,
    logic l
    requires exist {
        IsSet_ pass.old
        × HoldsFrame pass.old shared.old
        × HasAddress pass.old.out from
        × Knows pass.old (suc offer.local)
    }
    requires open { IsOpenLocal pass.old shared.old offer.local }
    requires loose { IsLoose shared.old offer.local }
    ensures value { Defining pass.old pass.new shared.old shared.new (loan_of offer) from }
    ensures exists { Stays pass.old pass.new × HoldsFrame pass.new shared.new }
    ensures same { SameBorrowing shared.old shared.new }
{
    let local = offer.local;
    let Some(term) = shared.open_type(pass, Operand::Copy(local)) else {
        unreachable!()
    };
    if shared.is_borrowing {
        return point(pass, offer, from);
    }
    copy_in(pass, shared, local, term, from);
}

/// Defines an open local from a copy of these bytes.
pub(super) fn copy_in<level l>(
    pass: &mut Lowering<'_>,
    shared: &mut Shared,
    local: Local,
    term: TermIndex,
    from: Addr,
)
where
    l >= 1,
    logic l
    requires exist {
        IsSet_ pass.old
        × HoldsFrame pass.old shared.old
        × HasAddress pass.old.out from
        × Knows pass.old (suc local)
    }
    requires open { IsOpenLocal pass.old shared.old local }
    ensures value { CopiesIn pass.old pass.new shared.old shared.new local term from }
    ensures exists { Stays pass.old pass.new × HoldsFrame pass.new shared.new }
    ensures same { SameBorrowing shared.old shared.new }
{
    let to = frame::buffer(pass, shared, local);
    let size = size_of_term(pass, term);
    copy_open(&mut pass.out, to, from, size);
    end_definition(pass, shared, local, to);
}

/// The destination is `within` that, and the caller forgets the loans that this ends.
pub(super) fn write<level l>(
    pass: &mut Lowering<'_>,
    shared: &mut Shared,
    to: Addr,
    within: Source,
    operand: Operand,
)
where
    l >= 1,
    logic l
    requires {
        IsSet_ pass.old
        × HoldsFrame pass.old shared.old
        × HasAddress pass.old.out to
        × Knows pass.old (named_by operand)
    }
    ensures value { Delivering pass.old pass.new shared.old shared.new to within operand }
    ensures exists { Stays pass.old pass.new × HoldsFrame pass.new shared.new }
    ensures same { SameBorrowing shared.old shared.new }
{
    if !is_elsewhere(within, operand) {
        return pass.out.declined = Some(Declined::Borrow);
    }
    let Some(term) = shared.open_type(pass, operand) else {
        if pass.is_too_large(operand) {
            return pass.out.declined = Some(Declined::TooLarge);
        }
        let value = pass.value(operand);
        return value::write(&mut pass.out, to, value);
    };
    let Operand::Copy(local) = operand else {
        // A constant of an open type is uninitialized.
        if !closed::is_uninit_term(pass.generics, term) {
            pass.out.declined = Some(Declined::Generic);
        }
        return;
    };

    let (from, _) = source(pass, shared, local, Need::Bytes);
    let size = size_of_term(pass, term);
    copy_open(&mut pass.out, to, from, size);
}

/// No value has a part of its own type.
fn is_elsewhere(within: Source, operand: Operand) -> bool
    ensures { IsTrue result → IsElsewhere (source_of within) operand }
{
    match operand {
        Operand::Copy(local) => !within.is_same(Source::Buffer(local)),
        _ => true,
    }
}

/// Where an open operand's value is.
pub(super) fn open_source<level l>(
    pass: &mut Lowering<'_>,
    shared: &mut Shared,
    operand: Operand,
    need: Need,
) -> (Addr, Loan)
where
    l >= 1,
    logic l
    requires exist {
        IsSet_ pass.old × HoldsFrame pass.old shared.old × Knows pass.old (named_by operand)
    }
    requires open { IsOpen pass.old shared.old operand }
    ensures value { Sources pass.old pass.new shared.old shared.new operand need result.0 result.1 }
    ensures exists {
        Stays pass.old pass.new × HoldsFrame pass.new shared.new × HasAddress pass.new.out result.0
    }
    ensures same { SameBorrowing shared.old shared.new }
{
    let Operand::Copy(local) = operand else {
        let nowhere = address::at(&mut pass.out, number(0));
        pass.out.declined = Some(Declined::Generic);
        return (nowhere, Loan::of_buffer(0));
    };
    source(pass, shared, local, need)
}
