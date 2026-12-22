// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The statements that may involve an open type. `statement` has those that direct control.

ghost { from Prim.Native.Nat use suc };
ghost { from Rattle.mir.specs.Bodies use body_of, statement_of };
ghost { from Rattle.mir.specs.Meaning use operand_of, place_of, rvalue_of, ty_of };
ghost { from Rattle.mir.specs.Size use body_size };
ghost { use Rattle.o3_tracking.specs.Admitting };
ghost { from Rattle.o3_tracking.specs.Shared.Loans use AreAmong };
ghost {
  from Rattle.to_mid.specs.Internal.Control.Walking use
    CoversNames, IsClosed, MayLend, WalksLeaf, WalksLeaves
};
ghost {
  from Rattle.to_mid.specs.Internal.Existing use
    HasFrame, HoldsFrame, IsSet as IsSet_, Knows, Stays, borrowers, named_by, named_by_leaf,
    named_by_place, named_by_rvalue
};
ghost { from Rattle.to_mid.specs.Internal.Shaped use IsSized };
ghost { from Rattle.to_mid.specs.Internal.Shared.Hints use HasHints, Takes, TakesBut };
ghost { from Rattle.to_mid.specs.Internal.Shared.Lending use loans_of };
ghost { from Rattle.to_mid.specs.Internal.Shared.Routing use IsBegun, MayBorrow, is_open };
ghost { from Rattle.to_mid.specs.Internal.Shared.Storing use AllocatesIn, FreesStorage };
ghost { from Rattle.to_mid.specs.Internal.Slots use fixed, is_away_in };
ghost { use RattleLanguage.Syntax as Mir };
ghost { from RattleLemmas.Tests use IsTrue };

use super::hints::{Hint, Hints, NO_HINT};
use super::wrapper::{Chain, inside};
use super::{Shared, access, assign, call, closed, copy, frame, fuse, open_term, returns, spots};
use crate::function::Lowering;
use crate::loans::{Loan, Source};
use crate::place::storage;
use crate::{Declined, loans, statement};
use mir::{Body, Local, Operand, Place, Rvalue, Statement, Ty};

pub(crate) fn lower_leaf<level l>(
    pass: &mut Lowering<'_>,
    shared: &mut Shared,
    hints: &mut Hints,
    hint: Hint,
    statement: Statement<'_>,
    rest: &mut Body<'_>,
)
where
    l >= 1,
    logic l
    requires {
        IsSet_ pass.old
        × HoldsFrame pass.old shared.old
        × Knows pass.old (named_by_leaf statement)
        × HasHints pass.old shared.old hints.old (body_size (body_of rest.old))
    }
    ensures hints {
        TakesBut hints.old hints.new (body_size (body_of rest.old)) (body_size (body_of rest.new))
    }
    ensures value {
        shared.old.is_generic ≡ true
        → WalksLeaves pass.old pass.new shared.old shared.new
            (statement_of statement)
            (body_of rest.old)
            (body_of rest.new)
    }
    ensures exists { Stays pass.old pass.new × HoldsFrame pass.new shared.new }
{
    begin(pass, shared, hints, hint, &statement);
    lower_with_next(pass, shared, hints, statement, rest);
}

fn lower_with_next<level l>(
    pass: &mut Lowering<'_>,
    shared: &mut Shared,
    hints: &mut Hints,
    statement: Statement<'_>,
    rest: &mut Body<'_>,
)
where
    l >= 1,
    logic l
    requires exist {
        IsSet_ pass.old
        × HoldsFrame pass.old shared.old
        × Knows pass.old (named_by_leaf statement)
        × HasHints pass.old shared.old hints.old (body_size (body_of rest.old))
    }
    requires begun { IsBegun pass.old shared.old statement }
    ensures hints {
        TakesBut hints.old hints.new (body_size (body_of rest.old)) (body_size (body_of rest.new))
    }
    ensures value {
        shared.old.is_generic ≡ true
        → WalksLeaves pass.old pass.new shared.old shared.new
            (statement_of statement)
            (body_of rest.old)
            (body_of rest.new)
    }
    ensures exists { Stays pass.old pass.new × HoldsFrame pass.new shared.new }
{
    match statement {
        Statement::Assign(local, rvalue) => {
            assign_with_next(pass, shared, hints, local, rvalue, rest)
        }
        other => lower_begun(pass, shared, other),
    }
}

fn assign_with_next<level l>(
    pass: &mut Lowering<'_>,
    shared: &mut Shared,
    hints: &mut Hints,
    local: Local,
    rvalue: Rvalue<'_>,
    rest: &mut Body<'_>,
)
where
    l >= 1,
    logic l
    requires exist {
        IsSet_ pass.old
        × HoldsFrame pass.old shared.old
        × Knows pass.old (suc local)
        × Knows pass.old (named_by_rvalue rvalue)
        × HasHints pass.old shared.old hints.old (body_size (body_of rest.old))
    }
    requires begun { MayBorrow pass.old shared.old local }
    ensures hints {
        TakesBut hints.old hints.new (body_size (body_of rest.old)) (body_size (body_of rest.new))
    }
    ensures value {
        shared.old.is_generic ≡ true
        → WalksLeaves pass.old pass.new shared.old shared.new
            (Mir.assign local (rvalue_of rvalue))
            (body_of rest.old)
            (body_of rest.new)
    }
    ensures exists { Stays pass.old pass.new × HoldsFrame pass.new shared.new }
{
    if let Rvalue::Construct(_, variant, fields) = &rvalue {
        if let Some(place) = fuse::take_store(pass, shared, local, fields.clone(), rest) {
            hints.take();
            return fuse::construct_at(pass, shared, local, *variant, fields.clone(), place);
        }
    }
    lower_begun(pass, shared, Statement::Assign(local, rvalue));
}

fn begin(
    pass: &Lowering<'_>,
    shared: &mut Shared,
    hints: &mut Hints,
    hint: Hint,
    statement: &Statement<'_>,
)
    requires {
        IsSet_ pass.now
        × HoldsFrame pass.now shared.old
        × Knows pass.now (named_by_leaf statement.now)
        × HasHints pass.now shared.old hints.old 0
    }
    ensures exists { HoldsFrame pass.now shared.new × Takes hints.old hints.new 0 }
    ensures value {
        shared.new ≡ record shared.old {
          returning = shared.new.returning;
          is_borrowing = shared.new.is_borrowing;
        }
    }
    ensures begun { IsBegun pass.now shared.new statement.now }
{
    if let Statement::Assign(local, _) | Statement::Call(local, ..) = statement {
        copy::begin_definition(pass, shared, hints, hint, *local);
    }
}

fn lower_begun<level l>(pass: &mut Lowering<'_>, shared: &mut Shared, statement: Statement<'_>)
where
    l >= 1,
    logic l
    requires exist {
        IsSet_ pass.old × HoldsFrame pass.old shared.old × Knows pass.old (named_by_leaf statement)
    }
    requires begun { IsBegun pass.old shared.old statement }
    ensures value {
        shared.old.is_generic ≡ true
        → WalksLeaf pass.old pass.new shared.old shared.new (statement_of statement)
    }
    ensures exists { Stays pass.old pass.new × HoldsFrame pass.new shared.new }
{
    if !closed::words(pass, shared, &statement) {
        pass.out.declined = Some(Declined::Generic);
        return;
    }

    match statement {
        Statement::Assign(local, rvalue) => assign::assign(pass, shared, local, rvalue),
        Statement::Call(local, callee, arguments) => {
            call::call(pass, shared, local, callee, arguments)
        }
        Statement::Store(place, value) => access::store(pass, shared, place, value),
        Statement::Return(value) => returns::return_value(pass, shared, value),
        other => lower_closed(pass, shared, other),
    }
}

/// As in any other function, unless it names an open local.
pub(crate) fn lower_closed<level l>(
    pass: &mut Lowering<'_>,
    shared: &Shared,
    statement: Statement<'_>,
)
where
    l >= 1,
    logic l
    requires {
        IsSet_ pass.old × HasFrame pass.old shared.now × Knows pass.old (named_by_leaf statement)
    }
    ensures value {
        CoversNames pass.old shared.now (statement_of statement)
        → WalksLeaf pass.old pass.new shared.now shared.now (statement_of statement)
    }
    ensures exists { Stays pass.old pass.new }
{
    if !shared.is_generic {
        return spots::lower_leaf(pass, shared, statement);
    }
    if !closed::statement(pass, shared, &statement) {
        pass.out.declined = Some(closed::fault(pass, &statement));
        return;
    }
    if loans::is_loud(&statement) {
        loans::forget(&mut pass.loans, Source::Memory);
    }
    statement::lower_leaf(pass, statement);
}

/// For the statement that starts here. A function that isn't generic has none.
pub(crate) fn take_hint(pass: &Lowering<'_>, shared: &Shared, hints: &mut Hints) -> Hint
    requires { HasHints pass.now shared.now hints.old 1 }
    ensures { Takes hints.old hints.new 1 }
{
    if shared.is_generic {
        hints.take()
    } else {
        NO_HINT
    }
}

/// The loans that are to hold at the end of the compound statement that starts here.
pub(crate) fn lasting(
    pass: &Lowering<'_>,
    shared: &Shared,
    hints: &mut Hints,
    hint: Hint,
) -> Vec<Loan>
    requires { IsSet_ pass.now × HasHints pass.now shared.now hints.old 0 }
    ensures may { MayLend shared.now.is_generic (loans_of result) }
    ensures among {
        shared.now.is_generic ≡ true
        → AreAmong (loans_of result) (loans_of pass.now.loans)
    }
    ensures named { borrowers result ≤ length pass.now.types }
    ensures hints { Takes hints.old hints.new 0 }
{
    if !shared.is_generic {
        return spots::joining(pass, hints);
    }
    let mut kept = read_after(&pass.loans, hints, hint);
    loans::forget(&mut kept, Source::Memory);
    kept
}

/// After a statement that control doesn't leave at its end.
pub(crate) fn end_path(pass: &mut Lowering<'_>, shared: &Shared, hints: &mut Hints)
    requires { IsSet_ pass.old }
    ensures value {
        (pass.new ≡ record pass.old { loans = pass.new.loans })
        × (MayLend shared.now.is_generic (loans_of pass.old.loans)
            → MayLend shared.now.is_generic (loans_of pass.new.loans))
    }
    ensures hints { Takes hints.old hints.new 0 }
    ensures exists { Stays pass.old pass.new }
{
    if !shared.is_generic {
        pass.loans = spots::joining(pass, hints);
    }
}

fn read_after(loans: &[Loan], hints: &Hints, compound: Hint) -> Vec<Loan>
    requires { borrowers loans.now ≤ length hints.now.last_reads }
    ensures among { AreAmong (loans_of result) (loans_of loans.now) }
    ensures named { borrowers result ≤ borrowers loans.now }
{
    let mut kept = Vec::new();
    for &loan in loans {
        if hints.is_read_after(loan.local, compound) {
            kept.push(loan);
        }
    }
    kept
}

/// Whether the operand's type is known and not too large.
pub(crate) fn is_closed<level l>(pass: &Lowering<'_>, shared: &Shared, operand: Operand) -> bool
where
    l >= 1,
    logic l
    requires { HasFrame pass.now shared.now × Knows pass.now (named_by operand) }
    ensures value {
        IsTrue result
        → shared.now.is_generic ≡ true
        → IsClosed pass.now shared.now (operand_of operand)
    }
    ensures sized { IsTrue result → IsSized pass.now operand }
    ensures tells {
        IsTrue result → shared.now.is_generic ≡ true → is_open pass.now shared.now operand ≡ false
    }
    ensures own {
        IsTrue result
        → shared.now.is_generic ≡ false
        → Admitting.is_closed (is_away_in (fixed pass.now)) (operand_of operand) ≡ true
    }
{
    if pass.is_too_large(operand) {
        return false;
    }
    if shared.is_generic {
        return !shared.is_open(pass, operand);
    }
    match operand {
        Operand::Copy(local) => {
            spots::find(pass, local).is_none() && !spots::is_special(pass, local)
        }
        Operand::Constant(ty, _) | Operand::WideConstant(ty, _) => {
            open_term(pass.layouts, ty).is_none()
        }
    }
}

pub(crate) fn load<level l>(
    pass: &mut Lowering<'_>,
    shared: &mut Shared,
    local: Local,
    place: Place<'_>,
)
where
    l >= 1,
    logic l
    requires {
        IsSet_ pass.old
        × HoldsFrame pass.old shared.old
        × Knows pass.old (suc local)
        × Knows pass.old (named_by_place place)
    }
    ensures value {
        shared.old.is_generic ≡ true
        → WalksLeaf pass.old pass.new shared.old shared.new
            (Mir.assign local (Mir.load (place_of place)))
    }
    ensures exists { Stays pass.old pass.new × HoldsFrame pass.new shared.new }
{
    shared.is_borrowing = false;
    if !closed::place(pass, shared, &place) {
        pass.out.declined = Some(Declined::Generic);
        return;
    }
    access::load(pass, shared, local, place);
}

/// Gives the chain to go back to, if the type is open.
pub(crate) fn allocate_storage<level l>(
    pass: &mut Lowering<'_>,
    shared: &mut Shared,
    pointer: Local,
    ty: Ty,
) -> Option<Chain>
where
    l >= 1,
    logic l
    requires { IsSet_ pass.old × HoldsFrame pass.old shared.old × Knows pass.old (suc pointer) }
    ensures value {
        shared.old.is_generic ≡ true
        → IsClosed pass.old shared.old (Mir.copy pointer)
        → AllocatesIn pass.old pass.new shared.old shared.new pointer (ty_of ty) result
    }
    ensures exists { Stays pass.old pass.new × HoldsFrame pass.new shared.new }
{
    let Some(term) = open_term(pass.layouts, ty) else {
        storage::allocate_storage(pass, pointer, ty);
        return None;
    };
    let Chain { terms } = inside(&pass.given, term);
    frame::allocate_storage(pass, shared, pointer, &terms);
    let terms = std::mem::replace(&mut pass.given, terms);
    Some(Chain { terms })
}

pub(crate) fn free_storage(pass: &mut Lowering<'_>, outer: Option<Chain>)
    requires { IsSet_ pass.old }
    ensures value { FreesStorage pass.old pass.new outer }
    ensures exists { Stays pass.old pass.new }
{
    if let Some(Chain { terms }) = outer {
        pass.given = terms;
    }
}
