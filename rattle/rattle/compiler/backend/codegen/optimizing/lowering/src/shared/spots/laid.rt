// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Storage in the shadow whose bytes are in the spot of a spare local, while that has its loan.

ghost { from Prim.Native.Nat use suc };
ghost { from Rattle.layout.specs.Errors use to_maybe };
ghost { from Rattle.mir.specs.Bodies use statement_of };
ghost { from Rattle.mir.specs.Meaning use ty_of };
ghost { from Rattle.mir.types use rvalue-Operand as Operand, ty-Ty as Ty };
ghost { from Rattle.o3_tracking.specs.Shared.Loans use AreAmong };
ghost { from Rattle.to_mid.specs.Internal.Control.Ceding use MayTake };
ghost {
  from Rattle.to_mid.specs.Internal.Control.Laying use
    AreClearOf, HasRoot, IsApartFrom, IsRoot, MayLay, OwnsSpares, is_access, is_store,
    rest_is_closed
};
ghost { from Rattle.to_mid.specs.Internal.Control.Overlays use AreGone, AreSafe, IsSpot };
ghost { from Rattle.to_mid.specs.Internal.Control.Usages use WritesNoRoot, WritesNoneLent };
ghost { from Rattle.to_mid.specs.Internal.Control.Walking use CoversNames, WalksLeaf };
ghost {
  from Rattle.to_mid.specs.Internal.Existing use
    HasFrame, IsSet as IsSet_, Knows, Stays, borrowers, named_by_leaf
};
ghost { from Rattle.to_mid.specs.Internal.Shaped use NamesSized };
ghost { from Rattle.to_mid.specs.Internal.Shared.Lending use loans_of };
ghost { from Rattle.to_mid.specs.Internal.Shared.Storing use AllocatesIn };
ghost {
  from Rattle.to_mid.specs.Internal.Slots use
    fixed, is_root_of, is_rooted_in, is_spare_in, mirror_in, stays_in
};
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use IsFalse, IsTrue };
ghost { from RattleTables.Table use IsIn };
ghost { from native.List use get_or };
ghost { from std.Option use some };

mod access;

use super::{
    Spot, ceded, find, home_in, is_beside, is_set, is_writable, lent, rejoin, safe, target_of,
};
use crate::call::parameters;
use crate::function::{Lowering, names};
use crate::loans::Loan;
use crate::place::{roots, storage};
use crate::shared::{Shared, closed};
use crate::statement::owned_type;
use crate::value::Value;
use crate::{Declined, loans};
use layout::Layouts;
use mir::{Function, List, Local, Operand, Place, Rvalue, Statement, Ty};

/// The spare local of each pointer, if the plan gives it a spot.
pub(crate) fn planned(
    function: &Function<'_>,
    layouts: &Layouts<'_>,
    types: &[Ty],
    spots: &[o3_homes::Spot],
) -> Vec<Option<Local>>
    requires { length types.now < 2 ^ 32 }
    ensures { length result ≤ length types.now }
{
    let mut roots = roots::find(function, layouts, types);
    for pointer in 0..roots.len() {
        if let Some(spare) = roots[pointer]
            && !matches!(
                spots.get(spare as usize),
                Some(o3_homes::Spot::Shared(_) | o3_homes::Spot::Result(_))
            )
        {
            roots[pointer] = None;
        }
    }
    roots
}

/// The pointer of each spare local.
pub(crate) fn mirrors(roots: &[Option<Local>]) -> Vec<Option<Local>>
    requires { length roots.now < 2 ^ 32 }
{
    let mut mirrors = vec![None; roots.len()];
    for pointer in 0..roots.len() {
        if let Some(spare) = roots[pointer]
            && (spare as usize) < mirrors.len()
        {
            mirrors[spare as usize] = Some(Local::try_from(pointer).unwrap());
        }
    }
    mirrors
}

fn entry(table: &[Option<Local>], local: Local) -> Option<Local>
    ensures { result ≡ get_or table.now local None }
{
    if (local as usize) < table.len() {
        table[local as usize]
    } else {
        None
    }
}

pub(crate) fn is_rooted(pass: &Lowering<'_>, local: Local) -> bool
    ensures { result ≡ is_rooted_in (fixed pass.now) local }
{
    entry(&pass.roots, local).is_some()
        && !(is_set(&pass.lent, local) | lent::is_bare(pass, local))
        && find(pass, local).is_none()
}

fn is_root_of(pass: &Lowering<'_>, pointer: Local, spare: Local) -> bool
    ensures { result ≡ is_root_of (fixed pass.now) pointer spare }
{
    match entry(&pass.roots, pointer) {
        Some(own) => own == spare && is_rooted(pass, pointer),
        None => false,
    }
}

fn mirror(pass: &Lowering<'_>, spare: Local) -> Option<Local>
    ensures { to_maybe result ≡ mirror_in (fixed pass.now) spare }
{
    let pointer = entry(&pass.mirrors, spare)?;
    let is_free = find(pass, spare).is_some() & !stays(&pass.homes, spare);
    if is_root_of(pass, pointer, spare) & is_free {
        Some(pointer)
    } else {
        None
    }
}

fn stays(homes: &[Value], local: Local) -> bool
    ensures { result ≡ stays_in homes.now local }
{
    match home_in(homes, local) {
        Some(home) => parameters::stays(home, local),
        None => false,
    }
}

pub(super) fn is_spare(pass: &Lowering<'_>, local: Local) -> bool
    ensures { result ≡ is_spare_in (fixed pass.now) local }
{
    mirror(pass, local).is_some()
}

/// With their types. The pass owns them, so that no statement may give them a value.
pub(crate) fn spares(pass: &Lowering<'_>) -> Vec<(Local, Ty)>
    requires { IsSet_ pass.now }
    ensures { OwnsSpares (fixed pass.now) result }
{
    let mut spares = Vec::new();
    let count = pass.homes.as_slice().len();
    for local in 0..names::as_local(count) {
        if is_spare(pass, local) {
            spares.push((local, pass.local_type(local)));
        }
    }
    spares
}

/// The spot that is to have the bytes of the pointer's storage.
fn spot_for(pass: &Lowering<'_>, pointer: Local) -> Option<Spot>
    ensures {
        IfSome result λ spot.
          IsSpot (fixed pass.now) spot × (mirror_in (fixed pass.now) spot.local ≡ some pointer)
    }
{
    let spare = entry(&pass.roots, pointer)?;
    if mirror(pass, spare)? == pointer {
        find(pass, spare)
    } else {
        None
    }
}

/// No byte has a value yet, so any will do.
pub(crate) fn open<level l>(pass: &mut Lowering<'_>, shared: &Shared, pointer: Local, ty: Ty)
where
    l >= 1,
    logic l
    requires {
        IsSet_ pass.old
        × Knows pass.old (suc pointer)
        × (shared.now.is_generic ≡ false)
        × (is_rooted_in (fixed pass.old) pointer ≡ true)
    }
    ensures value { AllocatesIn pass.old pass.new shared.now shared.now pointer (ty_of ty) None }
    ensures exists { Stays pass.old pass.new }
{
    let Some(spot) = spot_for(pass, pointer) else {
        return pass.out.declined = Some(Declined::Borrow);
    };
    if !may_lay(pass, pointer, ty, spot) {
        return pass.out.declined = Some(Declined::Borrow);
    }
    storage::hide_storage(pass, pointer, ty);
    loans::lend(&mut pass.loans, Loan::of_buffer(spot.local));
}

fn may_lay(pass: &Lowering<'_>, pointer: Local, ty: Ty, spot: Spot) -> bool
    ensures { IsTrue result → MayLay pass.now pointer (ty_of ty) spot }
{
    match storage::hidden_size(pass.layouts, ty) {
        Some(size) if size == spot.size as u64 => {
            loans::lack(&pass.loans, pointer) & !ceded::is_taken(pass, Some(spot))
        }
        _ => false,
    }
}

pub(super) fn is_written(pass: &Lowering<'_>, statement: &Statement<'_>) -> bool
    ensures { IsFalse result → WritesNoRoot pass.now (statement_of statement.now) }
{
    match statement {
        Statement::Assign(local, _)
        | Statement::Vector(local, _)
        | Statement::Bulk(local, _, _)
        | Statement::Call(local, _, _)
        | Statement::ReadConstant(local, _, _, _)
        | Statement::WithStorage(local, _, _) => is_rooted(pass, *local),
        _ => false,
    }
}

/// The pointer and the spot, if the statement loads or stores through such a pointer.
pub(super) fn root(pass: &Lowering<'_>, statement: &Statement<'_>) -> Option<(Local, Spot)>
    ensures named { IfSome result λ (_, spot). Knows pass.now (suc spot.local) }
    ensures value {
        IfSome result λ (pointer, spot).
          IsRoot pass.now pointer spot
          × (HasRoot (statement_of statement.now) pointer × (is_access statement.now ≡ true))
    }
{
    match statement {
        Statement::Assign(_, Rvalue::Load(place)) => root_of(pass, place),
        Statement::Store(place, _) => root_of(pass, place),
        _ => None,
    }
}

fn root_of(pass: &Lowering<'_>, place: &Place<'_>) -> Option<(Local, Spot)>
    ensures named { IfSome result λ (_, spot). Knows pass.now (suc spot.local) }
    ensures value {
        IfSome result λ (pointer, spot).
          IsRoot pass.now pointer spot × (place.now.pointer ≡ Operand.Copy pointer)
    }
{
    let Operand::Copy(pointer) = place.pointer else {
        return None;
    };
    let spot = spot_for(pass, pointer)?;
    owned_type(pass, pointer)?;
    if (spot.local as usize) < pass.types.len() {
        Some((pointer, spot))
    } else {
        None
    }
}

pub(super) fn lower_leaf<level l>(
    pass: &mut Lowering<'_>,
    shared: &Shared,
    statement: Statement<'_>,
    pointer: Local,
    spot: Spot,
)
where
    l >= 1,
    logic l
    requires exist {
        IsSet_ pass.old
        × HasFrame pass.old shared.now
        × Knows pass.old (named_by_leaf statement)
        × (shared.now.is_generic ≡ false)
        × Knows pass.old (suc spot.local)
    }
    requires root {
        IsRoot pass.old pointer spot
        × (HasRoot (statement_of statement) pointer × (is_access statement ≡ true))
    }
    ensures value {
        CoversNames pass.old shared.now (statement_of statement)
        → WalksLeaf pass.old pass.new shared.now shared.now (statement_of statement)
    }
    ensures exists { Stays pass.old pass.new }
{
    if let Some(taker) = access::taker(pass, &statement, spot) {
        return access::pass_on(pass, taker);
    }
    let is_store = is_store(&statement);
    let target = target_of(pass, &statement);
    let written = written(is_store, spot, target);
    if !may_write(pass, written, &statement) {
        return pass.out.declined = Some(Declined::Borrow);
    }
    let mut lent = lent::take_loans(pass);
    clear(pass, &mut lent, written, is_store);
    if !(is_there(is_store, &lent, spot) & reads_rest(pass, shared, &statement)) {
        return pass.out.declined = Some(Declined::Borrow);
    }

    let kept = std::mem::replace(&mut pass.loans, Vec::new());
    access::lower(pass, &mut lent, statement, pointer, spot);
    rejoin(pass, kept, &lent, target);
}

fn is_store(statement: &Statement<'_>) -> bool
    ensures { result ≡ is_store (statement_of statement.now) }
{
    matches!(statement, Statement::Store(..))
}

fn written(is_store: bool, spot: Spot, target: Option<Spot>) -> Option<Spot>
    ensures { result ≡ cond is_store (Some spot) target }
{
    if is_store { Some(spot) } else { target }
}

fn may_write(pass: &Lowering<'_>, written: Option<Spot>, statement: &Statement<'_>) -> bool
    ensures {
        IsTrue result
        → IfSome written (MayTake pass.now) × WritesNoneLent pass.now (statement_of statement.now)
    }
{
    is_writable(pass, written) && !lent::is_written(pass, statement)
}

/// Leaves only the loans that a write to the spot spares.
fn clear(pass: &mut Lowering<'_>, lent: &mut Vec<Loan>, written: Option<Spot>, keeps_own: bool)
    requires { IsSet_ pass.old }
    ensures value {
        (pass.new ≡ record pass.old { loans = pass.new.loans })
        × AreAmong (loans_of pass.new.loans) (loans_of pass.old.loans)
        × IfSome written λ spot. AreSafe pass.old spot [] (loans_of pass.new.loans)
    }
    ensures lent {
        AreAmong (loans_of lent.new) (loans_of lent.old)
        × AreClearOf pass.old written keeps_own (loans_of lent.new)
    }
    ensures named { borrowers lent.new ≤ borrowers lent.old }
    ensures exists { Stays pass.old pass.new }
{
    keep_apart(pass, lent, written, keeps_own);
    if let Some(spot) = written {
        pass.loans = safe(pass, spot, &List::empty());
    }
}

pub(super) fn keep_apart(
    pass: &Lowering<'_>,
    lent: &mut Vec<Loan>,
    written: Option<Spot>,
    keeps_own: bool,
)
    ensures value {
        AreAmong (loans_of lent.new) (loans_of lent.old)
        × AreClearOf pass.now written keeps_own (loans_of lent.new)
    }
    ensures named { borrowers lent.new ≤ borrowers lent.old }
{
    if let Some(spot) = written {
        *lent = apart(pass, lent, spot, keeps_own);
    }
}

fn apart(pass: &Lowering<'_>, lent: &[Loan], written: Spot, keeps_own: bool) -> Vec<Loan>
    ensures value {
        AreAmong (loans_of result) (loans_of lent.now)
        × AreClearOf pass.now (Some written) keeps_own (loans_of result)
    }
    ensures named { borrowers result ≤ borrowers lent.now }
{
    let mut kept = Vec::new();
    for &loan in lent {
        if is_clear(pass, written, keeps_own, loan.local) {
            kept.push(loan);
        }
    }
    kept
}

fn is_clear(pass: &Lowering<'_>, written: Spot, keeps_own: bool, local: Local) -> bool
    ensures { IsTrue result → IsApartFrom pass.now written keeps_own local }
{
    let Some(other) = find(pass, local) else {
        return true;
    };
    if keeps_own & (local == written.local) {
        return true;
    }
    is_beside(written, other) & is_beside(other, written)
}

/// A load needs the bytes.
fn is_there(is_store: bool, lent: &[Loan], spot: Spot) -> bool
    ensures {
        IsTrue result
        → is_store ≡ false
        → (loan : _) × IsIn loan (loans_of lent.now) × (loan.local ≡ spot.local)
    }
{
    match loans::find(lent, spot.local) {
        Some(_) => true,
        None => is_store,
    }
}

/// Whether the code can read what the statement names, but for its root.
fn reads_rest(pass: &Lowering<'_>, shared: &Shared, statement: &Statement<'_>) -> bool
    requires { HasFrame pass.now shared.now × Knows pass.now (named_by_leaf statement.now) }
    ensures value {
        IsTrue result
        → shared.now.is_generic ≡ false
        → (is_gone : _) → AreGone pass.now is_gone
        → rest_is_closed is_gone (statement_of statement.now) ≡ true
    }
    ensures sized { IsTrue result → NamesSized pass.now statement.now }
{
    match statement {
        Statement::Assign(_, Rvalue::Load(place)) => closed::place(pass, shared, &rootless(place)),
        Statement::Store(place, value) => {
            closed::place(pass, shared, &rootless(place)) & closed::operand(pass, shared, *value)
        }
        _ => false,
    }
}

fn rootless<'a>(place: &Place<'a>) -> Place<'a>
    ensures { result ≡ record place.now { pointer = Operand.Constant Ty.RawPointer 0 } }
{
    Place {
        pointer: Operand::Constant(Ty::RawPointer, 0),
        ty: place.ty,
        projections: place.projections.clone(),
    }
}
