// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A local that is built only to be stored by the next statement skips its home.

ghost { from Prim.Native.Nat use suc };
ghost { from Rattle.mir.specs.Bodies use body_of };
ghost { from Rattle.mir.specs.Meaning use place_of, rvalue_of };
ghost { from Rattle.mir.specs.Size use body_size };
ghost { from Rattle.to_mid.specs.Internal.Control.Overlays use IsBypassed, IsRelayed, IsWrapped };
ghost { from Rattle.to_mid.specs.Internal.Control.Walking use CoversNames, WalksLeaves };
ghost {
  from Rattle.to_mid.specs.Internal.Existing use
    HasFrame, IsSet as IsSet_, Knows, Stays, named_by_any_place, named_by_place, named_by_rvalue
};
ghost { from Rattle.mir.types use rvalue-Operand as Operand };
ghost { from Rattle.to_mid.specs.Internal.Statements use owned_in };
ghost { use RattleLanguage.Syntax as Mir };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from std.List use [], ◌∷◌ };
ghost { from std.Option use none };

use super::lent;
use crate::function::{Lowering, names};
use crate::loans::Source;
use crate::place::fuse::{self, Wrapped};
use crate::shared::hints::Hints;
use crate::shared::{Shared, closed, leaves};
use crate::{Declined, loans, statement};
use mir::{Body, List, Local, Operand, Place, Rvalue, Statement, Ty};

pub(crate) fn assign<level l>(
    pass: &mut Lowering<'_>,
    shared: &Shared,
    hints: &Hints,
    local: Local,
    rvalue: Rvalue<'_>,
    rest: &mut Body<'_>,
)
where
    l >= 1,
    logic l
    requires {
        IsSet_ pass.old
        × HasFrame pass.old shared.now
        × Knows pass.old (suc local)
        × Knows pass.old (named_by_rvalue rvalue)
        × (shared.now.is_generic ≡ false)
    }
    ensures shorter { body_size (body_of rest.new) ≤ body_size (body_of rest.old) }
    ensures value {
        CoversNames pass.old shared.now (Mir.assign local (rvalue_of rvalue))
        → WalksLeaves pass.old pass.new shared.now shared.now
            (Mir.assign local (rvalue_of rvalue))
            (body_of rest.old)
            (body_of rest.new)
    }
    ensures exists { Stays pass.old pass.new }
{
    if let Some(around) = take_wrapper(pass, hints, local, &rvalue, rest) {
        return wrap(pass, shared, local, rvalue, around);
    }
    match take_store(pass, hints, local, &rvalue, rest) {
        Some(place) => build(pass, shared, local, rvalue, place),
        None => assign_alone(pass, shared, hints, local, rvalue),
    }
}

/// Such a local is read only by those stores, so its other values need no code.
fn assign_alone<level l>(
    pass: &mut Lowering<'_>,
    shared: &Shared,
    hints: &Hints,
    local: Local,
    rvalue: Rvalue<'_>,
)
where
    l >= 1,
    logic l
    requires {
        IsSet_ pass.old
        × HasFrame pass.old shared.now
        × Knows pass.old (suc local)
        × Knows pass.old (named_by_rvalue rvalue)
        × (shared.now.is_generic ≡ false)
    }
    ensures value {
        (rest : Mir.Body)
        → CoversNames pass.old shared.now (Mir.assign local (rvalue_of rvalue))
        → WalksLeaves pass.old pass.new shared.now shared.now
            (Mir.assign local (rvalue_of rvalue))
            rest rest
    }
    ensures exists { Stays pass.old pass.new }
{
    match rvalue {
        Rvalue::Construct(_, variant, fields)
            if is_bypassed(pass, hints, local) & fuse::fits(pass, local, variant, fields.len()) => {
            loans::release(&mut pass.loans, local);
            let lent = lent::take_loans(pass);
            let kept = std::mem::replace(&mut pass.loans, Vec::new());
            super::rejoin(pass, kept, &lent, None);
        }
        _ => leaves::lower_closed(pass, shared, Statement::Assign(local, rvalue)),
    }
}

fn is_bypassed(pass: &Lowering<'_>, hints: &Hints, local: Local) -> bool
    ensures { IsTrue result → IsBypassed pass.now local }
{
    hints.is_relay(local) && lent::is_lent(pass, local) && lent::is_bare(pass, local)
}

/// The place that the next statement stores the local to, if the plan builds it there. What is
/// loaded is lent until that store.
fn take_store<'a>(
    pass: &Lowering<'_>,
    hints: &Hints,
    local: Local,
    rvalue: &Rvalue<'_>,
    rest: &mut Body<'a>,
) -> Option<Place<'a>>
    ensures value { IsRelayed pass.now local (body_of rest.old) (body_of rest.new) result }
    ensures named { Knows pass.now (named_by_any_place result) }
{
    if matches!(rvalue, Rvalue::Load(_)) {
        return None;
    }
    stored_next(pass, hints, local, rest)
}

fn stored_next<'a>(
    pass: &Lowering<'_>,
    hints: &Hints,
    local: Local,
    rest: &mut Body<'a>,
) -> Option<Place<'a>>
    ensures value { IsRelayed pass.now local (body_of rest.old) (body_of rest.new) result }
    ensures named { Knows pass.now (named_by_any_place result) }
{
    if !is_bypassed(pass, hints, local) {
        return None;
    }
    let mut later = rest.clone();
    match later.next() {
        Some(Statement::Store(place, Operand::Copy(stored)))
            if stored == local && is_known(pass, &place) => {
            *rest = later;
            Some(place)
        }
        _ => None,
    }
}

/// The walk has yet to test what the next statement names.
fn is_known(pass: &Lowering<'_>, place: &Place<'_>) -> bool
    ensures { IsTrue result → Knows pass.now (named_by_place place.now) }
{
    names::named_by_place(place) <= pass.types.len() as u64
}

fn build<level l>(
    pass: &mut Lowering<'_>,
    shared: &Shared,
    local: Local,
    rvalue: Rvalue<'_>,
    place: Place<'_>,
)
where
    l >= 1,
    logic l
    requires {
        IsSet_ pass.old
        × HasFrame pass.old shared.now
        × Knows pass.old (suc local)
        × Knows pass.old (named_by_rvalue rvalue)
        × Knows pass.old (named_by_place place)
        × (shared.now.is_generic ≡ false)
    }
    ensures value {
        (later : Mir.Body)
        → IsBypassed pass.old local
        → WalksLeaves pass.old pass.new shared.now shared.now
            (Mir.assign local (rvalue_of rvalue))
            (Mir.◌⨾◌ (Mir.store (place_of place) (Mir.copy local)) later)
            later
    }
    ensures exists { Stays pass.old pass.new }
{
    loans::release(&mut pass.loans, local);
    let mut lent = lent::take_loans(pass);
    if let Some(built) = lent::built(pass, shared, &rvalue, &place) {
        let kept = std::mem::replace(&mut pass.loans, Vec::new());
        lent::build(pass, &mut lent, local, built, place);
        return super::rejoin(pass, kept, &lent, None);
    }
    if !(closed::rvalue(pass, shared, &rvalue) & closed::place(pass, shared, &place)) {
        pass.out.declined = Some(Declined::Borrow);
        return;
    }

    loans::forget(&mut lent, Source::Memory);
    let kept = std::mem::replace(&mut pass.loans, loans::copy(&lent));
    fuse::build_at(pass, local, rvalue, place);
    super::rejoin(pass, kept, &lent, None);
}

/// The value that the next statement builds around a local, and where the third stores it.
#[derive(Drop)]
pub(crate) struct Around<'a> {
    pub(crate) local: Local,
    pub(crate) ty: Ty,
    pub(crate) variant: u32,
    pub(crate) place: Place<'a>,
}

fn take_wrapper<'a>(
    pass: &Lowering<'_>,
    hints: &Hints,
    local: Local,
    rvalue: &Rvalue<'_>,
    rest: &mut Body<'a>,
) -> Option<Around<'a>>
    ensures value { IsWrapped pass.now local (body_of rest.old) (body_of rest.new) result }
    ensures named {
        IfSome result λ it. Knows pass.now (suc it.local) × Knows pass.now (named_by_place it.place)
    }
{
    if !matches!(rvalue, Rvalue::Construct(..)) || !is_bypassed(pass, hints, local) {
        return None;
    }
    let mut later = rest.clone();
    let Some(Statement::Assign(outer, Rvalue::Construct(ty, variant, fields))) = later.next() else {
        return None;
    };
    if !(is_only(fields, local) & is_free(pass, outer)) {
        return None;
    }
    let place = stored_next(pass, hints, outer, &mut later)?;
    *rest = later;
    Some(Around {
        local: outer,
        ty,
        variant,
        place,
    })
}

fn is_only(mut fields: List<'_, Operand>, local: Local) -> bool
    ensures { IsTrue result → fields ≡ [ Operand.Copy local ] }
{
    let Some(Operand::Copy(first)) = fields.next() else {
        return false;
    };
    first == local && fields.next().is_none()
}

fn is_free(pass: &Lowering<'_>, local: Local) -> bool
    ensures {
        IsTrue result → Knows pass.now (suc local) × (owned_in pass.now.owned local ≡ none)
    }
{
    (local as usize) < pass.types.len() && statement::owned_type(pass, local).is_none()
}

fn wrap<level l>(
    pass: &mut Lowering<'_>,
    shared: &Shared,
    local: Local,
    rvalue: Rvalue<'_>,
    around: Around<'_>,
)
where
    l >= 1,
    logic l
    requires {
        IsSet_ pass.old
        × HasFrame pass.old shared.now
        × Knows pass.old (suc local)
        × Knows pass.old (named_by_rvalue rvalue)
        × Knows pass.old (suc around.local)
        × Knows pass.old (named_by_place around.place)
        × (shared.now.is_generic ≡ false)
    }
    ensures value {
        (rest later : Mir.Body)
        → IsWrapped pass.old local rest later (Some around)
        → WalksLeaves pass.old pass.new shared.now shared.now
            (Mir.assign local (rvalue_of rvalue))
            rest later
    }
    ensures exists { Stays pass.old pass.new }
{
    loans::release(&mut pass.loans, local);
    loans::release(&mut pass.loans, around.local);
    let mut lent = lent::take_loans(pass);
    let is_closed = closed::rvalue(pass, shared, &rvalue)
        & closed::place(pass, shared, &around.place);
    match rvalue {
        Rvalue::Construct(_, inner_variant, fields) if is_closed => {
            let wrapped = Wrapped {
                inner: local,
                inner_variant,
                fields,
                outer: around.local,
                variant: around.variant,
            };
            loans::forget(&mut lent, Source::Memory);
            let kept = std::mem::replace(&mut pass.loans, loans::copy(&lent));
            fuse::wrap_at(pass, wrapped, around.place);
            super::rejoin(pass, kept, &lent, None);
        }
        _ => pass.out.declined = Some(Declined::Borrow),
    }
}
