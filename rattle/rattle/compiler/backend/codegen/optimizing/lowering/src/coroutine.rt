// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Where a function starts, and where a coroutine resumes.

ghost { from Prim.Native.Nat use suc };
ghost { from Rattle.mir.specs.Bodies use body_of };
ghost { from Rattle.mir.specs.Meaning use place_of };
ghost { from Rattle.mir.specs.Size use body_size };
ghost { from Rattle.mir.types use item-Entry as Entry_variants_ };
ghost { from Rattle.to_mid.specs.Internal.Code use Nothing, Writes };
ghost {
  from Rattle.to_mid.specs.Internal.Control.Resuming use
    AbortsAtMissing, AreNumbered, BindsBelow, DispatchesToLabels, LowersEntry, ResumesHere,
    WalksCoroutine, WalksEntry
};
ghost { from Rattle.to_mid.specs.Internal.Control.Walking use CoversNames, WalksLeaf };
ghost {
  from Rattle.to_mid.specs.Internal.Existing use
    Expands, GoesOn, HasFrame, IsSet as IsSet_, IsSound, IsWaiting, KeepsFrame, Knows, Proceeds,
    Stays, named_by_place, open_in, waiting_in
};
ghost { from Rattle.to_mid.specs.Internal.Labels use are_waiting, besides, without };
ghost { from Rattle.to_mid.specs.Internal.Shared.Hints use HasHints };
ghost { use RattleLanguage.Syntax as Mir };
ghost { from RattleLemmas.Tests use IsTrue };

use crate::builder::Builder;
use crate::function::{Lowering, names};
use crate::shared::hints::Hints;
use crate::shared::{Shared, leaves, spots};
use crate::statement::dispatch::{Choice, dispatch};
use crate::{Declined, statement};
use ids::Label;
use mid::{Otherwise, Term};
use mir::{AbortKind, Body, Entry, Local, Operand, Place, Rvalue, Statement};
use o3_homes::Spot;

/// For a function with no generic parameters.
pub(crate) fn enter<level l>(
    pass: &mut Lowering<'_>,
    entry: &Entry<'_>,
    body: Body<'_>,
    lasting: Vec<Vec<Local>>,
    planned: &[Spot],
)
where
    l >= 1,
    logic l
    requires {
        IsSet_ pass.old
        × (pass.old.exits ≡ [])
        × (pass.old.resume_points ≡ [])
        × (length planned.now < 2 ^ 32)
    }
    ensures value { LowersEntry pass.old pass.new entry.now body }
    ensures exists { Proceeds pass.old pass.new }
{
    let mut shared = Shared::none();
    let mut hints = Hints::of_spots(lasting, planned);
    pass.loans = spots::lasting(pass, &mut hints);
    pass.owned = spots::laid::spares(pass);
    if !may_enter(pass, entry) {
        return pass.out.declined = Some(Declined::Borrow);
    }
    enter_with(pass, &mut shared, &mut hints, entry, body);
}

/// A label is outside all storage.
fn may_enter(pass: &Lowering<'_>, entry: &Entry<'_>) -> bool
    ensures { IsTrue result → (entry.now ≡ Entry_variants_.Start) ⊎ (pass.now.owned ≡ []) }
{
    match entry {
        Entry::Start => true,
        Entry::Resume(..) => pass.owned.is_empty(),
    }
}

pub(crate) fn enter_with<level l>(
    pass: &mut Lowering<'_>,
    shared: &mut Shared,
    hints: &mut Hints,
    entry: &Entry<'_>,
    body: Body<'_>,
)
where
    l >= 1,
    logic l
    requires {
        IsSet_ pass.old
        × HasFrame pass.old shared.old
        × (pass.old.resume_points ≡ [])
        × HasHints pass.old shared.old hints.old (body_size (body_of body))
    }
    ensures value { WalksEntry pass.old pass.new shared.old shared.new entry.now body }
    ensures exists { Proceeds pass.old pass.new × KeepsFrame pass.new shared.old shared.new }
{
    match entry {
        Entry::Start => statement::lower_body(pass, shared, hints, body),
        Entry::Resume(tag, local, labels) => {
            coroutine(pass, shared, hints, copy_place(tag), *local, *labels, body)
        }
    }
}

/// The code aborts if the tag names no label.
fn coroutine<level l>(
    pass: &mut Lowering<'_>,
    shared: &mut Shared,
    hints: &mut Hints,
    tag: Place<'_>,
    local: Local,
    labels: u32,
    body: Body<'_>,
)
where
    l >= 1,
    logic l
    requires {
        IsSet_ pass.old
        × HasFrame pass.old shared.old
        × (pass.old.resume_points ≡ [])
        × HasHints pass.old shared.old hints.old (body_size (body_of body))
    }
    ensures value {
        WalksCoroutine pass.old pass.new shared.old shared.new
          (place_of tag)
          local labels
          (body_of body)
    }
    ensures exists { Proceeds pass.old pass.new × KeepsFrame pass.new shared.old shared.new }
{
    let named = names::named_by_place(&tag).max(names::named_by_local(local));
    if named > pass.types.len() as u64 {
        return pass.out.declined = Some(Declined::IllTyped);
    }
    if labels == 0 || !starts_at_first_label(body.clone()) {
        return pass.out.declined = Some(Declined::IllTyped);
    }
    if !leaves::is_closed(pass, shared, Operand::Copy(local)) {
        pass.out.declined = Some(Declined::Generic);
        return;
    }

    let depth = pass.out.depth;
    load_tag(pass, shared, local, tag);
    statement::free_temporaries(&mut pass.out, depth);

    let missing = dispatch_to_labels(pass, local, labels);
    statement::lower_body(pass, shared, hints, body);
    abort_at_missing(pass, missing, labels);
}

fn starts_at_first_label(mut body: Body<'_>) -> bool
    ensures {
        IsTrue result → (rest : Mir.Body) × (body_of body ≡ Mir.◌⨾◌ (Mir.label 0) rest)
    }
{
    let Some(Statement::Label(number)) = body.next() else {
        return false;
    };
    number == 0
}

fn load_tag<level l>(pass: &mut Lowering<'_>, shared: &mut Shared, local: Local, tag: Place<'_>)
where
    l >= 1,
    logic l
    requires {
        IsSet_ pass.old
        × HasFrame pass.old shared.old
        × Knows pass.old (suc local)
        × Knows pass.old (named_by_place tag)
    }
    ensures value {
        let load = Mir.assign local (Mir.load (place_of tag)) in
        CoversNames pass.old shared.old load
        → WalksLeaf pass.old pass.new shared.old shared.new load
    }
    ensures exists { Stays pass.old pass.new × KeepsFrame pass.new shared.old shared.new }
{
    if shared.is_generic {
        leaves::load(pass, shared, local, tag);
    } else {
        leaves::lower_closed(pass, shared, Statement::Assign(local, Rvalue::Load(tag)));
    }
}

/// Gives where the code goes if the local names no label.
fn dispatch_to_labels<level l>(pass: &mut Lowering<'_>, local: Local, labels: u32) -> Label
where
    l >= 1,
    logic l
    requires { IsSet_ pass.old × Knows pass.old (suc local) × (pass.old.resume_points ≡ []) }
    ensures value { DispatchesToLabels pass.old pass.new local labels result }
    ensures exists {
        GoesOn pass.old pass.new × (waiting_in pass.new ≡ result.id ∷ waiting_in pass.old)
    }
{
    let (points, cases) = number_labels(&mut pass.out, labels);
    pass.resume_points = points;
    let missing = pass.out.new_label();
    dispatch(
        pass,
        Operand::Copy(local),
        &cases,
        Otherwise::Goto { to: missing },
    );
    missing
}

fn number_labels(out: &mut Builder, labels: u32) -> (Vec<Option<Label>>, Vec<Choice>)
    requires { IsSound out.old }
    ensures writes { Writes out.old out.new Nothing }
    ensures numbered { AreNumbered labels result.0 result.1 }
    ensures exists {
        Expands out.old out.new
        × (are_waiting result.0 (open_in out.new) ≡ true)
        × (besides result.0 (open_in out.new) ≡ open_in out.old)
    }
{
    let mut points = Vec::new();
    let mut cases = Vec::new();
    for number in 0..labels {
        let to = out.new_label();
        points.push(Some(to));
        cases.push(Choice {
            key: number as u128,
            to,
        });
    }
    (points, cases)
}

fn abort_at_missing<level l>(pass: &mut Lowering<'_>, missing: Label, labels: u32)
where
    l >= 1,
    logic l
    requires { IsSet_ pass.old × IsWaiting pass.old missing }
    ensures value { AbortsAtMissing pass.old pass.new missing labels }
    ensures exists {
        GoesOn pass.old pass.new × (waiting_in pass.new ≡ without missing.id (waiting_in pass.old))
    }
{
    pass.loans.clear();
    pass.out.end(Term::Stuck);
    pass.out.bind(missing);
    bind_missing_points(pass, labels);
    statement::abort(pass, AbortKind::UserAbort);
}

fn bind_missing_points<level l>(pass: &mut Lowering<'_>, labels: u32)
where
    l >= 1,
    logic l
    requires { IsSet_ pass.old }
    ensures value { BindsBelow pass.old pass.new labels }
    ensures exists { Proceeds pass.old pass.new }
{
    for number in 0..labels {
        resume_here(pass, number as usize);
    }
}

/// A label that the entry doesn't count, or that came before, is no place to resume.
pub(crate) fn resume_here<level l>(pass: &mut Lowering<'_>, number: usize)
where
    l >= 1,
    logic l
    requires { IsSet_ pass.old }
    ensures value { ResumesHere pass.old pass.new number }
    ensures exists { Proceeds pass.old pass.new }
{
    if number < pass.resume_points.len() {
        let point = pass.resume_points[number];
        pass.resume_points[number] = None;
        if let Some(label) = point {
            pass.out.bind(label);
        }
    }
}

fn copy_place<'a>(place: &Place<'a>) -> Place<'a>
    ensures { place_of result ≡ place_of place.now }
{
    Place {
        pointer: place.pointer,
        ty: place.ty,
        projections: place.projections.clone(),
    }
}
