// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Moving types under and out of binders.

ghost { from Rattle.types.specs.Known use AddsNothing };
ghost { from Rattle.types.specs.Ranges use HasAll };
ghost { from Rattle.types.specs.Table use Has, HasAny };

use crate::terms::comparing::is_projection_at_arguments;
use crate::terms::rebinding::Rebinding;
use base::SmallVec;
use types::proved::Inference;
use types::{Goal, Head, Lifetime, Ty};
use walk::Preorder;

pub(super) fn binders_inside(head: Head, outside: u32) -> Option<u32> {
    outside.checked_add(head.binds_lifetimes() as u32)
}

/// Moves a type under `by` more binders.
pub(super) fn shift(types: &mut Inference, ty: Ty, by: u32) -> Ty
    requires { Has types.old.table ty }
    ensures keeps { AddsNothing types.old.table types.new.table }
    ensures has { Has types.new.table result }
{
    if by == 0 {
        return ty;
    }
    Rebinding::Add(by).apply(types, ty, 0)
}

pub(crate) fn shift_lifetime(lifetime: Lifetime, by: u32, own: u32) -> Lifetime {
    match lifetime {
        Lifetime::HigherRanked { depth, index } if depth >= own => Lifetime::HigherRanked {
            depth: depth.saturating_add(by),
            index,
        },
        other => other,
    }
}

pub(crate) fn under_binder(types: &mut Inference, ty: Ty) -> Ty
    requires { Has types.old.table ty }
    ensures keeps { AddsNothing types.old.table types.new.table }
    ensures has { Has types.new.table result }
{
    shift(types, ty, 1)
}

/// The reverse. The lifetimes of the binder that it leaves are inferred.
pub(crate) fn out_of_binder(types: &mut Inference, ty: Ty, own: u32) -> Ty
    requires { Has types.old.table ty }
    ensures keeps { AddsNothing types.old.table types.new.table }
    ensures has { Has types.new.table result }
{
    Rebinding::Remove(&[]).apply(types, ty, own)
}

/// Moves a type out of this many binders, unless it has a lifetime that one of them binds.
pub(crate) fn unshift(types: &mut Inference, mut ty: Ty, binders: u32) -> Option<Ty>
    requires { Has types.old.table ty }
    ensures keeps { AddsNothing types.old.table types.new.table }
    ensures has { HasAny types.new.table result }
{
    for _ in 0..binders {
        if names_innermost_binder(types, ty) {
            return None;
        }
        ty = Rebinding::Leave.apply(types, ty, 0);
    }
    Some(ty)
}

/// It skips each witness that is an argument, since that is under its own bound's `for<..>`.
fn names_innermost_binder(types: &Inference, ty: Ty) -> bool
    requires { Has types.now.table ty }
{
    let mut walk = Preorder::new((ty, 0));
    while let Some((part, outside)) = walk.next() {
        let head = types.head(part);
        if !matches!(head, Head::Impl(_) | Head::BuiltIn(_))
            && !types.is_plain(part)
            && let Some(inner) = binders_inside(head, outside)
        {
            if any_at_depth(types.lifetimes(part), inner) {
                return true;
            }
            walk.enter_with(types.children(part), inner);
        }
    }
    false
}

fn any_at_depth(lifetimes: &[Lifetime], wanted: u32) -> bool {
    lifetimes.iter().any(
        |it| matches!(*it, Lifetime::HigherRanked { depth, .. } if depth == wanted),
    )
}

pub(crate) fn unshift_lifetime(lifetime: Lifetime, binders: u32) -> Option<Lifetime> {
    match lifetime {
        Lifetime::HigherRanked { depth, index } => Some(Lifetime::HigherRanked {
            depth: depth.checked_sub(binders)?,
            index,
        }),
        other => Some(other),
    }
}

/// Whether a type has a lifetime that any binder around it binds.
pub(crate) fn names_outer_binder(types: &Inference, ty: Ty) -> bool
    requires { Has types.now.table ty }
{
    let mut walk = Preorder::new((ty, 0));
    while let Some((part, outside)) = walk.next() {
        if types.is_plain(part) {
            continue;
        }
        let Some(inner) = binders_inside(types.head(part), outside) else {
            continue;
        };
        for &lifetime in types.lifetimes(part) {
            if matches!(lifetime, Lifetime::HigherRanked { depth, .. } if depth >= inner) {
                return true;
            }
        }
        walk.enter_with(types.children(part), inner);
    }
    false
}

/// Adds the lifetimes in a type that the innermost binder around it binds. It is already under `own`
/// binders of its own. An associated type may ignore those that it is taken at.
pub(crate) fn add_bound_lifetimes(
    types: &Inference,
    ty: Ty,
    own: u32,
    in_projections: bool,
    found: &mut SmallVec<Lifetime>,
)
    requires { Has types.now.table ty }
{
    add_through_goals(types, &[], ty, own, in_projections, found);
}

/// Adds all that the type may depend on. In a body an associated type is an unknown, and `goals` has its
/// arguments.
pub(crate) fn add_needed_lifetimes(
    types: &Inference,
    goals: &[Goal],
    ty: Ty,
    found: &mut SmallVec<Lifetime>,
)
    requires { Has types.now.table ty }
{
    add_through_goals(types, goals, ty, 0, true, found);
}

/// It skips each witness that is an argument, since its bound decides its lifetimes, and may bind them.
fn add_through_goals(
    types: &Inference,
    goals: &[Goal],
    ty: Ty,
    own: u32,
    in_projections: bool,
    found: &mut SmallVec<Lifetime>,
)
    requires { Has types.now.table ty }
{
    // Each part has the number of binders around it, and whether it counts even if it is a witness.
    let mut walk = Preorder::new((ty, (own, in_projections)));
    while let Some((part, (outside, may_be_witness))) = walk.next() {
        if types.is_plain(part) || (!in_projections && is_projection_at_arguments(types, part)) {
            continue;
        }
        if let Some(witness) = witness_behind(types, goals, part) {
            walk.push((witness, (outside, true)));
            continue;
        }
        let head = types.head(part);
        if !may_be_witness && matches!(head, Head::Impl(_) | Head::BuiltIn(_)) {
            continue;
        }
        let Some(inner) = binders_inside(head, outside) else {
            continue;
        };
        for &lifetime in types.lifetimes(part) {
            if let Lifetime::HigherRanked { depth, index } = lifetime
                && depth == inner
            {
                found.push(Lifetime::HigherRanked { depth: 0, index });
            }
        }
        let (projected, arguments) = split_projected(types, part);
        walk.enter_with(arguments, (inner, false));
        if let Some(witness) = projected {
            walk.push((witness, (inner, in_projections)));
        }
    }
}

/// The witness that a type is taken from, if any, and its other children.
fn split_projected(types: &Inference, ty: Ty) -> (Option<Ty>, &[Ty])
    requires { Has types.now.table ty }
    ensures witness { HasAny types.now.table result.0 }
    ensures others { HasAll types.now.table result.1.now }
{
    match (types.head(ty), types.children(ty)) {
        (Head::Part(_) | Head::Apply(_), [witness, others @ ..]) => (Some(*witness), others),
        (_, all) => (None, all),
    }
}

/// For an unknown that stands for an associated type at a bound lifetime, what that is a part of.
fn witness_behind(types: &Inference, goals: &[Goal], unknown: Ty) -> Option<Ty>
    requires { Has types.now.table unknown }
    ensures { HasAny types.now.table result }
{
    if !types.is_under_binder(unknown) {
        return None;
    }
    for index in 0..goals.len() {
        if let Goal::Part { witness, ty, .. } = goals[index]
            && ty == unknown
            && types.table().has(witness)
        {
            return Some(witness);
        }
    }
    None
}
