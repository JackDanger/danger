// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Matching an impl's header against a bound, without setting any unknown.

ghost { from Rattle.types.specs.Arity use HasChild };
ghost { from Rattle.types.specs.Ranges use HasAll, HasBoth, HasIndexed };
ghost { from Rattle.types.specs.Table use Has, HasAny };

use crate::bounds::{are_alike, are_equal, argument_count, first_part};
use base::SmallVec;
use types::proved::Inference;
use types::{Head, Scalar, Table, Ty, UnknownKind};
use walk::Preorder;

/// From best to worst.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Fit {
    Yes,
    /// It fits if the header's projections have the right values. They keep no impls apart, since
    /// the check for overlap takes a projection to be any type.
    IfProjections,
    /// It fits if some numbers get the right types.
    IfNumbers,
    /// It depends on other unknowns.
    Maybe,
    No,
}

/// Some of an impl's parameters, each with the type that it has matched.
pub(crate) type Matched = SmallVec<(u32, Ty)>;

pub(crate) fn matched_by(matched: &Matched, parameter: u32) -> Option<Ty>
    ensures { (table : _) → HasIndexed table matched.now → HasAny table result }
{
    for &(index, ty) in matched.as_slice() {
        if index == parameter {
            return Some(ty);
        }
    }
    None
}

/// How `Self` fits an impl's header, and how the bound's other arguments do.
#[inline]
pub(crate) fn match_header(
    inference: &Inference,
    table: &Table,
    header: Ty,
    self_ty: Ty,
    whole: Option<Ty>,
    matched: &mut Matched,
) -> (Fit, Fit)
    requires whole { HasAny inference.now.table whole }
    requires matched { HasIndexed inference.now.table matched.old }
    requires header { Has table.now header }
    requires subject { HasChild table.now header }
    requires has { Has inference.now.table self_ty }
    ensures { HasIndexed inference.now.table matched.new }
{
    let self_fit = match_type(
        inference,
        table,
        first_part(table, header),
        self_ty,
        matched,
    );
    let Some(bound) = whole else {
        return (self_fit, Fit::Yes);
    };

    let count = argument_count(inference, bound);
    match (
        table.children_at(header).get(1..count),
        inference.children(bound).get(1..count),
    ) {
        (Some(patterns), Some(types)) => (
            self_fit,
            match_all(inference, table, patterns, types, matched),
        ),
        _ => (Fit::No, Fit::No),
    }
}

pub(crate) fn match_type(
    inference: &Inference,
    table: &Table,
    pattern: Ty,
    ty: Ty,
    matched: &mut Matched,
) -> Fit
    requires matched { HasIndexed inference.now.table matched.old }
    requires pattern { Has table.now pattern }
    requires has { Has inference.now.table ty }
    ensures { HasIndexed inference.now.table matched.new }
{
    match match_head(inference, table, pattern, ty, matched) {
        Some(fit) => fit,
        None => match_children(inference, table, pattern, ty, matched),
    }
}

/// It is `None` if the heads fit, and the children decide.
#[inline]
fn match_head(
    inference: &Inference,
    table: &Table,
    pattern: Ty,
    ty: Ty,
    matched: &mut Matched,
) -> Option<Fit>
    requires matched { HasIndexed inference.now.table matched.old }
    requires pattern { Has table.now pattern }
    requires has { Has inference.now.table ty }
    ensures { HasIndexed inference.now.table matched.new }
{
    Some(match (table.head_at(pattern), inference.unknown_kind(ty)) {
        (Head::Parameter(index), _) => match_parameter(inference, index, ty, matched),
        (Head::Part(_), _) => Fit::IfProjections,
        (_, Some(UnknownKind::Any)) => Fit::Maybe,
        (Head::Scalar(Scalar::Int(_)), Some(UnknownKind::Integer)) => Fit::IfNumbers,
        (Head::Scalar(Scalar::Float(_)), Some(UnknownKind::Float)) => Fit::IfNumbers,
        (head, None) if are_alike(head, inference.head(ty)) => {
            let count = table.children_at(pattern).len();
            if count != inference.children(ty).len() {
                Fit::No
            } else if count == 0 {
                Fit::Yes
            } else {
                return None;
            }
        }
        _ => Fit::No,
    })
}

fn match_children(
    inference: &Inference,
    table: &Table,
    pattern: Ty,
    ty: Ty,
    matched: &mut Matched,
) -> Fit
    requires matched { HasIndexed inference.now.table matched.old }
    requires pattern { Has table.now pattern }
    requires has { Has inference.now.table ty }
    ensures { HasIndexed inference.now.table matched.new }
{
    let (mut worst, mut pairs) = (Fit::Yes, Preorder::empty());
    pairs.enter_pairs(table.children_at(pattern), inference.children(ty));
    while let Some((expected, found)) = pairs.next() {
        match match_head(inference, table, expected, found, matched) {
            Some(Fit::No) => return Fit::No,
            Some(fit) => worst = worst.max(fit),
            None => pairs.enter_pairs(table.children_at(expected), inference.children(found)),
        }
    }
    worst
}

#[inline]
fn match_all(
    inference: &Inference,
    table: &Table,
    patterns: &[Ty],
    types: &[Ty],
    matched: &mut Matched,
) -> Fit
    requires patterns { HasAll table.now patterns.now }
    requires types { HasAll inference.now.table types.now }
    requires matched { HasIndexed inference.now.table matched.old }
    ensures { HasIndexed inference.now.table matched.new }
{
    if patterns.len() != types.len() {
        return Fit::No;
    }

    let mut worst = Fit::Yes;
    for index in 0..patterns.len() {
        worst = worst.max(match_type(inference, table, patterns[index], types[index], matched));
        if worst == Fit::No {
            break;
        }
    }
    worst
}

fn match_parameter(inference: &Inference, index: u32, ty: Ty, matched: &mut Matched) -> Fit
    requires matched { HasIndexed inference.now.table matched.old }
    requires has { Has inference.now.table ty }
    ensures { HasIndexed inference.now.table matched.new }
{
    match matched_by(matched, index) {
        Some(earlier) => fit_together(inference, earlier, ty),
        None => {
            matched.push((index, ty));
            Fit::Yes
        }
    }
}

/// What it would take for two types to be the same.
pub(crate) fn fit_together(inference: &Inference, a: Ty, b: Ty) -> Fit
    requires { HasBoth inference.now.table a b }
{
    let mut worst = Fit::Yes;
    let mut pairs = Preorder::new((a, b));
    while let Some((left, right)) = pairs.next() {
        if are_equal(inference, left, right) {
            continue;
        }
        if !inference.may_unify(left, right) {
            return Fit::No;
        }

        match (inference.unknown_kind(left), inference.unknown_kind(right)) {
            (Some(UnknownKind::Any), _) | (_, Some(UnknownKind::Any)) => worst = Fit::Maybe,
            (Some(_), _) | (_, Some(_)) => worst = worst.max(Fit::IfNumbers),
            (None, None) => pairs.enter_pairs(inference.children(left), inference.children(right)),
        }
    }
    worst
}
