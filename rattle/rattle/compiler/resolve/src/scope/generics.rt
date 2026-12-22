// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Declaring an item's generic parameters and its bounds.

pub(crate) mod copied;
mod defaults;
pub(crate) mod export;
pub(crate) mod from_trait;
pub(crate) mod inherited;

ghost { from Rattle.resolve.specs.Scopes use Declares, IsReady, Stays };
ghost { from Rattle.resolve.specs.Terms use HasSubject, HasSubjects };
ghost { from Rattle.types.specs.Table use Has };
ghost { from RattleLemmas.Results use IfOk };

use crate::attributes::check_on_parameter;
use crate::error::{Outcome, at};
use crate::scope::{self, Elision, Scope, Subject};
use crate::{Error, LevelError};
use base::{SmallVec, Span, checked};
use syntax::{Bound, Generic, GenericArgument, GenericKind, Ident, List, Predicate};
use types::proved::Inference;
use types::{Head, IntTy, Outlives, Scalar, Ty};

/// Bounds that are yet to be resolved.
pub(crate) type Bounds<'s> = SmallVec<(Subject<'s>, Bound<'s>)>;

impl<'a> Scope<'a> {
    /// Declares the named parameters, and returns the bounds on types.
    pub(crate) fn declare(
        &mut self,
        types: &mut Inference,
        generics: List<'a, Generic<'a>>,
        predicates: Option<List<'a, Predicate<'a>>>,
    ) -> Outcome<Bounds<'a>>
        requires { IsReady self.old types.old }
        ensures keeps { Declares self.old self.new types.old types.new }
        ensures has { IfOk result (HasSubjects types.new.table) }
    {
        if let Some(list) = predicates {
            self.declare_levels(generics, list)?;
        }
        let mut pending = SmallVec::new();
        for index in 0..generics.len() {
            if index > 0
                && !may_follow(
                    generics.element(index - 1).kind(),
                    generics.element(index).kind(),
                )
            {
                return Err((
                    generics.element(index).name().span(),
                    Error::MisorderedParameter,
                ));
            }
            self.declare_one(types, generics.element(index), &mut pending)?;
        }
        for index in 0..generics.len() {
            if let GenericKind::Lifetime { bounds } = generics.element(index).kind() {
                self.assume_outlives(generics.element(index).name(), bounds)?;
            }
        }

        if let Some(list) = predicates {
            self.declare_predicates(list, &mut pending)?;
        }
        self.without_size_bounds(types, pending)
    }

    pub(crate) fn declare_predicates(
        &mut self,
        predicates: List<'a, Predicate<'a>>,
        pending: &mut Bounds<'a>,
    ) -> Outcome<()>
        ensures keeps { Stays self.old self.new }
        ensures has { (table : _) → HasSubjects table pending.old → HasSubjects table pending.new }
    {
        for index in 0..predicates.len() {
            let (lifetimes, subject, bounds) = match predicates.element(index) {
                Predicate::Bounded {
                    lifetimes,
                    subject,
                    bounds,
                } => (lifetimes, subject, bounds),
                Predicate::Logic { name } if index.saturating_add(1) < predicates.len() => {
                    return Err((name.span(), Error::Level(LevelError::MisplacedLogic)));
                }
                Predicate::LevelBound { .. } | Predicate::Logic { .. } => continue,
            };
            match subject {
                GenericArgument::Type(ty) if bounds.is_empty() && !self.is_parameter(ty) => {
                    return Err((ty.span(), Error::MissingBound));
                }
                GenericArgument::Type(ty) => {
                    push_bounds(Subject::Written(lifetimes, ty), bounds, pending)
                }
                GenericArgument::Lifetime(name) => self.assume_outlives(name, bounds)?,
                GenericArgument::Literal(value) | GenericArgument::Const(value) => {
                    return Err((value.span(), Error::ExpectedType));
                }
                GenericArgument::AssociatedType { name, .. } => {
                    return Err((name.span(), Error::ExpectedType));
                }
                GenericArgument::GenericAssociatedType { left, .. }
                | GenericArgument::AssociatedBound { left, .. } => {
                    return Err((left.span(), Error::ExpectedType));
                }
            }
        }
        Ok(())
    }

    fn is_parameter(&self, ty: syntax::Type<'_>) -> bool {
        let syntax::TypeKind::Path(path) = ty.kind() else {
            return false;
        };
        match path.as_ident() {
            Some(name) => name.as_str() == "Self" || self.parameter_named(name.as_str()).is_some(),
            None => false,
        }
    }

    pub(crate) fn assume_all(
        &mut self,
        types: &mut Inference,
        mut pending: Bounds<'a>,
    ) -> Outcome<()>
        requires ready { IsReady self.old types.old }
        requires pending { HasSubjects types.old.table pending }
        ensures { Declares self.old self.new types.old types.new }
    {
        self.assume_in_order(types, &mut pending)
    }

    /// Gives the bounds whose types need something more.
    pub(crate) fn assume_most(
        &mut self,
        types: &mut Inference,
        mut pending: Bounds<'a>,
    ) -> Outcome<Bounds<'a>>
        requires ready { IsReady self.old types.old }
        requires pending { HasSubjects types.old.table pending }
        ensures keeps { Declares self.old self.new types.old types.new }
        ensures has { IfOk result (HasSubjects types.new.table) }
    {
        match self.assume_in_order(types, &mut pending) {
            Err(error) if !needs_later_bound(error.1) => Err(error),
            _ => Ok(pending),
        }
    }

    /// What they need may be an impl that has an implicit `Drop` bound.
    pub(crate) fn assume_after_drops(
        &mut self,
        types: &mut Inference,
        span: Span,
        later: Bounds<'a>,
    ) -> Outcome<()>
        requires ready { IsReady self.old types.old }
        requires later { HasSubjects types.old.table later }
        ensures { Declares self.old self.new types.old types.new }
    {
        if later.is_empty() {
            return Ok(());
        }
        at(span, self.assume_drops(types))?;
        self.assume_all(types, later)
    }

    /// Those that wait for one another or for themselves, before any that has to follow is assumed.
    pub(super) fn stuck_bounds(&mut self, types: &mut Inference, all: &Bounds<'a>) -> Bounds<'a>
        requires ready { IsReady self.old types.old }
        requires all { HasSubjects types.old.table all.now }
        ensures keeps { Declares self.old self.new types.old types.new }
        ensures has { HasSubjects types.new.table result }
    {
        let mut pending = Bounds::new();
        push_all(all, &mut pending);
        self.put_families_first(&mut pending);
        self.take_followers(types, &mut pending);
        match self.assume_in_rounds(types, &mut pending) {
            Err(error) if needs_later_bound(error.1) => pending,
            _ => Bounds::new(),
        }
    }

    /// Leaves those that it can't resolve.
    fn assume_in_order(&mut self, types: &mut Inference, pending: &mut Bounds<'a>) -> Outcome<()>
        requires ready { IsReady self.old types.old }
        requires pending { HasSubjects types.old.table pending.old }
        ensures keeps { Declares self.old self.new types.old types.new }
        ensures pending { HasSubjects types.new.table pending.new }
    {
        self.put_families_first(pending);
        let mut followers = self.take_followers(types, pending);

        self.awaits_witness = true;
        let waited = self.assume_in_rounds(types, pending);
        self.awaits_witness = false;
        if let Err(error) = waited
            && !needs_later_bound(error.1)
        {
            return Err(error);
        }

        match self.assume_in_rounds(types, pending) {
            Err(error) if followers.is_empty() || !needs_later_bound(error.1) => Err(error),
            _ => {
                followers.extend_from_slice(pending.as_slice());
                *pending = followers;
                self.assume_in_rounds(types, pending)
            }
        }
    }

    /// A bound may use an associated type of a later one, so this goes round until none is left.
    fn assume_in_rounds(&mut self, types: &mut Inference, pending: &mut Bounds<'a>) -> Outcome<()>
        requires ready { IsReady self.old types.old }
        requires pending { HasSubjects types.old.table pending.old }
        ensures keeps { Declares self.old self.new types.old types.new }
        ensures pending { HasSubjects types.new.table pending.new }
    {
        while !pending.is_empty() {
            let mut failed = SmallVec::new();
            let (mut outcome, mut is_stuck) = (Ok(()), true);
            for &(subject, bound) in pending.as_slice() {
                self.recover(Elision::Forbidden);
                if let Err(error) = self.assume_outermost(types, subject, bound, &mut failed) {
                    if !needs_later_bound(error.1) {
                        return Err(error);
                    }
                    failed.push((subject, bound));
                    outcome = outcome.and(Err(error));
                } else {
                    self.note_place(subject);
                    is_stuck = false;
                }
            }

            if is_stuck {
                return outcome;
            }
            *pending = failed;
        }
        Ok(())
    }

    fn declare_one(
        &mut self,
        types: &mut Inference,
        generic: Generic<'a>,
        pending: &mut Bounds<'a>,
    ) -> Outcome<()>
        requires ready { IsReady self.old types.old }
        requires pending { HasSubjects types.old.table pending.old }
        ensures keeps { Declares self.old self.new types.old types.new }
        ensures pending { HasSubjects types.new.table pending.new }
    {
        check_on_parameter(generic.attributes())?;
        let name = generic.name().as_str();
        if self.parameter_named(name).is_some()
            || (self.is_level(name) && !matches!(generic.kind(), GenericKind::Level))
        {
            return Err((generic.name().span(), Error::DuplicateName));
        }

        match generic.kind() {
            GenericKind::Lifetime { .. } => self.declare_lifetime(generic.name())?,
            GenericKind::Type { bounds, default } => {
                if let Some(written) = default {
                    self.try_default(types, written)?;
                }
                let ty = self.add_parameter(types, scope::Generic::Type(name));
                push_bounds(Subject::Known(ty), bounds, pending);
            }
            GenericKind::Level => {}
            GenericKind::Const { ty, default } => self.declare_const(types, name, ty, default)?,
        }
        Ok(())
    }

    fn declare_const(
        &mut self,
        types: &mut Inference,
        name: &'a str,
        written: syntax::Type<'a>,
        default: Option<GenericArgument<'a>>,
    ) -> Outcome<()>
        requires { IsReady self.old types.old }
        ensures { Declares self.old self.new types.old types.new }
    {
        let ty = self.ty(types, written)?;
        let Some(scalar) = as_const_type(types.head(ty)) else {
            return Err((
                written.span(),
                Error::Unsupported(crate::Feature::ConstParameterType),
            ));
        };
        if let Some(argument) = default {
            let number = self.const_argument(types, argument, scalar)?;
            self.add_default(types, checked::to_u32(self.parameters.len()), number);
        }
        self.add_parameter(types, scope::Generic::Const(name, scalar));
        Ok(())
    }

    fn add_default(&mut self, types: &mut Inference, parameter: u32, default: Ty)
        requires ready { IsReady self.old types.old }
        requires has { Has types.old.table default }
        ensures { Declares self.old self.new types.old types.new }
    {
        self.cover(types);
        self.defaults.push((parameter, default));
    }

    fn assume_outlives(&mut self, name: Ident<'a>, bounds: List<'a, Bound<'a>>) -> Outcome<()>
        ensures { Stays self.old self.new }
    {
        let longer = self.lifetime(name)?;
        for index in 0..bounds.len() {
            match bounds.element(index) {
                Bound::Lifetime(other) => {
                    let shorter = self.lifetime(other)?;
                    self.outlives.push(Outlives::Lifetime { longer, shorter });
                }
                Bound::Trait { .. } | Bound::Use { .. } => {
                    return Err((name.span(), Error::ExpectedType));
                }
            }
        }
        Ok(())
    }
}

/// A bound fixes its trait's levels, so nothing would give an associated type its own.
pub(crate) fn refuse_levels(
    generics: List<'_, Generic<'_>>,
    predicates: List<'_, Predicate<'_>>,
) -> Outcome<()> {
    for index in 0..generics.len() {
        if let GenericKind::Level = generics.element(index).kind() {
            return Err((
                generics.element(index).name().span(),
                Error::Level(LevelError::LevelOfAssociatedType),
            ));
        }
    }
    refuse_level_predicates(predicates)
}

/// Nothing would check them on a `type` item, which only stands for another type.
pub(crate) fn refuse_level_predicates(predicates: List<'_, Predicate<'_>>) -> Outcome<()> {
    for index in 0..predicates.len() {
        if let Predicate::LevelBound { name, .. } | Predicate::Logic { name } = predicates.element(
            index,
        ) {
            return Err((name.span(), Error::Level(LevelError::LevelBoundOnAlias)));
        }
    }
    Ok(())
}

/// A const argument is passed in a word.
fn as_const_type(head: Head) -> Option<Scalar> {
    match head {
        Head::Scalar(Scalar::Int(int)) if !int.is_wide() => Some(Scalar::Int(int)),
        Head::Scalar(Scalar::Bool) => Some(Scalar::Bool),
        Head::Scalar(Scalar::Char) => Some(Scalar::Char),
        _ => None,
    }
}

/// The const parameters that aren't `usize`s, by index.
pub(super) fn const_types(parameters: &[scope::Generic<'_>]) -> Vec<(u32, Scalar)> {
    let mut found = Vec::new();
    for index in 0..parameters.len() {
        if let scope::Generic::Const(_, ty) = parameters[index]
            && ty != Scalar::Int(IntTy::Usize)
        {
            found.push((checked::to_u32(index), ty));
        }
    }
    found
}

fn needs_later_bound(error: Error) -> bool {
    error == Error::UnknownAssociatedType || error == Error::UnmetBound
}

fn may_follow(earlier: GenericKind<'_>, later: GenericKind<'_>) -> bool {
    match later {
        GenericKind::Lifetime { .. } => matches!(earlier, GenericKind::Lifetime { .. }),
        GenericKind::Level => matches!(earlier, GenericKind::Lifetime { .. } | GenericKind::Level),
        _ => has_default(later) || !has_default(earlier),
    }
}

fn has_default(kind: GenericKind<'_>) -> bool {
    match kind {
        GenericKind::Type { default, .. } => default.is_some(),
        GenericKind::Const { default, .. } => default.is_some(),
        GenericKind::Lifetime { .. } | GenericKind::Level => false,
    }
}

pub(crate) fn push_bounds<'s>(
    subject: Subject<'s>,
    bounds: List<'s, Bound<'s>>,
    pending: &mut Bounds<'s>,
)
    ensures {
        (table : _)
        → HasSubject table subject
        → HasSubjects table pending.old
        → HasSubjects table pending.new
    }
{
    for index in 0..bounds.len() {
        push_bound(subject, bounds.element(index), pending);
    }
}

pub(crate) fn push_bound<'s>(subject: Subject<'s>, bound: Bound<'s>, pending: &mut Bounds<'s>)
    ensures {
        (table : _)
        → HasSubject table subject
        → HasSubjects table pending.old
        → HasSubjects table pending.new
    }
{
    pending.push((subject, bound));
}

pub(crate) fn push_all<'s>(more: &Bounds<'s>, pending: &mut Bounds<'s>)
    ensures {
        (table : _)
        → HasSubjects table more.now
        → HasSubjects table pending.old
        → HasSubjects table pending.new
    }
{
    pending.extend_from_slice(more.as_slice());
}
