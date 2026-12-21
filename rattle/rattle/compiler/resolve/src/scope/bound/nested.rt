// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Bounds that speak of their own associated types.
//!
//! `I: Iterator<Item: Copy>` means `I: Iterator` and then `I::Item: Copy`.
//!
//! A bound may mention only earlier witnesses. So for `C: Codec<Out = <C as Codec>::In>`, a function
//! or an impl gets one more type parameter `X`, and the bound is `C: Codec<In = X, Out = X>`.

ghost { from Rattle.resolve.specs.Scopes use Declares, IsReady, Stays, items_of };
ghost { from Rattle.resolve.specs.Terms use HasSubject, HasSubjects, IsBound };
ghost { from Rattle.types.specs.Ranges use Grows, HasBoth };
ghost { from Rattle.types.specs.Table use Has };
ghost { from RattleLemmas.Results use IfOk };

use crate::error::{Outcome, at};
use crate::scope::Scope;
use crate::scope::bound::sharing::has_binding;
use crate::scope::bound::{Subject, with_bindings_sorted};
use crate::scope::family::has_same;
use crate::scope::generics::{Bounds, push_all, push_bounds};
use crate::scope::lifetime::Elision;
use crate::scope::path::{Omitted, last_segment};
use crate::terms::{Arguments, TraitBound, are_same};
use crate::{Error, Feature};
use syntax::{Bound, GenericArgument, Ident, List, Path, SegmentArguments, Type, TypeKind};
use types::proved::Inference;
use types::{Head, Ty};

pub(crate) const UNSUPPORTED: Error = Error::Unsupported(Feature::AssociatedBound);

impl<'a> Scope<'a> {
    /// Declares a parameter for each associated type that only the bound that names it can give.
    pub(crate) fn declare_own_types(&mut self, types: &mut Inference, pending: &Bounds<'a>)
        requires ready { IsReady self.old types.old }
        requires pending { HasSubjects types.old.table pending.now }
        ensures { Declares self.old self.new types.old types.new }
    {
        if !has_projection(pending) {
            return;
        }
        let mut trial = self.for_member();
        let stuck = trial.stuck_bounds(types, pending);
        for &(subject, bound) in stuck.as_slice() {
            if let Bound::Trait { path, .. } = bound {
                let own = trial.own_projections(types, subject, path);
                self.declare_projections(types, &own);
            }
        }
    }

    fn own_projections(
        &mut self,
        types: &mut Inference,
        subject: Subject<'a>,
        bound: Path<'a>,
    ) -> Vec<Path<'a>>
        requires ready { IsReady self.old types.old }
        requires subject { HasSubject types.old.table subject }
        ensures { Declares self.old self.new types.old types.new }
    {
        let mut own = Vec::new();
        for path in projections_in(bound) {
            if self.may_give(bound, path) && self.is_missing_from(types, subject, path) {
                own.push(path);
            }
        }
        own
    }

    /// Whether a bound implies a projection's trait, and leaves that type open.
    fn may_give(&mut self, bound: Path<'a>, projection: Path<'a>) -> bool
        ensures { Stays self.old self.new }
    {
        if let Some(qualifier) = projection.qualifier()
            && let Some(as_trait) = qualifier.as_trait()
            && let Ok(needed) = self.trait_named(as_trait)
            && let Ok(given) = self.trait_named(bound)
        {
            return self.definitions.implies(given.id(), needed.id())
                && !fixes(bound, first_name(projection).as_str());
        }
        false
    }

    /// Whether a projection is from this subject, and nothing in scope gives it.
    fn is_missing_from(
        &mut self,
        types: &mut Inference,
        subject: Subject<'a>,
        projection: Path<'a>,
    ) -> bool
        requires ready { IsReady self.old types.old }
        requires subject { HasSubject types.old.table subject }
        ensures { Declares self.old self.new types.old types.new }
    {
        let Some(qualifier) = projection.qualifier() else {
            return false;
        };
        let bounded = self.subject_so_far(types, subject);
        let is_same = match (bounded, self.ty(types, qualifier.ty())) {
            (Some(left), Ok(right)) => are_same(types, left, right),
            (None, Err(_)) => true,
            _ => false,
        };
        is_same && self.projected(types, projection).is_err()
    }

    fn projected(&mut self, types: &mut Inference, projection: Path<'a>) -> Outcome<Ty>
        requires { IsReady self.old types.old }
        ensures keeps { Declares self.old self.new types.old types.new }
        ensures has { IfOk result (Has types.new.table) }
    {
        // Shows that it has a first segment.
        projection.segments();
        self.recover(Elision::Forbidden);
        let end = projection.segments().len().min(1);
        self.type_path(types, projection, end, Omitted::Defaults)
    }

    /// Those with one name share a parameter.
    fn declare_projections(&mut self, types: &mut Inference, own: &[Path<'a>])
        requires { IsReady self.old types.old }
        ensures { Declares self.old self.new types.old types.new }
    {
        for &path in own {
            let name = first_name(path);
            match self.impl_type(first_namesake(own, name).span()) {
                Ok(ty) => self.add_returned(types, name.span(), ty),
                Err(_) => {
                    self.declare_unnamed(types, name.span(), name.as_str());
                }
            }
        }
    }

    /// Assumes a bound, and adds those inside it to `later`.
    pub(crate) fn assume_outermost(
        &mut self,
        types: &mut Inference,
        subject: Subject<'a>,
        written: Bound<'a>,
        later: &mut Bounds<'a>,
    ) -> Outcome<()>
        requires ready { IsReady self.old types.old }
        requires subject { HasSubject types.old.table subject }
        requires later { HasSubjects types.old.table later.old }
        ensures keeps { Declares self.old self.new types.old types.new }
        ensures later { HasSubjects types.new.table later.new }
    {
        let Bound::Trait {
            is_optional: false,
            lifetimes,
            path,
        } = written
        else {
            return self.assume_bound(types, subject, written);
        };
        let SegmentArguments::Angle(arguments) = last_segment(path).arguments() else {
            return self.assume_bound(types, subject, written);
        };
        let own = self.declared_projections(path);
        if own.is_empty() && !has_inner_bound(arguments) {
            return self.assume_bound(types, subject, written);
        }
        if self.open_trait.is_some() && !own.is_empty() {
            return Err((path.span(), UNSUPPORTED));
        }

        let bound = self.outer_bound(types, subject, path, lifetimes)?;
        if !matches!(types.head(bound.ty), Head::Bound { binds: 0, .. }) {
            return Err((path.span(), UNSUPPORTED));
        }
        let bound = self.with_own_types(types, bound, &own)?;
        let bound = at(path.span(), self.share_witnesses(types, bound))?;
        let bound = at(path.span(), self.share_under_binder(types, bound))?;
        let shared = at(path.span(), self.share_associated_types(types, bound))?;
        self.assume(types, shared);
        self.check_own_types(types, &own)?;

        // A bound that fails is tried again, so it mustn't leave any inner bounds behind.
        let mut inner = Bounds::new();
        self.push_inner_bounds(types, shared, arguments, &mut inner)?;
        push_all(&inner, later);
        Ok(())
    }

    /// Those in a bound that have a parameter.
    fn declared_projections(&self, bound: Path<'a>) -> Vec<Path<'a>> {
        let mut own = Vec::new();
        if !self.impl_types.is_empty() {
            for path in projections_in(bound) {
                if self.impl_type(first_name(path).span()).is_ok() {
                    own.push(path);
                }
            }
        }
        own
    }

    /// Fixes each of those types to its parameter.
    fn with_own_types(
        &self,
        types: &mut Inference,
        bound: TraitBound,
        own: &[Path<'a>],
    ) -> Outcome<TraitBound>
        requires ready { IsReady self.now types.old }
        requires bound { IsBound (items_of self.now) types.old.table bound }
        ensures keeps { Grows types.old.table types.new.table }
        ensures has { IfOk result (IsBound (items_of self.now) types.new.table) }
    {
        let mut whole = bound.ty;
        for &path in own {
            let name = first_name(path);
            let parameter = self.impl_type(name.span())?;
            let binding = self.fix(types, bound.trait_id, name.as_str(), parameter);
            whole = with_fixed(types, whole, at(name.span(), binding)?);
        }
        Ok(bound.like(whole))
    }

    /// With the bound in scope, each projection as it is written has to give its parameter.
    fn check_own_types(&self, types: &mut Inference, own: &[Path<'a>]) -> Outcome<()>
        requires { IsReady self.now types.old }
        ensures { Grows types.old.table types.new.table }
    {
        for &path in own {
            let parameter = self.impl_type(first_name(path).span())?;
            let mut plain = self.for_member();
            plain.impl_types = Vec::new();
            let found = plain.projected(types, path)?;
            if !are_same(types, found, parameter) {
                return Err((path.span(), Error::UnmetBound));
            }
        }
        Ok(())
    }

    fn push_inner_bounds(
        &mut self,
        types: &mut Inference,
        outer: TraitBound,
        arguments: List<'a, GenericArgument<'a>>,
        later: &mut Bounds<'a>,
    ) -> Outcome<()>
        requires ready { IsReady self.old types.old }
        requires outer { IsBound (items_of self.old) types.old.table outer }
        requires later { HasSubjects types.old.table later.old }
        ensures keeps { Declares self.old self.new types.old types.new }
        ensures later { HasSubjects types.new.table later.new }
    {
        for index in 0..arguments.len() {
            if let GenericArgument::AssociatedBound { left, bounds } = arguments.element(index) {
                let name = name_of(left).ok_or((left.span(), UNSUPPORTED))?;
                let ty = at(name.span(), self.type_in_bound(types, outer, name.as_str()))?;
                push_bounds(Subject::Known(ty), bounds, later);
            }
        }
        Ok(())
    }

    /// An associated type of the bound's trait or of a supertrait.
    fn type_in_bound(
        &mut self,
        types: &mut Inference,
        outer: TraitBound,
        name: &str,
    ) -> Result<Ty, Error>
        requires ready { IsReady self.old types.old }
        requires outer { IsBound (items_of self.old) types.old.table outer }
        ensures keeps { Declares self.old self.new types.old types.new }
        ensures has { IfOk result (Has types.new.table) }
    {
        let own = self.require(types, outer)?;
        let subject = types.child(outer.ty, 0);
        let facts = self.facts_toward(types, &[own], subject, Some(name))?;
        let (fact, index) = self.associated_type_among(types, facts.as_slice(), name)?;
        if !self.is_type_part(fact.trait_id, index) {
            return Err(UNSUPPORTED);
        }
        Ok(self.project(types, fact, index))
    }
}

fn with_fixed(types: &mut Inference, bound: Ty, binding: Ty) -> Ty
    requires { HasBoth types.old.table bound binding }
    ensures keeps { Grows types.old.table types.new.table }
    ensures has { Has types.new.table result }
{
    if has_same(types, types.children(bound), binding) {
        return bound;
    }
    let mut parts = Arguments::of(types, bound);
    parts.push(binding);
    parts.terms = with_bindings_sorted(types, parts.terms.as_slice());
    parts.make(types, types.head(bound))
}

fn has_inner_bound<'a>(arguments: List<'a, GenericArgument<'a>>) -> bool {
    for index in 0..arguments.len() {
        if let GenericArgument::AssociatedBound { .. } = arguments.element(index) {
            return true;
        }
    }
    false
}

fn fixes(bound: Path<'_>, wanted: &str) -> bool {
    if let SegmentArguments::Angle(arguments) = last_segment(bound).arguments() {
        for index in 0..arguments.len() {
            if let GenericArgument::AssociatedType { name, .. } = arguments.element(index)
                && name.as_str() == wanted
            {
                return true;
            }
        }
    }
    false
}

fn has_projection(bounds: &Bounds<'_>) -> bool {
    for &(_, bound) in bounds.as_slice() {
        if let Bound::Trait { path, .. } = bound
            && !projections_in(path).is_empty()
        {
            return true;
        }
    }
    false
}

/// Each `<T as Trait>::Name` in a bound that fixes an associated type.
fn projections_in<'a>(bound: Path<'a>) -> Vec<Path<'a>> {
    let mut found = Vec::new();
    if has_binding(last_segment(bound)) {
        for path in paths_inside(bound) {
            if matches!(path.qualifier(), Some(it) if it.as_trait().is_some()) {
                found.push(path);
            }
        }
    }
    found
}

/// The paths of the types in a trait's arguments, at any depth.
fn paths_inside<'a>(bound: Path<'a>) -> Vec<Path<'a>> {
    let (mut pending, mut found) = (Vec::new(), Vec::new());
    push_arguments(bound, &mut pending);
    while let Some(ty) = pending.pop() {
        if let TypeKind::Path(path) = ty.kind() {
            found.push(path);
        }
        push_parts(ty, &mut pending);
    }
    found
}

pub(crate) fn push_parts<'a>(ty: Type<'a>, pending: &mut Vec<Type<'a>>) {
    match ty.kind() {
        TypeKind::Path(path) => {
            push_arguments(path, pending);
            if let Some(qualifier) = path.qualifier() {
                pending.push(qualifier.ty());
                if let Some(as_trait) = qualifier.as_trait() {
                    push_arguments(as_trait, pending);
                }
            }
        }
        TypeKind::Dyn(bounds) | TypeKind::Impl(bounds) => {
            for index in 0..bounds.len() {
                if let Bound::Trait { path, .. } = bounds.element(index) {
                    push_arguments(path, pending);
                }
            }
        }
        TypeKind::Reference { target, .. } | TypeKind::Pointer { target, .. } => {
            pending.push(target)
        }
        TypeKind::Slice(element) | TypeKind::Array { element, .. } => pending.push(element),
        TypeKind::Tuple(fields) => push_types(fields, None, pending),
        TypeKind::Fn { inputs, output, .. } => push_types(inputs, output, pending),
        TypeKind::Macro { .. } | TypeKind::Never | TypeKind::Inferred => {}
    }
}

fn push_arguments<'a>(path: Path<'a>, pending: &mut Vec<Type<'a>>) {
    match last_segment(path).arguments() {
        SegmentArguments::Angle(arguments) => {
            for index in 0..arguments.len() {
                match arguments.element(index) {
                    GenericArgument::Type(ty)
                    | GenericArgument::AssociatedType { ty, .. }
                    | GenericArgument::GenericAssociatedType { ty, .. } => pending.push(ty),
                    _ => {}
                }
            }
        }
        SegmentArguments::Fn { inputs, output }
        | SegmentArguments::LevelFn { inputs, output, .. } => push_types(inputs, output, pending),
        SegmentArguments::None => {}
    }
}

fn push_types<'a>(list: List<'a, Type<'a>>, last: Option<Type<'a>>, pending: &mut Vec<Type<'a>>) {
    for index in 0..list.len() {
        pending.push(list.element(index));
    }
    if let Some(ty) = last {
        pending.push(ty);
    }
}

fn first_name<'a>(path: Path<'a>) -> Ident<'a> {
    path.segments().element(0).name()
}

fn first_namesake<'a>(paths: &[Path<'a>], name: Ident<'a>) -> Ident<'a> {
    for &path in paths {
        if first_name(path).as_str() == name.as_str() {
            return first_name(path);
        }
    }
    name
}

fn name_of<'a>(left: Type<'a>) -> Option<Ident<'a>> {
    match left.kind() {
        TypeKind::Path(path) => path.as_ident(),
        _ => None,
    }
}
