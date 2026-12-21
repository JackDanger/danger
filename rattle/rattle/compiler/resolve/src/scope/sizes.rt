// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The dialect's `Sized` and `?Sized`, and the places where it may write `str`, `[T]` or a `dyn` bare.
//!
//! None is a type, so each is kept as its shared reference.

ghost { from Rattle.resolve.specs.Scopes use Continues, IsReady, Stays, items_of };
ghost { from Rattle.resolve.specs.Terms use Adds, HasSubject, HasSubjects };
ghost { from Rattle.types.specs.Table use Has, HasAny };
ghost { from RattleLemmas.Results use IfOk };

use super::path::{last_segment, no_arguments};
use super::written::Task;
use crate::Error;
use crate::error::{Outcome, at};
use crate::scope::{Bounds, Scope, Subject, is_self, push_bound};
use crate::terms::trait_of;
use base::{ItemId, Span};
use syntax::{Bound, List, Path, Type, TypeKind};
use types::proved::Inference;
use types::{Access, Head, Item, LangItem, Lifetime, Ty};

impl<'a> Scope<'a> {
    /// Notes each `?Sized`, and gives the bounds that are neither that nor `Sized`.
    pub(super) fn without_size_bounds(
        &mut self,
        types: &Inference,
        written: Bounds<'a>,
    ) -> Outcome<Bounds<'a>>
        requires ready { IsReady self.old types.now }
        requires written { HasSubjects types.now.table written }
        ensures keeps { Stays self.old self.new }
        ensures has { IfOk result (HasSubjects types.now.table) }
    {
        if !may_have_size_bound(&written) {
            return Ok(written);
        }
        let mut kept = Bounds::new();
        for &(subject, bound) in written.as_slice() {
            if !self.take_size_bound(types, subject, bound)? {
                push_bound(subject, bound, &mut kept);
            }
        }

        // `Sized` wins, in either order.
        for &(subject, bound) in written.as_slice() {
            if matches!(named_sized(bound), Some((_, false))) {
                self.take_size_bound(types, subject, bound)?;
            }
        }
        Ok(kept)
    }

    /// Whether it is `Sized` or `?Sized`, which take no witness.
    pub(super) fn take_size_bound(
        &mut self,
        types: &Inference,
        subject: Subject<'a>,
        bound: Bound<'a>,
    ) -> Outcome<bool>
        requires ready { IsReady self.old types.now }
        requires subject { HasSubject types.now.table subject }
        ensures { Stays self.old self.new }
    {
        let Some((path, is_optional)) = named_sized(bound) else {
            return Ok(false);
        };
        if !is_sized(self.trait_named(path)?) {
            return Ok(false);
        }
        if !self.settings().unsized_syntax {
            return Err((path.span(), Error::SizeBound));
        }
        no_arguments(last_segment(path))?;

        match (self.parameter_of(types, subject), is_optional) {
            (Some(index), true) => self.maybe_sized.push(index),
            (Some(index), false) => remove(&mut self.maybe_sized, index),
            (None, true) => return Err((path.span(), Error::OptionalBound)),
            (None, false) => {}
        }
        Ok(true)
    }

    /// Leaves out each associated type's `?Sized`, from the bounds that a trait declares.
    pub(crate) fn without_relaxed_types(
        &self,
        types: &Inference,
        declared: Bounds<'a>,
    ) -> Bounds<'a>
        requires { HasSubjects types.now.table declared }
        ensures { HasSubjects types.now.table result }
    {
        let mut kept = Bounds::new();
        for &(subject, bound) in declared.as_slice() {
            if !is_associated(types, subject) || !self.is_relaxing_bound(bound) {
                push_bound(subject, bound, &mut kept);
            }
        }
        kept
    }

    /// Whether this is the dialect's `Sized`.
    pub(super) fn is_sized_bound(&self, bound: Bound<'a>) -> bool {
        matches!(named_sized(bound), Some((path, false)) if self.names_sized(path))
    }

    /// Whether this is the dialect's `?Sized`.
    fn is_relaxing_bound(&self, bound: Bound<'a>) -> bool {
        matches!(named_sized(bound), Some((path, true)) if self.names_sized(path))
    }

    fn names_sized(&self, path: Path<'a>) -> bool {
        let mut scope = Scope::new(self.definitions(), self.module());
        self.settings().unsized_syntax
            && no_arguments(last_segment(path)).is_ok()
            && matches!(scope.trait_named(path), Ok(item) if is_sized(item))
    }

    /// In the dialect, a trait's `Self` is `?Sized` unless a bound says otherwise.
    pub(crate) fn relax_self(&mut self)
        ensures { Stays self.old self.new }
    {
        if self.settings().unsized_syntax {
            self.maybe_sized.push(0);
        }
    }

    fn parameter_of(&self, types: &Inference, subject: Subject<'a>) -> Option<u32>
        requires ready { IsReady self.now types.now }
        requires subject { HasSubject types.now.table subject }
    {
        match subject {
            Subject::Known(ty) => parameter_in(types.head(ty)),
            Subject::Written(_, written) if is_self(written) => parameter_in(types.head(
                self.self_ty?,
            )),
            Subject::Written(_, written) => match written.kind() {
                TypeKind::Path(path) => self.parameter_named(path.as_ident()?.as_str()),
                _ => None,
            },
        }
    }

    /// Whether this is the dialect, and it is `str` or `[T]`.
    pub(crate) fn is_text_or_slice(&mut self, written: Type<'a>) -> bool
        ensures { Stays self.old self.new }
    {
        (matches!(written.kind(), TypeKind::Slice(_)) || self.is_str(written))
            && self.settings().unsized_syntax
    }

    /// `&written`, for one of those.
    pub(crate) fn shared_reference(
        &mut self,
        types: &mut Inference,
        written: Type<'a>,
    ) -> Outcome<Ty>
        requires { IsReady self.old types.old }
        ensures keeps { Continues self.old self.new types.old types.new }
        ensures has { IfOk result (Has types.new.table) }
    {
        let lifetime = self.elided(written.span())?;
        let TypeKind::Slice(inner) = written.kind() else {
            return self.wide_reference(types, written.span(), lifetime, Access::Shared, None);
        };
        let element = self.ty(types, inner)?;
        self.wide_reference(
            types,
            written.span(),
            lifetime,
            Access::Shared,
            Some(element),
        )
    }

    /// The bounds, if this is the dialect and it is a `dyn`.
    pub(crate) fn bare_dyn(&self, written: Type<'a>) -> Option<List<'a, Bound<'a>>> {
        match written.kind() {
            TypeKind::Dyn(bounds) if self.settings().unsized_syntax => Some(bounds),
            _ => None,
        }
    }

    /// `&dyn bounds`, where the `dyn` doesn't take the reference's lifetime.
    pub(crate) fn shared_dyn(
        &mut self,
        types: &mut Inference,
        span: Span,
        bounds: List<'a, Bound<'a>>,
    ) -> Outcome<Ty>
        requires { IsReady self.old types.old }
        ensures keeps { Continues self.old self.new types.old types.new }
        ensures has { IfOk result (Has types.new.table) }
    {
        let lifetime = self.elided(span)?;
        let object = self.resolve(types, Task::Dyn(bounds, self.owned_dyn_lifetime()))?;
        self.wide_reference(types, span, lifetime, Access::Shared, Some(object))
    }

    /// `&written`, if the dialect may write it bare.
    pub(crate) fn bare_reference(
        &mut self,
        types: &mut Inference,
        written: Type<'a>,
    ) -> Outcome<Option<Ty>>
        requires { IsReady self.old types.old }
        ensures keeps { Continues self.old self.new types.old types.new }
        ensures has { IfOk result (HasAny types.new.table) }
    {
        if self.is_text_or_slice(written) {
            return Ok(Some(self.shared_reference(types, written)?));
        }
        if let Some(bounds) = self.bare_dyn(written) {
            return Ok(Some(self.shared_dyn(types, written.span(), bounds)?));
        }
        match self.unsized_name(written) {
            Some(name) if self.settings().unsized_syntax => {
                let lifetime = self.elided(written.span())?;
                let reference = self.reference_form(types, name, lifetime);
                Ok(Some(at(written.span(), reference)?))
            }
            _ => Ok(None),
        }
    }

    /// `Self`, in an impl for a `dyn`.
    pub(crate) fn own_dyn(&self, types: &Inference) -> Option<Ty>
        requires { IsReady self.now types.now }
        ensures { HasAny types.now.table result }
    {
        if self.has_dyn_self {
            first_child(types, self.self_ty?)
        } else {
            None
        }
    }

    /// One of that `dyn`'s traits that is this crate's.
    pub(crate) fn local_trait_of_self(&self, types: &Inference) -> Option<ItemId>
        requires { IsReady self.now types.now }
    {
        for &bound in types.children(self.own_dyn(types)?) {
            if let Some(id) = trait_of(types.head(bound))
                && self.definitions().is_local(id)
            {
                return Some(id);
            }
        }
        None
    }

    /// `&Self`, in an impl for `str`, `[T]` or a `dyn`.
    pub(crate) fn reference_to_self(
        &self,
        types: &mut Inference,
        span: Span,
        lifetime: Lifetime,
        access: Access,
    ) -> Outcome<Ty>
        requires { IsReady self.now types.old }
        ensures keeps { Adds (items_of self.now) types.old types.new }
        ensures has { IfOk result (Has types.new.table) }
    {
        let Some(shared) = self.self_ty else {
            return Err((span, Error::MisplacedSelf));
        };
        let element = first_child(types, shared);
        self.wide_reference(types, span, lifetime, access, element)
    }

    /// `&Self` or `&Self::Target`, if that has no size.
    #[inline]
    pub(super) fn reference_to_own(
        &mut self,
        types: &mut Inference,
        lifetime: Lifetime,
        access: Access,
        target: Type<'a>,
    ) -> Outcome<Option<Ty>>
        requires { IsReady self.old types.old }
        ensures keeps { Continues self.old self.new types.old types.new }
        ensures has { IfOk result (HasAny types.new.table) }
    {
        if self.has_unsized_self && is_self(target) {
            return Ok(Some(self.reference_to_self(types, target.span(), lifetime, access)?));
        }
        if !is_own_target(target) {
            return Ok(None);
        }

        let span = target.span();
        match self.own_lang_trait(types) {
            Some(LangItem::DerefStr) => Ok(Some(self.wide_reference(
                types, span, lifetime, access, None,
            )?)),
            Some(LangItem::DerefSlice | LangItem::DerefSliceMut) => {
                let element = at(span, self.own_element(types))?;
                Ok(Some(self.wide_reference(types, span, lifetime, access, Some(element))?))
            }
            _ => Ok(None),
        }
    }

    fn own_lang_trait(&self, types: &Inference) -> Option<LangItem>
        requires { IsReady self.now types.now }
    {
        for fact in self.facts() {
            if matches!(types.head(fact.witness), Head::Impl(_)) {
                return self.items().find(fact.trait_id)?.lang();
            }
        }
        None
    }

    fn own_element(&mut self, types: &mut Inference) -> Result<Ty, Error>
        requires { IsReady self.old types.old }
        ensures keeps { Continues self.old self.new types.old types.new }
        ensures has { IfOk result (Has types.new.table) }
    {
        let Some(ty) = self.self_ty else {
            return Err(Error::UnknownName);
        };
        let (fact, index) = self.associated_type(types, ty, true, "Elem")?;
        Ok(self.normal_projection(types, fact, index))
    }

    /// A reference to `element` if that is a `dyn`, to a slice of it, or else to text.
    pub(crate) fn wide_reference(
        &self,
        types: &mut Inference,
        span: Span,
        lifetime: Lifetime,
        access: Access,
        element: Option<Ty>,
    ) -> Outcome<Ty>
        requires { HasAny types.old.table element }
        ensures keeps { Adds (items_of self.now) types.old types.new }
        ensures has { IfOk result (Has types.new.table) }
    {
        let is_dyn = matches!(element, Some(it) if types.head(it) == Head::Dyn);
        let lang = match (access, element.is_some()) {
            (Access::Shared, _) if is_dyn => LangItem::RefDyn,
            (Access::Unique, _) if is_dyn => LangItem::MutDyn,
            (Access::Pinned, _) if is_dyn => LangItem::PinDyn,
            (Access::Shared, true) => LangItem::RefSlice,
            (Access::Unique, true) => LangItem::MutSlice,
            (Access::Shared, false) => LangItem::RefStr,
            _ => return Err((span, Error::Unsized)),
        };
        let Some(id) = self.items().known_lang(lang) else {
            return Err((span, Error::MissingLangItem(lang)));
        };
        Ok(match element {
            Some(ty) => types.make(Head::Named(id), &[lifetime], &[ty]),
            None => types.make(Head::Named(id), &[lifetime], &[]),
        })
    }
}

pub(crate) fn first_child(types: &Inference, ty: Ty) -> Option<Ty>
    requires { Has types.now.table ty }
    ensures { HasAny types.now.table result }
{
    let children = types.children(ty);
    if children.is_empty() {
        None
    } else {
        Some(children[0])
    }
}

pub(super) fn is_sized(item: &Item) -> bool {
    item.path().as_str() == "core::marker::Sized"
}

fn is_associated(types: &Inference, subject: Subject<'_>) -> bool
    requires { HasSubject types.now.table subject }
{
    matches!(subject, Subject::Known(ty) if matches!(types.head(ty), Head::Part(_)))
}

fn may_have_size_bound(bounds: &Bounds<'_>) -> bool {
    for &(_, bound) in bounds.as_slice() {
        if named_sized(bound).is_some() {
            return true;
        }
    }
    false
}

/// Its path, and whether it has a `?`.
pub(crate) fn named_sized(bound: Bound<'_>) -> Option<(Path<'_>, bool)> {
    match bound {
        Bound::Trait {
            is_optional,
            path,
            ..
        } if last_segment(path).name().as_str() == "Sized" => Some((path, is_optional)),
        _ => None,
    }
}

/// `Self::Target`
#[inline]
fn is_own_target(written: Type<'_>) -> bool {
    let TypeKind::Path(path) = written.kind() else {
        return false;
    };
    path.segments().len() == 2
        && path.qualifier().is_none()
        && path.segments().element(0).name().as_str() == "Self"
        && last_segment(path).name().as_str() == "Target"
}

fn parameter_in(head: Head) -> Option<u32> {
    match head {
        Head::Parameter(index) => Some(index),
        _ => None,
    }
}

fn remove(indices: &mut Vec<u32>, index: u32) {
    indices.retain(|it| *it != index);
}
