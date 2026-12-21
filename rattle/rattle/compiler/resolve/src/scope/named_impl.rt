// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The names of impls in types and paths, as in `Set<ByX>` and `ByX::cmp`.
//!
//! A name may stand for impls of several traits, so it isn't a witness until it meets a bound.

mod arguments;

ghost { from Rattle.resolve.specs.Scopes use Continues, IsOver, IsReady, Stays, items_of };
ghost { from Rattle.resolve.specs.Steps.Written use IsTask };
ghost {
  from Rattle.resolve.specs.Terms use Adds, HasImpl, HasNames, HasTrait, IsBound, IsFact, IsOneOf
};
ghost { from Rattle.types.specs.Fits use FitsKind };
ghost { from Rattle.types.specs.Known use AddsNothing };
ghost { from Rattle.types.specs.Closure.Mentions use header_of, sort_of };
ghost { from Rattle.types.specs.Ranges use HasAll };
ghost { from Rattle.types.specs.Table use Has };
ghost { from Rattle.types.types use closed-Sort as Sort };
ghost { from RattleLemmas.Options use IfSome, OnSome };
ghost { from RattleLemmas.Results use IfOk, OnOk };

use super::witness::{has_lifetimes_of, is_same_bound};
use super::written::Task;
use crate::error::{Outcome, at};
use crate::names::Namespace;
use crate::scope::{Fact, Generic, Omitted, Scope, last_segment};
use crate::terms::{Arguments, TraitBound, trait_arguments, trait_of};
use crate::{Error, ImplError};
use base::{ItemId, SmallVec, Span};
use syntax::{Path, Segment, Type, TypeKind};
use traits::may_match;
use types::proved::Inference;
use types::{Head, Item, ItemKind, Items, Sort, Table, Ty};
use walk::Preorder;

/// A name with its arguments, as a [`Head::ImplName`].
#[derive(Clone, Copy)]
pub(crate) struct ImplName {
    first: ItemId,
    term: Ty,
    /// `Self` is a type as well, so it needn't meet a bound.
    is_self: bool,
}

impl ImplName {
    pub(super) fn written(first: ItemId, term: Ty) -> Self
        ensures { result.term ≡ term }
    {
        ImplName {
            first,
            term,
            is_self: false,
        }
    }

    pub(crate) fn is_self(self) -> bool {
        self.is_self
    }
}

/// A name that is written for one of an item's type parameters.
#[derive(Clone, Copy)]
pub(crate) struct NamedArgument {
    pub(crate) parameter: u32,
    pub(crate) name: ImplName,
    pub(crate) span: Span,
}

/// How to read what may be a type or an impl's name. A type is tried first.
#[derive(Clone, Copy)]
pub(crate) enum Reading {
    AsType,
    /// With the name's first impl, and where the name is written.
    AsName(ItemId, Span),
}

impl<'a> Scope<'a> {
    /// Makes `Self::` go by the name that is bound to `first`. The scope has the impl's parameters, and
    /// perhaps a member's after them.
    pub(crate) fn set_own_name(&mut self, types: &mut Inference, first: ItemId, own: &Arguments)
        requires ready { IsReady self.old types.old }
        requires own { HasAll types.old.table own.now.terms }
        ensures keeps { IsOver (items_of self.old) self.new types.new }
        ensures known { AddsNothing types.old.table types.new.table }
    {
        let mut terms = SmallVec::new();
        let (parameters, all) = (self.parameters.as_slice(), own.terms.as_slice());
        for index in 0..parameters.len().min(all.len()) {
            if !matches!(parameters[index], Generic::Witness(..)) {
                terms.push(all[index]);
            }
        }
        let term = types.make_with_levels(
            Head::ImplName(first),
            own.lifetimes.as_slice(),
            own.levels.as_slice(),
            terms.as_slice(),
        );
        self.cover(types);
        self.own_name = Some(ImplName {
            first,
            term,
            is_self: true,
        });
    }

    /// A type, or a name and the type that its impls are for.
    pub(super) fn type_or_name(
        &mut self,
        types: &mut Inference,
        written: Type<'a>,
    ) -> Outcome<(Ty, Option<ImplName>)>
        requires { IsReady self.old types.old }
        ensures keeps { Continues self.old self.new types.old types.new }
        ensures has {
            IfOk result
              (λ it. Has types.new.table it.0 × IfSome it.1 (λ name. Has types.new.table name.term))
        }
    {
        match self.ty(types, written) {
            Ok(ty) => self.with_name(types, written, Reading::AsType, ty),
            Err(error) => {
                let (name, reading) = self.as_name(written, error)?;
                let term = self.resolve(types, name)?;
                self.with_name(types, written, reading, term)
            }
        }
    }

    /// Reads `written` as an impl's name, after it failed as a type. It has to be just the name.
    pub(super) fn as_name(
        &mut self,
        written: Type<'a>,
        error: (Span, Error),
    ) -> Outcome<(Task<'a>, Reading)>
        ensures keeps { Stays self.old self.new }
        ensures task { IfOk result (λ it. (table : _) → IsTask (items_of self.old) table it.0) }
    {
        let ((span, Error::Impl(ImplError::ImplAsType)), TypeKind::Path(path)) = (
            error,
            written.kind(),
        ) else {
            return Err(error);
        };
        let first = self.impl_named(path).ok_or(error)?;
        Ok((
            Task::ImplName(first, last_segment(path), Omitted::Defaults),
            Reading::AsName(first.id(), span),
        ))
    }

    /// `found` is the type, or the name's term.
    #[inline]
    pub(super) fn with_name(
        &mut self,
        types: &mut Inference,
        written: Type<'a>,
        reading: Reading,
        found: Ty,
    ) -> Outcome<(Ty, Option<ImplName>)>
        requires ready { IsReady self.old types.old }
        requires has { Has types.old.table found }
        ensures keeps { Continues self.old self.new types.old types.new }
        ensures has {
            IfOk result
              (λ it. Has types.new.table it.0 × IfSome it.1 (λ name. Has types.new.table name.term))
        }
    {
        match reading {
            Reading::AsType if self.own_name.is_some() && is_self(written) => Ok((
                found,
                self.own_name,
            )),
            Reading::AsType => Ok((found, None)),
            Reading::AsName(first, span) => {
                let name = ImplName::written(first, found);
                Ok((at(span, self.type_of_name(types, name))?, Some(name)))
            }
        }
    }

    fn impl_named(&mut self, path: Path<'a>) -> Option<&'a Item>
        ensures keeps { Stays self.old self.new }
        ensures has { IfSome result (λ it. IsOneOf (items_of self.old) it.now) }
        ensures is_impl { IfSome result (λ it. HasImpl (items_of self.old) it.now.path.id) }
    {
        let id = self.whole_path(path, Namespace::Types).ok()?.id();
        let item = self.items().find_known(id)?;
        if item.is_named_impl() {
            Some(item)
        } else {
            None
        }
    }

    pub(crate) fn is_impl_name(&mut self, written: Type<'a>) -> bool
        ensures { Stays self.old self.new }
    {
        match written.kind() {
            _ if is_self(written) => self.own_name.is_some(),
            TypeKind::Path(path) => self.impl_named(path).is_some(),
            _ => false,
        }
    }

    /// `segment` names `first`, and has its arguments.
    pub(crate) fn impl_name(
        &mut self,
        types: &mut Inference,
        first: &'a Item,
        segment: Segment<'a>,
        omitted: Omitted,
    ) -> Outcome<ImplName>
        requires ready { IsReady self.old types.old }
        requires first { IsOneOf (items_of self.old) first.now }
        requires is_impl { HasImpl (items_of self.old) first.now.path.id }
        ensures keeps { Continues self.old self.new types.old types.new }
        ensures has { IfOk result (λ it. Has types.new.table it.term) }
    {
        let term = self.resolve(types, Task::ImplName(first, segment, omitted))?;
        Ok(ImplName::written(first.id(), term))
    }

    #[inline(never)]
    pub(super) fn term_of_name(
        &self,
        types: &mut Inference,
        first: &Item,
        named: &[NamedArgument],
        arguments: &Arguments,
    ) -> Outcome<Ty>
        requires ready { IsReady self.now types.old }
        requires is_impl { HasImpl (items_of self.now) first.now.path.id }
        requires named { HasNames types.old.table named.now }
        requires arguments { HasAll types.old.table arguments.now.terms }
        ensures keeps { Adds (items_of self.now) types.old types.new }
        ensures has { IfOk result (Has types.new.table) }
    {
        let mut terms = arguments.terms.as_slice().to_vec();
        for &inner in named {
            if !at(
                inner.span,
                self.any_has_use_for(types, first.namesakes(), arguments, inner),
            )? {
                if inner.name.is_self {
                    continue;
                }
                return Err((inner.span, Error::Impl(ImplError::UnusedImplName)));
            }
            if (inner.parameter as usize) < terms.len() {
                terms[inner.parameter as usize] = inner.name.term;
            }
        }

        Ok(types.make_with_levels(
            Head::ImplName(first.id()),
            arguments.lifetimes.as_slice(),
            arguments.levels.as_slice(),
            &terms,
        ))
    }

    /// Whether one of these impls, at these arguments, has a bound that the inner name may meet.
    fn any_has_use_for(
        &self,
        types: &mut Inference,
        impls: &[ItemId],
        arguments: &Arguments,
        inner: NamedArgument,
    ) -> Result<bool, Error>
        requires ready { IsReady self.now types.old }
        requires arguments { HasAll types.old.table arguments.now.terms }
        requires inner { Has types.old.table inner.name.term }
        ensures { Adds (items_of self.now) types.old types.new }
    {
        for &id in impls {
            if self.has_use_for(types, self.item(id)?, arguments, inner)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn has_use_for(
        &self,
        types: &mut Inference,
        item: &Item,
        arguments: &Arguments,
        inner: NamedArgument,
    ) -> Result<bool, Error>
        requires ready { IsReady self.now types.old }
        requires arguments { HasAll types.old.table arguments.now.terms }
        requires inner { Has types.old.table inner.name.term }
        requires item { IsOneOf (items_of self.now) item.now }
        ensures { Adds (items_of self.now) types.old types.new }
    {
        for index in 0..item.generics().parameters().len() {
            if let Some(declared) = self.items().parameter_bound(item, index)
                && self.may_meet(types, item, declared, arguments, inner)?
            {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// The item's witnesses aren't known yet, so a bound that mentions one goes by its trait alone.
    fn may_meet(
        &self,
        types: &mut Inference,
        item: &Item,
        declared: (ItemId, Ty),
        arguments: &Arguments,
        inner: NamedArgument,
    ) -> Result<bool, Error>
        requires ready { IsReady self.now types.old }
        requires arguments { HasAll types.old.table arguments.now.terms }
        requires inner { Has types.old.table inner.name.term }
        requires item { IsOneOf (items_of self.now) item.now × Has item.now.table declared.1 }
        ensures { Adds (items_of self.now) types.old types.new }
    {
        let table = item.own_table();
        if !matches!(table.children_at(declared.1).first(), Some(&subject) if table.head_at(subject) == Head::Parameter(inner.parameter))
        {
            return Ok(false);
        }
        if holds_witness(table, declared.1, arguments.terms.len()) {
            return Ok(
                self.traits_of_name(inner.name)?
                    .as_slice()
                    .contains(&declared.0),
            );
        }
        let bound = arguments.apply_bound(types, table, declared);
        Ok(!matches!(self.namesake_for(types, inner.name, bound.ty), Ok(None)))
    }

    pub(crate) fn traits_of_name(&self, name: ImplName) -> Result<SmallVec<ItemId>, Error> {
        let mut traits = SmallVec::new();
        for &id in self.definitions.namesakes(name.first) {
            traits.push(self.trait_of_impl(id)?);
        }
        Ok(traits)
    }

    pub(crate) fn trait_of_impl(&self, id: ItemId) -> Result<ItemId, Error>
        ensures is_impl { OnOk result (HasImpl (items_of self.now) id) }
        ensures is_trait { IfOk result (HasTrait (items_of self.now)) }
    {
        let item = self.item(id)?;
        match self.items().header_bound(item) {
            Some(bound) => Ok(bound.0),
            None => Err(Error::Unavailable),
        }
    }

    /// The name's impl whose trait has this function, constant or associated type.
    #[inline(never)]
    pub(crate) fn fact_with_member(
        &mut self,
        types: &mut Inference,
        name: ImplName,
        member: &str,
        namespace: Namespace,
    ) -> Result<Option<Fact>, Error>
        requires ready { IsReady self.old types.old }
        requires name { Has types.old.table name.term }
        ensures keeps { Continues self.old self.new types.old types.new }
        ensures has { IfOk result (λ it. IfSome it (IsFact (items_of self.old) types.new.table)) }
    {
        let mut found = None;
        for &id in self.definitions.namesakes(name.first) {
            let trait_id = self.trait_of_impl(id)?;
            let has_member = match namespace {
                Namespace::Types => self.definitions.part_named(trait_id, member).is_some(),
                _ => self.items().find_child(trait_id, member).is_some(),
            };
            if has_member && found.replace(id).is_some() {
                return Err(Error::AmbiguousName);
            }
        }

        let Some(id) = found else {
            return Ok(None);
        };
        let item = self.item(id)?;
        Ok(Some(self.fact_of(types, name, item)?))
    }

    /// The bound of `<Subject as Trait>`, and its fact if the subject is a name that has the trait.
    pub(crate) fn qualifier(
        &mut self,
        types: &mut Inference,
        subject: Type<'a>,
        as_trait: Path<'a>,
    ) -> Outcome<(TraitBound, Option<Fact>)>
        requires { IsReady self.old types.old }
        ensures keeps { Continues self.old self.new types.old types.new }
        ensures has {
            IfOk result (λ it.
              IsBound (items_of self.old) types.new.table it.0
              × IfSome it.1 (IsFact (items_of self.old) types.new.table))
        }
    {
        let (ty, name) = self.type_or_name(types, subject)?;
        let bound = self.trait_bound(types, super::Subject::Known(ty), as_trait, None)?;
        Ok((bound, self.fact_of_subject(types, subject, name, bound)?))
    }

    pub(super) fn fact_of_subject(
        &mut self,
        types: &mut Inference,
        subject: Type<'a>,
        name: Option<ImplName>,
        bound: TraitBound,
    ) -> Outcome<Option<Fact>>
        requires ready { IsReady self.old types.old }
        requires name { IfSome name (λ it. Has types.old.table it.term) }
        requires bound { IsBound (items_of self.old) types.old.table bound }
        ensures keeps { Continues self.old self.new types.old types.new }
        ensures has { IfOk result (λ it. IfSome it (IsFact (items_of self.old) types.new.table)) }
    {
        if let Some(own) = self.undefined_impl(types, name, bound) {
            return Ok(Some(own));
        }
        let Some(name) = name else {
            return Ok(None);
        };

        let is_self = name.is_self;
        let fact = at(subject.span(), self.fact_by_name(types, name, bound))?;
        if fact.is_none() && !is_self {
            return Err((subject.span(), Error::Impl(ImplError::UnusedImplName)));
        }
        Ok(fact)
    }

    /// The impl whose header this is, if that is the one meant. No search finds it yet.
    fn undefined_impl(
        &self,
        types: &Inference,
        name: Option<ImplName>,
        bound: TraitBound,
    ) -> Option<Fact>
        requires ready { IsReady self.now types.now }
        requires bound { IsBound (items_of self.now) types.now.table bound }
        ensures { IfSome result (IsFact (items_of self.now) types.now.table) }
    {
        let (id, _) = self.site?;
        let &own = self.facts().first()?;
        let has_its_name = match name {
            Some(it) => it.is_self,
            None => self.own_name.is_none(),
        };
        let is_own = has_its_name
            && types.head(own.witness) == Head::Impl(id)
            && is_same_bound(types, own.shown(), bound)
            && has_lifetimes_of(types, own.bound, bound.ty)
            && has_lifetimes_of(types, bound.ty, own.bound);
        if is_own { Some(own) } else { None }
    }

    pub(super) fn namesake_for(
        &self,
        types: &Inference,
        name: ImplName,
        bound: Ty,
    ) -> Result<Option<&'a Item>, Error>
        requires ready { IsReady self.now types.now }
        requires name { Has types.now.table name.term }
        requires has { Has types.now.table bound }
        ensures { IfOk result (λ it. IfSome it (λ found. IsOneOf (items_of self.now) found.now)) }
    {
        self.sole_impl(types, self.definitions.namesakes(name.first), false, bound)
    }

    pub(super) fn import_for(&self, types: &Inference, bound: Ty) -> Result<Option<&'a Item>, Error>
        requires ready { IsReady self.now types.now }
        requires has { Has types.now.table bound }
        ensures { IfOk result (λ it. IfSome it (λ found. IsOneOf (items_of self.now) found.now)) }
    {
        self.sole_impl(
            types,
            self.definitions.imported_impls(self.module),
            true,
            bound,
        )
    }

    /// The one of these impls whose header fits a bound.
    fn sole_impl(
        &self,
        types: &Inference,
        impls: &[ItemId],
        are_imported: bool,
        bound: Ty,
    ) -> Result<Option<&'a Item>, Error>
        requires ready { IsReady self.now types.now }
        requires has { Has types.now.table bound }
        ensures { IfOk result (λ it. IfSome it (λ found. IsOneOf (items_of self.now) found.now)) }
    {
        if impls.is_empty() || !takes_named_impls(self.items(), types.head(bound)) {
            return Ok(None);
        }

        let mut found = None;
        for &id in impls {
            if matches!(self.trait_of_own_impl(types, id), Some(own) if Some(own) != trait_of(types.head(bound)))
            {
                continue;
            }
            let item = self.item(id)?;
            let fits = (!are_imported || item.overrides_default(self.own_default_head(types)))
                && may_fit(item, types, bound);
            if fits && found.replace(id).is_some() {
                return Err(Error::Impl(ImplError::AmbiguousImpl));
            }
        }
        match found {
            Some(id) => Ok(Some(self.item(id)?)),
            None => Ok(None),
        }
    }

    /// In a default impl of a trait, the head of its type.
    fn own_default_head(&self, types: &Inference) -> Option<Head>
        requires { IsReady self.now types.now }
    {
        for fact in self.facts() {
            if self.own_name.is_none() && matches!(types.head(fact.witness), Head::Impl(_)) {
                return Some(types.head(self.self_ty?));
            }
        }
        None
    }

    /// An impl isn't defined while its own header resolves, but is among the facts.
    pub(super) fn trait_of_own_impl(&self, types: &Inference, id: ItemId) -> Option<ItemId>
        requires { IsReady self.now types.now }
    {
        for fact in self.facts() {
            if types.head(fact.witness) == Head::Impl(id) {
                return Some(fact.trait_id);
            }
        }
        None
    }
}

pub(super) fn add_name(named: &mut Vec<NamedArgument>, argument: NamedArgument)
    ensures {
        (table : _)
        → HasNames table named.old
        → Has table argument.name.term
        → HasNames table named.new
    }
{
    named.push(argument);
}

pub(crate) fn is_self(written: Type<'_>) -> bool {
    match written.kind() {
        TypeKind::Path(path) => matches!(path.as_ident(), Some(name) if name.as_str() == "Self"),
        _ => false,
    }
}

fn takes_named_impls(items: &Items, bound: Head) -> bool {
    match trait_of(bound) {
        Some(id) => matches!(items.find(id), Some(item) if item.takes_named_impls()),
        None => false,
    }
}

pub(crate) fn bounds_of(item: &Item) -> &[Ty]
    ensures { FitsKind item.now.table item.now.kind → HasAll item.now.table result.now }
{
    match item.kind() {
        ItemKind::Type(it) => it.bounds(),
        _ => &[],
    }
}

pub(super) fn header_of(item: &Item) -> Option<Ty>
    ensures is_impl { OnSome result (sort_of item.now.kind ≡ Sort.Impl) }
    ensures has { result ≡ header_of item.now.kind }
{
    match item.kind() {
        ItemKind::Impl(it) => it.implements(),
        _ => None,
    }
}

fn may_fit(item: &Item, types: &Inference, bound: Ty) -> bool
    requires { Has types.now.table bound }
{
    let Some(header) = header_of(item) else {
        return false;
    };
    if trait_of(item.own_table().head_at(header)) != trait_of(types.head(bound)) {
        return false;
    }
    let (patterns, wanted) = (
        item.own_table().children_at(header),
        trait_arguments(types, bound),
    );
    for index in 0..patterns.len().min(wanted.len()) {
        if !may_match(item.own_table(), patterns[index], types, wanted[index]) {
            return false;
        }
    }
    true
}

/// Whether a type mentions a parameter past the first `count`.
pub(super) fn holds_witness(table: &Table, ty: Ty, count: usize) -> bool
    requires { Has table.now ty }
{
    let mut walk = Preorder::new(ty);
    while let Some(part) = walk.next() {
        if matches!(table.head_at(part), Head::Parameter(index) if index as usize >= count) {
            return true;
        }
        walk.enter(table.children_at(part));
    }
    false
}
