// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Each `impl Trait` in a function's parameters is a type parameter that code can't name.

ghost { from Rattle.resolve.specs.Scopes use Declares, IsOver, IsReady, items_of };
ghost { from Rattle.resolve.specs.Terms use HasSubjects };
ghost { from Rattle.types.specs.Closure.Mentions use bound_of };
ghost { from Rattle.types.specs.Table use Has };
ghost { from RattleLemmas.Quantifiers use All };
ghost { from RattleLemmas.Results use IfOk };

use crate::Error;
use crate::error::Outcome;
use crate::scope::{Bounds, Generic, Scope, Subject, last_segment, push_bounds};
use base::{Name, Span};
use syntax::{Bound, GenericArgument, List, Path, SegmentArguments, Type, TypeKind};
use types::proved::Inference;
use types::{Parameter, Ty};
use walk::Preorder;

#[derive(Clone, Drop)]
pub(crate) struct ImplType {
    span: Span,
    /// Among the type parameters. One in the result isn't.
    index: Option<usize>,
    ty: Ty,
    /// For messages and clauses: `impl-Trait`, and then `impl-Trait-2`.
    name: Name,
}

/// Where each is written, and its bounds.
type Found<'s> = Vec<(Span, List<'s, Bound<'s>>)>;

impl<'a> Scope<'a> {
    /// Declares those in one parameter's type, and adds their bounds to `pending`.
    pub(crate) fn declare_impl_types(
        &mut self,
        types: &mut Inference,
        written: Type<'a>,
        pending: &mut Bounds<'a>,
    ) -> Outcome<()>
        requires ready { IsReady self.old types.old }
        requires pending { HasSubjects types.old.table pending.old }
        ensures keeps { Declares self.old self.new types.old types.new }
        ensures pending { HasSubjects types.new.table pending.new }
    {
        for (span, bounds) in impl_types_in(written) {
            let first = first_trait(bounds).ok_or((span, Error::ExpectedTrait))?;
            let ty = self.declare_unnamed(types, span, first);
            push_bounds(Subject::Known(ty), bounds, pending);
        }
        Ok(())
    }

    /// A parameter that stands for what is written at `span`.
    pub(super) fn declare_unnamed(&mut self, types: &mut Inference, span: Span, word: &str) -> Ty
        requires { IsReady self.old types.old }
        ensures keeps { Declares self.old self.new types.old types.new }
        ensures has { Has types.new.table result }
    {
        let (name, index) = (self.name_after(word), Some(self.parameters.len()));
        let ty = self.add_parameter(types, Generic::Type(""));
        self.cover(types);
        self.impl_types.push(ImplType {
            span,
            index,
            ty,
            name,
        });
        ty
    }

    pub(crate) fn add_returned(&mut self, types: &Inference, span: Span, ty: Ty)
        requires ready { IsReady self.old types.now }
        requires has { Has types.now.table ty }
        ensures { IsOver (items_of self.old) self.new types.now }
    {
        self.cover(types);
        self.impl_types.push(ImplType {
            span,
            index: None,
            ty,
            name: Name::new(""),
        });
    }

    pub(super) fn impl_type(&self, span: Span) -> Outcome<Ty>
        ensures { IfOk result (λ it. it.index < self.now.type_count) }
    {
        for it in &self.impl_types {
            if it.span == span {
                return Ok(it.ty);
            }
        }
        Err((span, Error::MisplacedImplTrait))
    }

    pub(super) fn type_parameter(&self, index: usize, written: &str) -> Parameter
        ensures { bound_of result ≡ None }
    {
        for it in &self.impl_types {
            if it.index == Some(index) {
                return Parameter::Type(it.name.clone());
            }
        }
        Parameter::Type(self.parameter_name(index, written))
    }

    fn name_after(&self, first: &str) -> Name {
        let (mut name, mut count) = (format!("impl-{first}"), 1usize);
        for earlier in &self.impl_types {
            if earlier.name.as_str() == name.as_str() {
                count = count.saturating_add(1);
                name = format!("impl-{first}-{count}");
            }
        }
        Name::new(&name)
    }
}

pub(super) fn copy_all(all: &[ImplType]) -> Vec<ImplType>
    ensures {
        (types : ℕ)
        → All (λ it. it.ty.index < types) all.now
        → All (λ it. it.ty.index < types) result
    }
{
    let mut copies = Vec::new();
    for it in all {
        copies.push(ImplType {
            span: it.span,
            index: it.index,
            ty: it.ty,
            name: it.name.clone(),
        });
    }
    copies
}

fn first_trait<'s>(bounds: List<'s, Bound<'s>>) -> Option<&'s str> {
    for index in 0..bounds.len() {
        if let Bound::Trait { path, .. } = bounds.element(index) {
            return Some(last_segment(path).name().as_str());
        }
    }
    None
}

/// It looks only where one is allowed, so not in a function type or before a `::`.
pub(crate) fn impl_types_in<'s>(written: Type<'s>) -> Found<'s> {
    find_impl_types(written, true)
}

/// Whether the one at `span` is inside no other.
pub(crate) fn is_outermost(written: Type<'_>, span: Span) -> bool {
    find_impl_types(written, false)
        .iter()
        .any(|it| it.0 == span)
}

fn find_impl_types<'s>(written: Type<'s>, looks_inside: bool) -> Found<'s> {
    let (mut walk, mut found) = (Preorder::new(written), Vec::new());
    while let Some(ty) = walk.next() {
        match ty.kind() {
            TypeKind::Impl(bounds) => {
                found.push((ty.span(), bounds));
                if looks_inside {
                    enter_bounds(bounds, true, &mut walk);
                }
            }
            TypeKind::Dyn(bounds) => enter_bounds(bounds, false, &mut walk),
            TypeKind::Path(path) => enter_arguments(path, false, &mut walk),
            TypeKind::Reference { target, .. } | TypeKind::Pointer { target, .. } => {
                walk.push(target)
            }
            TypeKind::Slice(element) | TypeKind::Array { element, .. } => walk.push(element),
            TypeKind::Tuple(fields) => {
                for index in (0..fields.len()).rev() {
                    walk.push(fields.element(index));
                }
            }
            _ => {}
        }
    }
    found
}

fn enter_bounds<'s>(bounds: List<'s, Bound<'s>>, is_nested: bool, walk: &mut Preorder<Type<'s>>) {
    for index in (0..bounds.len()).rev() {
        if let Bound::Trait { path, .. } = bounds.element(index) {
            enter_arguments(path, is_nested, walk);
        }
    }
}

/// One `impl Trait` may hold another only in an associated type.
fn enter_arguments<'s>(path: Path<'s>, is_nested: bool, walk: &mut Preorder<Type<'s>>) {
    let SegmentArguments::Angle(arguments) = last_segment(path).arguments() else {
        return;
    };
    for index in (0..arguments.len()).rev() {
        match arguments.element(index) {
            GenericArgument::Type(ty) if !is_nested => walk.push(ty),
            GenericArgument::AssociatedType { ty, .. } => walk.push(ty),
            _ => {}
        }
    }
}
