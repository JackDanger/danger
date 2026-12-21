// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Written types nest, so resolving one is a [`Machine`]. Each task gives a type.

ghost { from Rattle.resolve.specs.Scopes use Continues, IsReady, Stays, items_of };
ghost { from Rattle.resolve.specs.Terms use IsOneOf };
ghost { from Rattle.stack.types use step-Step as Step };
ghost { from Rattle.types.specs.Table use Has };
ghost { from RattleLemmas.Results use IfOk };

use super::bound::{Bindings, Object, OpenBound};
use super::family::FamilyArguments;
use super::lifetime::Arrow;
use super::named_impl::Reading;
use super::path::{Applied, Owner, Qualified, Rest, start_in_impl};
use super::ty::{Unsized, after_field};
use crate::Error;
use crate::error::Outcome;
use crate::scope::{ImplName, Omitted, Resolving, Scope};
use crate::terms::{Arguments, TraitBound};
use base::{ItemId, SmallVec, Span};
use stack::{Machine, Step};
use syntax::{Bound, GenericArgument, List, Path, Segment, SegmentArguments, Type};
use types::proved::Inference;
use types::{Access, Head, Item, ItemKind, Lifetime, Parameter, Ty, UnknownKind};

#[derive(Clone, Copy)]
pub(crate) enum Task<'a> {
    Type(Type<'a>),
    /// The segments of a path before this index.
    Path(Path<'a>, usize, Omitted),
    Qualified(Qualified<'a>),
    /// `Name::member`, where `Rest` starts at the impl's name.
    InImpl(&'a Item, Rest<'a>),
    Named(&'a Item, Segment<'a>, Omitted),
    /// A named type that is or ends in a `dyn`, as a form's argument.
    Tailed(Type<'a>),
    /// It gives the name's term.
    ImplName(&'a Item, Segment<'a>, Omitted),
    /// With the type that it bounds. Its binder is open.
    Bound(OpenBound<'a>, Ty),
    /// With the lifetime to use if none is written.
    Dyn(List<'a, Bound<'a>>, Lifetime),
}

/// What waits for a type. Each step moves a frame, so large ones are boxed.
#[derive(Drop)]
pub(crate) enum Frame<'a> {
    Pointer { is_mutable: bool },
    Reference(Lifetime, Access),
    SharedPin(Lifetime, Span),
    PinnedSlice(Unsized, Span),
    Unsized(Unsized),
    Array(GenericArgument<'a>),
    Tuple(List<'a, Type<'a>>, SmallVec<Ty>),
    Input(Box<Arrow<'a>>),
    Output(Box<Arrow<'a>>, Span),

    Rest(Rest<'a>),
    QualifiedType(Qualified<'a>, Reading),
    QualifiedTrait(Qualified<'a>, Option<ImplName>, ItemId),
    Member(ItemId, Segment<'a>, Omitted),
    Argument(Box<Applied<'a>>, Type<'a>, Reading),
    FamilyArgument(Box<FamilyArguments<'a>>),

    /// With the name before the `=`.
    Binding(Box<Bindings<'a>>, Segment<'a>),
    DynBound(Box<Object<'a>>, ItemId, Span),
}

pub(crate) type Next<'a> = Outcome<Step<Task<'a>, Frame<'a>, Outcome<Ty>>>;

impl<'a> Machine<Task<'a>> for Resolving<'_, 'a> {
    ghost { from Rattle.resolve.specs.Steps.Written use written_types };

    type Frame = Frame<'a>;

    type Value = Outcome<Ty>;

    ghost contract = { written_types };

    #[inline]
    fn start(&mut self, task: Task<'a>) -> Step<Task<'a>, Frame<'a>, Outcome<Ty>> {
        Step::or_error(self.scope.start_written(self.types, task))
    }

    #[inline]
    fn resume(
        &mut self,
        frame: Frame<'a>,
        value: Outcome<Ty>,
    ) -> Step<Task<'a>, Frame<'a>, Outcome<Ty>> {
        Step::or_error(self.scope.resume_written(self.types, frame, value))
    }
}

impl<'a> Scope<'a> {
    ghost { from Rattle.resolve.specs.Steps.Written use IsFrame, IsNext, IsTask };

    pub(super) fn resolve(&mut self, types: &mut Inference, task: Task<'a>) -> Outcome<Ty>
        requires ready { IsReady self.old types.old }
        requires task { IsTask (items_of self.old) types.old.table task }
        ensures keeps { Continues self.old self.new types.old types.new }
        ensures has { IfOk result (Has types.new.table) }
    {
        stack::run(&mut Resolving { scope: self, types }, task)
    }

    /// Most types that a body names have no arguments written, and take no steps.
    pub(super) fn resolve_named(
        &mut self,
        types: &mut Inference,
        item: &'a Item,
        segment: Segment<'a>,
        omitted: Omitted,
    ) -> Outcome<Ty>
        requires ready { IsReady self.old types.old }
        requires item { IsOneOf (items_of self.old) item.now }
        ensures keeps { Continues self.old self.new types.old types.new }
        ensures has { IfOk result (Has types.new.table) }
    {
        if omitted != Omitted::Inferred
            || !matches!(segment.arguments(), SegmentArguments::None)
            || !matches!(item.kind(), ItemKind::Type(_))
            || self.definitions.forms.is_unsized(item.id())
        {
            return self.resolve(types, Task::Named(item, segment, omitted));
        }

        let mut arguments = Arguments::new();
        self.push_lifetimes(item, segment, &mut arguments)?;
        self.set_levels(types, item, segment, &mut arguments)?;
        for parameter in item.generics().parameters() {
            if matches!(parameter, Parameter::Witness(_)) {
                break;
            }
            arguments.push(types.fresh(UnknownKind::Any));
        }
        self.type_with_arguments(types, item, segment.name().span(), &[], &mut arguments)
    }

    fn start_written(&mut self, types: &mut Inference, task: Task<'a>) -> Next<'a>
        requires ready { IsReady self.old types.old }
        requires task { IsTask (items_of self.old) types.old.table task }
        ensures keeps { Continues self.old self.new types.old types.new }
        ensures next { IsNext (items_of self.old) types.new.table result }
    {
        match task {
            Task::Type(written) => self.start_type(types, written),
            Task::Path(path, end, omitted) => self.start_path(types, path, end, omitted),
            Task::Qualified(path) => call(
                Task::Type(path.subject),
                Frame::QualifiedType(path, Reading::AsType),
            ),
            Task::InImpl(first, rest) => start_in_impl(first, rest),
            Task::Named(item, segment, omitted) => self.start_named(types, item, segment, omitted),
            Task::Tailed(written) => self.start_tailed(types, written),
            Task::ImplName(first, segment, omitted) => self.start_arguments(
                types,
                Owner::ImplName(first),
                segment,
                omitted,
                None,
                None,
            ),
            Task::Bound(bound, subject) => self.start_bound(types, bound, subject),
            Task::Dyn(written, default) => self.next_dyn_bound(
                types,
                Object::new(written, default),
            ),
        }
    }

    fn resume_written(
        &mut self,
        types: &mut Inference,
        frame: Frame<'a>,
        found: Outcome<Ty>,
    ) -> Next<'a>
        requires ready { IsReady self.old types.old }
        requires frame { IsFrame (items_of self.old) types.old.table frame }
        requires found { IfOk found (Has types.old.table) }
        ensures keeps { Continues self.old self.new types.old types.new }
        ensures next { IsNext (items_of self.old) types.new.table result }
    {
        match found {
            Ok(ty) => self.go_on(types, frame, ty),
            Err(error) => self.retry(frame, error),
        }
    }

    /// Tries what failed as a type again, as the name of an impl.
    #[cold]
    fn retry(&mut self, frame: Frame<'a>, error: (Span, Error)) -> Next<'a>
        ensures keeps { Stays self.old self.new }
        ensures next {
            (table : _)
            → IsFrame (items_of self.old) table frame
            → IsNext (items_of self.old) table result
        }
    {
        match frame {
            Frame::QualifiedType(path, Reading::AsType) => {
                let (name, reading) = self.as_name(path.subject, error)?;
                call(name, Frame::QualifiedType(path, reading))
            }
            Frame::Argument(applied, written, Reading::AsType) => {
                let (name, reading) = self.as_name(written, error)?;
                call(name, Frame::Argument(applied, written, reading))
            }
            _ => Err(error),
        }
    }

    fn go_on(&mut self, types: &mut Inference, frame: Frame<'a>, ty: Ty) -> Next<'a>
        requires ready { IsReady self.old types.old }
        requires frame { IsFrame (items_of self.old) types.old.table frame }
        requires has { Has types.old.table ty }
        ensures keeps { Continues self.old self.new types.old types.new }
        ensures next { IsNext (items_of self.old) types.new.table result }
    {
        match frame {
            Frame::Pointer { is_mutable } => done(types.make(
                Head::Pointer { is_mutable },
                &[],
                &[ty],
            )),
            Frame::Reference(lifetime, access) => done(types.make(
                Head::Reference(access),
                &[lifetime],
                &[ty],
            )),
            Frame::SharedPin(lifetime, span) => done(self.shared_pin(types, span, lifetime, ty)?),
            Frame::PinnedSlice(slice, span) => {
                let reference = self.unsized_reference(types, slice, ty)?;
                done(self.pin_ref(types, span, reference)?)
            }
            Frame::Unsized(reference) => done(self.unsized_reference(types, reference, ty)?),
            Frame::Array(length) => done(self.array(types, ty, length)?),
            Frame::Tuple(fields, parts) => after_field(types, fields, parts, ty),
            Frame::Input(arrow) => self.after_input(types, Box::into_inner(arrow), ty),
            Frame::Output(arrow, span) => self.after_output(
                types,
                Box::into_inner(arrow),
                span,
                ty,
            ),

            Frame::Rest(rest) => self.after_leading(types, rest, ty),
            Frame::QualifiedType(path, reading) => self.after_qualified_type(
                types, path, reading, ty,
            ),
            Frame::QualifiedTrait(path, name, trait_id) => self.after_qualified_trait(
                types,
                path,
                name,
                TraitBound { trait_id, ty },
            ),
            Frame::Member(first, member, omitted) => self.type_in_impl(
                types,
                ImplName::written(first, ty),
                member,
                omitted,
            ),
            Frame::Argument(applied, written, reading) => self.after_written_argument(
                types, applied, written, reading, ty,
            ),
            Frame::FamilyArgument(family) => self.after_family_argument(
                types,
                Box::into_inner(family),
                ty,
            ),

            Frame::Binding(bindings, left) => self.after_binding_value(
                types,
                Box::into_inner(bindings),
                left,
                ty,
            ),
            Frame::DynBound(object, trait_id, span) => self.after_dyn_bound(
                types,
                Box::into_inner(object),
                span,
                TraitBound { trait_id, ty },
            ),
        }
    }
}

#[inline]
pub(super) fn done<'a>(ty: Ty) -> Next<'a>
    ensures { result ≡ Ok (Step.Done (Ok ty)) }
{
    Ok(Step::Done(Ok(ty)))
}

#[inline]
pub(super) fn call<'a>(task: Task<'a>, frame: Frame<'a>) -> Next<'a>
    ensures { result ≡ Ok (Step.Call task frame) }
{
    Ok(Step::Call(task, frame))
}
