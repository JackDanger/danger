// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Turns the types of headers and bodies into values.
//!
//! A type may need a part of a witness, which may need more types, to any depth. So each step returns the
//! [`Next`] one for `stack::run` to take, in place of calling it.

ghost { from RattleLemmas.Results use IfOk };

use super::changing::moved_regions;
use super::families::{AppliedParts, BoundOfRoot, RootParts, TypeFamily};
use super::{Arguments, Form, PartOfImpl, Region, Scope, Value};
use crate::names::take_from;
use crate::scope::fitting::{FittingFamily, FittingImpl, FittingParts, is_always_fitted};
use crate::{Error, Flaw};
use stack::{Machine, Step, run};
use std::sync::Arc;
use types::{Access, BoundRef, Children, ContentRef, Head, HeadRef, ShapeRef, TraitRef, TypeRef};

/// The arguments that a task is at.
#[derive(Clone, Drop)]
pub(crate) enum At<'c, 'a> {
    /// The caller's.
    Given(&'c Arguments<'a>),
    Made(Arc<Arguments<'a>>),
}

impl<'c, 'a> At<'c, 'a> {
    pub(crate) fn made(arguments: Arguments<'a>) -> Self {
        At::Made(Arc::new(arguments))
    }

    pub(crate) fn get(&self) -> &Arguments<'a> {
        match self {
            At::Given(it) => *it,
            At::Made(it) => &**it,
        }
    }
}

#[derive(Drop)]
pub(crate) enum Task<'c, 'a> {
    Evaluate(TypeRef<'a>, At<'c, 'a>),
    Part(Value<'a>, u32),
    /// The part that a path leads to.
    Follow(Value<'a>, Vec<u32>),
    FamilyAt(Value<'a>, u32, Arguments<'a>),
    Root(TypeFamily<'a>, Vec<Value<'a>>),
    AppliedBound(BoundOfRoot<'a>, At<'c, 'a>),
    Fitted(Value<'a>, Arguments<'a>),
    FittedArgument(BoundRef<'a>, usize, At<'c, 'a>),
    FittedParts(FittingParts<'a>),
}

/// Each is named after what it waits for.
#[derive(Drop)]
pub(crate) enum Frame<'c, 'a> {
    FirstChild(TypeRef<'a>, At<'c, 'a>, Holder<'a>),
    /// With the element.
    Length(TypeRef<'a>, At<'c, 'a>, Value<'a>),
    OtherChild(Others<'a>, At<'c, 'a>, Whole<'a>),
    /// A part of a `for<..>` bound, with the lifetimes that it is taken at.
    RankedPart(Vec<Region>),
    /// What a path leads to before this position.
    Along(Vec<u32>, usize),
    PartOfImpl(PartOfImpl<'a>, At<'c, 'a>),
    PartOfRoot(RootParts<'c, 'a>),
    PartOfApplied(AppliedParts<'c, 'a>),
    ArgumentOfImpl(FittingImpl<'a>, usize, BoundRef<'a>),
    /// With the argument that has the part, and the type that its bound gives for it.
    FixedPart(FittingImpl<'a>, Value<'a>, TypeRef<'a>),
    ArgumentOfFamily(FittingFamily<'a>, usize),
    UnfittedPart(FittingParts<'a>, usize),
}

pub(crate) type Next<'c, 'a> = Step<Task<'c, 'a>, Frame<'c, 'a>, Result<Value<'a>, Error>>;

/// What holds its first child apart from the others.
#[derive(Drop)]
pub(crate) enum Holder<'a> {
    Reference(Access),
    /// With its length.
    Array(TypeRef<'a>),
    Tuple,
    Binding(u32),
    Part(u32),
    Apply(u32),
    BuiltIn(TraitRef<'a>),
    Function { binds: u32, is_unsafe: bool },
    Bound(UseOfBound<'a>),
}

/// What the other children complete.
#[derive(Drop)]
pub(crate) enum Whole<'a> {
    Node(Form<'a>),
    Apply(Value<'a>, u32),
    /// With its subject.
    Bound(Value<'a>, UseOfBound<'a>),
}

/// What a bound's arguments are for.
#[derive(Drop)]
pub(crate) enum UseOfBound<'a> {
    Fit(Value<'a>),
    /// The same, with these for the lifetimes that the bound is for all of.
    FitAt(Value<'a>, Vec<Region>),
    /// To find the bound of this part, which has this value.
    FitPart(PartOfImpl<'a>, Value<'a>),
    Apply(BoundOfRoot<'a>),
}

/// Some of a type's children, and the values of those so far.
#[derive(Drop)]
pub(crate) struct Others<'a> {
    ty: TypeRef<'a>,
    rest: Children<'a>,
    skips_bindings: bool,
    values: Vec<Value<'a>>,
}

impl<'a> Others<'a> {
    fn after(ty: TypeRef<'a>, skipped: usize) -> Self {
        let mut rest = ty.children();
        for _ in 0..skipped {
            rest.next();
        }
        Others {
            ty,
            rest,
            skips_bindings: false,
            values: Vec::new(),
        }
    }

    /// The trait's arguments after `Self`.
    fn of_bound(bound: TypeRef<'a>) -> Self {
        let mut others = Others::after(bound, 1);
        others.skips_bindings = true;
        others
    }

    fn next(&mut self) -> Option<TypeRef<'a>> {
        loop {
            let part = self.rest.next()?;
            if !self.skips_bindings || !matches!(part.head(), Head::Binding(_)) {
                return Some(part);
            }
        }
    }

    fn with_lifetimes(self, at: &Arguments<'a>) -> Result<Arguments<'a>, Error> {
        let Others { ty, values, .. } = self;
        let mut regions = Vec::new();
        for lifetime in ty.lifetimes() {
            regions.push(at.region(*lifetime)?);
        }
        Ok(Arguments {
            values,
            regions,
            levels: at.levels_of(ty),
        })
    }
}

impl<'c, 'a> Machine<Task<'c, 'a>> for Scope<'a> {
    type Frame = Frame<'c, 'a>;

    type Value = Result<Value<'a>, Error>;

    fn start(&mut self, task: Task<'c, 'a>) -> Next<'c, 'a> {
        Step::or_error(match task {
            Task::Evaluate(ty, at) => self.start_type(ty, at),
            Task::Part(witness, index) => self.start_part(witness, index),
            Task::Follow(value, path) => Ok(along(value, path, 0)),
            Task::FamilyAt(outer, index, own) => self.start_family(outer, index, own),
            Task::Root(family, own) => self.start_root(family, own),
            Task::AppliedBound(it, at) => Ok(it.start(at)),
            Task::Fitted(witness, of_trait) => self.start_fitting(witness, of_trait),
            Task::FittedArgument(bound, index, at) => start_argument(bound, index, at),
            Task::FittedParts(it) => it.next_part(self),
        })
    }

    fn resume(&mut self, frame: Frame<'c, 'a>, value: Result<Value<'a>, Error>) -> Next<'c, 'a> {
        let value = match value {
            Ok(value) => value,
            Err(error) => return Step::Done(Err(error)),
        };
        Step::or_error(match frame {
            Frame::FirstChild(ty, at, holder) => self.after_first_child(ty, at, holder, value),
            Frame::Length(ty, at, element) => self.finish(Form::Array(element, value), ty, 2, at),
            Frame::OtherChild(mut others, at, whole) => {
                others.values.push(value);
                self.next_child(others, at, whole)
            }
            Frame::RankedPart(regions) => Ok(Step::Done(Ok(match value.form() {
                Form::Variable(_) => self.taken_at(&value, &regions),
                _ => value,
            }))),
            Frame::Along(path, position) => Ok(along(value, path, position)),
            Frame::PartOfImpl(part, at) => Ok(part.after_value(value, at)),
            Frame::PartOfRoot(it) => self.after_part_of_root(it, value),
            Frame::PartOfApplied(it) => self.after_part_of_applied(it, value),
            Frame::ArgumentOfImpl(it, index, bound) => Ok(self.after_argument_of_impl(
                it, index, bound, value,
            )),
            Frame::FixedPart(it, argument, pattern) => Ok(self.after_fixed_part(
                it, argument, pattern, value,
            )),
            Frame::ArgumentOfFamily(it, index) => it.after_argument(index, value),
            Frame::UnfittedPart(it, index) => it.after_part(self, index, value),
        })
    }
}

impl<'a> Scope<'a> {
    /// What a type or a witness of some item's table is, at these arguments.
    pub fn evaluate(&mut self, ty: TypeRef<'a>, at: &Arguments<'a>) -> Result<Value<'a>, Error> {
        run(self, Task::Evaluate(ty, At::Given(at)))
    }

    /// A type's lifetimes, and its children after the first `skipped`.
    pub(crate) fn evaluate_after(
        &mut self,
        ty: TypeRef<'a>,
        skipped: usize,
        at: &Arguments<'a>,
    ) -> Result<Arguments<'a>, Error> {
        self.evaluate_others(Others::after(ty, skipped), at)
    }

    /// Its trait's arguments, without the witness.
    pub fn evaluate_bound(
        &mut self,
        bound: BoundRef<'a>,
        at: &Arguments<'a>,
    ) -> Result<Arguments<'a>, Error>
        ensures { IfOk result (λ it. 0 < length it.values) }
    {
        let subject = self.evaluate(bound.subject, at)?;
        let mut arguments = self.evaluate_others(Others::of_bound(bound.ty), at)?;
        arguments.values.insert(0, subject);
        Ok(arguments)
    }

    fn evaluate_others(
        &mut self,
        mut others: Others<'a>,
        at: &Arguments<'a>,
    ) -> Result<Arguments<'a>, Error> {
        while let Some(part) = others.next() {
            others.values.push(self.evaluate(part, at)?);
        }
        others.with_lifetimes(at)
    }

    fn start_type<'c>(&mut self, ty: TypeRef<'a>, at: At<'c, 'a>) -> Result<Next<'c, 'a>, Error> {
        if let Head::Parameter(index) = ty.head() {
            return Ok(Step::Done(argument(at.get(), index as usize)));
        }
        if let Some(it) = ty.as_impl() {
            return self.finish(Form::Impl(it), ty, 0, at);
        }
        let at = if ty.head().binds_lifetimes() {
            self.under_binder(at.get())
        } else {
            at
        };
        match first_child(ty) {
            Some((first, holder)) => Ok(start_first_child(ty, first, at, holder)),
            None => self.finish(Form::Other(ty.head_ref()), ty, 0, at),
        }
    }

    /// The same arguments, for what is inside a function pointer or one of a `dyn`'s bounds.
    fn under_binder<'c>(&mut self, at: &Arguments<'a>) -> At<'c, 'a> {
        let mut values = Vec::new();
        for value in &at.values {
            values.push(self.moved(value, 0, 1));
        }
        At::made(Arguments {
            values,
            regions: moved_regions(&at.regions, 0, 1),
            levels: at.levels.clone(),
        })
    }

    fn after_first_child<'c>(
        &mut self,
        ty: TypeRef<'a>,
        at: At<'c, 'a>,
        holder: Holder<'a>,
        first: Value<'a>,
    ) -> Result<Next<'c, 'a>, Error> {
        let form = match holder {
            Holder::Reference(access) => Form::Reference(access, first),
            Holder::Array(length) => {
                return Ok(Step::Call(
                    Task::Evaluate(length, at.clone()),
                    Frame::Length(ty, at, first),
                ));
            }
            Holder::Tuple => Form::Tuple(first),
            Holder::Binding(index) => Form::Binding(index, first),
            Holder::Part(index) if ty.taken_at().is_empty() => return self.start_part(first, index),
            Holder::Part(index) => {
                let mut regions = Vec::new();
                for lifetime in ty.taken_at() {
                    regions.push(at.get().region(*lifetime)?);
                }
                return Ok(Step::Call(Task::Part(first, index), Frame::RankedPart(regions)));
            }
            Holder::Apply(index) => {
                return self.next_child(Others::after(ty, 1), at, Whole::Apply(first, index));
            }
            Holder::BuiltIn(of) => Form::BuiltIn(of, first),
            Holder::Function { binds, is_unsafe } => Form::Function {
                binds,
                is_unsafe,
                output: first,
            },
            Holder::Bound(usage) => {
                return self.next_child(Others::of_bound(ty), at, Whole::Bound(first, usage));
            }
        };
        self.finish(form, ty, 1, at)
    }

    /// The form has the type's first `held` children.
    fn finish<'c>(
        &mut self,
        form: Form<'a>,
        ty: TypeRef<'a>,
        held: usize,
        at: At<'c, 'a>,
    ) -> Result<Next<'c, 'a>, Error> {
        self.next_child(Others::after(ty, held), at, Whole::Node(form))
    }

    fn next_child<'c>(
        &mut self,
        mut others: Others<'a>,
        at: At<'c, 'a>,
        whole: Whole<'a>,
    ) -> Result<Next<'c, 'a>, Error> {
        if let Some(part) = others.next() {
            return Ok(Step::Call(
                Task::Evaluate(part, at.clone()),
                Frame::OtherChild(others, at, whole),
            ));
        }

        let mut arguments = others.with_lifetimes(at.get())?;
        match whole {
            Whole::Node(Form::Other(HeadRef::Named(it)))
                if is_always_fitted(&HeadRef::Named(it))
                    || arguments.values.iter().any(|it| !it.is_fitted()) => FittingParts::of_type(
                it, arguments,
            ).next_part(self),
            Whole::Node(form) => Ok(Step::Done(Ok(self.add_node(form, arguments, &[])))),
            Whole::Apply(outer, index) => self.start_family(outer, index, arguments),
            Whole::Bound(subject, usage) => {
                arguments.values.insert(0, subject.clone());
                match usage {
                    UseOfBound::Fit(witness) => self.start_fitting(witness, arguments),
                    UseOfBound::FitAt(witness, regions) => {
                        let opened = self.open_binder(&arguments, &regions);
                        self.start_fitting(witness, opened)
                    }
                    UseOfBound::FitPart(part, value) => Ok(part.after_trait(value, arguments)),
                    UseOfBound::Apply(it) => self.after_applied_bound(it, at, subject, arguments),
                }
            }
        }
    }

    fn start_family<'c>(
        &mut self,
        outer: Value<'a>,
        index: u32,
        own: Arguments<'a>,
    ) -> Result<Next<'c, 'a>, Error> {
        let Arguments {
            values,
            regions,
            ..
        } = own;
        match self.type_family(&outer, index) {
            Some(family) => self.start_root(family, values),
            None => Ok(Step::Done(self.apply(&outer, index, &regions))),
        }
    }

    /// Like `evaluate`, for a type of a body, whose arguments nothing has counted.
    pub fn reduce(
        &mut self,
        head: HeadRef<'a>,
        mut all: Arguments<'a>,
    ) -> Result<Value<'a>, Error> {
        let (form, held) = match head.get() {
            Head::Part(index) => return self.part_at(&all.value(0)?, index, &all.regions),
            Head::Apply(index) => {
                let outer = all.value(0)?;
                all.values = take_from(&mut all.values, 1);
                return run(self, Task::FamilyAt(outer, index, all));
            }
            _ if let HeadRef::Impl(it) = &head => (
                Form::Impl(
                    it.with_trait()
                        .ok_or(Error::IllFormed(Flaw::WitnessWithoutTrait))?,
                ),
                0,
            ),
            _ if let HeadRef::BuiltIn(of) = &head => (Form::BuiltIn(*of, all.value(0)?), 1),
            Head::Reference(access) => (Form::Reference(access, all.value(0)?), 1),
            Head::Array => (Form::Array(all.value(0)?, all.value(1)?), 2),
            Head::Tuple => (Form::Tuple(all.value(0)?), 1),
            Head::Function { binds, is_unsafe } => (
                Form::Function {
                    binds,
                    is_unsafe,
                    output: all.value(0)?,
                },
                1,
            ),
            Head::Binding(index) => (Form::Binding(index, all.value(0)?), 1),
            _
                if let HeadRef::Named(it) = &head
                    && is_always_fitted(&head) => {
                return run(self, Task::FittedParts(FittingParts::of_type(*it, all)));
            }
            _ => return Ok(self.add_node(Form::Other(head), all, &[])),
        };

        all.values = take_from(&mut all.values, held);
        Ok(self.add_node(form, all, &[]))
    }
}

fn argument<'a>(at: &Arguments<'a>, index: usize) -> Result<Value<'a>, Error> {
    at.values.get(index).cloned().ok_or(Error::BoundsOutOfOrder)
}

fn first_child<'a>(ty: TypeRef<'a>) -> Option<(TypeRef<'a>, Holder<'a>)> {
    if let Some(content) = ty.content() {
        return Some(match content {
            ContentRef::Reference(access, target) => (target, Holder::Reference(access)),
            ContentRef::Array(element, length) => (element, Holder::Array(length)),
            ContentRef::Tuple(first) => (first, Holder::Tuple),
            ContentRef::Binding(index, given) => (given, Holder::Binding(index)),
        });
    }

    Some(match ty.shape() {
        ShapeRef::Part(index, first) => (first, Holder::Part(index)),
        ShapeRef::Apply(index, first) => (first, Holder::Apply(index)),
        ShapeRef::BuiltIn(of, first) => (first, Holder::BuiltIn(of)),
        ShapeRef::Function(binds, signature) => {
            let is_unsafe = matches!(
                ty.head(),
                Head::Function {
                    is_unsafe: true,
                    ..
                }
            );
            (signature.output, Holder::Function { binds, is_unsafe })
        }
        ShapeRef::Other(_) => return None,
    })
}

fn start_first_child<'c, 'a>(
    ty: TypeRef<'a>,
    first: TypeRef<'a>,
    at: At<'c, 'a>,
    holder: Holder<'a>,
) -> Next<'c, 'a> {
    Step::Call(
        Task::Evaluate(first, at.clone()),
        Frame::FirstChild(ty, at, holder),
    )
}

pub(super) fn start_bound<'c, 'a>(
    bound: BoundRef<'a>,
    at: At<'c, 'a>,
    usage: UseOfBound<'a>,
) -> Next<'c, 'a> {
    start_first_child(bound.ty, bound.subject, at, Holder::Bound(usage))
}

/// Fits the witness at this index to its bound.
fn start_argument<'c, 'a>(
    bound: BoundRef<'a>,
    index: usize,
    at: At<'c, 'a>,
) -> Result<Next<'c, 'a>, Error> {
    let given = argument(at.get(), index)?;
    Ok(start_bound(bound, at, UseOfBound::Fit(given)))
}

/// Takes each part that a path names, from this position on.
fn along<'c, 'a>(value: Value<'a>, path: Vec<u32>, position: usize) -> Next<'c, 'a> {
    match path.get(position).copied() {
        Some(index) => Step::Call(Task::Part(value, index), Frame::Along(path, position + 1)),
        None => Step::Done(Ok(value)),
    }
}
