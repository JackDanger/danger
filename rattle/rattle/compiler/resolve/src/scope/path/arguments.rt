// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The generic arguments that a segment writes or leaves out.

ghost { from Rattle.resolve.specs.Scopes use Continues, IsReady, Stays, items_of };
ghost { from Rattle.resolve.specs.Steps.Written use IsApplied, IsLeading, IsNext, IsOwner, IsTask };
ghost { from Rattle.resolve.specs.Terms use Adds, HasNames, IsOneOf, KnowsTypesOf };
ghost { from Rattle.types.specs.Fits use FitsGenerics };
ghost { from Rattle.types.specs.Known use AddsFrom };
ghost { from Rattle.types.specs.Ranges use HasAll };
ghost { from Rattle.types.specs.Table use Has, HasAny };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Results use IfOk };

use crate::error::{Outcome, at};
use crate::resolver::Shape;
use crate::scope::bound::OpenBound;
use crate::scope::named_impl::{Reading, add_name, holds_witness};
use crate::scope::path::forms::{element_of, push_tail};
use crate::scope::path::{Leading, Omitted, check_size, refuse_names};
use crate::scope::written::{Frame, Next, Task, call, done};
use crate::scope::{ImplName, NamedArgument, Scope, is_self};
use crate::terms::Arguments;
use crate::{Error, Feature};
use base::{SmallVec, checked};
use syntax::{GenericArgument, Segment, SegmentArguments, Type, TypeKind};
use types::proved::Inference;
use types::{Item, ItemKind, Lifetime, Parameter, Ty, UnknownKind};

/// What a segment's arguments are for.
#[derive(Clone, Copy)]
pub(crate) enum Owner<'a> {
    Type(&'a Item),
    /// With the type that it stands for.
    Alias(&'a Item, Ty),
    ImplName(&'a Item),
    Trait(OpenBound<'a>),
}

impl<'a> Owner<'a> {
    pub(super) fn item(self) -> &'a Item
        ensures { (items : _) → IsOwner items self → IsOneOf items result.now }
    {
        match self {
            Owner::Type(item) | Owner::Alias(item, _) | Owner::ImplName(item) => item,
            Owner::Trait(bound) => bound.item,
        }
    }
}

#[derive(Drop)]
pub(crate) struct Applied<'a> {
    pub(super) owner: Owner<'a>,
    pub(super) terms: Terms<'a>,
    pub(super) arguments: Arguments,
}

impl<'a> Applied<'a> {
    /// A bound's subject is its first argument.
    #[inline]
    pub(super) fn new(
        owner: Owner<'a>,
        segment: Segment<'a>,
        levels: usize,
        omitted: Omitted,
        subject: Option<Ty>,
        shape: Option<Shape>,
    ) -> Self
        ensures owner { result.owner ≡ owner }
        ensures named { length result.terms.named ≡ 0 }
        ensures has { (table : _) → HasAny table subject → HasAll table result.arguments.terms }
    {
        let mut arguments = Arguments::new();
        if let Some(ty) = subject {
            arguments.push(ty);
        }
        Applied {
            owner,
            terms: Terms::new(owner.item(), segment, levels, omitted, shape),
            arguments,
        }
    }
}

/// A cursor over a segment's type and const arguments.
#[derive(Drop)]
pub(crate) struct Terms<'a> {
    pub(super) segment: Segment<'a>,
    next: Option<GenericArgument<'a>>,
    /// The position after `next`.
    position: usize,
    are_inferred: bool,
    /// The shape that picked this form, until its first argument has been read.
    shape: Option<Shape>,
    pub(super) named: Vec<NamedArgument>,
}

impl<'a> Terms<'a> {
    /// It passes over this many arguments, which are levels. A form takes a slice's element or a `dyn` in
    /// place of the next, and nothing in place of a name.
    #[inline]
    pub(super) fn new(
        item: &Item,
        segment: Segment<'a>,
        levels: usize,
        omitted: Omitted,
        shape: Option<Shape>,
    ) -> Self
        ensures { length result.named ≡ 0 }
    {
        let mut position = after_levels(item, segment, levels);
        let first = next_term(item, segment, &mut position);
        let next = match shape {
            Some(Shape::Str | Shape::Named(_)) => next_term(item, segment, &mut position),
            Some(Shape::Slice) => element_of(first),
            _ => first,
        };
        Terms {
            segment,
            next,
            position,
            are_inferred: omitted == Omitted::Inferred && first.is_none(),
            shape,
            named: Vec::new(),
        }
    }

    #[inline]
    pub(super) fn advance(&mut self, item: &Item)
        ensures { self.new.named ≡ self.old.named }
    {
        self.next = next_term(item, self.segment, &mut self.position);
        self.shape = None;
    }

    #[inline]
    pub(super) fn push_type(
        &mut self,
        item: &Item,
        written: Type<'a>,
        found: (Ty, Option<ImplName>),
        arguments: &mut Arguments,
    )
        ensures named {
            (table : _)
            → HasNames table self.old.named
            → IfSome found.1 (λ it. Has table it.term)
            → HasNames table self.new.named
        }
        ensures arguments {
            (table : _)
            → HasAll table arguments.old.terms
            → Has table found.0
            → HasAll table arguments.new.terms
        }
    {
        let (ty, found_name) = found;
        if let Some(name) = found_name {
            let argument = NamedArgument {
                parameter: checked::to_u32(arguments.terms.len()),
                name,
                span: written.span(),
            };
            add_name(&mut self.named, argument);
        }
        arguments.push(ty);
        self.advance(item);
    }
}

impl<'a> Scope<'a> {
    pub(crate) fn push_lifetimes(
        &mut self,
        item: &Item,
        segment: Segment<'a>,
        arguments: &mut Arguments,
    ) -> Outcome<()>
        ensures keeps { Stays self.old self.new }
        ensures terms { arguments.new.terms ≡ arguments.old.terms }
    {
        arguments.lifetimes = self.written_lifetimes(segment)?;

        let count = item.generics().lifetimes().len();
        if arguments.lifetimes.is_empty() {
            for _ in 0..count {
                arguments
                    .lifetimes
                    .push(self.elided(segment.name().span())?);
            }
        }
        if arguments.lifetimes.len() == count {
            Ok(())
        } else {
            Err((segment.name().span(), Error::WrongArguments))
        }
    }

    /// Notes the lifetimes of `function::<'a, ..>`, and gives how many. A path writes all that the
    /// function itself names, or none.
    pub(crate) fn note_lifetimes(&mut self, item: &Item, segment: Segment<'a>) -> Outcome<usize>
        ensures { Stays self.old self.new }
    {
        let (span, written) = (segment.name().span(), self.written_lifetimes(segment)?);
        if written.is_empty() {
            return Ok(0);
        }

        let inherited = at(span, self.inherited_lifetimes(item))?;
        if written.len() != named_lifetimes(item, inherited) {
            return Err((span, Error::WrongArguments));
        }
        let mut all = vec![Lifetime::Inferred; inherited];
        all.extend_from_slice(written.as_slice());
        self.set_latest_lifetimes(all);
        Ok(written.len())
    }

    fn inherited_lifetimes(&self, item: &Item) -> Result<usize, Error> {
        let ItemKind::Function(function) = item.kind() else {
            return Err(Error::WrongArguments);
        };
        match function.owner() {
            types::Owner::Module => Ok(0),
            types::Owner::Trait(id, _) | types::Owner::Impl(id) | types::Owner::Final(id) => Ok(
                self.item(id)?.generics().lifetimes().len(),
            ),
        }
    }

    fn written_lifetimes(&mut self, segment: Segment<'a>) -> Outcome<SmallVec<Lifetime>>
        ensures { Stays self.old self.new }
    {
        let mut all = SmallVec::new();
        if let SegmentArguments::Angle(written) = segment.arguments() {
            for index in 0..written.len() {
                if let GenericArgument::Lifetime(name) = written.element(index) {
                    all.push(self.lifetime(name)?);
                }
            }
        }
        Ok(all)
    }

    /// Adds an argument for each type or const parameter that doesn't have one yet.
    pub(crate) fn push_terms(
        &mut self,
        types: &mut Inference,
        item: &Item,
        segment: Segment<'a>,
        omitted: Omitted,
        shape: Option<Shape>,
        arguments: &mut Arguments,
    ) -> Outcome<()>
        requires ready { IsReady self.old types.old }
        requires item { KnowsTypesOf (items_of self.old) item.now }
        requires arguments { HasAll types.old.table arguments.old.terms }
        ensures keeps { Continues self.old self.new types.old types.new }
        ensures arguments { HasAll types.new.table arguments.new.terms }
    {
        let named = self.push_terms_and_names(types, item, segment, omitted, shape, arguments)?;
        refuse_names(&named)
    }

    /// The same, where the name of an impl may stand for its type. The caller has to use each.
    pub(crate) fn push_terms_and_names(
        &mut self,
        types: &mut Inference,
        item: &Item,
        segment: Segment<'a>,
        omitted: Omitted,
        shape: Option<Shape>,
        arguments: &mut Arguments,
    ) -> Outcome<Vec<NamedArgument>>
        requires ready { IsReady self.old types.old }
        requires item { KnowsTypesOf (items_of self.old) item.now }
        requires arguments { HasAll types.old.table arguments.old.terms }
        ensures keeps { Continues self.old self.new types.old types.new }
        ensures arguments { HasAll types.new.table arguments.new.terms }
        ensures has { IfOk result (λ it. HasNames types.new.table it) }
    {
        let levels = self.set_levels(types, item, segment, arguments)?;
        let mut terms = Terms::new(item, segment, levels, omitted, shape);
        while let Some(written) = self.push_until_type(types, item, &mut terms, arguments)? {
            let found = self.type_or_name(types, written)?;
            terms.push_type(item, written, found, arguments);
        }
        Ok(terms.named)
    }

    /// The same, with the lifetimes first, inside a written type.
    pub(crate) fn start_arguments(
        &mut self,
        types: &mut Inference,
        owner: Owner<'a>,
        segment: Segment<'a>,
        omitted: Omitted,
        subject: Option<Ty>,
        shape: Option<Shape>,
    ) -> Next<'a>
        requires ready { IsReady self.old types.old }
        requires owner { IsOwner (items_of self.old) owner }
        requires subject { HasAny types.old.table subject }
        ensures keeps { Continues self.old self.new types.old types.new }
        ensures next { IsNext (items_of self.old) types.new.table result }
    {
        let levels = self.level_argument_count(owner.item(), segment);
        let mut applied = Applied::new(owner, segment, levels, omitted, subject, shape);
        self.push_lifetimes(owner.item(), segment, &mut applied.arguments)?;
        self.set_levels(types, owner.item(), segment, &mut applied.arguments)?;
        match self.push_until_task(types, &mut applied)? {
            Some((task, written)) => call(
                task,
                Frame::Argument(Box::new(applied), written, Reading::AsType),
            ),
            None => self.apply_arguments(types, &mut applied),
        }
    }

    pub(crate) fn after_written_argument(
        &mut self,
        types: &mut Inference,
        mut applied: Box<Applied<'a>>,
        written: Type<'a>,
        reading: Reading,
        found: Ty,
    ) -> Next<'a>
        requires ready { IsReady self.old types.old }
        requires applied { IsApplied (items_of self.old) types.old.table applied }
        requires has { Has types.old.table found }
        ensures keeps { Continues self.old self.new types.old types.new }
        ensures next { IsNext (items_of self.old) types.new.table result }
    {
        self.push_found(types, &mut applied, written, reading, found)?;
        match self.push_until_task(types, &mut applied)? {
            Some((task, next)) => call(task, Frame::Argument(applied, next, Reading::AsType)),
            None => self.apply_arguments(types, &mut applied),
        }
    }

    /// Pushes arguments up to the next that needs a task, and returns both.
    fn push_until_task(
        &mut self,
        types: &mut Inference,
        applied: &mut Applied<'a>,
    ) -> Outcome<Option<(Task<'a>, Type<'a>)>>
        requires ready { IsReady self.old types.old }
        requires applied { IsApplied (items_of self.old) types.old.table applied.old }
        ensures keeps { Continues self.old self.new types.old types.new }
        ensures applied { IsApplied (items_of self.old) types.new.table applied.new }
        ensures task {
            IfOk result
              (λ next. IfSome next (λ it. IsTask (items_of self.old) types.new.table it.0))
        }
    {
        let item = applied.owner.item();
        while let Some(written) = self.push_until_type(
            types,
            item,
            &mut applied.terms,
            &mut applied.arguments,
        )? {
            if let Some(task) = self.unsized_task(applied, written) {
                return Ok(Some((task, written)));
            }

            match self.look_up_argument(types, applied.terms.shape, written)? {
                Leading::Found(ty) => {
                    self.push_found(types, applied, written, Reading::AsType, ty)?
                }
                Leading::Wanted(task) => return Ok(Some((task, written))),
            }
        }
        Ok(None)
    }

    /// `Self` may be the `dyn` that picked a form.
    #[inline]
    fn look_up_argument(
        &mut self,
        types: &mut Inference,
        shape: Option<Shape>,
        written: Type<'a>,
    ) -> Outcome<Leading<'a>>
        requires { IsReady self.old types.old }
        ensures keeps { Continues self.old self.new types.old types.new }
        ensures has { IfOk result (IsLeading (items_of self.old) types.new.table) }
    {
        if shape == Some(Shape::Dyn)
            && is_self(written)
            && let Some(own) = self.own_dyn(types)
        {
            return Ok(Leading::Found(own));
        }
        self.look_up(types, written)
    }

    /// For the argument that picked a form, if it is or ends in a `dyn`.
    #[inline]
    fn unsized_task(&self, applied: &Applied<'a>, written: Type<'a>) -> Option<Task<'a>>
        ensures { (items : _) (table : _) → IfSome result (IsTask items table) }
    {
        match (applied.terms.shape?, written.kind()) {
            // A form with a lifetime borrows its `dyn`, as a reference does.
            (Shape::Dyn, TypeKind::Dyn(bounds)) => match applied.arguments.lifetimes.as_slice() {
                &[lifetime] => Some(Task::Dyn(bounds, lifetime)),
                _ => Some(Task::Dyn(bounds, self.owned_dyn_lifetime())),
            },
            (Shape::Dyn, _) if !is_self(written) => Some(Task::Tailed(written)),
            (Shape::Tail, _) => Some(Task::Tailed(written)),
            _ => None,
        }
    }

    #[inline]
    fn push_found(
        &mut self,
        types: &mut Inference,
        applied: &mut Applied<'a>,
        written: Type<'a>,
        reading: Reading,
        found: Ty,
    ) -> Outcome<()>
        requires ready { IsReady self.old types.old }
        requires applied { IsApplied (items_of self.old) types.old.table applied.old }
        requires has { Has types.old.table found }
        ensures keeps { Continues self.old self.new types.old types.new }
        ensures applied { IsApplied (items_of self.old) types.new.table applied.new }
    {
        if matches!(applied.terms.shape, Some(Shape::Tail)) {
            return self.push_tailed(types, applied, written, found);
        }

        let argument = self.with_name(types, written, reading, found)?;
        let item = applied.owner.item();
        applied
            .terms
            .push_type(item, written, argument, &mut applied.arguments);
        Ok(())
    }

    /// One written argument gives all three of the form's.
    fn push_tailed(
        &self,
        types: &mut Inference,
        applied: &mut Applied<'a>,
        written: Type<'a>,
        tailed: Ty,
    ) -> Outcome<()>
        requires ready { IsReady self.now types.old }
        requires applied { IsApplied (items_of self.now) types.old.table applied.old }
        requires has { Has types.old.table tailed }
        ensures keeps { Adds (items_of self.now) types.old types.new }
        ensures applied { IsApplied (items_of self.now) types.new.table applied.new }
    {
        push_tail(types, tailed, &mut applied.arguments);
        let outer = at(written.span(), self.tail_outer(types, tailed))?;
        let item = applied.owner.item();
        applied
            .terms
            .push_type(item, written, (outer, None), &mut applied.arguments);
        Ok(())
    }

    fn apply_arguments(&mut self, types: &mut Inference, applied: &mut Applied<'a>) -> Next<'a>
        requires ready { IsReady self.old types.old }
        requires applied { IsApplied (items_of self.old) types.old.table applied.old }
        ensures keeps { Continues self.old self.new types.old types.new }
        ensures next { IsNext (items_of self.old) types.new.table result }
    {
        let span = applied.terms.segment.name().span();
        let (named, arguments) = (&applied.terms.named, &mut applied.arguments);
        match applied.owner {
            Owner::Type(item) => done(self.type_with_arguments(
                types, item, span, named, arguments,
            )?),
            Owner::Alias(item, ty) => done(self.expand_alias(
                types, item, ty, span, named, arguments,
            )?),
            Owner::ImplName(first) => done(self.term_of_name(types, first, named, arguments)?),
            Owner::Trait(bound) => {
                refuse_names(named)?;
                self.start_bindings(types, bound, arguments)
            }
        }
    }

    /// Pushes arguments up to the next that is written as a type, and returns that.
    fn push_until_type(
        &mut self,
        types: &mut Inference,
        item: &Item,
        terms: &mut Terms<'a>,
        arguments: &mut Arguments,
    ) -> Outcome<Option<Type<'a>>>
        requires ready { IsReady self.old types.old }
        requires item { KnowsTypesOf (items_of self.old) item.now }
        requires arguments { HasAll types.old.table arguments.old.terms }
        ensures keeps { Continues self.old self.new types.old types.new }
        ensures arguments { HasAll types.new.table arguments.new.terms }
        ensures named { terms.new.named ≡ terms.old.named }
    {
        let span = terms.segment.name().span();
        let wrong = (span, Error::WrongArguments);
        let parameters = item.generics().parameters();
        if arguments.terms.len() > parameters.len() {
            return Err((span, Error::Internal));
        }
        for index in arguments.terms.len()..parameters.len() {
            let parameter = &parameters[index];
            let term = match (parameter, terms.next) {
                (Parameter::Witness(_), _) => break,
                (_, None) if parameter.is_impl_trait() => types.fresh(UnknownKind::Any),
                (_, Some(_)) if parameter.is_impl_trait() => return Err(wrong),
                (Parameter::Type(_), Some(GenericArgument::Type(written))) => {
                    return Ok(Some(written));
                }
                (Parameter::Type(_), Some(_)) => return Err(wrong),
                (Parameter::Const(_), Some(value)) => self.const_argument(
                    types,
                    value,
                    item.generics().const_type(index),
                )?,
                (_, None) if terms.are_inferred => types.fresh(UnknownKind::Any),
                (_, None) => at(
                    span,
                    self.default_term(types, item, arguments, &terms.named),
                )?,
            };
            arguments.push(term);
            terms.advance(item);
        }

        if terms.next.is_some()
            || matches!(
                terms.segment.arguments(),
                SegmentArguments::Fn { .. } | SegmentArguments::LevelFn { .. }
            )
        {
            Err(wrong)
        } else {
            Ok(None)
        }
    }

    fn default_term(
        &mut self,
        types: &mut Inference,
        item: &Item,
        earlier: &Arguments,
        named: &[NamedArgument],
    ) -> Result<Ty, Error>
        requires ready { IsReady self.old types.old }
        requires item { KnowsTypesOf (items_of self.old) item.now }
        requires earlier { HasAll types.old.table earlier.now.terms }
        ensures keeps { Continues self.old self.new types.old types.new }
        ensures has { IfOk result (Has types.new.table) }
    {
        let table = item.own_table();
        let declared = default_of(item, earlier.terms.len()).ok_or(Error::WrongArguments)?;
        let default = if !holds_witness(table, declared, earlier.terms.len()) {
            earlier.apply(types, table, declared)
        } else if named.is_empty() {
            self.default_with_witnesses(types, item, earlier, declared)?
        } else {
            return Err(Error::Unsupported(Feature::DefaultAfterName));
        };
        check_size(self.items(), types, default)?;
        Ok(default)
    }
}

/// How many of its lifetimes aren't elided, from this one on.
fn named_lifetimes(item: &Item, first: usize) -> usize {
    let own = item.generics().lifetimes().get(first..).unwrap_or(&[]);
    own.iter().filter(|it| it.as_str() != "_").count()
}

/// The default of the first parameter that has no argument.
pub(crate) fn default_argument(
    types: &mut Inference,
    item: &Item,
    earlier: &Arguments,
) -> Option<Ty>
    requires { HasAll types.old.table earlier.now.terms }
    ensures keeps { AddsFrom types.old.table types.new.table item.now.table }
    ensures has { HasAny types.new.table result }
{
    let table = item.own_table();
    let declared = default_of(item, earlier.terms.len())?;
    Some(earlier.apply(types, table, declared))
}

fn default_of(item: &Item, parameter: usize) -> Option<Ty>
    requires { FitsGenerics item.now.table item.now.generics }
    ensures { HasAny item.now.table result }
{
    for &(index, ty) in item.generics().defaults() {
        if index as usize == parameter {
            return Some(ty);
        }
    }
    None
}

/// The position after this many arguments, which are levels.
#[inline]
pub(crate) fn after_levels(item: &Item, segment: Segment<'_>, levels: usize) -> usize {
    let mut position = 0;
    for _ in 0..levels {
        next_term(item, segment, &mut position);
    }
    position
}

/// The next argument that should be a type or a number. A misplaced one is kept, to be refused.
#[inline]
pub(crate) fn next_term<'s>(
    item: &Item,
    segment: Segment<'s>,
    position: &mut usize,
) -> Option<GenericArgument<'s>> {
    let SegmentArguments::Angle(written) = segment.arguments() else {
        return None;
    };
    while *position < written.len() {
        let argument = written.element(*position);
        *position = position.saturating_add(1);

        let is_kept = match argument {
            GenericArgument::Lifetime(_) => false,
            GenericArgument::AssociatedType { .. }
            | GenericArgument::GenericAssociatedType { .. }
            | GenericArgument::AssociatedBound { .. } => !matches!(item.kind(), ItemKind::Trait(_)),
            _ => true,
        };
        if is_kept {
            return Some(argument);
        }
    }
    None
}
