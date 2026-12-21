// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The arguments that a name gives one of its impls. Names nest, so finding them is a [`Machine`].

ghost { from Rattle.resolve.specs.Scopes use Continues, IsOver, IsReady, items_of };
ghost { from Rattle.resolve.specs.Terms use HasNames, HasTrait, IsBound, IsFact, IsOneOf };
ghost { from Rattle.stack.types use step-Step as Step };
ghost { from Rattle.types.specs.Closure.Closed use HasItsTraits };
ghost { from Rattle.types.specs.Known use AreEnough };
ghost { from Rattle.types.specs.Ranges use HasAll };
ghost { from Rattle.types.specs.Table use Has };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Results use IfOk, OnOk };

use super::{ImplName, NamedArgument, add_name, holds_witness};
use crate::error::{Outcome, at};
use crate::scope::witness::is_same_bound;
use crate::scope::{Fact, Resolving, Scope};
use crate::terms::{Arguments, TraitBound};
use crate::{Error, ImplError};
use base::{ItemId, SmallVec, Span};
use stack::{Machine, Step};
use types::proved::Inference;
use types::{Goal, Head, Item, ItemKind, Table, Ty};

#[derive(Clone, Copy)]
struct Task<'a> {
    name: ImplName,
    item: &'a Item,
    /// The impl's type, if only the arguments that it needs are wanted.
    only_for: Option<Ty>,
}

/// A task with the arguments found so far.
#[derive(Drop)]
struct Started<'a> {
    task: Task<'a>,
    arguments: Arguments,
    named: Vec<NamedArgument>,
}

/// The impl of a written name that has to meet a bound.
#[derive(Clone, Copy)]
struct ByName<'a> {
    parameter: u32,
    name: ImplName,
    item: &'a Item,
    bound: TraitBound,
}

impl<'a> ByName<'a> {
    fn task(&self) -> Task<'a>
        ensures {
            (result.name ≡ self.now.name)
            × (result.item.now ≡ self.now.item.now)
            × (result.only_for ≡ None)
        }
    {
        Task {
            name: self.name,
            item: self.item,
            only_for: None,
        }
    }
}

/// What waits for an inner name's arguments.
#[derive(Drop)]
enum Frame<'a> {
    /// With the name's first impl, and the type that it declares.
    InnerType(Box<Started<'a>>, &'a Item, Ty),
    /// With the parameter that follows.
    Witness(Box<Started<'a>>, ByName<'a>, usize),
}

type Found = Result<Arguments, Error>;

type Next<'a> = Step<Task<'a>, Frame<'a>, Found>;

impl<'a> Machine<Task<'a>> for Resolving<'_, 'a> {
    ghost { from Rattle.resolve.specs.Steps.Names use arguments_of };

    type Frame = Frame<'a>;

    type Value = Found;

    ghost contract = { arguments_of };

    fn start(&mut self, task: Task<'a>) -> Next<'a> {
        Step::or_error(self.scope.start_arguments_of(self.types, task))
    }

    fn resume(&mut self, frame: Frame<'a>, found: Found) -> Next<'a> {
        Step::or_error(self.scope.resume_arguments_of(self.types, frame, found))
    }
}

impl<'a> Scope<'a> {
    ghost {
      from Rattle.resolve.specs.Steps.Names use
        DeclaresType, IsByName, IsFound, IsFrame, IsNext, IsStarted, IsTask
    };

    /// The type that a name's impls are for.
    pub(super) fn type_of_name(
        &mut self,
        types: &mut Inference,
        name: ImplName,
    ) -> Result<Ty, Error>
        requires ready { IsReady self.old types.old }
        requires name { Has types.old.table name.term }
        ensures keeps { Continues self.old self.new types.old types.new }
        ensures has { IfOk result (Has types.new.table) }
    {
        let (item, declared) = self.first_impl(name)?;
        let arguments = self.arguments_of(
            types,
            Task {
                name,
                item,
                only_for: Some(declared),
            },
        )?;
        Ok(self.type_at(types, item, declared, &arguments))
    }

    /// What one of a name's impls shows.
    pub(super) fn fact_of(
        &mut self,
        types: &mut Inference,
        name: ImplName,
        item: &'a Item,
    ) -> Result<Fact, Error>
        requires ready { IsReady self.old types.old }
        requires name { Has types.old.table name.term }
        requires item { IsOneOf (items_of self.old) item.now }
        ensures keeps { Continues self.old self.new types.old types.new }
        ensures has { IfOk result (IsFact (items_of self.old) types.new.table) }
    {
        let arguments = self.arguments_of(
            types,
            Task {
                name,
                item,
                only_for: None,
            },
        )?;
        self.fact_at(types, item, &arguments)
    }

    /// How a name meets a bound, if it has an impl of that trait at those arguments.
    pub(super) fn fact_by_name(
        &mut self,
        types: &mut Inference,
        name: ImplName,
        bound: TraitBound,
    ) -> Result<Option<Fact>, Error>
        requires ready { IsReady self.old types.old }
        requires name { Has types.old.table name.term }
        requires bound { IsBound (items_of self.old) types.old.table bound }
        ensures keeps { Continues self.old self.new types.old types.new }
        ensures has { IfOk result (λ it. IfSome it (IsFact (items_of self.old) types.new.table)) }
    {
        let Some(item) = self.namesake_for(types, name, bound.ty)? else {
            return Ok(None);
        };
        let fact = self.fact_of(types, name, item)?;
        self.check_meets(types, fact, bound)?;
        Ok(Some(fact))
    }

    /// Completes the arguments of the item at `span` with its witnesses. Each name has to give one.
    #[inline]
    pub(crate) fn complete_arguments(
        &mut self,
        types: &mut Inference,
        span: Span,
        item: &Item,
        named: &[NamedArgument],
        arguments: &mut Arguments,
    ) -> Outcome<()>
        requires ready { IsReady self.old types.old }
        requires item { IsOneOf (items_of self.old) item.now }
        requires named { HasNames types.old.table named.now }
        requires arguments { HasAll types.old.table arguments.old.terms }
        ensures keeps { Continues self.old self.new types.old types.new }
        ensures arguments { HasAll types.new.table arguments.new.terms }
        ensures enough { OnOk result (AreEnough item.now arguments.new.terms) }
    {
        let used = at(span, self.push_witnesses(types, item, named, arguments))?;
        for it in named {
            if !it.name.is_self && !used.contains(&it.parameter) {
                return Err((it.span, Error::Impl(ImplError::UnusedImplName)));
            }
        }
        Ok(())
    }

    /// Returns the parameters whose names gave a witness.
    fn push_witnesses(
        &mut self,
        types: &mut Inference,
        item: &Item,
        named: &[NamedArgument],
        arguments: &mut Arguments,
    ) -> Result<Vec<u32>, Error>
        requires ready { IsReady self.old types.old }
        requires item { IsOneOf (items_of self.old) item.now }
        requires named { HasNames types.old.table named.now }
        requires arguments { HasAll types.old.table arguments.old.terms }
        ensures keeps { Continues self.old self.new types.old types.new }
        ensures arguments { HasAll types.new.table arguments.new.terms }
        ensures enough { OnOk result (AreEnough item.now arguments.new.terms) }
    {
        let (mut used, mut first) = (Vec::new(), arguments.terms.len());
        while let Some((by_name, next)) = self.push_until_name(
            types, item, named, arguments, first,
        )? {
            let fact = self.fact_of(types, by_name.name, by_name.item)?;
            self.check_meets(types, fact, by_name.bound)?;
            used.push(by_name.parameter);
            arguments.terms.push(fact.witness);
            first = next;
        }
        Ok(used)
    }

    /// The arguments have each inner name's type in its place, and then the witnesses.
    fn arguments_of(&mut self, types: &mut Inference, task: Task<'a>) -> Found
        requires ready { IsReady self.old types.old }
        requires task { IsTask (items_of self.old) types.old.table task }
        ensures keeps { Continues self.old self.new types.old types.new }
        ensures has { IsFound (items_of self.old) types.new.table result }
    {
        stack::run(&mut Resolving { scope: self, types }, task)
    }

    fn start_arguments_of(
        &mut self,
        types: &mut Inference,
        task: Task<'a>,
    ) -> Result<Next<'a>, Error>
        requires ready { IsReady self.old types.old }
        requires task { IsTask (items_of self.old) types.old.table task }
        ensures keeps { Continues self.old self.new types.old types.new }
        ensures has { IfOk result (IsNext (items_of self.old) types.new.table) }
    {
        let arguments = Arguments {
            lifetimes: SmallVec::from_slice(types.lifetimes(task.name.term)),
            levels: SmallVec::from_slice(types.levels(task.name.term)),
            terms: SmallVec::new(),
        };
        self.next_written(
            types,
            Started {
                task,
                arguments,
                named: Vec::new(),
            },
        )
    }

    fn resume_arguments_of(
        &mut self,
        types: &mut Inference,
        frame: Frame<'a>,
        found: Found,
    ) -> Result<Next<'a>, Error>
        requires ready { IsReady self.old types.old }
        requires frame { IsFrame (items_of self.old) types.old.table frame }
        requires found { IsFound (items_of self.old) types.old.table found }
        ensures keeps { Continues self.old self.new types.old types.new }
        ensures has { IfOk result (IsNext (items_of self.old) types.new.table) }
    {
        let inner = found?;
        match frame {
            Frame::InnerType(outer, item, declared) => {
                let mut started = Box::into_inner(outer);
                let ty = self.type_at(types, item, declared, &inner);
                started.arguments.push(ty);
                self.next_written(types, started)
            }
            Frame::Witness(outer, by_name, next) => {
                let mut started = Box::into_inner(outer);
                let fact = self.fact_at(types, by_name.item, &inner)?;
                self.check_meets(types, fact, by_name.bound)?;
                started.arguments.push(fact.witness);
                self.next_witness(types, started, next)
            }
        }
    }

    fn next_written(
        &mut self,
        types: &mut Inference,
        mut started: Started<'a>,
    ) -> Result<Next<'a>, Error>
        requires ready { IsReady self.old types.old }
        requires started { IsStarted (items_of self.old) types.old.table started }
        ensures keeps { Continues self.old self.new types.old types.new }
        ensures has { IfOk result (IsNext (items_of self.old) types.new.table) }
    {
        let written = types.children(started.task.name.term);
        for index in started.arguments.terms.len()..written.len() {
            let term = written[index];
            let Head::ImplName(first) = types.head(term) else {
                started.arguments.push(term);
                continue;
            };

            add_name(
                &mut started.named,
                NamedArgument {
                    parameter: u32::try_from(index).unwrap_or(u32::MAX),
                    name: ImplName::written(first, term),
                    span: Span::new(0, 0),
                },
            );
            let name = ImplName::written(first, term);
            let (item, declared) = self.first_impl(name)?;
            let inner = Task {
                name,
                item,
                only_for: Some(declared),
            };
            return Ok(Step::Call(inner, Frame::InnerType(Box::new(started), item, declared)));
        }

        let (table, count) = (started.task.item.own_table(), started.arguments.terms.len());
        match started.task.only_for {
            Some(ty) if !holds_witness(table, ty, count) => Ok(started.done()),
            _ => self.next_witness(types, started, count),
        }
    }

    fn next_witness(
        &mut self,
        types: &mut Inference,
        mut started: Started<'a>,
        first: usize,
    ) -> Result<Next<'a>, Error>
        requires ready { IsReady self.old types.old }
        requires started { IsStarted (items_of self.old) types.old.table started }
        ensures keeps { Continues self.old self.new types.old types.new }
        ensures has { IfOk result (IsNext (items_of self.old) types.new.table) }
    {
        let (item, named) = (started.task.item, &started.named);
        match self.push_until_name(types, item, named, &mut started.arguments, first)? {
            Some((by_name, next)) => Ok(Step::Call(
                by_name.task(),
                Frame::Witness(Box::new(started), by_name, next),
            )),
            None => Ok(started.done()),
        }
    }

    /// Pushes the witnesses from the parameter `first` up to one that a name has to give. Returns
    /// that name, and the parameter that follows.
    fn push_until_name(
        &mut self,
        types: &mut Inference,
        item: &Item,
        named: &[NamedArgument],
        arguments: &mut Arguments,
        first: usize,
    ) -> Result<Option<(ByName<'a>, usize)>, Error>
        requires ready { IsReady self.old types.old }
        requires item { IsOneOf (items_of self.old) item.now }
        requires named { HasNames types.old.table named.now }
        requires arguments { HasAll types.old.table arguments.old.terms }
        requires names { HasItsTraits (items_of self.old) item.now }
        ensures keeps { Continues self.old self.new types.old types.new }
        ensures arguments { HasAll types.new.table arguments.new.terms }
        ensures has {
            IfOk result
              (λ found. IfSome found (λ it. IsByName (items_of self.old) types.new.table it.0))
        }
        ensures count {
            first ≤ length arguments.old.terms
            → IfOk result (λ found.
              IfSome found (λ it. it.1 ≤ length arguments.new.terms + 1)
              × (found ≡ None → AreEnough item.now arguments.new.terms))
        }
    {
        let parameters = item.generics().parameters();
        for index in first..parameters.len() {
            let declared = self
                .items()
                .parameter_bound(item, index)
                .ok_or(Error::Internal)?;
            let applied = arguments.apply_bound(types, item.table(), declared);
            let bound = self.normalize_bound(types, applied);
            if let Some(name) = self.name_for(types, named, item.table(), declared.1, bound)? {
                return Ok(Some((name, index + 1)));
            }
            arguments
                .terms
                .push(self.require_for(types, item, bound)?.witness);
        }
        Ok(None)
    }

    /// The name that is written for a bound's subject, if it has an impl for the bound.
    fn name_for(
        &self,
        types: &Inference,
        named: &[NamedArgument],
        table: &Table,
        declared: Ty,
        bound: TraitBound,
    ) -> Result<Option<ByName<'a>>, Error>
        requires ready { IsReady self.now types.now }
        requires named { HasNames types.now.table named.now }
        requires bound { IsBound (items_of self.now) types.now.table bound }
        requires own { Has table.now declared }
        ensures { IfOk result (λ it. IfSome it (IsByName (items_of self.now) types.now.table)) }
    {
        let subject = *table
            .children_at(declared)
            .first()
            .ok_or(Error::UnmetBound)?;
        for &argument in named {
            let (name, parameter) = (argument.name, Head::Parameter(argument.parameter));
            let is_on_parameter = table.head_at(subject) == parameter;
            if is_on_parameter
                && let Some(item) = self.namesake_for(types, name, bound.ty)?
            {
                return Ok(Some(ByName {
                    parameter: argument.parameter,
                    name,
                    item,
                    bound,
                }));
            }
            if !name.is_self && table.contains_at(subject, parameter) {
                self.check_independent(name, bound.trait_id, is_on_parameter)?;
            }
        }
        Ok(None)
    }

    /// A default impl would bypass the name in a subtrait of its traits, or for a larger type.
    fn check_independent(
        &self,
        name: ImplName,
        wanted: ItemId,
        is_on_parameter: bool,
    ) -> Result<(), Error>
        requires { HasTrait (items_of self.now) wanted }
    {
        let traits = self.traits_of_name(name)?;
        for &implemented in traits.as_slice() {
            if self.definitions.implies(wanted, implemented)
                && (wanted != implemented || !is_on_parameter)
            {
                return Err(Error::Impl(ImplError::BypassedImplName));
            }
        }
        Ok(())
    }

    /// With the type that it declares.
    fn first_impl(&self, name: ImplName) -> Result<(&'a Item, Ty), Error>
        ensures {
            IfOk result (λ it. IsOneOf (items_of self.now) it.0.now × DeclaresType it.0.now it.1)
        }
    {
        let first = self.item(name.first)?;
        match first.kind() {
            ItemKind::Impl(it) => Ok((first, it.self_ty())),
            _ => Err(Error::ExpectedType),
        }
    }

    fn type_at(
        &mut self,
        types: &mut Inference,
        item: &Item,
        declared: Ty,
        arguments: &Arguments,
    ) -> Ty
        requires ready { IsReady self.old types.old }
        requires item { IsOneOf (items_of self.old) item.now }
        requires declared { DeclaresType item.now declared }
        requires arguments { HasAll types.old.table arguments.now.terms }
        ensures keeps { Continues self.old self.new types.old types.new }
        ensures has { Has types.new.table result }
    {
        let ty = arguments.apply(types, item.own_table(), declared);
        self.normalize(types, ty)
    }

    fn fact_at(
        &mut self,
        types: &mut Inference,
        item: &Item,
        arguments: &Arguments,
    ) -> Result<Fact, Error>
        requires ready { IsReady self.old types.old }
        requires item { IsOneOf (items_of self.old) item.now }
        requires arguments { HasAll types.old.table arguments.now.terms }
        requires names { HasItsTraits (items_of self.old) item.now }
        ensures keeps { Continues self.old self.new types.old types.new }
        ensures has { IfOk result (IsFact (items_of self.old) types.new.table) }
    {
        let Some(declared) = self.items().header_bound(item) else {
            return Err(Error::ExpectedTrait);
        };
        if arguments.terms.len() < item.generics().parameters().len() {
            return Err(Error::Internal);
        }

        let shown = arguments.apply_bound(types, item.table(), declared);
        Ok(Fact::new(
            self.normalize_bound(types, shown),
            arguments.make(types, Head::Impl(item.id())),
        ))
    }

    /// In a body, this check is left to the trait solver.
    fn check_meets(&mut self, types: &Inference, fact: Fact, bound: TraitBound) -> Result<(), Error>
        requires ready { IsReady self.old types.now }
        requires fact { IsFact (items_of self.old) types.now.table fact }
        requires bound { IsBound (items_of self.old) types.now.table bound }
        ensures { IsOver (items_of self.old) self.new types.now }
    {
        if self.is_body {
            self.push_goal(
                types,
                Goal::Holds {
                    bound: bound.ty,
                    witness: fact.witness,
                },
            );
        } else if !is_same_bound(types, fact.shown(), bound) {
            return Err(Error::UnmetBound);
        }
        Ok(())
    }
}

impl<'a> Started<'a> {
    fn done(self) -> Next<'a>
        ensures { result ≡ Step.Done (Ok self.arguments) }
    {
        let Started { arguments, .. } = self;
        Step::Done(Ok(arguments))
    }
}
