// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The generics that source doesn't declare.
//!
//! In the logic, a function pointer's or a `dyn`'s type holds its contract, and a struct's holds its ghost
//! parameters. A Rattle type holds neither. So an item is generic over them, once for each such type in
//! its header, and every mention of that type within the item means the same one.
//!
//! | Name | What it is |
//! |---|---|
//! | `step-fn.pre`, `.post`, `.allows` | The contract of the function pointer `step`, as for `Fn`. The first such type's is also `the-fn`, and the next `the-fn-2`. |
//! | `step-fn-is_total` | Whether every call through `step` ends, given its `pre`. |
//! | `dyn-Show.shows` | A ghost member of a `dyn Show` among the parameters, unless it lists `Unconditional`. |
//! | `Queue-ghosts.is_ready` | A ghost parameter of `Queue`, which is a predicate on models. |
//! | `T-decode` | How a model is read as a `T`, in an item that has ghost parameters of some type. |
//! | `D-Drop`, `D-is_total` | For `D: DynDrop`, the members of its `Drop`, and whether a call through it can be total. |
//!
//! An `async fn`'s future holds its arguments, so that type and its impls have the function's.
//!
//! A trait has the ghost parameters of the types in its methods' headers, and so has a header that names it.
//!
//! Anywhere else, such as in a field, a trait or an impl's associated type, code has the default contract of `code.rt`.
//! So has a function pointer that a closure's header mentions, and its function's doesn't.

ghost { from Rattle.statements.specs.Slots use HasPath, is_implicit };
ghost { from Rattle.statements.specs.Subjects use Backs, HasSubject };
ghost { from RattleLemmas.Tests use IsTrue };

use crate::functions::is_exported;
use crate::names::{Library, is_of_closure, list, logic, quote_bool};
use crate::opaque::async_function_of;
use crate::scope::{
    Arguments, Form, Level, LevelVariable, Mention, Scope, Shape, Slots, Sort, Value, own_levels,
};
use crate::terms::{Selection, Terms};
use crate::writing::{Draft, draft, source};
use crate::{Error, Flaw};
use antt::{Signature, Term};
use types::{
    DataRef, FunctionRef, GhostMembers, Head, HeadRef, ImplRef, ItemRef, KindRef, LangItem,
    OwnerRef, ParameterRef, TraitRef, TypeRef, Visibility,
};
use walk::{Postorder, Step};

impl<'a> Scope<'a> {
    pub(crate) fn add_implicit(&mut self, item: ItemRef<'a>) -> Result<(), Error> {
        let maker = async_function_of(item);
        match &item.kind() {
            KindRef::Type(_) if maker.is_some() => {}
            KindRef::Type(it) if it.get().has_ghost_parameters() => {
                let value = self.type_of(*it, self.own());
                return self.add_subject(Mention::Itself(*it), &value);
            }
            KindRef::Type(it) => return self.add_held(*it),
            KindRef::Function(it) if matches!(it.owner(), OwnerRef::Trait(..)) => return Ok(()),
            KindRef::Impl(_) | KindRef::Function(_) => {}
            _ => return Ok(()),
        }

        let function = enclosing_function(item)?;
        if let Some(function) = function {
            self.search_header(function.item())?;
        }
        match maker {
            Some(maker) => self.search_function(maker)?,
            None => self.search_header(item)?,
        }

        if self
            .slots()
            .iter()
            .any(|slot| slot.sort == Sort::TypeGhosts)
        {
            self.add_decoders()?;
        }
        if let Some(function) = function {
            self.slots.add_outer(function)?;
        }
        Ok(())
    }

    /// The slot that has a type's contract or its ghost parameters.
    pub fn slot_for(&self, ty: &Value<'_>) -> Option<usize> {
        for subject in self.slots.subjects() {
            if subject.value.is_same_type(ty) {
                return Some(subject.slot.index);
            }
        }
        None
    }

    fn search_header(&mut self, item: ItemRef<'a>) -> Result<(), Error> {
        match &item.kind() {
            KindRef::Function(it) => self.search_function(*it),
            KindRef::Impl(it) => self.search_impl(*it),
            _ => Ok(()),
        }
    }

    /// A trait's method has the same type in every impl, so it has only its trait's or its impl's.
    fn search_function(&mut self, function: FunctionRef<'a>) -> Result<(), Error> {
        match &function.owner() {
            OwnerRef::Module | OwnerRef::Final(_) => {}
            OwnerRef::Trait(..) => return self.search_traits_of_bounds(function.item()),
            OwnerRef::Impl(owner) => {
                self.search_impl(*owner)?;
                if owner.implements().is_some() {
                    return Ok(());
                }
            }
        }

        // A caller can't pick the contract of code that is returned to it.
        if let Some(future) = function.future() {
            self.search(function.item(), future.polls.bound.ty, false)?;
        }
        for (index, ty) in function.ty().children().enumerate() {
            self.search(function.item(), ty, index > 0)?;
        }
        self.search_bounds(function.item())
    }

    /// An associated type is like a result: its user can't pick the contract of code in it.
    fn search_impl(&mut self, it: ImplRef<'a>) -> Result<(), Error> {
        let header = it.implements().unwrap_or(it.self_ty());
        for ty in header.children() {
            self.search(it.item(), ty, !matches!(ty.head(), Head::Binding(_)))?;
        }
        self.search_head(it.item(), header, true)?;
        self.search_bounds(it.item())
    }

    fn search_bounds(&mut self, item: ItemRef<'a>) -> Result<(), Error> {
        for bound in bounds_of(item) {
            self.search(item, bound, true)?;
        }
        Ok(())
    }

    fn search(
        &mut self,
        owner: ItemRef<'a>,
        ty: TypeRef<'a>,
        wants_code: bool,
    ) -> Result<(), Error> {
        let mut walk = Postorder::new(ty);
        loop {
            match walk.step() {
                Step::Enter(ty) => walk.open(ty, ty.children_list().as_slice()),
                Step::Leave(ty) => {
                    self.search_head(owner, ty, wants_code)?;
                    walk.finish(());
                }
                Step::Done => return Ok(()),
            }
        }
    }

    /// This comes after the search of its children.
    fn search_head(
        &mut self,
        owner: ItemRef<'a>,
        ty: TypeRef<'a>,
        wants_code: bool,
    ) -> Result<(), Error> {
        let mut found = Vec::new();
        match &ty.head_ref() {
            HeadRef::Named(it) if it.get().has_ghost_parameters() => found.push(ty),
            HeadRef::Named(it) => self.add_held(*it)?,
            HeadRef::Bound { of, .. } => self.add_of_trait(*of)?,
            HeadRef::Plain(Head::Function { .. })
                if wants_code
                    && !is_of_closure(owner.path())
                    && !is_unconditional_pointer(owner, ty) => { found.push(ty) }
            HeadRef::Plain(Head::Dyn) if wants_code && !is_unconditional(ty) => {
                for bound in ty.children() {
                    if matches!(&bound.head_ref(), HeadRef::Bound { of, .. } if has_a_contract(*of))
                    {
                        found.push(bound);
                    }
                }
            }
            _ => {}
        }

        for subject in found {
            let value = self.evaluate(subject, &self.own())?;
            self.add_subject(Mention::InHeader(subject), &value)?;
        }
        Ok(())
    }

    /// The types with ghost parameters in the fields of one that has no `impl Owns`. It takes those too.
    pub fn held_by(&mut self, ty: DataRef<'a>) -> Result<Vec<(DataRef<'a>, Value<'a>)>, Error> {
        let mut held = Vec::new();
        for (source, _) in &ty.ghost_sources().ok_or(Error::UnknownGhostArguments)? {
            if source.id() != ty.id() {
                held.push((*source, self.plain_source(*source)));
            }
        }
        Ok(held)
    }

    fn add_held(&mut self, ty: DataRef<'a>) -> Result<(), Error> {
        for (source, value) in &self.held_by(ty)? {
            self.add_subject(Mention::Held(*source), value)?;
        }
        Ok(())
    }

    /// These come before the item's parameters, since a bound's members take them.
    pub(crate) fn search_traits_of_bounds(&mut self, item: ItemRef<'a>) -> Result<(), Error> {
        for parameter in &item.parameters() {
            if let ParameterRef::Witness(bound) = parameter {
                self.add_of_trait(bound.of)?;
            }
        }
        Ok(())
    }

    fn add_of_trait(&mut self, of: TraitRef<'a>) -> Result<(), Error> {
        for source in of.ghost_sources() {
            let value = self.plain_source(source);
            self.add_subject(Mention::Held(source), &value)?;
        }
        Ok(())
    }

    /// A type that has ghost parameters, and no generics.
    pub fn plain_source(&mut self, source: DataRef<'a>) -> Value<'a> {
        self.type_of(source, Arguments::none())
    }

    fn add_subject(&mut self, written: Mention<'a>, value: &Value<'a>) -> Result<(), Error> {
        if self.slot_for(value).is_some() {
            return Ok(());
        }

        let (stem, sort) = match value.form() {
            Form::Other(HeadRef::Named(it)) => (
                format!("{}-ghosts", it.item().name()),
                Sort::TypeGhosts,
            ),
            Form::Other(HeadRef::Bound { of, .. }) => (
                format!("dyn-{}", of.item().name()),
                Sort::Contract,
            ),
            _ => (String::from("the-fn"), Sort::Contract),
        };

        let name = self.unused_name(stem);
        let index = base::checked::to_u32(self.slots.subjects().len());
        self.slots.add_subject(&name, sort, written, value.clone())?;

        if let Shape::Built(Head::Function { .. }) = value.shape() {
            self.add_slot(&format!("{name}-is_total"), Sort::PointerIsTotal, &[index])?;
            self.add_slot(&format!("{name}-measure"), Sort::PointerMeasure, &[index])?;
        }
        Ok(())
    }

    fn add_decoders(&mut self) -> Result<(), Error> {
        for slot in self.slots_of(Sort::Type) {
            self.add_slot(&format!("{}-decode", slot.name), Sort::Decoder, &slot.path)?;
        }
        Ok(())
    }
}

impl<'a> Terms<'a> {
    /// The type that another item's slot belongs to, at these arguments. If this item has no slot for
    /// it, a proof that calls the other has to choose.
    pub fn subject_at(
        &mut self,
        other: &Scope<'a>,
        path: &[u32],
        at: &Arguments<'a>,
    ) -> Result<Value<'a>, Error>
        requires { HasSubject other.now.slots path.now }
    {
        match &other.slots.subject(path).written {
            Mention::InHeader(ty) => self.scope.evaluate(*ty, at),
            Mention::Itself(it) => Ok(self.scope.type_of(*it, at.clone())),
            Mention::Held(it) => Ok(self.scope.type_of(*it, Arguments::none())),
        }
    }

    /// The antt type of a subject's contract, ghost parameters or members.
    pub fn type_of_choice(&mut self, subject: &Value<'a>) -> Result<Term, Error> {
        match subject.shape() {
            _ if let Some(it) = subject.as_data() => Ok(if subject.levels().is_empty() {
                Library::Values.cite(it.item(), "Ghosts")
            } else {
                at_levels(
                    Library::Contracts.cite(it.item(), "Ghosts"),
                    subject.levels(),
                )
            }),
            Shape::Built(Head::Impl(_)) => self.cite_trait(subject, "Members"),
            Shape::Built(Head::Bound { .. }) => self.dyn_members_type(subject),
            _ => self.pointer_members_type(subject),
        }
    }

    /// The slot for a subject, or else what was chosen for it.
    pub fn choice_for(&self, subject: &Value<'a>) -> Option<Term> {
        for own in self.scope.slots.subjects() {
            if own.value.is_same_type(subject) {
                return Some(self.variable(&own.slot));
            }
        }

        for (ty, variable) in &self.chosen {
            if ty.is_same_type(subject) {
                return Some(Term::Local(*variable));
            }
        }
        None
    }

    /// The function pointer that one of another item's slots goes with, at these arguments.
    pub fn pointer_at(
        &mut self,
        other: &Scope<'a>,
        path: &[u32],
        at: &Arguments<'a>,
    ) -> Result<Value<'a>, Error> {
        for subject in other.slots.subjects() {
            if let Mention::InHeader(ty) = &subject.written
                && subject.slot.path.first().copied() == path.first().copied()
            {
                return self.scope.evaluate(*ty, at);
            }
        }
        Err(Error::UnknownGhostArguments)
    }

    /// The slot of this sort that goes with a function pointer's contract.
    fn slot_of_pointer(&self, pointer: &Value<'a>, sort: Sort) -> Option<Term> {
        for own in self.scope.slots.subjects() {
            for slot in self.scope.slots() {
                if slot.sort == sort
                    && slot.path == own.slot.path
                    && own.value.is_same_type(pointer)
                {
                    return Some(self.variable(slot));
                }
            }
        }
        None
    }

    /// The variable for the measure of a total pointer that the function itself makes.
    pub fn own_measure(&self, pointer: &Value<'a>) -> Option<usize> {
        for (ty, variable) in &self.total_pointers {
            if ty.is_same_type(pointer) {
                return Some(*variable);
            }
        }
        None
    }

    pub fn pointer_is_total(&self, pointer: &Value<'a>) -> Term {
        match self.slot_of_pointer(pointer, Sort::PointerIsTotal) {
            Some(own) => own,
            None => quote_bool(self.own_measure(pointer).is_some()),
        }
    }

    pub(crate) fn pointer_measure(&self, pointer: &Value<'a>) -> Term {
        match (
            self.slot_of_pointer(pointer, Sort::PointerMeasure),
            self.own_measure(pointer),
        ) {
            (Some(own), _) => own,
            (None, Some(variable)) => Term::Local(variable),
            (None, None) => logic("least_pointer_measure"),
        }
    }

    /// `slots` is a copy of the scope's.
    pub(crate) fn type_of_implicit(
        &mut self,
        slots: &Slots<'a>,
        sort: Sort,
        path: &[u32],
    ) -> Result<Term, Error>
        requires path { HasPath sort path.now }
        requires backed { Backs slots.now sort path.now }
        requires sort { IsTrue (is_implicit sort) }
    {
        let own = self.scope.own();
        match sort {
            Sort::Decoder => {
                let ty = self.scope.follow(path, &own)?;
                Ok(logic("Decoder").apply(self.value_type(&ty)?))
            }
            Sort::OuterGhosts => {
                let function = slots.outer();
                let library = if is_exported(function) {
                    Library::Contracts
                } else {
                    Library::PrivateContracts
                };
                let item = function.item();
                let ghosts = self.cite(library, item, "Ghosts", &own, Selection::Plain)?;

                // A public constant is stated privately if it has a value. It has no ghost parameters.
                let is_constant = item.get().constant().is_some();
                if is_exported(function) && is_constant && item.as_trait_constant().is_none() {
                    return Ok(Term::OrElse(Box::new(ghosts), Box::new(logic("Trivial"))));
                }
                Ok(ghosts)
            }
            Sort::AnyDyn => Ok(logic("AnyDyn")),
            Sort::DynIsTotal | Sort::PointerIsTotal => Ok(logic("Bool")),
            Sort::PointerMeasure => Ok(logic("PointerMeasure")),
            Sort::DynDrop => {
                let ty = self.scope.follow(path, &own)?;
                Ok(self.of_drop("Members", &ty)?.apply(logic("DynValue")))
            }
            Sort::Contract | Sort::TypeGhosts => self.type_of_choice(&slots.subject(path).value),
            _ => unreachable!(),
        }
    }

    /// What to pass for another item's slot.
    pub(crate) fn draft_implicit_argument(
        &mut self,
        other: &Scope<'a>,
        sort: Sort,
        path: &[u32],
        at: &Arguments<'a>,
    ) -> Result<Draft<'a>, Error>
        requires path { HasPath sort path.now }
        requires backed { Backs other.now.slots sort path.now }
    {
        if sort == Sort::OuterGhosts {
            return Ok(draft(self.outer_ghosts()));
        }

        if matches!(sort, Sort::PointerIsTotal | Sort::PointerMeasure) {
            let pointer = self.pointer_at(other, path, at)?;
            return Ok(draft(if sort == Sort::PointerIsTotal {
                self.pointer_is_total(&pointer)
            } else {
                self.pointer_measure(&pointer)
            }));
        }

        if matches!(sort, Sort::Contract | Sort::TypeGhosts) {
            let subject = self.subject_at(other, path, at)?;
            return match (self.choice_for(&subject), subject.shape()) {
                (Some(choice), _) => Ok(draft(choice)),
                (None, Shape::Built(Head::Function { .. })) => Ok(self.draft_pointer_members(
                    &subject,
                )),
                (None, Shape::Built(Head::Bound { .. })) => self.draft_default_dyn_members(
                    &subject,
                ),
                (None, _) => Err(Error::UnknownGhostArguments),
            };
        }

        let ty = self.scope.follow(path, at)?;
        match sort {
            Sort::Decoder => self.draft_decoder(&ty),
            Sort::AnyDyn => self.draft_any_dyn(&ty),
            Sort::DynIsTotal => Ok(self.draft_dyn_is_total(&ty)),
            _ => Ok(draft(self.dyn_drop_members(&ty))),
        }
    }

    /// The ghost parameters of the function that a closure is in.
    pub(crate) fn outer_ghosts(&self) -> Term {
        match (
            self.scope
                .slots()
                .iter()
                .find(|slot| slot.sort == Sort::OuterGhosts),
            self.own_ghosts,
        ) {
            (Some(slot), _) => self.variable(slot),
            (None, Some(variable)) => Term::Local(variable),
            (None, None) => logic("no_ghosts"),
        }
    }

    /// The slot of this sort that goes with a type variable.
    pub(crate) fn slot_beside(&self, ty: &Value<'a>, sort: Sort) -> Option<Term> {
        let Form::Variable(own) = ty.form() else {
            return None;
        };
        Some(self.variable(
            self.scope
                .slots()
                .iter()
                .find(|slot| slot.sort == sort && slot.path == own.path)?,
        ))
    }

    fn draft_decoder(&self, ty: &Value<'a>) -> Result<Draft<'a>, Error> {
        if self.has_sources() {
            return Ok(source(ty).project("decode"));
        }
        let slot = self.slot_beside(ty, Sort::Decoder);
        Ok(draft(slot.ok_or(Error::UnknownGhostArguments)?))
    }
}

/// Whether an item has the bound `Unconditional` on a function pointer's type.
fn is_unconditional_pointer(item: ItemRef<'_>, ty: TypeRef<'_>) -> bool {
    for bound in bounds_of(item) {
        if is_bound_of(bound, LangItem::Unconditional) && bound.children().any(|it| it.is(ty)) {
            return true;
        }
    }
    false
}

pub(crate) fn is_bound_of(bound: TypeRef<'_>, lang: LangItem) -> bool {
    matches!(&bound.head_ref(), HeadRef::Bound { of, .. } if of.item().lang() == Some(lang))
}

/// Those of its witnesses.
pub(crate) fn bounds_of<'a>(item: ItemRef<'a>) -> Vec<TypeRef<'a>> {
    let mut bounds = Vec::new();
    for parameter in &item.parameters() {
        if let ParameterRef::Witness(bound) = parameter {
            bounds.push(bound.ty);
        }
    }
    bounds
}

/// Whether a parameter has the bound `DynDrop`.
pub(crate) fn is_droppable_dyn(item: ItemRef<'_>, index: u32) -> bool {
    dyn_drop_bound(item, index).is_some()
}

pub(crate) fn dyn_drop_bound<'a>(item: ItemRef<'a>, index: u32) -> Option<TypeRef<'a>> {
    for bound in bounds_of(item) {
        if is_bound_of(bound, LangItem::DynDrop)
            && bound
                .children()
                .next()
                .is_some_and(|ty| ty.head() == Head::Parameter(index))
        {
            return Some(bound);
        }
    }
    None
}

/// For a closure's item, the function that has the closure, unless a static does. For one in a definition, it
/// is the function that this defines, which has the contract.
pub fn enclosing_function<'a>(item: ItemRef<'a>) -> Result<Option<FunctionRef<'a>>, Error> {
    let Visibility::Within(id) = item.get().visibility() else {
        return Ok(None);
    };
    if !is_of_closure(item.path()) {
        return Ok(None);
    }

    let items = item.items();
    match items.find(items.get().in_mir(id)).map(|it| it.kind()) {
        Some(KindRef::Function(function)) => Ok(Some(function)),
        Some(KindRef::Static(_)) => Ok(None),
        _ => Err(Error::IllFormed(Flaw::ClosureOutsideFunction)),
    }
}

/// What its clauses call the logic's level.
pub fn level_in<'a>(item: ItemRef<'a>) -> Option<&'a str> {
    binder_of_levels(item)
        .get()
        .generics()
        .level()
        .map(|it| it.as_str())
}

/// The levels that its definitions take.
pub fn signature_of(item: ItemRef<'_>) -> Signature {
    signature_with(item, item)
}

/// The same, with the bound of an impl whose text they have. It names the levels alike.
pub(crate) fn signature_with(item: ItemRef<'_>, implementation: ItemRef<'_>) -> Signature {
    let generics = binder_of_levels(item).get().generics();
    let least = generics
        .least_level()
        .max(implementation.get().generics().least_level());
    let mut signature = Signature::above(quote_written_level(least));
    for it in generics.levels() {
        let key = it.binder().child(it.name().as_str()).to_bits();
        signature.push(it.name(), key, quote_written_level(it.least()));
    }
    signature
}

/// Whether its definitions take further levels.
pub(crate) fn has_levels(item: ItemRef<'_>) -> bool {
    !binder_of_levels(item).get().generics().levels().is_empty()
}

pub fn quote_written_level(level: types::Level) -> antt::Level {
    let mut quoted = antt::Level::number(level.constant());
    if let Some(steps) = level.above_logic() {
        quoted.raise_to_logic(steps);
    }
    for index in 0..limits::MAX_LEVELS {
        if let Some(steps) = level.above_declared(index) {
            quoted.raise_to_further(index, steps);
        }
    }
    quoted
}

/// An unknown is left to antt.
pub fn quote_level(level: &Level) -> antt::Level {
    let mut quoted = antt::Level::number(level.constant());
    for (variable, steps) in level.terms() {
        match variable {
            LevelVariable::Logic | LevelVariable::Unfitted => quoted.raise_to_logic(*steps),
            LevelVariable::Further(index) => quoted.raise_to_further(*index, *steps),
            LevelVariable::Unknown(_) => return antt::Level::blank(),
        }
    }
    quoted
}

/// A definition about an item, at these of its further levels.
pub fn at_levels(cited: Term, levels: &[Level]) -> Term {
    cited.at_levels(levels.iter().map(|it| quote_level(it)).collect())
}

/// The number of a type's instance at its own levels.
pub(crate) fn levels_number(ty: ItemRef<'_>) -> Term {
    let mut numbers = Vec::new();
    for level in &own_levels(ty) {
        numbers.push(Term::LevelNumber(quote_level(level)));
    }
    logic("levels_number").apply(list(numbers))
}

/// A closure has its function's levels.
fn binder_of_levels<'a>(item: ItemRef<'a>) -> ItemRef<'a> {
    match enclosing_function(item) {
        Ok(Some(function)) => function.item(),
        _ => item,
    }
}

/// Whether a `dyn` lists `Unconditional`, and so has its traits' default members.
fn is_unconditional(object: TypeRef<'_>) -> bool {
    object
        .children()
        .any(|bound| is_bound_of(bound, LangItem::Unconditional))
}

/// A `dyn`'s `Drop`, `Future` and `fmt::Write` always have their default ones.
pub fn has_a_contract(of: TraitRef<'_>) -> bool {
    !of.get().is_marker()
        && of.get().ghosts() != GhostMembers::Absent
        && !matches!(
            of.item().lang(),
            Some(LangItem::Drop | LangItem::Future | LangItem::FmtWrite)
        )
}
