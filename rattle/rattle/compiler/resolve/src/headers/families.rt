// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The hidden traits and impls that a generic associated type becomes. See [`types::Family`].

ghost { from Rattle.resolve.specs.Presence use CanJoin, NamesOnceDefined, WillHaveItsTraits };
ghost { from Rattle.resolve.specs.Scopes use Declares, IsReady, Stays, items_of };
ghost {
  from Rattle.resolve.specs.Terms use
    AreBounds, AreFacts, HasFact, HasSubject, HasSubjects, HasTrait, IsFact
};
ghost {
  from Rattle.types.specs.Closure.Closed use
    HasItsTraits, HasTraits, KeepsTraits, ParametersName, PartsName
};
ghost { from Rattle.types.specs.Fits use FitsGenerics };
ghost { from Rattle.types.specs.Closure.Mentions use sort_of, witness_of };
ghost { from Rattle.types.specs.Ranges use Grows, HasAll, HasParts };
ghost { from Rattle.types.specs.Table use Has };
ghost { from Rattle.types.types use closed-Sort as Sort };
ghost { from RattleLemmas.Quantifiers use All };
ghost { from RattleLemmas.Results use IfOk };

use crate::collect::{Declared, Kind};
use crate::definitions::Home;
use crate::error::{Outcome, at};
use crate::headers::results::{is_late, result_family, result_name};
use crate::headers::type_definition::{assume_for_layout, is_assumed};
use crate::headers::{finish, scope_in_owner};
use crate::scope::generics::refuse_levels;
use crate::scope::{Bounds, Fact, Generic, Scope, Subject, declared_levels, push_bound};
use crate::terms::{Arguments, TraitBound, intern, intern_bound, under_binder};
use crate::{Definitions, Error, Feature};
use base::{ItemId, Name, SmallVec, Span};
use syntax::{Bound, GenericKind, ItemKind as Written, List, Polarity, Predicate, Type};
use types::proved::Inference;
use types::{
    FAMILY_TYPE, Family, Generics, Head, Impl, Interner, Item, ItemKind, Items, Origin, Part, Sort,
    Trait, Ty, Visibility,
};

/// `type Name<generics>: bounds = ty where ..;`
#[derive(Clone, Copy)]
struct Declaration<'s> {
    name: &'s str,
    span: Span,
    generics: List<'s, syntax::Generic<'s>>,
    bounds: List<'s, Bound<'s>>,
    predicates: List<'s, Predicate<'s>>,
    ty: Option<Type<'s>>,
    later_predicates: List<'s, Predicate<'s>>,
}

impl<'s> Declaration<'s> {
    fn of(item: syntax::Item<'s>) -> Option<Self> {
        match item.kind() {
            Written::TypeAlias {
                name,
                generics,
                bounds,
                predicates,
                ty,
                later_predicates,
            } if !generics.is_empty() => Some(Declaration {
                name: name.as_str(),
                span: name.span(),
                generics,
                bounds,
                predicates,
                ty,
                later_predicates,
            }),
            _ => None,
        }
    }

    /// Declares the parameters, and returns the bounds on types.
    fn declare(self, scope: &mut Scope<'s>, types: &mut Inference) -> Outcome<Bounds<'s>>
        requires { IsReady scope.old types.old }
        ensures keeps { Declares scope.old scope.new types.old types.new }
        ensures has { IfOk result (HasSubjects types.new.table) }
    {
        for index in 0..self.generics.len() {
            let span = self.generics.element(index).name().span();
            match self.generics.element(index).kind() {
                GenericKind::Const { .. } => {
                    return Err((span, Error::Unsupported(Feature::ConstOfAssociatedType)));
                }
                GenericKind::Type {
                    default: Some(_),
                    ..
                } => return Err((span, Error::MisplacedDefault)),
                _ => {}
            }
        }

        refuse_levels(self.generics, self.predicates)?;
        refuse_levels(self.generics, self.later_predicates)?;
        let mut clauses = scope.declare(types, self.generics, Some(self.predicates))?;
        scope.declare_predicates(self.later_predicates, &mut clauses)?;
        Ok(clauses)
    }
}

/// The second family's name, given the first's.
pub(super) fn bounds_name(name: &str) -> String {
    format!("{name}-bounds")
}

/// An associated type with no parameters has no family to hold a `where` clause.
pub(super) fn check_plain_type(member: syntax::Item<'_>) -> Outcome<()> {
    match member.kind() {
        Written::TypeAlias {
            name,
            generics,
            predicates,
            later_predicates,
            ..
        } if generics.is_empty() && !(predicates.is_empty() && later_predicates.is_empty()) => Err((
            name.span(),
            Error::Unsupported(Feature::ClauseOnPlainType),
        )),
        _ => Ok(()),
    }
}

/// Adds two items for each generic associated type of a trait or an impl.
pub(crate) fn push_families<'s>(owner: &Declared<'s>, found: &mut Vec<Declared<'s>>) {
    let may_have_any = match owner.item.kind() {
        Written::Trait(_) => true,
        Written::Impl(it) => it.trait_path().is_some() && it.polarity() == Polarity::Positive,
        _ => false,
    };
    if !may_have_any {
        return;
    }
    for origin in owner.origin.members() {
        let member = origin.item();
        if let Some(written) = Declaration::of(member) {
            found.push(hidden(owner, origin, written.name));
            found.push(hidden(owner, origin, &bounds_name(written.name)));
        } else if owner.kind == Kind::Trait
            && let Some(name) = result_name(member)
        {
            found.push(hidden(owner, origin, &name));
            found.push(hidden(owner, origin, &bounds_name(&name)));
        } else if is_late(owner, member)
            && let Written::Function(method) = member.kind()
        {
            let mut entry = hidden(owner, origin, method.name().as_str());
            entry.kind = Kind::Function;
            found.push(entry);
        }
    }
}

fn hidden<'s>(owner: &Declared<'s>, origin: syntax::ItemIn<'s>, name: &str) -> Declared<'s> {
    Declared {
        item: origin.item(),
        origin,
        kind: owner.kind,
        path: owner.path.child(name),
        visibility: Visibility::Public,
        home: Home {
            module: owner.home.module,
            owner: Some(owner.path.id()),
        },
        file: owner.file,
        foreign: None,
    }
}

/// One of those items. Each waits for its owner, and the second waits for the first.
pub(crate) fn family<'a>(
    definitions: &'a Definitions,
    types: &mut Inference,
    entry: &Declared<'a>,
    owner: ItemId,
) -> Outcome<Item>
    requires { HasTraits definitions.now.items }
    ensures keeps { IfOk result (λ it. it.path.id ≡ entry.now.path.id) }
    ensures names { IfOk result (CanJoin definitions.now.items) }
{
    if let Written::Function(method) = entry.item.kind() {
        return result_family(definitions, types, entry, owner, method);
    }

    let written = Declaration::of(entry.item).ok_or((entry.item.span(), Error::MisplacedItem))?;
    let first = owner.child(written.name);
    let is_first = entry.path.id() == first;
    if !definitions.has_owner(&entry.home) || (!is_first && !definitions.is_local(first)) {
        return Err((written.span, Error::Unavailable));
    }

    let mut scope = scope_in_owner(definitions, types, entry);
    if entry.kind == Kind::Impl {
        family_impl(&mut scope, types, entry, written)
    } else if is_first {
        type_family(&mut scope, types, entry, written)
    } else {
        at(written.span, definitions.check_finished(owner))?;
        bounds_family(&mut scope, types, entry, written, first)
    }
}

fn type_family<'a>(
    scope: &mut Scope<'a>,
    types: &mut Inference,
    entry: &Declared<'a>,
    written: Declaration<'a>,
) -> Outcome<Item>
    requires { IsReady scope.old types.old }
    ensures keeps { Declares scope.old scope.new types.old types.new }
    ensures id { IfOk result (λ it. it.path.id ≡ entry.now.path.id) }
    ensures names { IfOk result (CanJoin (items_of scope.old)) }
{
    let clauses = written.declare(scope, types)?;
    assume_for_layout(scope, types, &clauses, &[], false)?;
    scope.assume_static_subjects(types, &clauses)?;
    let own = scope.add_parameter(types, Generic::OwnWitness);

    let subject = Subject::Known(types.make(Head::Part(FAMILY_TYPE), &[], &[own]));
    for index in 0..written.bounds.len() {
        if let Bound::Lifetime(_) | Bound::Use { .. } = written.bounds.element(index) {
            scope.assume_bound(types, subject, written.bounds.element(index))?;
        }
    }

    let (table, generics) = scope.export(types);
    let mut parts = vec![Part::Type(Name::new("Self"))];
    push_plain(Part::Type(Name::new(written.name)), &mut parts);
    hidden_trait(scope.items(), entry, table, generics, parts)
}

/// Like any trait, this takes two turns, and has no bounds after the first.
fn bounds_family<'a>(
    scope: &mut Scope<'a>,
    types: &mut Inference,
    entry: &Declared<'a>,
    written: Declaration<'a>,
    first: ItemId,
) -> Outcome<Item>
    requires { IsReady scope.old types.old }
    ensures keeps { Declares scope.old scope.new types.old types.new }
    ensures id { IfOk result (λ it. it.path.id ≡ entry.now.path.id) }
    ensures names { IfOk result (CanJoin (items_of scope.old)) }
{
    let of_type = scope
        .items()
        .as_family(first)
        .ok_or((written.span, Error::Unavailable))?;
    let inherited = scope.own_arguments(types);
    let clauses = written.declare(scope, types)?;
    assume_for_layout(scope, types, &clauses, &[], false)?;

    let subject = applied_type(scope, types, &inherited, of_type.index());

    let others = unassumed(scope, &clauses)?;
    scope.assume_all(types, others)?;
    at(written.span, scope.assume_drops(types))?;
    if scope.has_own_bound_on_inherited(types) {
        return Err((
            written.span,
            Error::Unsupported(Feature::ClauseOnTraitParameter),
        ));
    }
    scope.add_parameter(types, Generic::OwnWitness);

    let bounds = own_bounds(
        scope,
        types,
        entry.path.id(),
        subject,
        written.bounds,
        written.span,
    )?;
    bounds_item(scope, types, entry, &bounds)
}

/// The first family's type, at the parameters that the scope has gained.
pub(super) fn applied_type(
    scope: &Scope<'_>,
    types: &mut Inference,
    inherited: &Arguments,
    index: u32,
) -> Ty
    requires ready { IsReady scope.now types.old }
    requires inherited { HasAll types.old.table inherited.now.terms }
    ensures keeps { Grows types.old.table types.new.table }
    ensures has { Has types.new.table result }
{
    // The last that it inherits is the outer trait's witness.
    let own = scope.own_arguments(types).after(
        inherited.lifetimes.len(),
        inherited.terms.len().saturating_sub(1),
    );
    let witness = own.make(types, Head::Apply(index));
    types.make(Head::Part(FAMILY_TYPE), &[], &[witness])
}

fn own_bounds<'a>(
    scope: &mut Scope<'a>,
    types: &mut Inference,
    id: ItemId,
    subject: Ty,
    written: List<'a, Bound<'a>>,
    span: base::Span,
) -> Outcome<Vec<TraitBound>>
    requires ready { IsReady scope.old types.old }
    requires has { Has types.old.table subject }
    ensures keeps { Declares scope.old scope.new types.old types.new }
    ensures has { IfOk result (λ it. AreBounds (items_of scope.old) types.new.table it) }
{
    if !scope.definitions().has_own_trait(id) {
        return Ok(Vec::new());
    }

    scope.open_trait(types, id);
    let bounds = scope.without_relaxed_types(types, trait_bounds(subject, written));
    scope.assume_all(types, bounds)?;
    if scope.implicit_drop().is_some() {
        scope.assume_drop(types, subject);
    }
    scope.assume_clone(types, subject);
    at(span, scope.assume_open_drops(types, subject))?;
    Ok(scope.close_trait())
}

pub(super) fn bounds_item(
    scope: &Scope<'_>,
    types: &Inference,
    entry: &Declared<'_>,
    bounds: &[TraitBound],
) -> Outcome<Item>
    requires ready { IsReady scope.now types.now }
    requires bounds { AreBounds (items_of scope.now) types.now.table bounds.now }
    ensures keeps { IfOk result (λ it. it.path.id ≡ entry.now.path.id) }
    ensures names { IfOk result (CanJoin (items_of scope.now)) }
{
    let (mut table, generics) = scope.export(types);
    let mut parts = vec![Part::Type(Name::new("Self"))];
    push_witnesses(scope.items(), types, bounds, &mut table, &mut parts);
    let mut it = Trait::new(false, false, parts, Vec::new(), Vec::new());
    it.set_inner_bounds(scope.inner_bounds(types, 1, bounds));
    finish_first(scope.items(), entry, table, generics, it)
}

/// Those that `assume_for_layout` leaves.
pub(super) fn unassumed<'a>(scope: &mut Scope<'a>, clauses: &Bounds<'a>) -> Outcome<Bounds<'a>>
    ensures keeps { Stays scope.old scope.new }
    ensures has {
        IfOk result (λ it. (table : _) → HasSubjects table clauses.now → HasSubjects table it)
    }
{
    let mut others = Bounds::new();
    for &(subject, bound) in clauses.as_slice() {
        if !is_assumed(scope, bound, &[])? {
            others.push((subject, bound));
        }
    }
    Ok(others)
}

fn trait_bounds<'s>(subject: Ty, written: List<'s, Bound<'s>>) -> Bounds<'s>
    ensures { (table : _) → Has table subject → HasSubjects table result }
{
    let mut bounds = Bounds::new();
    for index in 0..written.len() {
        if let Bound::Trait { .. } = written.element(index) {
            push_bound(Subject::Known(subject), written.element(index), &mut bounds);
        }
    }
    bounds
}

/// For a trait whose scope has a `Generic::OwnWitness`.
pub(super) fn finish_first(
    items: &Items,
    entry: &Declared<'_>,
    mut table: Interner,
    generics: Generics,
    it: Trait,
) -> Outcome<Item>
    requires generics { FitsGenerics table.table generics }
    requires parameters { ParametersName items.now table.table generics.parameters }
    requires parts { HasParts table.table it.parts }
    requires names { PartsName items.now table.table it.parts }
    ensures id { IfOk result (λ it. it.path.id ≡ entry.now.path.id) }
    ensures names { IfOk result (CanJoin items.now) }
{
    let own = own_bound(entry.path.id(), &generics, &mut table);
    let item = finish_trait(items, entry, table, generics, it)?;
    Ok(with_own(items, &item, own))
}

fn with_own(_items: &Items, item: &Item, own: Ty) -> Item
    requires has { Has item.now.table own }
    requires names { HasItsTraits _items.now item.now }
    requires sort { sort_of item.now.kind ≡ Sort.Trait }
    requires own { NamesOnceDefined item.now.path.id item.now.table own }
    ensures id { result.path.id ≡ item.now.path.id }
    ensures names { WillHaveItsTraits _items.now result }
{
    item.with_witness(own)
}

fn own_bound(trait_id: ItemId, generics: &Generics, table: &mut Interner) -> Ty
    ensures grows { Grows table.old.table table.new.table }
    ensures traits { KeepsTraits table.old.table table.new.table }
    ensures has { Has table.new.table result }
    ensures names { NamesOnceDefined trait_id table.new.table result }
{
    let (mut lifetimes, mut terms) = (SmallVec::new(), SmallVec::new());
    for lifetime in 0..base::checked::to_u32(generics.lifetimes().len()) {
        lifetimes.push(types::Lifetime::Declared(lifetime));
    }
    for index in 0..base::checked::to_u32(generics.parameters().len()) {
        terms.push(table.add(Head::Parameter(index), &[], &[]));
    }
    let levels = declared_levels(generics.levels().len());
    table.add_bound(
        trait_id,
        0,
        lifetimes.as_slice(),
        levels.as_slice(),
        terms.as_slice(),
    )
}

pub(super) fn push_witnesses(
    _items: &Items,
    types: &Inference,
    bounds: &[TraitBound],
    table: &mut Interner,
    parts: &mut Vec<Part>,
)
    requires bounds { AreBounds _items.now types.now.table bounds.now }
    requires has { HasParts table.old.table parts.old }
    requires names { PartsName _items.now table.old.table parts.old }
    ensures grows { Grows table.old.table table.new.table }
    ensures traits { KeepsTraits table.old.table table.new.table }
    ensures has { HasParts table.new.table parts.new }
    ensures names { PartsName _items.now table.new.table parts.new }
{
    for &bound in bounds {
        parts.push(Part::Witness(intern_bound(types, bound, table)));
    }
}

pub(super) fn finish_trait(
    items: &Items,
    entry: &Declared<'_>,
    table: Interner,
    generics: Generics,
    it: Trait,
) -> Outcome<Item>
    requires generics { FitsGenerics table.table generics }
    requires parameters { ParametersName items.now table.table generics.parameters }
    requires parts { HasParts table.table it.parts }
    requires names { PartsName items.now table.table it.parts }
    ensures id { IfOk result (λ it. it.path.id ≡ entry.now.path.id) }
    ensures names { IfOk result (HasItsTraits items.now) }
    ensures is {
        IfOk result (λ item. (item.table ≡ table.table) × (sort_of item.kind ≡ Sort.Trait))
    }
{
    finish(items, entry, table, generics, ItemKind::Trait(it))
}

pub(super) fn hidden_trait(
    items: &Items,
    entry: &Declared<'_>,
    table: Interner,
    generics: Generics,
    parts: Vec<Part>,
) -> Outcome<Item>
    requires generics { FitsGenerics table.table generics }
    requires parts { HasParts table.table parts }
    requires parameters { ParametersName items.now table.table generics.parameters }
    requires names { PartsName items.now table.table parts }
    ensures keeps { IfOk result (λ it. it.path.id ≡ entry.now.path.id) }
    ensures names { IfOk result (CanJoin items.now) }
{
    let it = Trait::new(false, false, parts, Vec::new(), Vec::new());
    finish_first(items, entry, table, generics, it)
}

/// It takes the witnesses that the trait lists, in whatever order the impl writes their bounds.
fn family_impl<'a>(
    scope: &mut Scope<'a>,
    types: &mut Inference,
    entry: &Declared<'a>,
    written: Declaration<'a>,
) -> Outcome<Item>
    requires { IsReady scope.old types.old }
    ensures keeps { Declares scope.old scope.new types.old types.new }
    ensures id { IfOk result (λ it. it.path.id ≡ entry.now.path.id) }
    ensures names { IfOk result (HasItsTraits (items_of scope.old)) }
{
    let (outer, family) = at(written.span, implemented(scope, entry.path.last()))?;
    if !written.bounds.is_empty() {
        return Err((written.span, Error::MisplacedBound));
    }

    let (mut arguments, clauses) = declare_own(scope, types, written, outer, family)?;
    let declared = assume_clauses(scope, types, family, &mut arguments);
    let repeated = written_clauses(scope, types, family, &clauses)?;

    if family.has_type() {
        scope.assume_static_subjects(types, &clauses)?;
        arguments.push(type_binding(scope, types, written)?);
        return hidden_impl(scope, types, entry, family.id(), &arguments);
    }

    at(
        written.span,
        check_repeated(scope, types, declared.as_slice(), repeated.as_slice()),
    )?;
    hidden_impl(scope, types, entry, family.id(), &arguments)
}

/// Gives the family's arguments, up to its witnesses, and the bounds on types.
fn declare_own<'a>(
    scope: &mut Scope<'a>,
    types: &mut Inference,
    written: Declaration<'a>,
    outer: Fact,
    family: Family<'_>,
) -> Outcome<(Arguments, Bounds<'a>)>
    requires ready { IsReady scope.old types.old }
    requires outer { HasFact types.old.table outer }
    ensures keeps { Declares scope.old scope.new types.old types.new }
    ensures has {
        IfOk result (λ it. HasAll types.new.table it.0.terms × HasSubjects types.new.table it.1)
    }
{
    let inherited = scope.own_arguments(types);
    let clauses = written.declare(scope, types)?;
    let own = scope
        .own_arguments(types)
        .after(inherited.lifetimes.len(), inherited.terms.len());
    if own.lifetimes.len() != family.lifetime_count() || own.terms.len() != family.type_count() {
        return Err((written.span, Error::WrongParameters));
    }

    let mut arguments = Arguments::of_trait(types, outer.bound, outer.witness);
    arguments
        .lifetimes
        .extend_from_slice(own.lifetimes.as_slice());
    arguments.extend(own.terms.as_slice());
    Ok((arguments, clauses))
}

fn type_binding<'a>(
    scope: &mut Scope<'a>,
    types: &mut Inference,
    written: Declaration<'a>,
) -> Outcome<Ty>
    requires { IsReady scope.old types.old }
    ensures keeps { Declares scope.old scope.new types.old types.new }
    ensures has { IfOk result (Has types.new.table) }
{
    let value = scope.ty(types, written.ty.ok_or((written.span, Error::MissingType))?)?;
    let inside = under_binder(types, value);
    Ok(types.make(Head::Binding(FAMILY_TYPE), &[], &[inside]))
}

fn check_repeated(
    scope: &Scope<'_>,
    types: &mut Inference,
    declared: &[TraitBound],
    repeated: &[Fact],
) -> Result<(), Error>
    requires ready { IsReady scope.now types.old }
    requires declared { AreBounds (items_of scope.now) types.old.table declared.now }
    requires repeated { AreFacts (items_of scope.now) types.old.table repeated.now }
    ensures { Grows types.old.table types.new.table }
{
    for &clause in declared {
        if !scope.follows_from(types, repeated, clause)? {
            return Err(Error::MissingClause);
        }
    }
    Ok(())
}

pub(super) fn hidden_impl(
    scope: &Scope<'_>,
    types: &mut Inference,
    entry: &Declared<'_>,
    family: ItemId,
    arguments: &Arguments,
) -> Outcome<Item>
    requires ready { IsReady scope.now types.old }
    requires arguments { HasAll types.old.table arguments.now.terms }
    requires is_trait { HasTrait (items_of scope.now) family }
    ensures keeps { Grows types.old.table types.new.table }
    ensures id { IfOk result (λ it. it.path.id ≡ entry.now.path.id) }
    ensures names { IfOk result (HasItsTraits (items_of scope.now)) }
{
    let bound = arguments.make(
        types,
        Head::Bound {
            trait_id: family,
            binds: 0,
            has_self: true,
        },
    );
    let (mut table, generics) = scope.export(types);
    let self_ty = intern(types, types.child(bound, 0), &mut table);
    let implements = Some(intern_bound(
        types,
        TraitBound {
            trait_id: family,
            ty: bound,
        },
        &mut table,
    ));
    super::impls::finish_impl(
        scope.items(),
        entry,
        table,
        generics,
        Impl::new(self_ty, implements, Vec::new(), Origin::Written),
    )
}

/// What the impl around this scope shows, and its trait's family of this name.
fn implemented<'a>(scope: &Scope<'a>, name: &str) -> Result<(Fact, Family<'a>), Error>
    ensures keeps {
        IfOk result (λ it.
          (it.0.bound.index < scope.now.type_count) × (it.0.witness.index < scope.now.type_count))
    }
    ensures family {
        IfOk result (λ it.
          HasTrait (items_of scope.now) it.1.item.now.path.id
          × HasItsTraits (items_of scope.now) it.1.item.now)
    }
{
    let outer = *scope.facts().last().ok_or(Error::Unavailable)?;
    match scope.items().as_family(outer.trait_id.child(name)) {
        Some(family) if family.item().name() == name => Ok((outer, family)),
        Some(_) => Err(Error::IdCollision),
        None => Err(Error::Unavailable),
    }
}

fn assume_clauses(
    scope: &mut Scope<'_>,
    types: &mut Inference,
    family: Family<'_>,
    arguments: &mut Arguments,
) -> SmallVec<TraitBound>
    requires ready { IsReady scope.old types.old }
    requires arguments { HasAll types.old.table arguments.old.terms }
    requires names { HasItsTraits (items_of scope.old) family.item.now }
    ensures keeps { Declares scope.old scope.new types.old types.new }
    ensures arguments { HasAll types.new.table arguments.new.terms }
    ensures has { AreBounds (items_of scope.old) types.new.table result }
{
    let mut bounds = SmallVec::new();
    for index in 0..family.parameters().len() {
        if let Some(declared) = scope.items().clause_bound(family, index) {
            assume_clause(
                scope,
                types,
                family.item().table(),
                declared,
                arguments,
                &mut bounds,
            );
        }
    }
    bounds
}

fn assume_clause(
    scope: &mut Scope<'_>,
    types: &mut Inference,
    from: &types::Table,
    declared: (ItemId, Ty),
    arguments: &mut Arguments,
    bounds: &mut SmallVec<TraitBound>,
)
    requires ready { IsReady scope.old types.old }
    requires arguments { HasAll types.old.table arguments.old.terms }
    requires bounds { AreBounds (items_of scope.old) types.old.table bounds.old }
    requires own { HasTrait (items_of scope.old) declared.0 × Has from.now declared.1 }
    ensures keeps { Declares scope.old scope.new types.old types.new }
    ensures arguments { HasAll types.new.table arguments.new.terms }
    ensures bounds { AreBounds (items_of scope.old) types.new.table bounds.new }
{
    let instance = arguments.apply_bound(types, from, declared);
    let bound = scope.normalize_bound(types, instance);
    let witness = scope.add_witness(types, bound);
    scope.add_fact(types, Fact::new(bound, witness));
    arguments.push(witness);
    bounds.push(bound);
}

/// The trait's `where` clauses have to imply the impl's. The borrow checker compares their lifetimes.
fn written_clauses<'a>(
    scope: &mut Scope<'a>,
    types: &mut Inference,
    family: Family<'_>,
    clauses: &Bounds<'a>,
) -> Outcome<SmallVec<Fact>>
    requires ready { IsReady scope.old types.old }
    requires clauses { HasSubjects types.old.table clauses.now }
    ensures keeps { Declares scope.old scope.new types.old types.new }
    ensures has { IfOk result (AreFacts (items_of scope.old) types.new.table) }
{
    let mut facts = SmallVec::new();
    for &(subject, written) in clauses.as_slice() {
        let Bound::Trait {
            is_optional: false,
            lifetimes,
            path,
        } = written
        else {
            scope.assume_bound(types, subject, written)?;
            continue;
        };
        if !family.has_type() {
            facts.push(written_clause(scope, types, subject, path, lifetimes)?);
        }
    }
    Ok(facts)
}

fn written_clause<'a>(
    scope: &mut Scope<'a>,
    types: &mut Inference,
    subject: Subject<'a>,
    path: syntax::Path<'a>,
    lifetimes: List<'a, syntax::Ident<'a>>,
) -> Outcome<Fact>
    requires ready { IsReady scope.old types.old }
    requires subject { HasSubject types.old.table subject }
    ensures keeps { Declares scope.old scope.new types.old types.new }
    ensures has { IfOk result (IsFact (items_of scope.old) types.new.table) }
{
    let bound = scope.trait_bound(types, subject, path, Some(lifetimes))?;
    scope
        .exact_fact(types, bound)
        .ok_or((path.span(), Error::StricterThanTrait))
}

/// For any part but a witness.
pub(super) fn push_plain(part: Part, parts: &mut Vec<Part>)
    requires part { witness_of part ≡ None }
    requires plain { All (λ it. witness_of it ≡ None) parts.old }
    ensures { All (λ it. witness_of it ≡ None) parts.new }
{
    parts.push(part);
}
