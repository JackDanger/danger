// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Futures, whose users know only which traits they have.
//!
//! The record `X-Hidden` has all that such a type hides, and each definition that mentions the type takes
//! one as an instance. The proof of the function that returns the type picks it, and every other proof
//! holds for any.
//!
//! | Field | What it is |
//! |---|---|
//! | `Value`, `read` | As for a struct. |
//! | `arguments` | What its `Name` carries. Unlike a struct's, this may depend on its bounds' members. |
//! | `definition` | What it owns, given those. |
//! | `Future`, `Drop` | The members of its impl. |
//! | `earns` | If a future has a rule for `Send`, that its definition keeps to that. |

use crate::callable::declared_method;
use crate::data::is_among;
use crate::data::rules::futures::future_needs;
use crate::names::{
    Library, Named, apply_all, block_of, is_of_closure, list, logic, part_name, quote_id,
};
use crate::scope::implicit::{levels_number, quote_written_level};
use crate::scope::{Scope, Sort};
use crate::stating::{Stated, Written};
use crate::terms::{Selection, Terms, apply_named};
use crate::traits::generic_methods::is_generic_method;
use crate::{Error, Feature, Summaries, Summary};
use antt::{SubtermsMut, Term};
use base::{ItemId, Name, checked};
use types::{
    DataRef, FAMILY_TYPE, FunctionRef, Head, HeadRef, ItemKind, ItemRef, Items, KindRef, Level,
    Origin, OwnerRef, TraitImplRef,
};

/// The position of that field in a future's record.
const DEFINITION: usize = 3;

/// How far a description follows bounds for a pick.
const LONGEST_PATH: usize = 4;

pub fn is_opaque(items: &Items, id: ItemId) -> bool {
    match items.find(id).map(|item| item.kind()) {
        Some(ItemKind::Type(definition)) => matches!(definition.origin(), Origin::Coroutine(_)),
        _ => false,
    }
}

/// Whether an item depends on what an impl's method returns, in a way that can't be stated.
pub(crate) fn misuses_impl_result(item: ItemRef<'_>) -> bool {
    let may_depend = match item.kind() {
        KindRef::Type(_) => is_of_closure(item.path()) || is_opaque(item.items().get(), item.id()),
        KindRef::Trait(_) => false,
        _ => true,
    };
    for result in item.impl_results() {
        if !may_depend || !result.item().generics().levels().is_empty() {
            return true;
        }
    }
    false
}

/// Whether the type has a generic variable that its description can't pass to its pick.
pub(crate) fn has_unpicked_slot(opaque: DataRef<'_>) -> Result<bool, Error> {
    let (scope, mut other) = (Scope::new(opaque.item())?, Scope::new(opaque.item())?);
    for slot in scope.slots() {
        match slot.sort {
            Sort::Family | Sort::FamilyWitness | Sort::FamilyMembers => return Ok(true),
            Sort::Unconditional if opaque.is_impl_result() => return Ok(true),
            Sort::ByLifetimes
                if opaque.is_impl_result() && !is_near_family(&mut other, &slot.path)? => {
                return Ok(true);
            }
            _ => {}
        }
    }
    Ok(false)
}

/// Whether this leads to a generic associated type's own type, past a few bounds and no other such type.
fn is_near_family(scope: &mut Scope<'_>, path: &[u32]) -> Result<bool, Error> {
    let Some((&FAMILY_TYPE, to_family)) = path.split_last() else {
        return Ok(false);
    };
    let own = scope.own();
    let Some((&first, parts)) = to_family.split_first() else {
        return Ok(false);
    };
    let mut witness = own.value(first as usize)?;
    for &index in parts {
        if scope.is_family(&witness) {
            return Ok(false);
        }
        witness = scope.part(&witness, index)?;
    }
    Ok(to_family.len() <= LONGEST_PATH && scope.is_family(&witness))
}

/// The future that an item is or belongs to, as its `async fn`, one of its impls, or a method of those.
pub fn opaque_type_of<'a>(item: ItemRef<'a>) -> Option<DataRef<'a>> {
    if let KindRef::Function(function) = item.kind()
        && let Some(future) = function.future()
    {
        return Some(future.ty);
    }
    Some(async_function_of(item)?.future()?.ty)
}

/// For a future's type, its impls and their methods.
pub(crate) fn async_function_of<'a>(item: ItemRef<'a>) -> Option<FunctionRef<'a>> {
    let future = match item.kind() {
        KindRef::Type(it) => it,
        KindRef::Impl(it) if let HeadRef::Named(ty) = it.self_ty().head_ref() => ty,
        _ => self_type_of(item)?,
    };
    let Origin::Coroutine(id) = future.get().origin() else {
        return None;
    };
    match item.items().find(id)?.kind() {
        KindRef::Function(function) => Some(function),
        _ => None,
    }
}

/// The opaque type that an item is or is a method of, and those that its header mentions.
pub fn opaque_types_in<'a>(item: ItemRef<'a>) -> Vec<DataRef<'a>> {
    let (items, mut found) = (item.items().get(), Vec::new());
    if let KindRef::Type(it) = &item.kind()
        && is_opaque(items, it.id())
    {
        found.push(*it);
    }

    // A method's signature need not mention `Self`.
    if let Some(ty) = self_type_of(item)
        && is_opaque(items, ty.id())
    {
        found.push(ty);
    }

    for ty in item.types() {
        if let HeadRef::Named(it) = &ty.head_ref()
            && is_opaque(items, it.id())
            && !is_among(*it, &found)
        {
            found.push(*it);
        }
    }
    found
}

/// For a function in an impl on a struct or an enum.
fn self_type_of<'a>(item: ItemRef<'a>) -> Option<DataRef<'a>> {
    let KindRef::Function(function) = item.kind() else {
        return None;
    };
    let OwnerRef::Impl(owner) = function.owner() else {
        return None;
    };
    let HeadRef::Named(ty) = owner.self_ty().head_ref() else {
        return None;
    };
    Some(ty)
}

pub fn is_future(ty: DataRef<'_>) -> bool {
    matches!(ty.get().origin(), Origin::Coroutine(_))
}

/// The logic's `TypeRule` for a future that has one, and its proof. Both come from its pick.
pub fn future_rule(summaries: &Summaries, future: DataRef<'_>) -> Option<(Term, Term)> {
    let rule = about_rule(summaries, future, "future_rule_item")?;
    Some((
        rule.apply(hidden(future, "definition")),
        hidden(future, "earns"),
    ))
}

fn about_rule(summaries: &Summaries, opaque: DataRef<'_>, head: &str) -> Option<Term> {
    if !is_future(opaque) {
        return None;
    }
    let needs = future_needs(summaries, opaque.id())?;
    Some(logic(head).apply(instance_id(opaque.item())).apply(needs))
}

/// `X-Hidden`
pub fn hidden_record(opaque: DataRef<'_>) -> Term {
    Library::Contracts.cite(opaque.item(), "Hidden")
}

/// `⦃X-Hidden⦄ → ty`, which binds no variable, for each list of levels at which the item has the type.
fn for_any_hidden(item: ItemRef<'_>, opaque: DataRef<'_>, mut ty: Term) -> Term {
    let count = checked::to_u32(opaque.item().generics().levels().len());
    let mut lists = Vec::new();
    if !opaque_type_of(item).is_some_and(|own| own.id() == opaque.id()) {
        for mention in item.types() {
            let levels: Vec<Level> = (0..count).map(|index| mention.level(index)).collect();
            if mention.head() == Head::Named(opaque.id()) && !lists.contains(&levels) {
                lists.push(levels);
            }
        }
    }
    if lists.is_empty() {
        lists.push(Vec::new());
    }

    for levels in lists {
        let written = levels.into_iter().map(quote_written_level).collect();
        let record = hidden_record(opaque).at_levels(written);
        ty = Term::InstancePi(Name::new(""), Box::new(record), Box::new(ty));
    }
    ty
}

/// [`opaque_types_in`], and those that the item mentions only through impls.
pub fn opaque_types_under<'a>(summaries: &Summaries, item: ItemRef<'a>) -> Vec<DataRef<'a>> {
    let is_apart =
        matches!(item.kind(), KindRef::Function(it) if is_apart_from_impl(summaries, it));
    opaque_types_reached(item, is_apart)
}

/// Whether a method's statement doesn't cite its impl, so that a future's pick which rests on it needs no
/// other's. An `async` method has no clause, and a method beside one may have none either.
pub(crate) fn is_apart_from_impl(summaries: &Summaries, function: FunctionRef<'_>) -> bool {
    if function.get().is_async() {
        return true;
    }
    let item = function.item();
    if item.impl_results().len() == item.impl_results_in_header().len()
        || function.is_of_closure()
        || item.get().constant().is_some()
        || is_generic_method(function)
    {
        return false;
    }
    let says_nothing = |id| summaries.required(id).is_ok_and(Summary::has_no_clause);
    says_nothing(function.id()) && declared_method(function).is_some_and(says_nothing)
}

pub(crate) fn opaque_types_reached<'a>(item: ItemRef<'a>, is_apart: bool) -> Vec<DataRef<'a>> {
    let results = if is_apart {
        item.impl_results_in_header()
    } else {
        item.impl_results()
    };

    let mut found = opaque_types_in(item);
    for result in results {
        if !is_among(result, &found) {
            found.push(result);
        }
    }
    found
}

/// The full type of one of an item's definitions, where `under` is what the item mentions.
pub(crate) fn with_hidden<'a>(
    item: ItemRef<'a>,
    under: Vec<DataRef<'a>>,
    part: &str,
    mut ty: Term,
) -> Term {
    // A pick may cite its function's other parts.
    let own = opaque_type_of(item).map(|it| it.id());
    for opaque in under {
        let is_returned_here = opaque.get().body() == Some(item.id());
        let is_mentioned = if is_returned_here {
            part.starts_with("ensures") || part == "contract"
        } else if part.starts_with("Ghosts")
            && (opaque.is_impl_result() || !is_of_closure(item.path()))
        {
            // The function's closures cite these, and may be a part of the pick.
            own == Some(opaque.id()) && !is_returned_here
        } else if part == "Generics" {
            // A generic method's own bounds may be on `Self`.
            matches!(item.kind(), KindRef::Function(it) if is_generic_method(it))
        } else {
            !["Hidden", "threads-rule"].contains(&part)
        };
        if is_mentioned {
            ty = for_any_hidden(item, opaque, ty);
        }
    }
    ty
}

pub(crate) fn state_type(
    written: &Written<'_>,
    opaque: DataRef<'_>,
    impls: &[TraitImplRef<'_>],
    stated: &mut Stated,
) -> Result<(), Error> {
    if block_of(opaque.item().path()).is_some()
        && impls
            .iter()
            .any(|it| opaque_types_in(it.implementation.item()).len() > 1)
    {
        return Err(Error::Unsupported(Feature::BlockGivesOpaque));
    }

    let mut terms = Terms::new(written.item)?;
    let mut fields = hidden_fields(opaque, impls)?;
    if let Some(rule) = about_rule(written.summaries, opaque, "future_rule")
        && let Some(earns) = about_rule(written.summaries, opaque, "FutureEarns")
    {
        fields.push("earns", earns.apply(Term::Local(DEFINITION)));
        written.define(
            stated,
            Library::Contracts,
            "threads-rule",
            Named::new(),
            logic("StatedRule"),
            rule,
        );
    }

    let fields = Term::Declared(Box::new(fields.into_fields()));
    written.define(
        stated,
        Library::Contracts,
        "Hidden",
        Named::new(),
        Term::UniverseAboveLevel(1),
        fields,
    );

    let ty = terms
        .bind(Selection::Values, 0)?
        .into_pis(Term::Universe(0));
    written.define(
        stated,
        Library::Contracts,
        "Value",
        Named::new(),
        ty,
        hidden(opaque, "Value"),
    );

    let reader = reader_type(&mut terms, hidden(opaque, "Value"), 0)?;
    written.define(
        stated,
        Library::Contracts,
        "read",
        Named::new(),
        reader,
        hidden(opaque, "read"),
    );

    let ownership = logic("ownership")
        .apply(instance_id(opaque.item()))
        .apply(hidden(opaque, "definition"));
    written.define(
        stated,
        Library::Contracts,
        "ownership",
        Named::new(),
        logic("Use"),
        ownership,
    );

    let binders = under_declarations(&mut terms, Selection::All, 0)?;
    let source = source_type(&mut terms, opaque, binders.len())?;
    written.define(
        stated,
        Library::Contracts,
        "source",
        binders,
        logic("SourceType"),
        source,
    );

    // The same as its function mentions it, which rebuilds each type that takes lifetimes.
    let binders = under_declarations(&mut terms, Selection::All, 0)?;
    let source = Library::Contracts.cite(written.item, "source");
    let own = at_own(&mut terms, source.apply(Term::Local(0)), Selection::All)?;
    written.define(
        stated,
        Library::Contracts,
        "own-source",
        binders,
        logic("SourceType"),
        own,
    );
    Ok(())
}

pub(crate) fn state_impl(
    written: &Written<'_>,
    it: TraitImplRef<'_>,
    opaque: DataRef<'_>,
    stated: &mut Stated,
) -> Result<(), Error> {
    let mut terms = Terms::new(it.implementation.item())?;
    let own = terms.scope.own();
    let witness = terms.scope.witness_of(it, own);
    let (of, _) = terms.scope.bound_of(&witness)?;
    if of.get().is_marker() {
        return Ok(());
    }

    let ty = terms
        .bind(Selection::Plain, 0)?
        .into_pis(terms.cite_trait(&witness, "Members")?);
    let members = hidden(opaque, field_for(written.item));
    written.define(
        stated,
        Library::Contracts,
        "members",
        Named::new(),
        ty,
        members,
    );

    Ok(())
}

/// The field that has an impl's members is named after its trait.
fn field_for<'a>(owner: ItemRef<'a>) -> &'a str {
    match owner.name() {
        "impl-Future" => "Future",
        _ => "Drop",
    }
}

/// A field of the instance that is in scope.
fn hidden(opaque: DataRef<'_>, field: &str) -> Term {
    Term::project(logic("the").apply(hidden_record(opaque)), field)
}

/// Each field is a variable of the later ones, so `Value` is variable 0.
fn hidden_fields(opaque: DataRef<'_>, impls: &[TraitImplRef<'_>]) -> Result<Named, Error> {
    let mut terms = Terms::new(opaque.item())?;
    let mut fields = Named::new().with(
        "Value",
        terms
            .bind(Selection::Values, 0)?
            .into_pis(Term::Universe(0)),
    );

    fields.push("read", reader_type(&mut terms, Term::Local(0), 1)?);

    let binders = under_declarations(&mut terms, Selection::All, fields.len())?;
    fields.push("arguments", binders.into_pis(logic("Name")));
    fields.push("definition", logic("Ownership"));

    let mut earlier = vec![(part_name(opaque.item().path(), "Value"), 0)];
    for it in impls {
        earlier.push((
            part_name(it.implementation.item().path(), "members"),
            fields.len(),
        ));
        add_members(
            &mut Terms::new(it.implementation.item())?,
            *it,
            &earlier,
            &mut fields,
        )?;
    }
    Ok(fields)
}

/// `depth` is how many variables are in scope.
fn reader_type(terms: &mut Terms<'_>, value: Term, depth: usize) -> Result<Term, Error> {
    let mut binders = under_declarations(terms, Selection::Values, depth)?.with("_", logic("Ends"));
    for parameter in type_slots(terms) {
        binders.push("_", logic("Reader").apply(parameter));
    }
    Ok(binders.into_pis(logic("Reader").apply(at_own(terms, value, Selection::Values)?)))
}

/// Adds the field for the impl whose scope this is.
fn add_members<'a>(
    terms: &mut Terms<'a>,
    it: TraitImplRef<'a>,
    earlier: &[(String, usize)],
    fields: &mut Named,
) -> Result<(), Error> {
    let binders = terms.bind(Selection::Plain, fields.len())?;
    let own = terms.scope.own();
    let witness = terms.scope.witness_of(it, own);
    let (of, at) = terms.scope.bound_of(&witness)?;
    let implemented = of.item();
    let field = field_for(terms.item);

    // A trait's first slot is `Self`, and its last is the members.
    let mut slots = terms.instantiate(implemented, &at, Selection::Plain)?;
    slots.pop();
    let others = slots
        .into_iter()
        .skip(1)
        .map(|(_, term)| by_fields(term, earlier))
        .collect();

    let members = Library::Contracts.cite(implemented.path(), "Members");
    let members = crate::at_levels(members, &at.levels).apply(at_own(
        terms,
        Term::Local(0),
        Selection::Values,
    )?);
    fields.push(field, binders.into_pis(apply_all(members, others)));

    Ok(())
}

fn position_among(term: &Term, earlier: &[(String, usize)]) -> Option<usize> {
    let name = match term {
        Term::Global(_, name) => name,
        Term::GlobalAt(_, name, _) => name,
        _ => return None,
    };
    for (other, position) in earlier {
        if other.as_str() == name.as_str() {
            return Some(*position);
        }
    }
    None
}

/// Inside the record, these of the type's definitions are its earlier fields, such as a supertrait's members.
fn by_fields(mut term: Term, earlier: &[(String, usize)]) -> Term {
    let mut subterms = SubtermsMut::of(&mut term);
    while let Some(subterm) = subterms.next() {
        match subterm {
            Term::Apply(..) | Term::Pi(..) | Term::Project(..) => subterms.enter(subterm),
            _ => {
                if let Some(position) = position_among(&*subterm, earlier) {
                    *subterm = Term::Local(position);
                }
            }
        }
    }
    drop(subterms);
    term
}

/// The id of what it owns, at its own levels.
pub fn instance_id(ty: ItemRef<'_>) -> Term {
    logic("instance_id")
        .apply(quote_id(ty.id()))
        .apply(levels_number(ty))
}

/// `depth` is how many variables are in scope.
fn source_type<'a>(
    terms: &mut Terms<'a>,
    opaque: DataRef<'a>,
    depth: usize,
) -> Result<Term, Error> {
    let arguments = at_own(
        terms,
        hidden(opaque, "arguments").apply(Term::Local(0)),
        Selection::All,
    )?;
    let generic_args = terms.generic_args(&terms.scope.own())?;
    let mut parameters = Vec::new();
    for slot in type_slots(terms) {
        parameters.push(Term::project(slot, "name"));
    }
    let name = logic("opaque_name")
        .apply(quote_id(opaque.id()))
        .apply(levels_number(opaque.item()))
        .apply(generic_args)
        .apply(list(parameters))
        .apply(arguments);

    let mut reader = at_own(
        terms,
        hidden(opaque, "read").apply(Term::Local(0)),
        Selection::Values,
    )?
    .apply(Term::Local(depth));
    for parameter in type_slots(terms) {
        reader = reader.apply(Term::project(parameter, "decode").apply(Term::Local(depth)));
    }

    let value = at_own(terms, hidden(opaque, "Value"), Selection::Values)?;
    Ok(
        Named::new()
            .with("name", name)
            .with("Value", value)
            .with("decode", Term::lambda("the-ends", reader))
            .into_record(),
    )
}

/// Binds the program's `Declarations` as the variable `first`, and then the selected slots.
fn under_declarations(
    terms: &mut Terms<'_>,
    selection: Selection,
    first: usize,
) -> Result<Named, Error> {
    Ok(
        Named::new()
            .with("the-declarations", logic("Declarations"))
            .then(terms.bind(selection, first.saturating_add(1))?),
    )
}

/// Applies a function to the selected slots.
fn at_own(terms: &mut Terms<'_>, function: Term, selection: Selection) -> Result<Term, Error> {
    Ok(apply_named(
        function,
        terms.instantiate(terms.item, &terms.scope.own(), selection)?,
    ))
}

fn type_slots(terms: &Terms<'_>) -> Vec<Term> {
    let mut found = Vec::new();
    for slot in terms.scope.slots() {
        if slot.sort == Sort::Type {
            found.push(terms.variable(slot));
        }
    }
    found
}
