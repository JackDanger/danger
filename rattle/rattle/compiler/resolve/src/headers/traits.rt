// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Traits.

ghost { from Rattle.resolve.specs.Presence use CanJoin };
ghost { from Rattle.resolve.specs.Scopes use Declares, IsOver, IsReady, items_of };
ghost { from Rattle.resolve.specs.Terms use AreBounds, HasSubjects, HasTrait };
ghost {
  from Rattle.types.specs.Closure.Closed use HasItsTraits, HasTraits, ParametersName, PartsName
};
ghost { from Rattle.types.specs.Fits use FitsGenerics };
ghost { from Rattle.types.specs.Closure.Mentions use witness_of };
ghost { from Rattle.types.specs.Ranges use Grows, HasParts };
ghost { from Rattle.types.specs.Table use Has };
ghost { from RattleLemmas.Quantifiers use All };
ghost { from RattleLemmas.Results use IfOk };

use super::families::{finish_first, finish_trait, push_plain, push_witnesses};
use crate::attributes::find;
use crate::collect::Declared;
use crate::definitions::supertraits::{any_outlives, check_routes, implied_count};
use crate::error::{Outcome, at};
use crate::headers::families::{bounds_name, check_plain_type};
use crate::headers::results::{hides_result, result_name};
use crate::headers::{constant_ids, member_ids, scope_of, why_taken};
use crate::scope::{Bounds, Generic, Scope, Subject, push_all, push_bounds};
use crate::terms::{TraitBound, trait_of};
use crate::{Definitions, Error};
use base::{ItemId, Name};
use limits::Limit;
use syntax::{Bound, ItemKind as Written};
use types::proved::Inference;
use types::{GhostMembers, Head, Item, LangItem, Part, Trait, Ty};

/// The trait with its parameters and associated types, which is enough to use it in a bound.
pub(crate) fn trait_outline<'a>(
    definitions: &'a Definitions,
    types: &mut Inference,
    entry: &Declared<'a>,
    written: syntax::Trait<'a>,
) -> Outcome<Item>
    requires { HasTraits definitions.now.items }
    ensures keeps { IfOk result (λ it. it.path.id ≡ entry.now.path.id) }
    ensures names { IfOk result (CanJoin definitions.now.items) }
{
    let (mut scope, _bounds, _own) = trait_scope(definitions, types, entry, written)?;
    scope.add_parameter(types, Generic::OwnWitness);
    let (table, generics, it) = trait_pieces(&scope, types, entry, written, &[])?;
    finish_first(definitions.items(), entry, table, generics, it)
}

pub(crate) fn trait_with_bounds<'a>(
    definitions: &'a Definitions,
    types: &mut Inference,
    entry: &Declared<'a>,
    written: syntax::Trait<'a>,
) -> Outcome<Item>
    requires given { HasTrait definitions.now.items entry.now.path.id }
    requires traits { HasTraits definitions.now.items }
    ensures keeps { IfOk result (λ it. it.path.id ≡ entry.now.path.id) }
    ensures names { IfOk result (HasItsTraits definitions.now.items) }
{
    let (mut scope, on_parameters, ty) = trait_scope(definitions, types, entry, written)?;
    scope.assume(
        types,
        TraitBound {
            trait_id: entry.path.id(),
            ty,
        },
    );
    let bounds = own_bounds(&mut scope, types, entry.path.id(), written, &on_parameters)?;
    check_supertraits(definitions, types, entry.path.id(), written, &bounds)?;
    trait_item(&scope, types, entry, written, &bounds)
}

fn own_bounds<'a>(
    scope: &mut Scope<'a>,
    types: &mut Inference,
    id: ItemId,
    written: syntax::Trait<'a>,
    on_parameters: &Bounds<'a>,
) -> Outcome<Vec<TraitBound>>
    requires ready { IsReady scope.old types.old }
    requires is_trait { HasTrait (items_of scope.old) id }
    requires has { HasSubjects types.old.table on_parameters.now }
    ensures keeps { Declares scope.old scope.new types.old types.new }
    ensures has { IfOk result (λ it. AreBounds (items_of scope.old) types.new.table it) }
{
    let witness = scope.open_trait(types, id);
    let pending = written_bounds(
        scope.definitions(),
        types,
        id,
        written,
        witness,
        on_parameters,
    );
    assume_parts(scope, types, written, pending)?;
    scope.finish_defaults(types, written.generics())?;
    Ok(scope.close_trait())
}

fn written_bounds<'a>(
    definitions: &'a Definitions,
    types: &mut Inference,
    id: ItemId,
    written: syntax::Trait<'a>,
    witness: Ty,
    on_parameters: &Bounds<'a>,
) -> Bounds<'a>
    requires is_trait { HasTrait definitions.now.items id }
    requires has { Has types.old.table witness × HasSubjects types.old.table on_parameters.now }
    ensures keeps { Grows types.old.table types.new.table }
    ensures has { HasSubjects types.new.table result }
{
    let mut pending = Bounds::new();
    push_bounds(
        Subject::Known(types.leaf(Head::Parameter(0))),
        written.supertraits(),
        &mut pending,
    );
    push_all(on_parameters, &mut pending);
    push_type_bounds(definitions, types, id, written, witness, &mut pending);
    pending
}

/// A supertrait has to be finished first, so that they form no cycle. A `dyn` lists them, so none can hold it.
fn check_supertraits(
    definitions: &Definitions,
    types: &Inference,
    id: ItemId,
    written: syntax::Trait<'_>,
    bounds: &[TraitBound],
) -> Outcome<()>
    requires { AreBounds definitions.now.items types.now.table bounds.now }
{
    let mut supertraits = Vec::new();
    for &bound in bounds {
        if types.head(types.child(bound.ty, 0)) == Head::Parameter(0) {
            if holds_dyn_of(types, bound.ty, id) {
                return Err((written.name().span(), Error::Unavailable));
            }
            let supertrait = bound.trait_id;
            at(
                written.name().span(),
                definitions.finished_trait(supertrait),
            )?;
            supertraits.push(supertrait);

            // The borrow checker follows every route to such a bound.
            if any_outlives(definitions.items(), vec![supertrait], None) {
                at(
                    written.name().span(),
                    check_routes(definitions.items(), supertrait),
                )?;
            }
        }
    }

    // The trait itself counts too.
    let most = definitions.items().limits().max_implied_bounds;
    if implied_count(definitions.items(), supertraits, most) >= most {
        return Err((written.name().span(), Error::Reached(Limit::ImpliedBounds)));
    }
    Ok(())
}

fn holds_dyn_of(types: &Inference, bound: Ty, id: ItemId) -> bool
    requires { Has types.now.table bound }
{
    let table = types.table();
    table.any_part(bound, |part| trait_of(table.head_at(part)) == Some(id))
}

fn trait_item<'a>(
    scope: &Scope<'a>,
    types: &Inference,
    entry: &Declared<'a>,
    written: syntax::Trait<'a>,
    bounds: &[TraitBound],
) -> Outcome<Item>
    requires ready { IsReady scope.now types.now }
    requires bounds { AreBounds (items_of scope.now) types.now.table bounds.now }
    ensures id { IfOk result (λ it. it.path.id ≡ entry.now.path.id) }
    ensures names { IfOk result (HasItsTraits (items_of scope.now)) }
{
    let (table, generics, it) = trait_pieces(scope, types, entry, written, bounds)?;
    finish_trait(scope.items(), entry, table, generics, it)
}

/// The bounds of each associated type that has no parameters. `witness` is the trait's own.
fn push_type_bounds<'a>(
    definitions: &Definitions,
    types: &mut Inference,
    id: ItemId,
    written: syntax::Trait<'a>,
    witness: Ty,
    pending: &mut Bounds<'a>,
)
    requires is_trait { HasTrait definitions.now.items id }
    requires has { Has types.old.table witness }
    requires pending { HasSubjects types.old.table pending.old }
    ensures grows { Grows types.old.table types.new.table }
    ensures pending { HasSubjects types.new.table pending.new }
{
    for index in 0..written.members().len() {
        if let Written::TypeAlias {
            name,
            generics,
            bounds,
            ..
        } = written.members().element(index).kind()
            && generics.is_empty()
            && let Some(part) = definitions.part_named(id, name.as_str())
        {
            push_bounds(
                Subject::Known(types.make(Head::Part(part), &[], &[witness])),
                bounds,
                pending,
            );
        }
    }
}

/// The written bounds, and then the implicit ones.
fn assume_parts<'a>(
    scope: &mut Scope<'a>,
    types: &mut Inference,
    written: syntax::Trait<'a>,
    pending: Bounds<'a>,
) -> Outcome<()>
    requires ready { IsReady scope.old types.old }
    requires pending { HasSubjects types.old.table pending }
    ensures { Declares scope.old scope.new types.old types.new }
{
    let bounds = scope.without_relaxed_types(types, pending);
    scope.assume_all(types, bounds)?;
    at(written.name().span(), scope.assume_drops(types))?;
    scope.assume_clones(types);
    at(written.name().span(), scope.assume_drops_in_parts(types))?;
    if has_code(written) {
        let own = types.leaf(Head::Parameter(0));
        at(written.name().span(), scope.assume_open_drops(types, own))?;
    }
    Ok(())
}

fn has_code(written: syntax::Trait<'_>) -> bool {
    for index in 0..written.members().len() {
        if let Written::Function(function) = written.members().element(index).kind()
            && function.body().is_some()
        {
            return true;
        }
    }
    false
}

/// `trait_with_bounds` fails for such a trait.
pub(crate) fn has_unfinished_supertrait<'a>(
    definitions: &'a Definitions,
    entry: &Declared<'a>,
    written: syntax::Trait<'a>,
) -> bool
    requires { HasTraits definitions.now.items }
{
    let mut scope = scope_of(definitions, entry);
    for index in 0..written.supertraits().len() {
        if let Bound::Trait { path, .. } = written.supertraits().element(index)
            && let Ok(supertrait) = scope.trait_named(path)
            && supertrait.id() != entry.path.id()
            && definitions.check_finished(supertrait.id()).is_err()
        {
            return true;
        }
    }
    false
}

fn trait_scope<'a>(
    definitions: &'a Definitions,
    types: &mut Inference,
    entry: &Declared<'a>,
    written: syntax::Trait<'a>,
) -> Outcome<(Scope<'a>, Bounds<'a>, Ty)>
    requires { HasTraits definitions.now.items }
    ensures keeps { Grows types.old.table types.new.table }
    ensures has {
        IfOk result (λ it.
          IsOver definitions.now.items it.0 types.new
          × HasSubjects types.new.table it.1
          × Has types.new.table it.2)
    }
{
    let mut scope = scope_of(definitions, entry);
    let self_ty = scope.add_parameter(types, Generic::Type("Self"));
    scope.set_self(types, self_ty);
    scope.relax_self();
    let bounds = scope.declare(types, written.generics(), Some(written.predicates()))?;

    let own = scope.own_arguments(types);
    let implements = own.make(
        types,
        Head::Bound {
            trait_id: entry.path.id(),
            binds: 0,
            has_self: true,
        },
    );
    Ok((scope, bounds, implements))
}

fn trait_pieces<'a>(
    scope: &Scope<'a>,
    types: &Inference,
    entry: &Declared<'a>,
    written: syntax::Trait<'a>,
    bounds: &[TraitBound],
) -> Outcome<(types::Interner, types::Generics, Trait)>
    requires ready { IsReady scope.now types.now }
    requires bounds { AreBounds (items_of scope.now) types.now.table bounds.now }
    ensures fits {
        IfOk result (λ it. FitsGenerics it.0.table it.1 × HasParts it.0.table it.2.parts)
    }
    ensures names {
        IfOk result (λ it.
          ParametersName (items_of scope.now) it.0.table it.1.parameters
          × PartsName (items_of scope.now) it.0.table it.2.parts)
    }
{
    let mut parts = vec![Part::Type(Name::new("Self"))];
    let mut names = Vec::new();
    for index in 0..written.members().len() {
        push_type(
            entry.path.id(),
            written.members().element(index),
            &mut parts,
            &mut names,
        )?;
    }
    push_results(entry.path.id(), written, &mut parts);

    let inner_bounds = scope.inner_bounds(types, parts.len(), bounds);
    let (mut table, generics) = scope.export(types);
    push_witnesses(scope.items(), types, bounds, &mut table, &mut parts);

    let is_marker = matches!(
        super::lang::of(entry.item)?,
        Some(
            LangItem::Copy
                | LangItem::Send
                | LangItem::Sync
                | LangItem::Unpin
                | LangItem::FnPtr
                | LangItem::DynDrop
                | LangItem::Unconditional
                | LangItem::Owns
                | LangItem::Model
                | LangItem::SimdElement
                | LangItem::SupportedLaneCount
        )
    );
    let constants = if scope.settings().constants_as_methods {
        Vec::new()
    } else {
        constant_ids(entry.path.id(), written.members())
    };
    let final_methods = final_methods(entry.path.id(), written);
    let mut methods = member_ids(entry.path.id(), written.members())?;
    methods.retain(|id| !constants.contains(id) && !final_methods.contains(id));

    let mut declared = Trait::new(is_marker, entry.item.is_unsafe(), parts, methods, constants);
    let ghosts = ghost_members(written, is_default_in_dyn(entry.item)?);
    declared.set_ghosts(ghosts, has_contracts(written));
    declared.set_final_methods(final_methods);
    declared.set_inner_bounds(inner_bounds);
    Ok((table, generics, declared))
}

fn is_default_in_dyn(item: syntax::Item<'_>) -> Outcome<bool> {
    let Some(attribute) = find(item.attributes(), "default_in_dyn") else {
        return Ok(false);
    };
    // An unsafe trait's members are part of the types that it bounds.
    if item.is_unsafe() {
        return Err((attribute.name().span(), Error::MisplacedAttribute));
    }
    Ok(true)
}

/// Adds a member's parts, if it is an associated type.
fn push_type<'a>(
    trait_id: ItemId,
    member: syntax::Item<'a>,
    parts: &mut Vec<Part>,
    names: &mut Vec<&'a str>,
) -> Outcome<()>
    requires { All (λ it. witness_of it ≡ None) parts.old }
    ensures { All (λ it. witness_of it ≡ None) parts.new }
{
    let Written::TypeAlias {
        name,
        generics,
        ty,
        ..
    } = member.kind()
    else {
        return Ok(());
    };
    check_plain_type(member)?;

    let (plain, family) = (
        Part::Type(Name::new(name.as_str())),
        Part::Family(trait_id.child(name.as_str())),
    );
    match ty {
        _ if parts.contains(&plain) || parts.contains(&family) => {
            return Err((name.span(), why_taken(names.as_slice(), name.as_str())));
        }
        Some(default) => return Err((default.span(), Error::MisplacedItem)),
        None if generics.is_empty() => push_plain(plain, parts),
        None => {
            push_plain(family, parts);
            push_plain(
                Part::Family(trait_id.child(&bounds_name(name.as_str()))),
                parts,
            );
        }
    }
    names.push(name.as_str());
    Ok(())
}

/// These follow the written types.
fn push_results(trait_id: ItemId, written: syntax::Trait<'_>, parts: &mut Vec<Part>)
    requires { All (λ it. witness_of it ≡ None) parts.old }
    ensures { All (λ it. witness_of it ≡ None) parts.new }
{
    for index in 0..written.members().len() {
        if let Some(name) = result_name(written.members().element(index)) {
            push_plain(Part::Family(trait_id.child(&name)), parts);
            push_plain(Part::Family(trait_id.child(&bounds_name(&name))), parts);
        }
    }
}

fn final_methods(trait_id: ItemId, written: syntax::Trait<'_>) -> Vec<ItemId> {
    let mut ids = Vec::new();
    for index in 0..written.members().len() {
        let member = written.members().element(index);
        if let Written::Function(function) = member.kind()
            && (member.is_final() || function.body().is_some() && hides_result(member))
        {
            ids.push(trait_id.child(function.name().as_str()));
        }
    }
    ids
}

fn has_contracts(written: syntax::Trait<'_>) -> bool {
    for index in 0..written.members().len() {
        match written.members().element(index).kind() {
            Written::Ghost { .. } => return true,
            Written::Function(function) if function.clauses().len() > 0 => return true,
            _ => {}
        }
    }
    false
}

/// With `is_fixed`, a `dyn` can't choose a member that has a default.
fn ghost_members(written: syntax::Trait<'_>, is_fixed: bool) -> GhostMembers {
    let mut found = GhostMembers::Absent;
    for index in 0..written.members().len() {
        match written.members().element(index).kind() {
            Written::Ghost { value: None, .. } => return GhostMembers::SomeLackDefaults,
            Written::Ghost { .. } if !is_fixed => found = GhostMembers::AllHaveDefaults,
            _ => {}
        }
    }
    found
}
