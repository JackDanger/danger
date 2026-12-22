// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

ghost { from Rattle.resolve.specs.Arities use HasArities, slots_at };
ghost { from Rattle.resolve.specs.Presence use Replaces };
ghost { from Rattle.types.specs.Closure.Closed use HasTraits };
ghost { from Rattle.types.specs.Fits use IsVersion };
ghost { from Rattle.types.specs.Table use Has };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Results use IfOk };

use super::arity::{check_arities, data_item, definition_in, open};
use crate::attributes::find;
use crate::{Definitions, Error};
use base::{ItemId, Name};
use syntax::{GenericKind, ItemKind};
use types::{
    Definition, DropUse, GhostParameter, Head, Item, Items, LangItem, Lifetime, Parameter,
    ProofView, Table, Ty,
};
use walk::Seen;

/// Records in a type's definition what a written impl of a lang trait says about it.
pub(crate) fn with_impl(
    definitions: &Definitions,
    lang: LangItem,
    header: &Item,
    written: syntax::Item<'_>,
) -> Result<Option<Item>, Error>
    requires { HasTraits definitions.now.items }
    ensures { IfOk result (λ it. IfSome it (Replaces definitions.now.items)) }
{
    check_arities(definitions, header)?;
    let (types::ItemKind::Impl(it), table) = (header.kind(), header.own_table()) else {
        return Ok(None);
    };
    Ok(with_impl_for(
        definitions.items(),
        lang,
        header,
        table,
        it.self_ty(),
        written,
    ))
}

fn with_impl_for(
    items: &Items,
    lang: LangItem,
    header: &Item,
    table: &Table,
    self_ty: Ty,
    written: syntax::Item<'_>,
) -> Option<Item>
    requires traits { HasTraits items.now }
    requires header { HasArities items.now header.now }
    requires table { table.now ≡ header.now.table }
    requires has { Has table.now self_ty }
    ensures { IfSome result (Replaces items.now) }
{
    let (head, _lifetimes, _parts) = open(header, self_ty);
    let Head::Named(id) = head else {
        return None;
    };
    if !items.has(id, types::Sort::Data) {
        return None;
    }

    let before = data_item(items, id);
    let mut item = before.draft();
    note_written_impl(
        &mut item,
        definition_in(before),
        lang,
        items,
        header,
        table,
        self_ty,
        written,
    );
    Some(before.edited(item))
}

fn note_written_impl(
    item: &mut types::Draft,
    before: &Definition,
    lang: LangItem,
    items: &Items,
    header: &Item,
    table: &Table,
    self_ty: Ty,
    written: syntax::Item<'_>,
)
    requires traits { HasTraits items.now }
    requires has { Has table.now self_ty }
    requires slots { length before.now.drop_uses ≡ slots_at table.now self_ty }
    ensures { IsVersion item.old.header item.new.header }
{
    if lang == LangItem::Drop {
        let is_destructor = has_a_body(written) || before.rust_path().is_some();
        let uses = written_drop_uses(
            before.drop_uses(),
            items,
            header,
            table,
            self_ty,
            written,
            is_destructor,
        );
        item.set_drop(true, uses);
        if is_destructor {
            item.note_destructor();
        }
        return;
    }

    let view = match lang {
        LangItem::Model => ProofView::Modeled,
        LangItem::Owns => ProofView::Custom,
        _ => return,
    };

    let view = before.proof_view().max(view);
    item.set_proof_view(view);
    if lang == LangItem::Owns
        && let Head::Named(id) = table.head_at(self_ty)
    {
        item.set_ghost_parameters(ghost_parameters(id, written));
    }
    if lang == LangItem::Model && has_member(written, "given") {
        item.take_given();
    }
    if lang == LangItem::Owns && has_member(written, "keeps_invariants") {
        item.keep_invariants();
    }
}

fn has_member(item: syntax::Item<'_>, wanted: &str) -> bool {
    let ItemKind::Impl(written) = item.kind() else {
        return false;
    };
    for index in 0..written.members().len() {
        if matches!(written.members().element(index).kind(), ItemKind::Ghost { name, .. } if name.as_str() == wanted)
        {
            return true;
        }
    }
    false
}

/// Unless its `drop` is plainly written with none, as a macro's call may stand for it.
fn has_a_body(item: syntax::Item<'_>) -> bool {
    let ItemKind::Impl(written) = item.kind() else {
        return false;
    };
    for index in 0..written.members().len() {
        if matches!(written.members().element(index).kind(), ItemKind::Function(it) if it.body().is_none())
        {
            return false;
        }
    }
    true
}

fn ghost_parameters(ty: ItemId, item: syntax::Item<'_>) -> Vec<GhostParameter> {
    let mut found = Vec::new();
    let ItemKind::Impl(written) = item.kind() else {
        return found;
    };
    for index in 0..written.members().len() {
        if let ItemKind::Ghost {
            name,
            ty: Some(_),
            value: None,
            ..
        } = written.members().element(index).kind()
        {
            found.push((ty, Name::new(name.as_str())));
        }
    }
    found
}

/// For each of an impl's named lifetimes, or else each of its other parameters, whether it is marked
/// `#[may_dangle]`.
fn may_dangle(item: syntax::Item<'_>, of_lifetimes: bool) -> Vec<bool> {
    let mut marked = Vec::new();
    let ItemKind::Impl(written) = item.kind() else {
        return marked;
    };

    for index in 0..written.generics().len() {
        let generic = written.generics().element(index);
        if !matches!(generic.kind(), GenericKind::Level)
            && matches!(generic.kind(), GenericKind::Lifetime { .. }) == of_lifetimes
        {
            marked.push(find(generic.attributes(), "may_dangle").is_some());
        }
    }
    marked
}

/// Takes the mark off whatever these types name.
fn unmark_all(header: &Item, types: &[Ty], lifetimes: &mut Vec<bool>, parameters: &mut Vec<bool>) {
    let (table, mut pending, mut seen) = (header.table(), types.to_vec(), Seen::new());
    while let Some(ty) = pending.pop() {
        if !table.has(ty) || !seen.is_new(ty) {
            continue;
        }
        unmark_lifetimes(lifetimes, table.lifetimes_at(ty));
        pending.extend_from_slice(named_parts(table, ty));

        if let Head::Parameter(index) = table.head_at(ty) {
            unmark(parameters, index);
            // An associated type may hold whatever its bound names.
            if let Some(bound) = bound_at(header, index as usize)
                && table.has(bound)
            {
                pending.push(bound);
                pending.extend_from_slice(table.children_at(bound));
            }
        }
    }
}

/// A bound doesn't count as naming the parameter that it is on, since a drop can't call the methods of a marked one.
fn named_parts(table: &Table, ty: Ty) -> &[Ty]
    requires { Has table.now ty }
{
    match (table.head_at(ty), table.children_at(ty)) {
        (Head::Bound { has_self: true, .. }, [subject, rest @ ..])
            if table.has(*subject) && matches!(table.head_at(*subject), Head::Parameter(_)) => rest,
        (_, all) => all,
    }
}

/// The bounds with associated types. A destructor may read what one names, whatever its mark, since under
/// `V: Visit<Item = T>` the methods of a live `V` take a `T`. A supertrait may hide that binding.
fn bounds_with_types(items: &Items, header: &Item) -> Vec<Ty>
    requires { HasTraits items.now }
{
    let (table, mut found) = (header.table(), Vec::new());
    for index in 0..header.generics().parameters().len() {
        if let Some(bound) = bound_at(header, index)
            && table.has(bound)
            && let Head::Bound { trait_id, .. } = table.head_at(bound)
            && items.has(trait_id, types::Sort::Trait)
            && traits::has_types(items, trait_id)
        {
            found.push(bound);
        }
    }
    found
}

fn bound_at(header: &Item, parameter: usize) -> Option<Ty> {
    match header.generics().parameters().get(parameter)? {
        Parameter::Witness(bound) => Some(*bound),
        _ => None,
    }
}

fn unmark_lifetimes(marked: &mut Vec<bool>, named: &[Lifetime]) {
    for position in 0..named.len() {
        if let Lifetime::Declared(index) = named[position] {
            unmark(marked, index);
        }
    }
}

fn unmark(marked: &mut Vec<bool>, index: u32) {
    if let Some(mark) = marked.get_mut(index as usize) {
        *mark = false;
    }
}

/// A written drop may use every argument, except that it at most drops one that may dangle. One with no body
/// leaves that to its fields, and likewise a witness, which is a parameter after the written ones.
fn written_drop_uses(
    before: &[DropUse],
    items: &Items,
    header: &Item,
    table: &Table,
    self_ty: Ty,
    written: syntax::Item<'_>,
    is_destructor: bool,
) -> Vec<DropUse>
    requires traits { HasTraits items.now }
    requires has { Has table.now self_ty }
    requires slots { length before.now ≡ slots_at table.now self_ty }
{
    let (lifetimes, arguments) = (table.lifetimes_at(self_ty), table.children_at(self_ty));
    let mut uses = Vec::new();

    let (mut ended, mut marked) = (may_dangle(written, true), may_dangle(written, false));
    if is_destructor {
        unmark_all(
            header,
            &bounds_with_types(items, header),
            &mut ended,
            &mut marked,
        );
    }

    for slot in 0..lifetimes.len() {
        let own = match lifetimes[slot] {
            Lifetime::Declared(index) if ended.get(index as usize) == Some(&true) =>
                DropUse::Ignores,
            _ => DropUse::Uses,
        };
        uses.push(own.max(before[slot]));
    }

    for position in 0..arguments.len() {
        let own = match table.head_at(arguments[position]) {
            Head::Parameter(index)
                if !is_destructor && marked.get(index as usize) != Some(&false) => DropUse::Ignores,
            Head::Parameter(index) if marked.get(index as usize) == Some(&true) => DropUse::Drops,
            _ => DropUse::Uses,
        };
        uses.push(own.max(before[lifetimes.len() + position]));
    }
    uses
}
