// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The types of `extern "Rattle"` blocks, and the items that define what such a block declares.

ghost { from Rattle.types.specs.Closure.Closed use HasItsTraits, HasTraits };
ghost { from RattleLemmas.Results use IfOk };

use crate::attributes::defined_path;
use crate::collect::Declared;
use crate::error::Outcome;
use crate::headers::scope_of;
use crate::names::{Namespace, Target};
use crate::{Definitions, Error};
use base::Name;
use types::proved::Inference;
use types::{Definition, Form, Item, ItemKind, Origin, ProofView, Variant};

/// A struct that no code can make. Its stage is above all that doesn't use it.
pub(crate) fn linked_type<'a>(
    definitions: &'a Definitions,
    types: &mut Inference,
    entry: &Declared<'a>,
) -> Outcome<Item>
    requires { HasTraits definitions.now.items }
    ensures keeps { IfOk result (λ it. it.path.id ≡ entry.now.path.id) }
    ensures names { IfOk result (HasItsTraits definitions.now.items) }
{
    let (table, generics) = scope_of(definitions, entry).export(types);
    let variant = Variant::new(Name::new(entry.path.last()), Form::Braces, Vec::new(), true);
    let definition = Definition::new(
        Origin::Written,
        ProofView::Plain,
        false,
        false,
        None,
        Vec::new(),
        Vec::new(),
        vec![variant],
    );
    let items = definitions.items();
    let item = super::type_definition::finish_type(items, entry, table, generics, definition)?;

    let mut tier = 0u32;
    for library in items.libraries() {
        for below in library.items() {
            tier = tier.max((below.stage() >> u32::BITS) as u32);
        }
    }
    let mut draft = item.draft();
    draft.set_stage((tier.saturating_add(1) as u64) << u32::BITS);
    Ok(item.edited(draft))
}

pub(super) fn with_defined<'a>(
    definitions: &'a Definitions,
    entry: &Declared<'a>,
    namespace: Namespace,
    item: Item,
) -> Outcome<Item>
    requires traits { HasTraits definitions.now.items }
    requires names { HasItsTraits definitions.now.items item }
    ensures keeps { (id : _) → item.path.id ≡ id → IfOk result (λ it. it.path.id ≡ id) }
    ensures names { IfOk result (HasItsTraits definitions.now.items) }
{
    let Some(defined) = defined_item(definitions, entry, namespace)? else {
        return Ok(item);
    };
    if let (ItemKind::Function(own), ItemKind::Function(declared)) = (item.kind(), defined.kind())
        && (own.ty() != declared.ty() || item.table() != defined.table())
    {
        return Err((entry.item.span(), Error::OtherSignature));
    }
    if !item.generics().can_define(defined.generics()) {
        return Err((entry.item.span(), Error::OtherBounds));
    }

    let mut draft = item.draft();
    draft.set_defines(Some(defined.id()));
    Ok(item.edited(draft))
}

/// What `#[unsafe(defines(..))]` names.
fn defined_item<'a>(
    definitions: &'a Definitions,
    entry: &Declared<'a>,
    namespace: Namespace,
) -> Outcome<Option<&'a Item>>
    requires { HasTraits definitions.now.items }
{
    let Some(path) = defined_path(entry.item) else {
        return Ok(None);
    };
    if let Target::Item(id) = scope_of(definitions, entry).whole_path(path, namespace)?
        && !definitions.is_local(id)
        && let Some(declared) = definitions.items().find(id)
        && declared.is_linked()
    {
        return Ok(Some(declared));
    }
    Err((path.span(), Error::ExpectedLinked))
}
