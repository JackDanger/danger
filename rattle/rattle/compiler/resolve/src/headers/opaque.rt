// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The types of `extern "Rust"` blocks. Each is a struct that holds a foreign `Box` of the value,
//! in a field that no module can see.

ghost { from Rattle.resolve.specs.Terms use HaveTheirTraits };
ghost { from Rattle.types.specs.Closure.Closed use HasItsTraits, HasTraits };
ghost { from Rattle.types.specs.Fits use HasVariants };
ghost { from Rattle.types.specs.Table use Has };
ghost { from RattleLemmas.Results use IfOk };

use crate::collect::{Declared, check_marks};
use crate::error::{Outcome, at};
use crate::headers::scope_of;
use crate::scope::Scope;
use crate::steps::derive::derive;
use crate::terms::{add_item, intern};
use crate::{Definitions, Error, ForeignError};
use base::{ItemId, Name};
use syntax::{Bound, ItemKind as Written};
use types::proved::Inference;
use types::{
    Definition, Field, Form, Head, Implementation, Item, ItemKind, Items, LangItem, Origin,
    ProofView, Variant, Visibility,
};

pub(crate) fn opaque_type<'a>(
    definitions: &'a Definitions,
    types: &mut Inference,
    entry: &Declared<'a>,
    rust_path: &Name,
) -> Outcome<Item>
    requires { HasTraits definitions.now.items }
    ensures keeps { IfOk result (λ it. it.path.id ≡ entry.now.path.id) }
    ensures names { IfOk result (HasItsTraits definitions.now.items) }
{
    let items = definitions.items();
    let rust_box = items
        .lang(LangItem::RustBox)
        .ok_or((entry.item.span(), Error::Unavailable))?;
    let has_drop = lists_drop(definitions, entry)?;

    let (mut table, generics) = scope_of(definitions, entry).export(types);
    let ty = types.leaf(Head::Named(rust_box));
    let definition = boxed(entry, rust_path, has_drop, intern(types, ty, &mut table));
    super::type_definition::finish_type(items, entry, table, generics, definition)
}

fn lists_drop(definitions: &Definitions, entry: &Declared<'_>) -> Outcome<bool>
    requires { HasTraits definitions.now.items }
{
    let drop = definitions.items().lang(LangItem::Drop);
    Ok(
        markers(definitions, entry)?
            .iter()
            .any(|it| Some(*it) == drop),
    )
}

fn boxed(entry: &Declared<'_>, rust_path: &Name, has_drop: bool, ty: types::Ty) -> Definition
    ensures empty { (length result.bounds ≡ 0) × (length result.discriminants ≡ 0) }
    ensures variants { (table : _) → Has table ty → HasVariants table result.variants }
{
    let hidden = Visibility::Within(entry.path.id());
    let field = Field::new(Name::new("value"), 0, hidden, false, ty);
    let variant = Variant::new(
        Name::new(entry.path.last()),
        Form::Braces,
        vec![field],
        false,
    );

    let mut definition = Definition::new(
        Origin::Written,
        ProofView::Plain,
        false,
        has_drop,
        None,
        Vec::new(),
        Vec::new(),
        vec![variant],
    );
    definition.set_rust_path(rust_path.clone());
    definition
}

/// An impl of each trait that the declaration lists. Their only method is a foreign `drop`.
pub(crate) fn opaque_impls<'a>(
    definitions: &'a Definitions,
    types: &mut Inference,
    entry: &Declared<'a>,
    item: &'a Item,
) -> Outcome<Vec<Item>>
    requires traits { HasTraits definitions.now.items }
    requires names { HasItsTraits definitions.now.items item.now }
    ensures { IfOk result (λ it. HaveTheirTraits definitions.now.items it) }
{
    let mut all = Vec::new();
    for &marker in &markers(definitions, entry)? {
        let derived = derive(
            definitions,
            types,
            entry.home.module,
            item,
            marker,
            &[],
            Origin::Derived,
            false,
        );
        for part in &at(entry.item.span(), derived)? {
            add_item(&mut all, with_foreign_drop(part));
        }
    }
    Ok(all)
}

fn markers<'a>(definitions: &'a Definitions, entry: &Declared<'a>) -> Outcome<Vec<ItemId>>
    requires { HasTraits definitions.now.items }
{
    let mut found = Vec::new();
    let Written::TypeAlias { name, bounds, .. } = entry.item.kind() else {
        return Ok(found);
    };

    for index in 0..bounds.len() {
        let Bound::Trait {
            is_optional: false,
            path,
            ..
        } = bounds.element(index)
        else {
            return Err((name.span(), Error::Foreign(ForeignError::InvalidMarker)));
        };

        let marker = Scope::new(definitions, entry.home.module).trait_named(path)?;
        if !matches!(
            marker.lang(),
            Some(LangItem::Drop | LangItem::Send | LangItem::Sync)
        ) || found.contains(&marker.id())
        {
            return Err((path.span(), Error::Foreign(ForeignError::InvalidMarker)));
        }
        found.push(marker.id());
    }
    Ok(found)
}

fn with_foreign_drop(item: &Item) -> Item
    ensures { (items : _) → HasItsTraits items item.now → HasItsTraits items result }
{
    let mut draft = item.draft();
    draft.set_implementation(foreign_drop());
    item.edited(draft)
}

fn foreign_drop() -> Implementation {
    Implementation::Rust(Name::new("core::mem::drop"))
}

pub(super) fn is_opaque(items: &Items, head: Option<Head>) -> bool {
    let Some(Head::Named(id)) = head else {
        return false;
    };
    matches!(items.find(id), Some(item) if matches!(item.kind(), ItemKind::Type(it) if it.rust_path().is_some()))
}

/// An `unsafe impl Drop` says what is assumed of the foreign `drop`.
pub(super) fn written_drop(
    entry: &Declared<'_>,
    written: syntax::Function<'_>,
) -> Outcome<Implementation> {
    check_marks(entry.item.attributes())?;
    match written.body() {
        Some(body) => Err((body.span(), Error::Foreign(ForeignError::ImportWithBody))),
        None => Ok(foreign_drop()),
    }
}
