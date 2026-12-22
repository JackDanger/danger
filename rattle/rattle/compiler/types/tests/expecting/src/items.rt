// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use base::ItemId;
use types::{
    ClosedItems, DataRef, Definition, FullName, Generics, Item, ItemKind, ItemRef, Items, KindRef,
    LangItem, Signature, Table, Trait, Visibility,
};

pub fn new_item(
    path: FullName,
    visibility: Visibility,
    lang: Option<LangItem>,
    table: Table,
    generics: Generics,
    kind: ItemKind,
) -> Item {
    Item::try_new(path, visibility, lang, table, generics, kind).expect(
        "each type is in its item's table",
    )
}

pub trait ExpectInItems {
    fn get(&self, id: ItemId) -> &Item;

    fn definition(&self, id: ItemId) -> &Definition;

    fn trait_of(&self, id: ItemId) -> &Trait;

    fn signature(&self, id: ItemId) -> &Signature;
}

impl ExpectInItems for Items {
    fn get(&self, id: ItemId) -> &Item
        panics_only_if { ⊤ }
    {
        self.find(id).expect("the item is there")
    }

    fn definition(&self, id: ItemId) -> &Definition
        panics_only_if { ⊤ }
    {
        match self.get(id).kind() {
            ItemKind::Type(it) => it,
            _ => panic!("the item isn't a type"),
        }
    }

    fn trait_of(&self, id: ItemId) -> &Trait
        panics_only_if { ⊤ }
    {
        match self.get(id).kind() {
            ItemKind::Trait(it) => it,
            _ => panic!("the item isn't a trait"),
        }
    }

    fn signature(&self, id: ItemId) -> &Signature
        panics_only_if { ⊤ }
    {
        match self.get(id).kind() {
            ItemKind::Function(it) => it,
            _ => panic!("the item isn't a function"),
        }
    }
}

pub trait ExpectInClosedItems<'a> {
    fn expect(self, id: ItemId) -> ItemRef<'a>;

    fn expect_data(self, id: ItemId) -> DataRef<'a>;
}

impl<'a> ExpectInClosedItems<'a> for ClosedItems<'a> {
    fn expect(self, id: ItemId) -> ItemRef<'a>
        panics_only_if { ⊤ }
    {
        self.find(id).expect("the item is there")
    }

    fn expect_data(self, id: ItemId) -> DataRef<'a>
        panics_only_if { ⊤ }
    {
        let KindRef::Type(it) = self.expect(id).kind() else {
            panic!("the item isn't a type");
        };
        it
    }
}
