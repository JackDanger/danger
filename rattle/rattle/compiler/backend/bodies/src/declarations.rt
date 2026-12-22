// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The declarations that the optimizer may read.

ghost { from Rattle.codegen.specs.Internal.Index use IsDeclaredBy };
ghost { from Rattle.layout.specs.Internal.Memos use Has };
ghost { from Rattle.mir_library.specs.Declarations use AreItemsOf, HaveTermsInOrder, Listing };
ghost { use RattleLanguage.Types };
ghost { from RattleUsable.Conditions use Each };

use crate::ordered::is_in_order;
use codegen::Named;
use layout::ItemMap;
use limits::CompilationConfig;
use mir::PackedDeclaration;
use std::marker::Model;

/// The map is what types are evaluated with, and the list is what a run records.
#[derive(Drop)]
pub struct Declarations {
    map: ItemMap,
    list: Vec<Named<PackedDeclaration>>,
    ghost invariant: {
        AreItemsOf list map × HaveTermsInOrder map
    },
}

impl Model for Declarations {
    ghost Value = { Listing };

    ghost Declarations = {
        λ map list. record { items = map; list = list }
    };
}

impl Declarations {
    pub fn new(limits: CompilationConfig) -> Self
        ensures { result.list ≡ [] }
    {
        Declarations {
            map: ItemMap::new(limits),
            list: Vec::new(),
        }
    }

    pub fn insert(&mut self, named: Named<PackedDeclaration>)
        ensures { self.new.list ≡ self.old.list ++ [ named ] }
    {
        add_item(&mut self.map, &named);
        self.list.push(named);
    }

    #[total]
    pub fn items(&self) -> &ItemMap
        ensures items { result.now ≡ self.now.items }
        ensures in_order { HaveTermsInOrder result.now }
        ensures listed { AreItemsOf self.now.list self.now.items }
    {
        &self.map
    }

    #[total]
    pub fn limits(&self) -> CompilationConfig
        ensures { result ≡ self.now.items.0 }
    {
        self.map.limits()
    }

    #[total]
    pub fn list(&self) -> &[Named<PackedDeclaration>]
        ensures list { result.now ≡ self.now.list }
        ensures has_items { AreItemsOf result.now self.now.items }
    {
        &self.list
    }
}

/// It leaves out an ill-formed declaration, so a function that needs it isn't optimized.
fn add_item(map: &mut ItemMap, named: &Named<PackedDeclaration>)
    ensures items {
        (program : Types.Declarations)
        → IsDeclaredBy program named.now
        → Each (Has program) map.old.1
        → Each (Has program) map.new.1
    }
    ensures in_order { HaveTermsInOrder map.old → HaveTermsInOrder map.new }
{
    let declaration = named.item().get();
    if !is_in_order(&declaration) {
        return;
    }
    map.insert(named.id(), &declaration);
}
