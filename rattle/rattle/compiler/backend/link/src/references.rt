// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Checks that every item that an object refers to exists, with the interface that it expects.

ghost { from Rattle.link.specs.Internal.Layout use Owns, Provides, address_in, find };
ghost { from Rattle.link.specs.Internal.Recent use Knows, Locates };
ghost { from Rattle.link.specs.Internal.References use Declares, IsKnownIn, IsSetOf, KnowsTargets };
ghost { from Rattle.link.specs.Link use AllTargets, declared_symbols, is_from_runtime };
ghost { from RattleLemmas.Options use IfSome, IsSome, IsSomeAnd };
ghost { from RattleLemmas.Quantifiers use All, Contains };
ghost { from RattleLemmas.Results use IfOk, IsOk };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from std.List use map };

use crate::Error;
use crate::layout::{Layout, Owner, Placed};
use crate::recent::Recent;
use base::ItemId;
use object::{Declaration, Definition, Symbol};
use std::collections::HashSet;

/// The symbols that an object defines or imports.
#[derive(Drop)]
pub struct Declared<'a> {
    owner: Owner<'a>,
    imported: HashSet<u128>,
}

impl<'a> Declared<'a> {
    /// Checks the object's imports.
    pub fn new(owner: Owner<'a>, layout: &Layout<'_>) -> Result<Self, Error>
        requires { Owns layout.now owner }
        ensures ok { IsOk result ↔ All (Provides layout.now) owner.object.now.imports }
        ensures declares { IfOk result λ it. (it.owner ≡ owner) × Declares layout.now it }
    {
        let imports = owner.object.imports();
        check_imports(imports, layout)?;
        Ok(Declared {
            owner,
            imported: keys_of(imports),
        })
    }

    /// Checks what some of the object's items refer to, and notes some of the addresses.
    pub fn check(
        &self,
        piece: &[Placed<'_>],
        layout: &Layout<'_>,
        recent: &mut Recent,
    ) -> Result<(), Error>
        requires declares { Declares layout.now self.now }
        requires knows { Knows layout.now self.now.owner.object.now recent.old }
        requires locates { Locates layout.now recent.old }
        ensures ok { IsOk result ↔ KnowsTargets layout.now self.now.owner.object.now piece.now }
        ensures locates { Locates layout.now recent.new }
    {
        for item in piece {
            self.check_targets(item.definition, layout, recent)?;
        }
        Ok(())
    }

    fn check_targets(
        &self,
        definition: &Definition,
        layout: &Layout<'_>,
        recent: &mut Recent,
    ) -> Result<(), Error>
        requires declares { Declares layout.now self.now }
        requires knows { Knows layout.now self.now.owner.object.now recent.old }
        requires locates { Locates layout.now recent.old }
        ensures ok {
            IsOk result ↔ AllTargets (IsKnownIn layout.now self.now.owner.object.now) definition.now
        }
        ensures knows { Knows layout.now self.now.owner.object.now recent.new }
        ensures locates { Locates layout.now recent.new }
    {
        let contents = definition.contents();

        for relocation in contents.relocations() {
            self.check_target(definition, relocation.target(), layout, recent)?;
        }
        for pointer in contents.pointers() {
            self.check_target(definition, pointer.target(), layout, recent)?;
        }
        Ok(())
    }

    #[inline(always)]
    fn check_target(
        &self,
        user: &Definition,
        target: Symbol,
        layout: &Layout<'_>,
        recent: &mut Recent,
    ) -> Result<(), Error>
        requires declares { Declares layout.now self.now }
        requires knows { Knows layout.now self.now.owner.object.now recent.old }
        requires locates { Locates layout.now recent.old }
        ensures ok { IsOk result ↔ IsKnownIn layout.now self.now.owner.object.now target }
        ensures knows { Knows layout.now self.now.owner.object.now recent.new }
        ensures locates { Locates layout.now recent.new }
    {
        if let Some(_) = recent.find(target) {
            return Ok(());
        }
        let Some(address) = self.known_address(target, layout) else {
            return Err(Error::UnknownTarget(user.declaration().name().clone(), target));
        };
        recent.add(target, address);
        Ok(())
    }

    /// It is `None` if the object may not refer to this.
    fn known_address(&self, target: Symbol, layout: &Layout<'_>) -> Option<u64>
        requires { Declares layout.now self.now }
        ensures known { IsSome result ↔ IsKnownIn layout.now self.now.owner.object.now target }
        ensures address { IfSome result λ it. it ≡ address_in layout.now target }
    {
        if let Symbol::Marker(_) = target {
            return Some(layout.address(target));
        }

        let entry = layout.find(target)?;
        if is_from_runtime(target) || self.declares(target, entry.index, layout) {
            Some(entry.site.address)
        } else {
            None
        }
    }

    /// Whether the object defines or imports this symbol, whose item has this index.
    #[inline]
    fn declares(&self, symbol: Symbol, index: usize, layout: &Layout<'_>) -> bool
        requires declares { Declares layout.now self.now }
        requires index { IsSomeAnd (find layout.now symbol) λ entry. entry.index ≡ index }
        ensures { IsTrue result ↔ Contains (declared_symbols self.now.owner.object.now) symbol }
    {
        if self.owner.first <= index && index - self.owner.first < self.owner.items.len() {
            return true;
        }
        self.imported.contains(&symbol.key())
    }
}

fn check_imports(imports: &[Declaration], layout: &Layout<'_>) -> Result<(), Error>
    ensures { IsOk result ↔ All (Provides layout.now) imports.now }
{
    for import in imports {
        layout.check_import(import)?;
    }
    Ok(())
}

fn keys_of(imports: &[Declaration]) -> HashSet<u128>
    ensures { IsSetOf result (map (λ it. it.symbol) imports.now) }
{
    let mut keys = HashSet::with_capacity(imports.len());
    for import in imports {
        keys.insert(import.symbol().key());
    }
    keys
}

#[inline]
pub(crate) fn is_from_runtime(symbol: Symbol) -> bool
    ensures { result ≡ is_from_runtime symbol }
{
    match symbol {
        Symbol::Runtime(_) => true,
        Symbol::Static(id) => id.to_bits() == ItemId::input_bounds().to_bits(),
        _ => false,
    }
}
