// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The declarations that types are evaluated with.

ghost { from Rattle.layout.specs.Errors use Gives };
ghost { from Rattle.layout.specs.Internal.Memos use FixedItems, Has };
ghost { from Rattle.layout.specs.Internal.Owning use AreDistinct, AreIndexed, KeepNoLayouts };
ghost { from Rattle.layout.specs.Sources use Declares };
ghost { from Rattle.layout.specs.Types.Item use Item };
ghost { from Rattle.layout.specs.Types.ItemRoot use Root };
ghost { from Rattle.mir.specs.Items use impl_of, type_definition_of };
ghost { from Rattle.mir.specs.Types.Items.ItemDeclaration use Declaration };
ghost { from Rattle.std.specs.Collections.Hashed use referent as option_copied };
ghost { from RattleLanguage.Types use Declarations };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from RattleUsable.Conditions use Each, In };

use crate::concrete::Concrete;
use crate::error::{Error, Missing, unless_missing};
use crate::memo::{Measured, Memo};
use crate::table::Table;
use base::{Id, IdVec, ItemId};
use limits::CompilationConfig;
use mir::{Declaration, Impl, PackedDeclaration, TypeDefinition};
use std::collections::HashMap;
use std::marker::Model;

/// A type or an impl.
#[derive(Drop)]
pub struct Item {
    pub(crate) id: ItemId,
    pub(crate) declaration: PackedDeclaration,
    /// It is set if all the type's instances are known to have one layout.
    pub(crate) root: Option<Root>,
    pub(crate) memo: Memo,
    pub(crate) stop: Option<Stop>,
}

/// The parameter whose layout a type needs first. While that argument is unknown, the type's layout
/// stops there.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) struct Stop {
    pub(crate) parameter: u32,
    pub(crate) parameter_count: u32,
    /// How deeply the type holds the parameter.
    pub(crate) levels: u32,
    /// How many other types come before it.
    pub(crate) before: u32,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) struct Root {
    /// The type at unknown arguments, which `memo` has the shape of.
    pub(crate) ty: Concrete,
    measured: Measured,
    parameter_count: u32,
}

/// Where items come from, such as the query engine.
pub trait Items<'a> {
    ghost { from Rattle.layout.specs.Internal.Memos use Has };
    ghost { from Rattle.layout.specs.Sources use Source, untrusted_source };
    ghost { from RattleLemmas.Options use IfSome };
    ghost { from RattleLanguage.Types use Declarations };

    // With the default, nothing is promised of the layouts.
    ghost source: { Source Self } = { untrusted_source Self };

    fn get(&mut self, id: ItemId) -> Option<&'a Item>
        ensures precedes { source.precedes self.old self.new }
        ensures item {
            IfSome result λ item. (program : Declarations)
              → source.is_in self.new program
              → (item.now.id ≡ id) × Has program item.now
        };

    /// The limits that the program is built with.
    fn limits(&self) -> CompilationConfig
        ensures {
            (program : Declarations) → source.is_in self.now program → program.limits ≡ result
        };
}

impl Item {
    pub fn new(id: ItemId, declaration: &Declaration<'_>) -> Self
        ensures id { result.id ≡ id }
        ensures root { result.root ≡ None }
        ensures declaration { result.declaration ≡ declaration.now }
        ensures holds {
            (program : Declarations) → Declares program id declaration.now → Has program result
        }
    {
        Item::from_packed(id, PackedDeclaration::new(declaration))
    }

    pub fn from_packed(id: ItemId, declaration: PackedDeclaration) -> Self
        ensures id { result.id ≡ id }
        ensures root { result.root ≡ None }
        ensures declaration { result.declaration ≡ declaration }
        ensures no_root { result.root ≡ None }
        ensures holds {
            (program : Declarations) → Declares program id declaration → Has program result
        }
    {
        Item {
            id,
            declaration,
            root: None,
            memo: Memo::with_capacity(0),
            stop: None,
        }
    }

    /// Keeps a type's layout if that doesn't depend on its arguments, so that its users needn't work
    /// it out.
    ///
    /// The only types that this reads are ones that every instance holds by value. So if it leads
    /// back to itself, the type is infinite.
    #[partial]
    pub fn lay_out<'a, S: Items<'a>>(&mut self, items: &mut S) -> Result<(), Missing>
        ensures precedes { S-Items.source.precedes items.old items.new }
        ensures id { self.new.id ≡ self.old.id }
        ensures declaration { self.new.declaration ≡ self.old.declaration }
        ensures holds {
            (program : Declarations)
            → S-Items.source.is_in items.new program
            → Has program self.old
            → Has program self.new
        }
    {
        let Declaration::Type(definition) = self.declaration.get() else {
            return Ok(());
        };

        let parameter_count = definition.generics.parameter_count;
        let mut table: Table<'a> = Table::with_capacity(
            definition.generics.terms.len().saturating_add(1),
        );
        let Some((ty, measured)) = unless_missing(table.lay_out_generic(
            items, self.id, definition,
        ))?
        else {
            self.stop = table.stop(parameter_count);
            return Ok(());
        };

        let Table {
            nodes: _,
            kept,
            spares: _,
            budget: _,
            held: _,
            unknown: _,
        } = table;
        self.root = Some(Root {
            ty,
            measured,
            parameter_count,
        });
        self.memo = kept.into_memo();
        Ok(())
    }

    pub fn declaration(&self) -> Declaration<'_>
        ensures { result ≡ self.now.declaration }
    {
        self.declaration.get()
    }

    #[inline]
    pub(crate) fn as_type(&self) -> Result<TypeDefinition<'_>, Error>
        ensures {
            (program : Declarations)
            → Has program self.now
            → Gives result type_definition_of (program.types self.now.id)
        }
    {
        match self.declaration() {
            Declaration::Type(definition) => Ok(definition),
            _ => Err(Error::Missing(self.id)),
        }
    }

    pub(crate) fn as_impl(&self) -> Result<Impl<'_>, Error>
        ensures {
            (program : Declarations)
            → Has program self.now
            → Gives result impl_of (program.impls self.now.id)
        }
    {
        match self.declaration() {
            Declaration::Impl(declaration) => Ok(declaration),
            _ => Err(Error::Missing(self.id)),
        }
    }

    /// The kept layout, if it applies to this many arguments and its fields nest within `depth`.
    #[inline]
    pub(crate) fn shared_layout(&self, argument_count: u32, depth: u64) -> Option<Measured>
        ensures {
            IfSome result λ measured.
              (root : Root) × (self.now.root ≡ Some root)
              × (root.measured ≡ measured)
              × (root.parameter_count ≡ argument_count)
              × (measured.height ≤ depth + 1)
        }
    {
        let root = self.root?;
        if root.parameter_count == argument_count && root.measured.height() - 1 <= depth {
            Some(root.measured)
        } else {
            None
        }
    }

    pub fn is_same(&self, other: &Self) -> bool
        ensures { IsTrue result → self.now ≡ other.now }
    {
        if self.id != other.id || self.stop != other.stop {
            return false;
        }
        if !self.declaration.is_same(&other.declaration) {
            return false;
        }
        self.root == other.root && self.memo.is_same(&other.memo)
    }
}

/// A fixed set of items.
#[derive(Drop)]
pub struct ItemMap {
    limits: CompilationConfig,
    items: IdVec<Item, Item>,
    positions: HashMap<ItemId, Id<Item>>,
    ghost invariant: {
        KeepNoLayouts items × AreIndexed items positions
    },
}

impl Model for ItemMap {
    ghost Value = { FixedItems };

    ghost ItemMap = {
        λ limits items positions. (limits, items)
    };
}

impl ItemMap {
    pub fn new(limits: CompilationConfig) -> Self
        ensures { result ≡ (limits, []) }
    {
        ItemMap {
            limits,
            items: IdVec::new(),
            positions: HashMap::new(),
        }
    }

    /// Replaces any item that has this id.
    pub fn insert<level l>(&mut self, id: ItemId, declaration: &Declaration<'_>)
    where
        l >= 1,
        logic l
        ensures limits { self.new.0 ≡ self.old.0 }
        ensures items {
            (program : Declarations)
            → Declares program id declaration.now
            → Each (Has program) self.old.1
            → Each (Has program) self.new.1
        }
        ensures members {
            (P : Declaration → Type 0)
            → P declaration.now
            → Each (λ (it : Item). P it.declaration) self.old.1
            → Each (λ (it : Item). P it.declaration) self.new.1
        }
    {
        let item = Item::new(id, declaration);
        if let Some(position) = self.positions.get(&id) {
            *self.items.at_mut(*position) = item;
            return;
        }
        let position = self.items.push(item);
        self.positions.insert(id, position);
    }

    pub fn limits(&self) -> CompilationConfig
        ensures { result ≡ self.now.0 }
    {
        self.limits
    }

    /// Does nothing, but tells the caller's proof the invariant.
    #[inline]
    pub(crate) fn note_unshared(&self)
        ensures unshared { KeepNoLayouts self.now.1 }
        ensures distinct { AreDistinct self.now.1 }
    {
        let _ = &self.items;
    }

    pub fn find(&self, id: ItemId) -> Option<&Item>
        ensures item { IfSome result (λ item. (item.now.id ≡ id) × In item.now self.now.1) }
        ensures found {
            (item : Item) → In item self.now.1 → item.id ≡ id → option_copied result ≡ Some item
        }
    {
        let position = *self.positions.get(&id)?;
        Some(self.items.at(position))
    }
}

impl<'a> Items<'a> for &'a ItemMap {
    ghost { from Rattle.layout.specs.Internal.Memos use fixed_source };

    ghost source = { fixed_source };

    fn get(&mut self, id: ItemId) -> Option<&'a Item> {
        let map: &'a ItemMap = *self;
        map.find(id)
    }

    fn limits(&self) -> CompilationConfig {
        self.limits
    }
}
