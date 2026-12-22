// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Checks on a whole program's ids.

ghost {
  from Rattle.codegen.specs.Internal.Index use
    HasOwnId, Indexes, IndexesMore, ReturnsStatus, declarations_of, has_id
};
ghost { from RattleLemmas.Results use IfOk };

use crate::{BuildError, Named, Unit};
use base::ItemId;
use mir::{Function, IntTy, PackedDeclaration, Ty};
use std::collections::HashSet;

/// The ids of a program's types, impls and statics.
#[derive(Drop)]
pub(crate) struct Index {
    ids: HashSet<u64>,
}

impl Index {
    #[never_panics]
    pub(crate) fn new(crates: &[Unit]) -> Result<Index, BuildError>
        ensures { IfOk result (λ index. Indexes index (declarations_of crates.now)) }
    {
        let mut index = Index::empty();
        for unit in crates {
            index.add_all(unit.declarations())?;
        }
        Ok(index)
    }

    #[never_panics]
    fn empty() -> Index
        ensures { Indexes result [] }
    {
        Index {
            ids: HashSet::new(),
        }
    }

    #[never_panics]
    fn add_all(&mut self, declarations: &[Named<PackedDeclaration>]) -> Result<(), BuildError>
        ensures { IfOk result (λ _. IndexesMore self.old declarations.now self.new) }
    {
        for named in declarations {
            self.add(named)?;
        }
        Ok(())
    }

    #[never_panics]
    fn add(&mut self, named: &Named<PackedDeclaration>) -> Result<(), BuildError>
        ensures { IfOk result (λ _. IndexesMore self.old [ named.now ] self.new) }
    {
        let id = named.id();
        if self.declares(id) {
            return Err(BuildError::SameId(id));
        }

        let declaration = named.item().get();
        if !has_own_id(id, &declaration) {
            return Err(BuildError::OtherId(named.name().clone()));
        }
        self.ids.insert(id.to_bits());
        Ok(())
    }

    #[never_panics]
    pub(crate) fn declares(&self, id: ItemId) -> bool
        ensures { result ≡ has_id self.now id }
    {
        self.ids.contains(&id.to_bits())
    }
}

#[never_panics]
fn has_own_id(id: ItemId, declaration: &mir::Declaration<'_>) -> bool
    ensures { result ≡ true → HasOwnId id declaration.now }
{
    match declaration {
        mir::Declaration::Static(it) => it.id.to_bits() == id.to_bits(),
        _ => true,
    }
}

#[never_panics]
pub fn returns_status(function: &Function<'_>) -> bool
    ensures { result ≡ true → ReturnsStatus function.now }
{
    let takes_nothing = function.generics.parameter_count == 0 && function.parameters.len() == 0;
    takes_nothing && matches!(function.result, Ty::Int(IntTy::U8))
}
