// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The types and impls that a crate's pieces may lay out.

ghost { from Rattle.codegen.specs.Internal.Index use IsItemFor };
ghost { from Rattle.codegen.specs.Internal.Maps use EntriesMeet, HasAt };
ghost { from Rattle.codegen.types use unit-Named as Named };
ghost { from Rattle.mir.specs.Types.Items.ItemDeclaration use Declaration };
ghost { from RattleLemmas.Options use IfSome };

use crate::Named;
use base::ItemId;
use layout::{Item, Items};
use limits::{CompilationConfig, HEADERS_PER_TASK};
use mir::PackedDeclaration;
use pool::Pool;
use std::collections::HashMap;
use std::marker::Model;

/// Nothing here is trusted, since a piece records the limits and each declaration that it reads.
#[derive(Drop)]
pub struct Declarations {
    /// In lists of `HEADERS_PER_TASK`, so that no thread copies them all.
    all: Vec<Vec<Declared>>,
    /// A list's position, and the declaration's within it.
    positions: HashMap<u64, (usize, usize)>,
    limits: CompilationConfig,
    ghost finds: {
        EntriesMeet
          (λ id place. HasAt all place.0 λ list. HasAt list place.1 λ it. it.id ≡ id)
          positions
    },
}

/// The item has no layout yet, so it depends on no other declaration.
#[derive(Drop)]
pub(crate) struct Declared {
    named: Named<PackedDeclaration>,
    item: Item,
    ghost invariant: {
        IsItemFor named item
    },
}

impl Model for Declared {
    ghost Value = { Named Declaration };

    ghost Declared = {
        λ named item. named
    };
}

impl Declared {
    #[never_panics]
    fn new(named: &Named<PackedDeclaration>) -> Self {
        let item = Item::from_packed(named.id(), named.item().clone());
        Declared {
            named: copy(named),
            item,
        }
    }

    #[total]
    pub(crate) fn named(&self) -> &Named<PackedDeclaration>
        ensures { result.now ≡ self.now }
    {
        &self.named
    }

    #[total]
    pub(crate) fn item(&self) -> &Item
        ensures { IsItemFor self.now result.now }
    {
        &self.item
    }
}

#[never_panics]
fn declare_all(declarations: &[&Named<PackedDeclaration>]) -> Vec<Declared> {
    let mut all = Vec::with_capacity(declarations.len());
    for named in declarations {
        all.push(Declared::new(*named));
    }
    all
}

#[never_panics]
fn tasks<T>(list: &[T]) -> Vec<&[T]> {
    let mut tasks = Vec::new();
    let mut rest = list;
    while !rest.is_empty() {
        let (task, later) = rest.split_at(rest.len().min(HEADERS_PER_TASK));
        tasks.push(task);
        rest = later;
    }
    tasks
}

impl Declarations {
    #[never_panics]
    pub fn empty(limits: CompilationConfig) -> Self {
        Declarations {
            all: Vec::new(),
            positions: HashMap::new(),
            limits,
        }
    }

    #[never_panics]
    pub fn new(
        declarations: &[&Named<PackedDeclaration>],
        limits: CompilationConfig,
        pool: &Pool,
    ) -> Self {
        let all = pool.map(&tasks(declarations), |task| declare_all(task));
        let positions = positions_in(all.as_slice(), declarations.len());
        Declarations {
            all,
            positions,
            limits,
        }
    }

    #[total]
    pub(crate) fn limits(&self) -> CompilationConfig {
        self.limits
    }

    #[total]
    pub(crate) fn find(&self, id: ItemId) -> Option<&Declared>
        ensures { IfSome result (λ it. it.now.id ≡ id) }
    {
        let place = self.positions.get(&id.to_bits())?;
        let list = &self.all[place.0];
        Some(&list[place.1])
    }
}

#[never_panics]
fn positions_in(all: &[Vec<Declared>], count: usize) -> HashMap<u64, (usize, usize)>
    ensures {
        EntriesMeet
          (λ id place. HasAt all.now place.0 λ list. HasAt list place.1 λ it. it.id ≡ id)
          result
    }
{
    let mut positions = HashMap::with_capacity(count);
    for task in 0..all.len() {
        let list = &all[task];
        for within in 0..list.len() {
            positions.insert(list[within].named().id().to_bits(), (task, within));
        }
    }
    positions
}

impl<'a> Items<'a> for &'a Declarations {
    #[total]
    fn get(&mut self, id: ItemId) -> Option<&'a Item> {
        let declarations: &'a Declarations = *self;
        Some(declarations.find(id)?.item())
    }

    #[total]
    fn limits(&self) -> CompilationConfig {
        self.limits
    }
}

#[never_panics]
pub(crate) fn copy(named: &Named<PackedDeclaration>) -> Named<PackedDeclaration>
    ensures { result ≡ named.now }
{
    Named::new(named.id(), named.name().clone(), named.item().clone())
}
