// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A piece before it is known which thunks and recipes the program needs.

ghost { from Rattle.codegen.specs.Internal.Pieces use IsDraft, IsPiece, Settles };

use crate::convention::Convention;
use crate::files::Origin;
use crate::output::{Extra, Output};
use crate::{Named, Piece, Refusal, Unit, pointed, unneeded};
use base::ItemId;
use limits::CompilationConfig;
use mir::{PackedDeclaration, PackedFunction};
use object::{Definition, Symbol};
use std::collections::{HashMap, HashSet};
use std::sync::Arc;

#[derive(Drop)]
pub struct Draft {
    pub(crate) limits: CompilationConfig,
    pub(crate) unit: Arc<Unit>,
    pub(crate) declarations: Vec<Named<PackedDeclaration>>,
    pub(crate) conventions: Vec<Named<Convention>>,
    pub(crate) uncompiled: Vec<Named<Refusal>>,
    pub(crate) output: Output,
}

impl Draft {
    /// The thunks and recipes that its functions lead to directly.
    #[never_panics]
    pub fn needs(&self) -> Vec<ItemId> {
        let mut needs = Vec::new();
        add_targets(&self.output.always, &mut needs);
        add_pointed(&self.unit, &mut needs);
        add_named(self, &mut needs);
        needs
    }

    #[never_panics]
    pub fn finish<level l>(self, wanted: &Wanted) -> Piece
    where
        l >= 1,
        logic l
        ensures { IsDraft self → IsPiece result }
    {
        let Draft {
            limits,
            unit,
            declarations,
            conventions,
            uncompiled,
            output,
        } = self;
        let (definitions, omitted, with_tables, used) = settle(output, wanted);
        let origin = Origin::new(
            unit,
            declarations,
            conventions,
            uncompiled,
            omitted,
            with_tables,
            used,
        );
        Piece::new(limits, origin, definitions)
    }
}

/// Gives the definitions, the items whose extras are left out, the functions with steps, and the
/// copies that they use.
#[never_panics]
fn settle(
    output: Output,
    wanted: &Wanted,
) -> (
    Vec<Definition>,
    Vec<ItemId>,
    Vec<ItemId>,
    Vec<Named<PackedFunction>>,
)
    ensures settles { Settles output output.extras result.0 result.1 result.2 }
    ensures used { result.3 ≡ output.used }
{
    let Output {
        mut always,
        extras,
        mut omitted,
        with_tables,
        used,
    } = output;
    for extra in extras {
        let Extra {
            id,
            mut definitions,
        } = extra;
        if !wanted.has(id) {
            omitted.push(id);
            continue;
        }
        always.append(&mut definitions);
    }
    (always, omitted, with_tables, used)
}

/// The items whose thunks or recipes to keep. The theorem doesn't rely on it.
#[derive(Drop)]
pub struct Wanted {
    /// `None` for all of them.
    ids: Option<HashSet<u64>>,
}

impl Wanted {
    #[never_panics]
    pub fn all() -> Self {
        Wanted { ids: None }
    }

    /// What the drafts need, if no other code needs anything of them.
    #[never_panics]
    pub fn reached(drafts: &[&Draft]) -> Self {
        let mut roots = Vec::new();
        for draft in drafts {
            roots.append(&mut draft.needs());
        }
        Self::reached_from(drafts, roots)
    }

    /// The same, from what each [needs](Draft::needs) and what else descriptors lead to.
    #[never_panics]
    pub fn reached_from(drafts: &[&Draft], mut pending: Vec<ItemId>) -> Self {
        let (mut extras, mut declarations) = (HashMap::new(), HashMap::new());
        for draft in drafts {
            for extra in &draft.output.extras {
                extras.insert(extra.id.to_bits(), extra);
            }
            for it in draft.unit.declarations() {
                declarations.insert(it.id().to_bits(), it.item());
                unneeded::add_static(it.item(), &mut pending);
            }
        }

        let mut ids = HashSet::new();
        while let Some(id) = pending.pop() {
            if !ids.insert(id.to_bits()) {
                continue;
            }
            if let Some(extra) = extras.get(&id.to_bits()) {
                add_targets(&extra.definitions, &mut pending);
            }
            if let Some(declaration) = declarations.get(&id.to_bits()) {
                unneeded::add_listed(*declaration, &mut pending);
            }
        }
        Wanted { ids: Some(ids) }
    }

    #[never_panics]
    pub fn has(&self, id: ItemId) -> bool {
        match &self.ids {
            Some(ids) => ids.contains(&id.to_bits()),
            None => true,
        }
    }
}

#[never_panics]
fn add_targets(definitions: &[Definition], out: &mut Vec<ItemId>) {
    for definition in definitions {
        for relocation in definition.contents().relocations() {
            add_target(relocation.target(), out);
        }
        for pointer in definition.contents().pointers() {
            add_target(pointer.target(), out);
        }
    }
}

#[never_panics]
fn add_target(symbol: Symbol, out: &mut Vec<ItemId>) {
    match symbol {
        Symbol::Thunk(id) | Symbol::Descriptors(id) | Symbol::Recipe(id) => out.push(id),
        _ => {}
    }
}

/// A backend may have dropped a pointer that nothing uses, but the theorem asks for its thunk.
#[never_panics]
fn add_pointed(unit: &Unit, out: &mut Vec<ItemId>) {
    for function in unit.functions() {
        pointed::add_body(function.item().get().body, out);
        crate::scopes::add_ids(&function.item().get(), out);
    }
}

/// Likewise, a recipe leaves out the terms that nothing reads, but the verdict asks for them all.
#[never_panics]
fn add_named(draft: &Draft, out: &mut Vec<ItemId>) {
    // Both lists are in the unit's order.
    let mut rest = draft.output.with_tables.as_slice();
    for function in draft.unit.functions() {
        if let Some((first, later)) = rest.split_first()
            && *first == function.id()
        {
            pointed::add_heads(function.item().get().generics.terms, out);
            rest = later;
        }
    }
}
