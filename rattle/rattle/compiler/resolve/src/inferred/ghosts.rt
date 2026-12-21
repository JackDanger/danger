// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

ghost { from Rattle.resolve.specs.Arities use IsFlawless };
ghost { from Rattle.resolve.specs.Rounds use IsOf };
ghost { from Rattle.resolve.specs.Terms use HasData };
ghost { from Rattle.types.specs.Ranges use HasAll };
ghost { from Rattle.types.specs.Table use Has };

use super::arity::{definition_in, open};
use super::fields_of;
use crate::inferred::Known;
use base::{ItemId, Name};
use types::{GhostParameter, Head, Item, Items, ProofView, Ty};
use walk::Preorder;

/// See `Definition::ghost_parameters`. Those of one type stay together, in their written order.
pub(super) fn parameters_of(items: &Items, known: &Known<'_>, item: &Item) -> Vec<GhostParameter>
    requires known { IsOf items.now known.now }
    requires item { IsFlawless items.now item.now }
{
    let definition = definition_in(item);
    if definition.proof_view() == ProofView::Custom {
        return definition.ghost_parameters().to_vec();
    }

    let (mut found, mut walk) = (Vec::new(), Preorder::over(&fields_of(item)));
    while let Some(ty) = walk.next() {
        enter(items, known, item, ty, &mut walk, &mut found);
    }
    found.sort_by_key(|it| it.0);
    found
}

fn enter(
    items: &Items,
    known: &Known<'_>,
    item: &Item,
    ty: Ty,
    walk: &mut Preorder<Ty>,
    found: &mut Vec<GhostParameter>,
)
    requires known { IsOf items.now known.now }
    requires item { IsFlawless items.now item.now }
    requires has { Has item.now.table ty }
    requires walk { HasAll item.now.table walk.old }
    ensures { HasAll item.now.table walk.new }
{
    let (head, _, parts) = open(item, ty);
    match head {
        // A raw pointer's name in the logic has nothing of its target.
        Head::Pointer { .. } => return,
        Head::Named(id) => add_those_so_far(items, known, id, found),
        Head::Bound { trait_id, .. } if !is_in_library(items, trait_id) => {
            add_new(&[(trait_id, Name::new(""))], found)
        }
        _ => {}
    }
    walk.enter(parts);
}

fn add_those_so_far(items: &Items, known: &Known<'_>, id: ItemId, found: &mut Vec<GhostParameter>)
    requires known { IsOf items.now known.now }
    requires is_type { HasData items.now id }
{
    match known.get(id) {
        Some(facts) => add_new(&facts.ghost_parameters, found),
        None => add_new(items.present_definition(id).ghost_parameters(), found),
    }
}

fn is_in_library(items: &Items, id: ItemId) -> bool {
    matches!(items.find(id), Some(it) if it.is_in_library())
}

fn add_new(parameters: &[GhostParameter], found: &mut Vec<GhostParameter>) {
    for parameter in parameters {
        if !found.contains(parameter) {
            found.push(parameter.clone());
        }
    }
}
