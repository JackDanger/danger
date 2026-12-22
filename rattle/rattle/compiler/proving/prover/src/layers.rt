// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Divides a crate's theorem into the layers that a verdict links.
//!
//! A crate that defines what crates below it declared has several. Two items share a layer if the same
//! definitions lead to them, and the upper layer has those that none leads to. So the crates that call a
//! definition can be linked above it, and below another definition that calls them. The layers form a cycle
//! only if a definition reaches a crate that calls it. A wrong division fails to check.

mod gathering;
mod stacking;

use crate::link::items::{UsesByItem, used_by_each};
use crate::select::Selected;
use crate::{Contracts, Error, Theorem};
use antt::Term;
use base::{IdVec, ItemId, ItemPath, Name, checked};
use codegen::Unit;
pub use gathering::Gathering;
use goals::{Library, Plan};
pub use stacking::{Chain, stack};
use std::collections::{BTreeMap, BTreeSet};
use types::Items;

/// A crate's lower layers, each after those that it imports from, and its upper layer.
pub type Layers = (IdVec<(), Theorem>, Theorem);

/// An item, and one that uses it.
pub type Need = (ItemId, ItemId);

#[never_panics]
pub fn all_layers(crates: Vec<Layers>) -> Vec<Theorem> {
    let mut all = Vec::new();
    for (lower, upper) in crates {
        all.append(&mut lower.into_vec());
        all.push(upper);
    }
    all
}

/// Names a layer's antt libraries.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Place<'a> {
    pub krate: &'a str,
    /// A lower layer's number, or `None` for the upper layer.
    pub lower: Option<u32>,
}

impl Place<'_> {
    #[never_panics]
    pub fn path(self, library: Library) -> ItemPath {
        self.within(library.path(self.krate))
    }

    /// This layer's path, given the whole crate's.
    #[never_panics]
    pub fn within(self, path: ItemPath) -> ItemPath {
        match self.lower {
            Some(number) => path.child(&format!("lower{number}")),
            None => path,
        }
    }

    #[never_panics]
    pub fn cite(self, library: Library, name: &str) -> Term {
        Term::global(&self.path(library), name)
    }

    /// Like `app` or `app-lower0`. A crate's name has no `-`, so these can't clash.
    #[never_panics]
    pub fn name(self) -> String {
        match self.lower {
            Some(number) => format!("{}-lower{number}", self.krate),
            None => String::from(self.krate),
        }
    }
}

/// A layer, before it is proved.
#[derive(Drop)]
pub struct Divided<'p, 'a> {
    pub place: Place<'a>,
    pub selected: Selected<'p, 'a>,
    pub needs: Vec<Need>,
    /// What it exports, even if that is private.
    pub kept: BTreeSet<ItemId>,
    /// All that the crate's earlier layers have.
    pub below: BTreeSet<ItemId>,
}

impl Divided<'_, '_> {
    #[never_panics]
    pub fn imports(&self, plan: &Plan<'_>, id: ItemId) -> bool {
        !plan.is_own(id) || self.below.contains(&id)
    }
}

/// Whether some crate declares it, for another to define.
#[never_panics]
pub fn is_linked(items: &Items, id: ItemId) -> bool {
    items.find(id).is_some_and(|item| item.is_linked())
}

/// The logic keeps a type's MIR with what it owns. So a theorem has the linked types that its crate defines, and
/// not those that it declares.
#[never_panics]
pub fn move_linked_types(
    compiled: &Unit,
    items: &Items,
    below: &[Contracts],
) -> Result<Unit, Vec<Error>> {
    let mut declarations = compiled.declarations().to_vec();
    declarations.retain(|it| !is_linked(items, it.id()));
    for item in items.added() {
        if let Some(ty) = item.defines().and_then(|id| items.find(id))
            && ty.is_linked_type()
        {
            let mut found = below
                .iter()
                .filter_map(|it| it.declarations().declaration(ty.id()));
            let Some(declaration) = found.next() else {
                return Err(vec![Error::MissingContract(Name::new(ty.path().as_str()))]);
            };
            declarations.push(declaration.clone());
        }
    }
    Ok(Unit::new(compiled.functions().to_vec(), declarations))
}

#[never_panics]
fn declared_for_others(plan: &Plan<'_>) -> Vec<(ItemId, Name)> {
    let mut declared = Vec::new();
    for item in plan.items().all() {
        if item.is_linked() && item.krate() == plan.krate() {
            declared.push((item.id(), Name::new(item.path().as_str())));
        }
    }
    declared
}

#[never_panics]
fn divide<'p, 'a>(
    plan: &'p Plan<'a>,
    selected: &Selected<'p, 'a>,
) -> (Vec<Divided<'p, 'a>>, Divided<'p, 'a>) {
    let (uses, krate) = (uses_by_item(plan, selected), plan.krate());
    let mut definitions: BTreeSet<ItemId> = BTreeSet::from_iter(selected.mir.ids().into_iter());
    definitions.retain(|id| is_linked(plan.items(), *id));

    let groups = group(&uses, &definitions);
    let (mut rest, mut kept) = (selected.ids(), definitions.clone());
    for it in &groups {
        rest.retain(|id| !it.contains(id));
        kept.extend(imports_of(&uses, it).iter().map(|need| need.0));
    }
    let imports = imports_of(&uses, &rest);
    kept.extend(imports.iter().map(|need| need.0));

    let (mut lower, mut below) = (Vec::new(), BTreeSet::new());
    for own in groups {
        let mut starts = shared(&own, &definitions);
        if starts.is_empty() {
            starts = shared(&own, &kept);
        }
        lower.push(Divided {
            place: Place {
                krate,
                lower: Some(checked::to_u32(lower.len())),
            },
            selected: selected.only(&own),
            needs: reach(&uses, &own, starts),
            kept: kept.clone(),
            below: below.clone(),
        });
        below.extend(own);
    }
    let upper = Divided {
        place: Place { krate, lower: None },
        selected: selected.only(&rest),
        needs: imports,
        kept: BTreeSet::new(),
        below,
    };
    (lower, upper)
}

/// Groups the items by the definitions that lead to them. Those also lead to all that an item uses, so the groups
/// with more definitions come first.
#[never_panics]
fn group(uses: &UsesByItem, definitions: &BTreeSet<ItemId>) -> Vec<BTreeSet<ItemId>> {
    let own: BTreeSet<ItemId> = BTreeSet::from_iter(uses.keys().copied());
    let mut sources = BTreeMap::new();
    for definition in definitions {
        let mut reached = vec![*definition];
        reached.extend(reach(uses, &own, vec![*definition]).iter().map(|it| it.0));
        for id in reached.iter().filter(|id| own.contains(*id)) {
            sources.entry(*id).or_insert(Vec::new()).push(*definition);
        }
    }

    let mut groups = BTreeMap::new();
    for (id, from) in sources {
        groups
            .entry((from.len(), from))
            .or_insert(BTreeSet::new())
            .insert(id);
    }
    let mut all: Vec<BTreeSet<ItemId>> = groups.into_values().collect();
    all.reverse();
    all
}

#[never_panics]
fn shared(first: &BTreeSet<ItemId>, second: &BTreeSet<ItemId>) -> Vec<ItemId> {
    first
        .iter()
        .filter(|id| second.contains(*id))
        .copied()
        .collect()
}

/// What these items use of any others.
#[never_panics]
pub fn imports_of(uses: &UsesByItem, own: &BTreeSet<ItemId>) -> Vec<Need> {
    let mut imports = BTreeMap::new();
    for (user, used) in uses.iter().filter(|(user, _)| own.contains(*user)) {
        for id in used.iter().filter(|id| !own.contains(*id)) {
            imports.insert(*id, *user);
        }
    }
    imports.into_iter().collect()
}

/// It has an entry for each item. A type stays with its `Copy` and `Sync`. An opaque one also stays with its
/// functions, since they are proved at one choice of what it hides.
#[never_panics]
fn uses_by_item(plan: &Plan<'_>, selected: &Selected<'_, '_>) -> UsesByItem {
    let mut all = used_by_each(plan, selected);
    for id in selected.ids() {
        let mut beside: Vec<ItemId> = plan.markers_of(id).iter().map(|it| it.id()).collect();
        beside.extend(plan.opaque_type_of(id).map(|it| it.id()));
        for other in &beside {
            all.entry(*other).or_insert(Vec::new()).push(id);
        }

        beside.extend(plan.opaque_below(id).iter().map(|it| it.id()));
        all.entry(id).or_insert(Vec::new()).append(&mut beside);
    }
    all
}

/// All else that these lead to through `own`, nearest first.
#[never_panics]
fn reach(uses: &UsesByItem, own: &BTreeSet<ItemId>, mut round: Vec<ItemId>) -> Vec<Need> {
    let mut seen: BTreeSet<ItemId> = BTreeSet::from_iter(round.iter().copied());
    let mut needs = Vec::new();
    while !round.is_empty() {
        let mut next = Vec::new();
        for user in round.iter().filter(|id| own.contains(*id)) {
            let Some(used) = uses.get(user) else {
                continue;
            };
            for id in used {
                if seen.insert(*id) {
                    needs.push((*id, *user));
                    next.push(*id);
                }
            }
        }
        round = next;
    }
    needs
}
