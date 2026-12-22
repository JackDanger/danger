// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! How far each of a crate's modules and items is reachable.

use super::{Mention, add_mentions, id_at, shown};
use crate::Definitions;
use crate::names::Binding;
use crate::resolver::Place;
use base::ItemId;
use std::collections::{HashMap, HashSet};
use types::{Item, ItemKind, Origin, Parameter, Part, Ty, Visibility};
use walk::Distinct;

#[derive(Drop)]
pub(super) struct Reach {
    is_as_written: bool,
    /// It lacks those that reach only the module that they are in.
    found: HashMap<ItemId, Visibility>,
}

/// `to` reaches as far as both of `from` do, up to the limit.
#[derive(Clone, Copy)]
struct Edge {
    from: (ItemId, ItemId),
    to: ItemId,
    limit: Visibility,
}

impl Reach {
    /// Nothing reaches farther than this says.
    pub(super) fn as_written() -> Self {
        Reach {
            is_as_written: true,
            found: HashMap::new(),
        }
    }

    pub(super) fn new(definitions: &Definitions, places: &[Place<'_>]) -> Self {
        let mut graph = Graph {
            all: Vec::new(),
            from: HashMap::new(),
        };
        graph.add_names(definitions);
        for place in places {
            graph.add_item(definitions, place.id);
        }

        let mut reach = Reach {
            is_as_written: false,
            found: HashMap::new(),
        };
        let mut pending = graph.all.clone();
        while let Some(edge) = pending.pop() {
            if reach.widen(definitions, edge) {
                pending.extend_from_slice(graph.edges_from(edge.to));
            }
        }
        reach
    }

    #[inline(always)]
    pub(super) fn of(&self, definitions: &Definitions, id: ItemId) -> Visibility {
        if self.is_as_written {
            return written(definitions, id);
        }
        if let Some(&found) = self.found.get(&id) {
            return found;
        }

        let names = definitions.names();
        match definitions
            .home(id)
            .map(|home| home.module)
            .or(names.parent(id))
        {
            Some(module) => Visibility::Within(names.named_module(module)),
            None => Visibility::Public,
        }
    }

    fn widen(&mut self, definitions: &Definitions, edge: Edge) -> bool {
        let (first, second) = (
            self.of(definitions, edge.from.0),
            self.of(definitions, edge.from.1),
        );
        let new = narrower(
            definitions,
            narrower(definitions, first, second),
            edge.limit,
        );
        let old = self.of(definitions, edge.to);
        if new == old || !definitions.names().is_at_least(new, old) {
            return false;
        }
        self.found.insert(edge.to, new);
        true
    }
}

#[derive(Drop)]
struct Graph {
    all: Vec<Edge>,
    from: HashMap<ItemId, Vec<Edge>>,
}

impl Graph {
    fn edges_from(&self, id: ItemId) -> &[Edge] {
        match self.from.get(&id) {
            Some(edges) => edges.as_slice(),
            None => &[],
        }
    }

    fn add(&mut self, from: (ItemId, ItemId), to: ItemId, limit: Visibility) {
        let edge = Edge { from, to, limit };
        self.all.push(edge);
        self.index(from.0, edge);
        if from.1 != from.0 {
            self.index(from.1, edge);
        }
    }

    fn index(&mut self, from: ItemId, edge: Edge) {
        let mut edges = self.from.remove(&from).unwrap_or(Vec::new());
        edges.push(edge);
        self.from.insert(from, edges);
    }

    fn add_names(&mut self, definitions: &Definitions) {
        let names = definitions.names();
        for binding in names.added() {
            self.add_name(definitions, binding.parent, binding, binding.visibility);
        }

        let mut done = HashSet::new();
        for &(module, _, visibility) in names.globs() {
            if visibility != Visibility::Within(names.named_module(module)) && done.insert(module) {
                self.add_globs(definitions, module);
            }
        }
    }

    fn add_globs(&mut self, definitions: &Definitions, module: ItemId) {
        let (names, mut globs, mut opened) = (
            definitions.names(),
            Distinct::new(Vec::new()),
            HashSet::new(),
        );
        names.push_globs_into(module, &mut globs);
        for &(_, from) in globs.as_slice() {
            opened.insert(from);
        }

        for binding in names.added() {
            if opened.contains(&binding.parent)
                && let Ok(Some(visibility)) = names.visibility_in(module, binding)
            {
                self.add_name(definitions, module, binding, visibility);
            }
        }
    }

    /// No path leads into a block.
    fn add_name(
        &mut self,
        definitions: &Definitions,
        module: ItemId,
        binding: &Binding,
        limit: Visibility,
    ) {
        if !definitions.names().is_block(module) {
            self.add((module, module), binding.target.id(), limit);
        }
    }

    fn add_item(&mut self, definitions: &Definitions, id: ItemId) {
        let (Some(item), Some(home)) = (definitions.items().find(id), definitions.home(id)) else {
            return;
        };
        if matches!(item.kind(), ItemKind::Impl(it) if it.origin() == Origin::Derived) {
            return;
        }

        if let Some(owner) = home.owner {
            self.add((owner, owner), id, item.visibility());
        }
        if let Some(heads) = heads_of(item, definitions.names().root()) {
            self.add(heads, id, Visibility::Public);
        }
        for &(named, field) in &mentions(definitions, item) {
            if definitions.is_local(named) {
                self.add(
                    (id, id),
                    named,
                    narrower(definitions, field, written(definitions, named)),
                );
            }
        }
    }
}

/// An impl's type and its trait. The root stands for either if there is none.
fn heads_of(item: &Item, root: ItemId) -> Option<(ItemId, ItemId)> {
    let ItemKind::Impl(it) = item.kind() else {
        return None;
    };
    let subject = id_at(item.table(), it.self_ty()).unwrap_or(root);
    match it.implements() {
        Some(bound) => Some((subject, id_at(item.table(), bound)?)),
        None => Some((subject, root)),
    }
}

/// What it shows, and what its bounds have.
fn mentions(definitions: &Definitions, item: &Item) -> Vec<Mention> {
    let mut found = shown(definitions, item);
    for &bound in &bounds_of(item) {
        add_mentions(definitions, item, bound, Visibility::Public, &mut found);
    }
    found
}

fn bounds_of(item: &Item) -> Vec<Ty> {
    let mut bounds = Vec::new();
    for parameter in item.generics().parameters() {
        if let Parameter::Witness(bound) = parameter {
            bounds.push(*bound);
        }
    }

    match item.kind() {
        ItemKind::Type(it) => bounds.extend_from_slice(it.bounds()),
        ItemKind::Impl(it) => bounds.extend(it.implements()),
        ItemKind::Trait(it) => {
            for part in it.parts() {
                if let Part::Witness(bound) = part {
                    bounds.push(*bound);
                }
            }
        }
        _ => {}
    }
    bounds
}

/// Another crate's item counts as public.
pub(super) fn written(definitions: &Definitions, id: ItemId) -> Visibility {
    match definitions.items().find(id) {
        Some(item) if definitions.is_local(id) => item.visibility(),
        _ => Visibility::Public,
    }
}

pub(super) fn narrower(definitions: &Definitions, a: Visibility, b: Visibility) -> Visibility {
    if definitions.names().is_at_least(a, b) {
        b
    } else {
        a
    }
}
