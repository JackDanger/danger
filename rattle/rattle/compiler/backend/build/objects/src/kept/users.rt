// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finds the code that an edit reaches.

use super::stocks::Stocks;
use base::ItemId;
use mir::{FunctionRef, PackedFunction, Statement, Term};
use mir_library::{Bodies, Visible};
use specializer::{Library, Use};
use std::collections::{HashMap, HashSet};

#[derive(Drop)]
pub(super) struct Users {
    /// What mentions each item, or has done so.
    of_item: HashMap<ItemId, Vec<User>>,
    /// What has looked into each function's body, or each instance's code.
    of_body: HashMap<ItemId, Vec<ItemId>>,
    /// The same for statics, whose trips are made for all that name them.
    statics: HashMap<ItemId, Vec<ItemId>>,
    /// The functions whose callers read only the header. They aren't copied, and aren't small.
    closed: HashSet<ItemId>,
}

#[derive(Drop)]
pub(super) struct Stale {
    pub(super) all: HashSet<ItemId>,
    /// Those of them that have taken along all that mentions them.
    named: HashSet<ItemId>,
}

impl Stale {
    fn new() -> Self {
        Stale {
            all: HashSet::new(),
            named: HashSet::new(),
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct User {
    id: ItemId,
    kind: Kind,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    Function,
    Declaration,
    /// Its description names what it is made from.
    Instance,
}

impl Users {
    pub(super) fn new() -> Self {
        Users {
            of_item: HashMap::new(),
            of_body: HashMap::new(),
            statics: HashMap::new(),
            closed: HashSet::new(),
        }
    }

    pub(super) fn of(all: &[&Bodies]) -> Self {
        let mut users = Users::new();
        for bodies in all {
            users.add_items(bodies);
        }
        users
    }

    /// Gives the changed items, and all whose code may depend on them unless a function opens.
    pub(super) fn update(
        &mut self,
        stocks: Stocks<'_>,
        changed: &[ItemId],
        redeclared: &[ItemId],
    ) -> Stale {
        let (mut stale, mut named) = (Stale::new(), redeclared.to_vec());
        'changed: for &id in changed {
            stale.all.insert(id);
            // Its body also says how to call it.
            if !matches!(stocks.find_function(id), Some(it) if it.header.is_some()) {
                named.push(id);
            }
        }
        'redeclared: for id in &named {
            self.closed.remove(id);
        }
        self.spread_from(named, changed.to_vec(), &mut stale);

        let picked = stocks.pick(changed);
        self.add_items(&picked.own);
        'below: for bodies in &picked.below {
            self.add_items(bodies);
        }
        stale
    }

    pub(super) fn is_closed(&self, id: ItemId) -> bool {
        self.closed.contains(&id)
    }

    /// Adds all that has looked into these bodies, and gives what is new.
    pub(super) fn spread(&self, bodies: Vec<ItemId>, stale: &mut Stale) -> Vec<ItemId> {
        self.spread_from(Vec::new(), bodies, stale)
    }

    /// An item that is `named` takes along all that mentions it.
    fn spread_from(
        &self,
        mut named: Vec<ItemId>,
        mut bodies: Vec<ItemId>,
        stale: &mut Stale,
    ) -> Vec<ItemId> {
        let (mut added, mut found) = (Vec::new(), Vec::new());
        'search: loop {
            if let Some(id) = named.pop() {
                if stale.named.insert(id) {
                    found.push(id);
                    self.add_mentioning(id, &mut named, &mut found);
                }
            } else if let Some(id) = bodies.pop() {
                self.add_readers(id, &mut named, &mut found);
            } else {
                return added;
            }
            'found: while let Some(id) = found.pop() {
                if stale.all.insert(id) {
                    bodies.push(id);
                    added.push(id);
                }
            }
        }
    }

    fn add_mentioning(&self, id: ItemId, named: &mut Vec<ItemId>, found: &mut Vec<ItemId>) {
        let Some(users) = self.of_item.get(&id) else {
            return;
        };
        for user in users {
            if user.kind == Kind::Declaration {
                named.push(user.id);
            } else {
                found.push(user.id);
            }
        }
    }

    /// A function's private copies go with it, even if it is closed.
    fn add_readers(&self, id: ItemId, named: &mut Vec<ItemId>, found: &mut Vec<ItemId>) {
        if let Some(statics) = self.statics.get(&id) {
            named.extend_from_slice(statics);
        }
        if !self.closed.contains(&id) {
            if let Some(readers) = self.of_body.get(&id) {
                found.extend_from_slice(readers);
            }
        } else if let Some(users) = self.of_item.get(&id) {
            for user in users {
                if user.kind == Kind::Instance {
                    found.push(user.id);
                }
            }
        }
    }

    pub(super) fn add_uses(&mut self, uses: Vec<Use>, by_statics: Vec<Use>) {
        add_new(&mut self.of_body, uses);
        add_new(&mut self.statics, by_statics);
    }

    /// For items that have just been made. Gives those whose callers now look into them.
    pub(super) fn note_made(
        &mut self,
        library: &Library<'_, '_>,
        made: &[ItemId],
        small: &[ItemId],
    ) -> Vec<ItemId> {
        let (small, mut opened): (HashSet<ItemId>, _) = (
            small.iter().copied().collect(),
            Vec::new(),
        );
        for &id in made {
            if is_plain(library, id) && !small.contains(&id) {
                self.closed.insert(id);
            } else if self.closed.remove(&id) {
                opened.push(id);
            }
        }
        opened
    }

    pub(super) fn add_instance(&mut self, id: ItemId, description: &PackedFunction) {
        let (function, mut mentioned) = (description.get(), Vec::new());
        'terms: for term in function.generics.terms.clone() {
            if let Term::Named(item, _) | Term::Impl(item, _) = term {
                mentioned.push(item);
            }
        }
        'calls: for statement in function.body.clone() {
            if let Statement::Call(_, FunctionRef::Function(item, _), _) = statement {
                mentioned.push(item);
            }
        }
        let kind = Kind::Instance;
        self.add(User { id, kind }, &mut mentioned);
    }

    fn add_items(&mut self, bodies: &Bodies) {
        let mut mentioned = Vec::new();
        'functions: for it in bodies.functions() {
            it.add_mentioned(Visible::All, &mut mentioned);
            let (id, kind) = (it.id, Kind::Function);
            self.add(User { id, kind }, &mut mentioned);
        }
        'declarations: for it in bodies.declarations() {
            it.add_reachable(&mut mentioned);
            let (id, kind) = (it.id, Kind::Declaration);
            self.add(User { id, kind }, &mut mentioned);
        }
    }

    /// Empties the list.
    fn add(&mut self, user: User, mentioned: &mut Vec<ItemId>) {
        while let Some(id) = mentioned.pop() {
            let users = self.of_item.entry(id).or_default();
            if users.last() != Some(&user) {
                users.push(user);
            }
        }
    }
}

fn is_plain(library: &Library<'_, '_>, id: ItemId) -> bool {
    matches!(library.own_function(id), Some(it) if !it.is_generic && it.header.is_some())
}

/// Each list stays sorted.
fn add_new(known: &mut HashMap<ItemId, Vec<ItemId>>, mut uses: Vec<Use>) {
    uses.sort_unstable();
    uses.dedup();
    for (used, user) in uses {
        let users = known.entry(used).or_default();
        if !matches!(users.last(), Some(last) if *last >= user) {
            users.push(user);
        } else if let Err(position) = users.binary_search(&user) {
            users.insert(position, user);
        }
    }
}
