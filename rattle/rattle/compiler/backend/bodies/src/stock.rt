// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Items by their ids, which edits replace one at a time.

use crate::bodies::{Bodies, Declared, Defined, Visible};
use crate::changes::are_same;
use base::{ItemId, Name};
use std::collections::{HashMap, HashSet};

#[derive(Drop)]
pub struct Stock {
    functions: HashMap<ItemId, Defined>,
    declarations: HashMap<ItemId, Declared>,
    foreign: Vec<Name>,
    linked: Vec<Defined>,
}

/// Copies of some of a stock's items.
#[derive(Drop)]
pub struct Part {
    functions: Vec<Defined>,
    declarations: Vec<Declared>,
}

impl Part {
    pub fn new() -> Self {
        Part {
            functions: Vec::new(),
            declarations: Vec::new(),
        }
    }
}

impl Stock {
    pub fn new(foreign: Vec<Name>, linked: Vec<Defined>) -> Self {
        Stock {
            functions: HashMap::new(),
            declarations: HashMap::new(),
            foreign,
            linked,
        }
    }

    pub fn function(&self, id: ItemId) -> Option<&Defined> {
        self.functions.get(&id)
    }

    pub fn declaration(&self, id: ItemId) -> Option<&Declared> {
        self.declarations.get(&id)
    }

    pub fn has(&self, id: ItemId) -> bool {
        self.functions.contains_key(&id) || self.declarations.contains_key(&id)
    }

    pub fn foreign_names(&self) -> &[Name] {
        &self.foreign
    }

    pub fn linked_functions(&self) -> &[Defined] {
        &self.linked
    }

    pub fn has_externs(&self, foreign: &[Name], linked: &[Defined]) -> bool {
        self.foreign.as_slice() == foreign && are_same(&self.linked, linked)
    }

    /// Says whether all the new ids were free.
    pub fn replace(&mut self, removed: &Bodies, added: &Bodies) -> bool {
        'functions: for it in removed.functions() {
            self.remove_item(it.id);
        }
        'declarations: for it in removed.declarations() {
            self.remove_item(it.id);
        }
        let mut are_free = true;
        'new_functions: for it in added.functions() {
            are_free &= !self.has(it.id);
            self.add_function(it.clone());
        }
        'new_declarations: for it in added.declarations() {
            are_free &= !self.has(it.id);
            self.add_declaration(it.clone());
        }
        are_free
    }

    pub(crate) fn add_function(&mut self, function: Defined) {
        self.functions.insert(function.id, function);
    }

    pub(crate) fn add_declaration(&mut self, declared: Declared) {
        self.declarations.insert(declared.id, declared);
    }

    /// Says whether it was there.
    pub(crate) fn remove_item(&mut self, id: ItemId) -> bool {
        let was_function = self.functions.remove(&id).is_some();
        self.declarations.remove(&id).is_some() || was_function
    }

    /// Adds what code may name because it names this item.
    pub fn add_reachable_from(&self, id: ItemId, visible: Visible, out: &mut Vec<ItemId>) {
        if let Some(function) = self.function(id) {
            function.add_mentioned(visible, out);
        }
        if let Some(declared) = self.declaration(id) {
            declared.add_reachable(out);
        }
    }

    /// The same, and it copies the item.
    pub fn pick(&self, id: ItemId, visible: Visible, part: &mut Part, out: &mut Vec<ItemId>) {
        if let Some(function) = self.function(id) {
            function.add_mentioned(visible, out);
            part.functions.push(function.export(visible));
        }
        if let Some(declared) = self.declaration(id) {
            declared.add_reachable(out);
            part.declarations.push(declared.clone());
        }
    }

    /// The same as [`Self::part`] for their ids, in order.
    pub fn with_picked(&self, part: Part) -> Bodies {
        let Part {
            mut functions,
            mut declarations,
        } = part;
        functions.sort_unstable_by_key(|it| it.id);
        declarations.sort_unstable_by_key(|it| it.id);
        self.with_externs(functions, declarations)
    }

    /// Its items, and all that they mention.
    pub(crate) fn wanted(&self) -> Vec<ItemId> {
        let mut wanted = Vec::new();
        'functions: for it in self.functions.values() {
            wanted.push(it.id);
            it.add_mentioned(Visible::All, &mut wanted);
        }
        'declarations: for it in self.declarations.values() {
            wanted.push(it.id);
            it.add_reachable(&mut wanted);
        }
        wanted
    }

    pub fn to_bodies(&self) -> Bodies {
        let functions = self.functions.values().map(|it| it.clone()).collect();
        let declarations = self.declarations.values().map(|it| it.clone()).collect();
        self.with_externs(functions, declarations)
    }

    /// Those of these items that it has, and its foreign and linked functions.
    pub fn part(&self, ids: &[(ItemId, Visible)]) -> Bodies {
        let (mut functions, mut declarations) = (Vec::new(), Vec::new());
        for &(id, visible) in ids {
            functions.extend(self.function(id).map(|it| it.export(visible)));
            declarations.extend(self.declaration(id).map(|it| it.clone()));
        }
        self.with_externs(functions, declarations)
    }

    /// What [`Bodies::export`] gives for these roots, and the ids that it looked for.
    pub fn export_from(
        &self,
        mut pending: Vec<ItemId>,
        visible: Visible,
    ) -> (Bodies, HashSet<ItemId>) {
        let (mut seen, mut reached) = (HashSet::new(), Vec::new());
        while let Some(id) = pending.pop() {
            if !seen.insert(id) {
                continue;
            }
            reached.push((id, visible));
            if let Some(function) = self.function(id) {
                function.add_mentioned(visible, &mut pending);
            }
            if let Some(declared) = self.declaration(id) {
                declared.add_reachable(&mut pending);
            }
        }
        reached.sort_unstable_by_key(|it| it.0);
        (self.part(&reached), seen)
    }

    fn with_externs(&self, functions: Vec<Defined>, declarations: Vec<Declared>) -> Bodies {
        Bodies::with_foreign(functions, declarations, Vec::new(), self.foreign.clone()).with_linked(
            self.linked.clone(),
        )
    }
}
