// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which `macro_rules!` a name alone means.
//!
//! A macro is in scope in its module and in those inside it. `#[macro_use]` on a module widens that to
//! its parent. Order matters only if several macros of one name are in scope, counting the prelude's.
//! Then a use means the last one that is defined before it.

use super::{Binding, Names, Namespace, Target};
use crate::Error;
use crate::collect::FileId;
use base::{ItemId, Name, Span};
use std::collections::{HashMap, HashSet};
use types::Visibility;

/// An offset in one of the sources.
#[derive(Clone, Copy)]
pub(crate) struct Position {
    file: usize,
    offset: u32,
}

impl Position {
    pub(crate) fn new(file: FileId, start: Span) -> Self {
        Position {
            file: file.index,
            offset: start.start(),
        }
    }
}

#[derive(Drop)]
struct Definition {
    id: ItemId,
    module: ItemId,
    /// The outermost module that sees it.
    scope: ItemId,
    place: Position,
}

/// An update in place leaves its offsets stale. So in a crate that needs them, it can't move an item.
#[derive(Drop)]
pub(super) struct Rules {
    by_name: HashMap<String, Vec<Definition>>,
    /// Where each source but the root is declared, or was expanded.
    parents: HashMap<usize, Position>,
    /// The modules that say `#[macro_use]`.
    open: HashSet<ItemId>,
}

/// Every `macro_rules!` of a crate, in the order of its text.
#[derive(Drop)]
pub(crate) struct MacroOrder {
    places: Vec<Vec<u32>>,
    /// Each one's id, and the outermost module that sees it.
    pub(crate) macros: Vec<(ItemId, ItemId)>,
}

impl Rules {
    pub(super) fn new() -> Self {
        Rules {
            by_name: HashMap::new(),
            parents: HashMap::new(),
            open: HashSet::new(),
        }
    }

    fn named(&self, name: &str) -> &[Definition] {
        match self.by_name.get(name) {
            Some(all) => all.as_slice(),
            None => &[],
        }
    }

    /// Its offset, and then that of each source that it is in, up to the root.
    fn offsets(&self, mut place: Position) -> Vec<u32> {
        let mut offsets = vec![place.offset];
        while let Some(&parent) = self.parents.get(&place.file) {
            offsets.push(parent.offset);
            place = parent;
        }
        offsets
    }

    fn offsets_from_root(&self, place: Position) -> Vec<u32> {
        let mut offsets = self.offsets(place);
        offsets.reverse();
        offsets
    }

    fn is_before(&self, first: Position, second: Position) -> bool {
        let (mut these, mut those) = (self.offsets(first), self.offsets(second));
        while let (Some(this), Some(that)) = (these.pop(), those.pop()) {
            if this != that {
                return this < that;
            }
        }
        false
    }
}

impl Names {
    pub(crate) fn place_source(&mut self, file: usize, parent: Position) {
        self.rules.parents.insert(file, parent);
    }

    pub(crate) fn is_placed(&self, file: usize) -> bool {
        self.rules.parents.contains_key(&file)
    }

    /// Where in a source this is, or else the item that it was expanded or hoisted from.
    pub(crate) fn offset_in(&self, file: usize, mut position: Position) -> Option<u32> {
        while position.file != file {
            position = *self.rules.parents.get(&position.file)?;
        }
        Some(position.offset)
    }

    pub(crate) fn open_macros(&mut self, module: ItemId) {
        self.rules.open.insert(module);
    }

    pub(crate) fn define_rules(
        &mut self,
        module: ItemId,
        name: &str,
        id: ItemId,
        place: Position,
    ) -> Result<(), Error> {
        let mut scope = module;
        while self.rules.open.contains(&scope)
            && let Some(parent) = self.parent(scope)
        {
            scope = parent;
        }

        let mut all = self.rules.by_name.remove(name).unwrap_or(Vec::new());
        all.push(Definition {
            id,
            module,
            scope,
            place,
        });
        self.rules.by_name.insert(String::from(name), all);

        // Only the first of its scope is bound, which is enough to tell an edit's readers.
        let binding = Binding {
            parent: scope,
            name: Name::new(name),
            namespace: Namespace::Rules,
            target: Target::Item(id),
            visibility: Visibility::Within(scope),
        };
        if self.collides(&binding) {
            return Err(Error::IdCollision);
        }
        self.bind(binding);
        Ok(())
    }

    /// `found` is what the name means as a path. `place` is needed only if [`Self::needs_order`].
    pub(crate) fn with_rules(
        &self,
        module: ItemId,
        place: Option<Position>,
        name: &str,
        found: Result<Target, Error>,
    ) -> Result<Target, Error> {
        let visible = self.rules_in(module, name);
        let Some(&first) = visible.first() else {
            return found;
        };

        let is_unknown = found == Err(Error::UnknownName) && !is_kept_for_prelude(name);
        if visible.len() == 1 && (is_unknown || found == Ok(Target::Item(first.id))) {
            return Ok(Target::Item(first.id));
        }

        let Some(last) = self.last_before(&visible, place.ok_or(Error::AmbiguousName)?) else {
            return found;
        };
        if self.may_hide(module, last, name, found)
            || visible.iter().any(|it| found == Ok(Target::Item(it.id)))
        {
            Ok(Target::Item(last.id))
        } else {
            Err(Error::AmbiguousName)
        }
    }

    /// Whether this is a `macro_rules!` that a call sees by its place in the text. `place` is needed only
    /// if [`Self::needs_order`].
    pub(crate) fn sees_rules(
        &self,
        module: ItemId,
        place: Option<Position>,
        name: &str,
        id: ItemId,
    ) -> bool {
        for definition in self.rules_in(module, name) {
            if definition.id == id {
                return !matches!(place, Some(call) if self.rules.is_before(call, definition.place));
            }
        }
        false
    }

    pub(crate) fn defines_rules(&self, module: ItemId, name: &str, id: ItemId) -> bool {
        for definition in self.rules.named(name) {
            if definition.id == id && definition.module == module {
                return true;
            }
        }
        false
    }

    /// A macro hides the prelude's, and what its own module imports.
    fn may_hide(
        &self,
        caller: ItemId,
        definition: &Definition,
        name: &str,
        found: Result<Target, Error>,
    ) -> bool {
        found
            == self
                .fallback(caller, name, Namespace::Macros)
                .ok_or(Error::UnknownName)
            || (self.named_module(caller) == self.named_module(definition.module)
                && found == self.first(definition.module, name, Namespace::Macros))
    }

    /// Whether one macro hides another anywhere in the crate.
    pub(crate) fn needs_order(&self) -> bool {
        for (name, all) in self.rules.by_name.iter() {
            if all.iter().any(|it| self.has_rival(name, it)) {
                return true;
            }
        }
        !self.rules.by_name.is_empty() && self.imports_a_rival()
    }

    /// Whether some module has another macro, or a glob of one, under the name of a `macro_rules!`.
    fn imports_a_rival(&self) -> bool {
        let mut offered = Vec::new();
        for &(_, from, _) in self.globs() {
            self.push_shared(from, &mut offered);
        }
        self.added().iter().any(|it| self.is_rival(it))
            || offered.iter().any(|it| self.is_rival(it))
    }

    fn is_rival(&self, binding: &Binding) -> bool {
        if binding.namespace != Namespace::Macros {
            return false;
        }
        let namesakes = self.rules.named(binding.name.as_str());
        namesakes.iter().any(|it| it.id != binding.target.id())
    }

    pub(crate) fn macro_order(&self) -> MacroOrder {
        let mut all = Vec::new();
        for (_, definitions) in self.rules.by_name.iter() {
            for it in definitions {
                all.push((self.rules.offsets_from_root(it.place), (it.id, it.scope)));
            }
        }
        all.sort_by(|this, that| this.0.as_slice().cmp(&that.0.as_slice()));

        let mut order = MacroOrder {
            places: Vec::new(),
            macros: Vec::new(),
        };
        for (place, defined) in all {
            order.places.push(place);
            order.macros.push(defined);
        }
        order
    }

    /// How many macros are defined before a place.
    pub(crate) fn rank(&self, order: &MacroOrder, place: Position) -> usize {
        let offsets = self.rules.offsets_from_root(place);
        order
            .places
            .partition_point(|it| it.as_slice() < offsets.as_slice())
    }

    fn has_rival(&self, name: &str, definition: &Definition) -> bool {
        let mut next = Some(definition.scope);
        while let Some(scope) = next {
            if matches!(self.get(scope, name, Namespace::Rules), Some(it) if it.target.id() != definition.id)
            {
                return true;
            }
            next = self.parent(scope);
        }
        self.fallback(self.root, name, Namespace::Macros).is_some() || is_kept_for_prelude(name)
    }

    fn rules_in(&self, module: ItemId, name: &str) -> Vec<&Definition> {
        let mut visible = Vec::new();
        for definition in self.rules.named(name) {
            if self.can_see(module, Visibility::Within(definition.scope)) {
                visible.push(definition);
            }
        }
        visible
    }

    fn last_before<'d>(
        &self,
        definitions: &[&'d Definition],
        place: Position,
    ) -> Option<&'d Definition> {
        let mut last: Option<&'d Definition> = None;
        for &definition in definitions {
            if self.rules.is_before(definition.place, place)
                && !matches!(last, Some(other) if self.rules.is_before(definition.place, other.place))
            {
                last = Some(definition);
            }
        }
        last
    }
}

/// Programs expect these in the prelude, so a call before a definition doesn't mean that one.
fn is_kept_for_prelude(name: &str) -> bool {
    matches!(
        name,
        "column"
            | "dbg"
            | "env"
            | "file"
            | "include"
            | "include_bytes"
            | "include_str"
            | "line"
            | "module_path"
            | "option_env"
            | "thread_local"
    )
}
