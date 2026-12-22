// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Keeping each id to one path.
//!
//! An id is a hash, and an author can give a name any id. So no two paths that a crate knows may share
//! one, counting the paths that they start with. A path's last name and id decide its parent's id, so
//! a lookup by id then has to compare only that name.

pub(crate) mod stored;

ghost {
  from Rattle.resolve.specs.Paths use HasNoParent, IsIdOf, IsParentOf, above_crates as no_path
};
ghost { from RattleLemmas.Options use MatchOption };

use crate::collect::Tree;
use crate::names::ALL_CRATES;
use crate::{Definitions, Diagnostic, Error, Interface};
use base::{ItemId, ItemPath, Name};
use std::collections::HashMap;
use std::sync::Arc;
use stored::StoredPaths;
use types::{FullName, Item, ItemKind, Origin};

/// The ids of a crate's and its dependencies' roots, modules, blocks and macros, and of its expansions.
/// The table of items refuses any collision between two of its own.
#[derive(Clone, Drop)]
pub(crate) struct Paths {
    by_id: HashMap<ItemId, Name>,
    /// Clones share these, which have other ids than those above.
    shared: Arc<HashMap<ItemId, Name>>,
    /// And these, which count last.
    in_place: Vec<Arc<StoredPaths>>,
}

impl Paths {
    pub(crate) fn new() -> Self {
        let mut paths = Paths {
            by_id: HashMap::new(),
            shared: Arc::new(HashMap::new()),
            in_place: Vec::new(),
        };
        paths.reserve(above_crates());
        paths.reserve(ItemId::root(ALL_CRATES));
        // An object's list of versions has this id.
        paths.reserve(ItemId::root("use"));
        paths
    }

    /// The same paths, in a form that is cheap to clone.
    pub(crate) fn into_shared(self) -> Self {
        let Paths {
            by_id,
            shared,
            in_place,
        } = self;
        let mut all = (*shared).clone();
        for (id, path) in by_id {
            all.insert(id, path);
        }
        Paths {
            by_id: HashMap::new(),
            shared: Arc::new(all),
            in_place,
        }
    }

    /// Takes an id that no path may have. It is false if the id is taken.
    pub(crate) fn reserve(&mut self, id: ItemId) -> bool {
        self.get(id).is_none() && self.claim_id(id, "")
    }

    /// It is false if another path has the id.
    pub(crate) fn claim(&mut self, path: &FullName) -> bool {
        self.claim_id(path.id(), path.as_str())
    }

    /// The same for a path and for each that it starts with. Only this claims another crate's paths, so
    /// it stops at one that it finds claimed.
    fn claim_with_parents(&mut self, path: &str) -> bool {
        let mut next = Some(path);
        while let Some(text) = next {
            let id = id_of(text);
            if let Some(earlier) = self.get(id) {
                return earlier == text;
            }
            self.by_id.insert(id, Name::new(text));
            next = parent_of(text);
        }
        true
    }

    /// The ids that claiming this path would take.
    pub(crate) fn push_unclaimed(&self, path: &str, ids: &mut Vec<ItemId>) {
        let mut next = Some(path);
        while let Some(text) = next
            && self.get(id_of(text)).is_none()
        {
            ids.push(id_of(text));
            next = parent_of(text);
        }
    }

    /// Later steps find these paths by id, so they are taken even if they are absent.
    pub(crate) fn claim_crate(&mut self, krate: &str) -> bool {
        self.claim_with_parents(&format!("{krate}::main")) && self.claim_library()
    }

    pub(crate) fn claim_library(&mut self) -> bool {
        self.claim_with_parents("std::prelude::unconfined")
            && self.claim_with_parents("os::thread_local::destroy_all")
            && self.claim_with_parents("std::lang::rust::names")
            && self.claim_with_parents("std::lang::rust::native")
            && self.claim_with_parents("std::lang::rust::prelude")
    }

    pub(crate) fn claim_interface(&mut self, interface: &Interface) -> bool {
        let mut are_distinct = self.claim_with_parents(interface.krate());
        for path in interface.paths() {
            are_distinct &= self.claim_with_parents(path.as_str());
        }
        are_distinct
    }

    /// The same, for paths that stay in their file.
    pub(crate) fn claim_in_place(&mut self, paths: &Arc<StoredPaths>) -> bool {
        let agrees = |(id, path): (&ItemId, &Name)| paths.get(*id).unwrap_or(path.as_str())
            == path.as_str();
        let are_distinct = self.by_id.iter().all(agrees)
            && self.shared.iter().all(agrees)
            && paths.agree_with(&self.in_place);
        self.in_place.push(paths.clone());
        are_distinct
    }

    fn claim_id(&mut self, id: ItemId, path: &str) -> bool {
        if let Some(earlier) = self.get(id) {
            return earlier == path;
        }
        self.by_id.insert(id, Name::new(path));
        true
    }

    pub(crate) fn get(&self, id: ItemId) -> Option<&str> {
        if let Some(path) = self.by_id.get(&id).or_else(|| self.shared.get(&id)) {
            return Some(path.as_str());
        }
        self.in_place.iter().find_map(|it| it.get(id))
    }

    pub(crate) fn ids(&self) -> Vec<ItemId> {
        let mut ids = self.shared_ids();
        ids.append(&mut self.unshared_ids());
        ids
    }

    /// One may come twice.
    fn shared_ids(&self) -> Vec<ItemId> {
        let mut ids: Vec<ItemId> = self.shared.keys().copied().collect();
        for paths in &self.in_place {
            paths.push_ids(&mut ids);
        }
        ids
    }

    pub(crate) fn shared_count(&self) -> usize {
        let mut count = self.shared.len();
        for paths in &self.in_place {
            count = count.saturating_add(paths.len());
        }
        count
    }

    pub(crate) fn unshared_ids(&self) -> Vec<ItemId> {
        self.by_id.keys().copied().collect()
    }

    /// Whether something else has the item's id. A function may have a module's path, but its future may not.
    pub(crate) fn collides(&self, item: &Item) -> bool {
        matches!(self.get(item.id()), Some(path) if path != item.path().as_str() || is_future(item))
    }
}

impl Definitions {
    /// The ids of the paths that aren't items', such as modules and macros, unless none is wanted.
    pub fn other_paths_for(&self, wanted: &HashMap<ItemId, ItemId>) -> Vec<ItemId> {
        let are_few = wanted.len() < self.paths.shared_count();
        if are_few && wanted.keys().all(|id| self.paths.get(*id).is_none()) {
            return Vec::new();
        }
        self.paths.ids()
    }

    pub(crate) fn colliding_item(&self) -> Option<ItemId> {
        // The shared paths were tested with the items that are shared with them.
        for id in self.paths.shared_ids() {
            if !self.items().is_as_started(id) && self.has_colliding_item(id) {
                return Some(id);
            }
        }
        for &id in self.paths.by_id.keys() {
            if self.has_colliding_item(id) {
                return Some(id);
            }
        }
        None
    }

    /// The part of that test which it takes as done.
    pub(crate) fn shared_paths_collide(&self) -> bool {
        let ids = self.paths.shared_ids();
        ids.iter().any(|id| self.has_colliding_item(*id))
    }

    fn has_colliding_item(&self, id: ItemId) -> bool {
        matches!(self.items().find(id), Some(item) if self.paths.collides(item))
    }

    pub(crate) fn why_it_collides(&self, id: ItemId) -> Error {
        if self.paths.get(id).map(|it| it.as_bytes()) == self.path_of(id) {
            Error::FutureNameTaken
        } else {
            Error::IdCollision
        }
    }

    /// A function's future or returned type is looked up before it is defined, which must find no other item.
    pub(crate) fn check_unwritten(&self, unwritten: &[Item]) -> Result<(), Error> {
        for item in unwritten {
            if let Some(other) = self.items().find(item.id()) {
                if other.path() != item.path() {
                    return Err(Error::IdCollision);
                } else if is_future(item) && !is_future(other) {
                    return Err(Error::FutureNameTaken);
                }
            }
        }
        Ok(())
    }

    /// A collision can cause an error that stops resolution before both items are defined.
    pub(crate) fn collision_behind(
        &self,
        errors: &[Diagnostic],
        tree: &Tree<'_>,
    ) -> Option<Diagnostic> {
        if errors.is_empty() || has_collision(errors) {
            return None;
        }

        let mut earlier = Paths::new();
        for (_, entry) in tree.declared() {
            let path = &entry.path;
            if !earlier.claim(path)
                || matches!(self.path_of(path.id()), Some(other) if other != path.as_str().as_bytes())
            {
                let span = entry.item.span();
                return Some(Diagnostic::new(entry.file, span, Error::IdCollision));
            }
        }
        None
    }

    /// The path of whatever has this id. It is empty for something that has none.
    pub fn path_of(&self, id: ItemId) -> Option<&[u8]> {
        match self.items().path_of(id) {
            Some(path) => Some(path),
            None => Some(self.paths.get(id)?.as_bytes()),
        }
    }

    /// Whether it is what [`Self::path_of`] gives, if that gives any.
    pub fn has_path(&self, id: ItemId, path: &[u8]) -> Option<bool> {
        match self.items().has_path(id, path) {
            Some(has) => Some(has),
            None => Some(self.paths.get(id)?.as_bytes() == path),
        }
    }

    /// For an interface with a name or an item that differs from the one that is loaded.
    pub(crate) fn why_it_disagrees(&self, interface: &Interface) -> Error {
        for binding in interface.bindings() {
            if self.names().collides(binding) {
                return Error::IdCollision;
            }
        }
        for item in interface.items() {
            if matches!(self.path_of(item.id()), Some(path) if path != item.path().as_str().as_bytes())
            {
                return Error::IdCollision;
            }
        }
        Error::StaleInterface
    }
}

pub(crate) fn has_collision(errors: &[Diagnostic]) -> bool {
    errors.iter().any(|it| it.error == Error::IdCollision)
}

pub(super) fn is_future(item: &Item) -> bool {
    matches!(item.kind(), ItemKind::Type(it) if matches!(it.origin(), Origin::Coroutine(_)))
}

/// The id of the empty path, whose children are the crates.
fn above_crates() -> ItemId
    ensures { result ≡ no_path }
{
    ItemPath::new(Vec::new()).id()
}

pub(crate) fn id_of(path: &str) -> ItemId
    ensures { IsIdOf path.now result }
{
    let mut id = above_crates();
    for name in path.split("::") {
        id = id.child(name);
    }
    id
}

pub(crate) fn parent_of(path: &str) -> Option<&str>
    ensures { MatchOption result (HasNoParent path.now) λ it. IsParentOf it.now path.now }
{
    Some(path.rsplit_once("::")?.0)
}
