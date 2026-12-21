// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Libraries that many crates load. They are indexed and checked once, and each crate takes a copy.

ghost { from Rattle.types.specs.Closure.Closed use KnowsItem };
ghost { from Rattle.types.specs.Internal.Needs use IsFound };
ghost {
  from Rattle.types.specs.Internal.Shared use ArePlaced, KnowsLibraries, place_of, shared_part
};
ghost { from Rattle.types.specs.Layout.Layers use FindsFiles };
ghost { from Rattle.types.specs.Layout.Lookup use item_at };
ghost { from RattleLemmas.Quantifiers use All };
ghost { from RattleLemmas.Tests use IsTrue, if◌then◌else◌ };
ghost { from native.List use get_elem? as slice_get };

mod placed;

use super::Items;
use super::changes::Changes;
use super::found::Found;
use super::layered::{Below, LayeredIndex};
use super::shared::Shared;
use crate::{Library, Needs};
use base::ItemId;
use encoding::Keys;
use limits::EffortConfig;
use placed::{Copied, Placed};
use std::sync::Arc;

impl Items {
    /// The libraries of `base`, with room for this many more items.
    pub fn copy_of(base: &Items, more: usize, shards: usize, limits: EffortConfig) -> Items
        requires { length base.now.added ≡ 0 }
        ensures { length result.added ≡ 0 }
    {
        let shared = base.shared.copy_with_room(more);
        let mut by_lang = [None; 256];
        by_lang.copy_from_slice(&base.by_lang);
        Items {
            libraries: base.libraries.as_slice().to_vec(),
            shared,
            added: Vec::new(),
            by_id: base.by_id.copy_with_room(more),
            found: Found::none(),
            by_lang,
            changes: Changes::new(false),
            settled: base.settled,
            shard_count: shards.max(1),
            limits: Box::new(limits),
        }
    }

    /// Whether the id means what it did after [`Self::start_with`].
    #[inline]
    pub fn is_as_started(&self, id: ItemId) -> bool {
        self.by_id.is_left_to_below(id)
    }

    /// The same as adding each library, but copies then share the index. It is false if they disagree or
    /// are too large, or if these items have a library already. The pair's files took their copies of
    /// the items of `parts` from those.
    pub fn start_with(
        &mut self,
        libraries: &[&Arc<Library>],
        pair: Option<Pair>,
        parts: &[usize],
    ) -> bool
        requires { length self.old.added ≡ 0 }
        ensures { length self.new.added ≡ 0 }
    {
        if !self.libraries.is_empty() {
            return false;
        }
        let Some(placed) = Placed::of(libraries, pair, parts) else {
            return false;
        };
        let Placed {
            index,
            first,
            second,
            rest,
            copies,
        } = placed;
        let Some(shared) = Shared::after(first, second, rest) else {
            return false;
        };
        self.place(index, shared);

        'libraries: for &library in libraries {
            self.list(library.clone());
            'langs: for &(lang, id) in library.langs() {
                self.set_lang(lang, Some(id));
            }
        }
        pair.is_some_and(|it| it.are_compared) || copies.iter().all(|it| self.has_same(it))
    }

    fn place(&mut self, index: Below, shared: Shared)
        ensures { self.new.added ≡ self.old.added }
    {
        self.changes.are_known = false;
        self.found.clear();
        self.settled = 0;
        self.by_id = LayeredIndex::above(index);
        self.shared = shared;
    }

    fn has_same(&self, copy: &Copied<'_>) -> bool {
        if let Some(earlier) = self.position(copy.id)
            && let Some((first, index)) = self.shared.get(earlier)
            && let Some(other) = self.libraries.get(first as usize)
            && other.packs_like(index as usize, copy.library, copy.position)
        {
            return true;
        }
        match (self.search(copy.id), copy.library.item(copy.position)) {
            (Some(first), Some(item)) => first.is_same(item),
            _ => false,
        }
    }

    /// Checks the libraries now, so that closing these items or a copy of them doesn't. `needs` may be
    /// those of any libraries.
    pub fn settle(&mut self, needs: &[&Needs])
        requires { length self.old.added ≡ 0 }
        ensures { self.new ≡ self.old }
    {
        self.settled = self.count_known(needs);
    }

    fn count_known(&self, needs: &[&Needs]) -> usize
        ensures { KnowsLibraries self.now self.now.libraries result }
    {
        let libraries = self.libraries();
        let finds_files = self.settled() == 0 && self.by_id.finds_files();
        for index in self.settled()..libraries.len() {
            if !self.knows_listed(index, &libraries[index], needs, finds_files) {
                return index;
            }
        }
        libraries.len()
    }

    /// The same as the next. It is quicker if no earlier library has any of its items.
    fn knows_listed(
        &self,
        number: usize,
        library: &Arc<Library>,
        needs: &[&Needs],
        finds_files: bool,
    ) -> bool
        requires listed { slice_get self.now.libraries number ≡ Some library.now }
        requires files { IsTrue finds_files → FindsFiles self.now.last_shard }
        ensures { IsTrue result → All (KnowsItem self.now) (library.now).items }
    {
        if self.finds_all(number, library, finds_files)
            && library.items.are_known_where_found(self)
        {
            return true;
        }
        self.knows_library(library, needs)
    }

    /// It is false unless the items are packed.
    fn finds_all(&self, number: usize, library: &Arc<Library>, finds_files: bool) -> bool
        requires listed { slice_get self.now.libraries number ≡ Some library.now }
        requires files { IsTrue finds_files → FindsFiles self.now.last_shard }
        ensures { IsTrue result → All (IsFound self.now) (library.now).items }
    {
        let Some(ids) = library.items.stored_ids() else {
            return false;
        };
        self.finds_ids(number, &ids, finds_files)
    }

    fn finds_ids(&self, library: usize, ids: &Keys, finds_files: bool) -> bool
        requires { IsTrue finds_files → FindsFiles self.now.last_shard }
        ensures { IsTrue result → ArePlaced self.now library ids.now.keys (length ids.now.keys) }
    {
        if finds_files && self.finds_in_file(library, ids) {
            return true;
        }
        self.finds_each(library, ids)
    }

    fn finds_in_file(&self, library: usize, ids: &Keys) -> bool
        requires { FindsFiles self.now.last_shard }
        ensures { IsTrue result → ArePlaced self.now library ids.now.keys (length ids.now.keys) }
    {
        let Some(start) = self.shared.start_of(library, ids.len()) else {
            return false;
        };
        self.by_id.has_file(start, ids)
    }

    fn finds_each(&self, library: usize, ids: &Keys) -> bool
        ensures { IsTrue result → ArePlaced self.now library ids.now.keys (length ids.now.keys) }
    {
        for position in 0..ids.len() {
            if !self.is_shared_from(ItemId::from_bits(ids.get(position)), library, position) {
                return false;
            }
        }
        true
    }

    #[inline]
    fn is_shared_from(&self, id: ItemId, library: usize, position: usize) -> bool
        ensures { IsTrue result → place_of self.now id ≡ Some (library, position) }
    {
        let Some(at) = self.position(id) else {
            return false;
        };
        match self.shared.get(at) {
            Some(it) => it.0 as usize == library && it.1 as usize == position,
            None => false,
        }
    }

    /// It may be false of a library that passes a full check.
    pub(crate) fn knows_library(&self, library: &Arc<Library>, needs: &[&Needs]) -> bool
        ensures { IsTrue result → All (KnowsItem self.now) (library.now).items }
    {
        if library.items.are_known_to(self) {
            return true;
        }
        for it in needs {
            if it.are_met(library, self) {
                return true;
            }
        }
        false
    }

    /// How many of the first libraries need no check.
    pub(crate) fn settled(&self) -> usize
        ensures { KnowsLibraries self.now self.now.libraries result }
    {
        self.settled
    }

    #[inline]
    pub(super) fn is_shared(&self, id: ItemId) -> bool
        ensures { result ≡ false → item_at (shared_part self.now) id ≡ None }
    {
        match self.position(id) {
            Some(position) => position < self.shared.len(),
            None => false,
        }
    }
}

/// Two of some libraries that have no id in common, whose items come first.
#[derive(Clone, Copy)]
pub struct Pair {
    pub first: u32,
    pub second: u32,
    /// Whether their ids are searched in their files. That saves an index, and makes each search longer.
    pub stays_in_files: bool,
    /// Whether the libraries were found to agree already.
    pub are_compared: bool,
}

#[inline]
pub(super) fn none_if(condition: bool, count: usize) -> usize
    ensures { result ≡ (if condition then 0 else count) }
{
    if condition { 0 } else { count }
}
