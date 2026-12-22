// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Adding what a step made to the definitions.

ghost {
  from Rattle.resolve.specs.Presence use Advances, AreBatches, AreMade, CanJoin, IsLocated, Replaces
};
ghost { from Rattle.resolve.specs.Terms use HasItem };
ghost { from Rattle.types.specs.Closure.Closed use HasItsTraits, HasTraits };
ghost { from RattleLemmas.Quantifiers use All };
ghost { from RattleLemmas.Results use IfErr, OnOk };

use crate::Error;
use crate::collect::FileId;
use crate::definitions::Home;
use crate::definitions::index::Listing;
use crate::error::Outcome;
use crate::resolver::forms::Forms;
use crate::resolver::{Place, Resolver, check_allowed};
use crate::steps::made::Made;
use crate::steps::{self, Batch};
use base::ItemId;
use pool::Pool;
use types::{Item, Items};

impl<'s> Resolver<'s> {
    pub(super) fn add_and_replace(&mut self, pool: &Pool, batches: Vec<Batch<'s>>)
        requires located { IsLocated self.old }
        requires traits { HasTraits self.old.definitions.items }
        requires all {
            All (λ it. All (Replaces self.old.definitions.items) it.edited) batches
        }
        requires made { AreBatches self.old.definitions.items batches }
        ensures { Advances self.old self.new }
    {
        let mut earlier = Vec::with_capacity(batches.len());
        for batch in &batches {
            earlier.push(self.replace_each(&batch.edited));
        }
        parallel::drop_all(pool, earlier);
        self.add_all(pool, batches);
    }

    /// Gives the earlier versions, for the caller to free in parallel.
    fn replace_each(&mut self, items: &[Item]) -> Vec<Item>
        requires located { IsLocated self.old }
        requires items { All (Replaces self.old.definitions.items) items.now }
        requires traits { HasTraits self.old.definitions.items }
        ensures { Advances self.old self.new }
    {
        let mut earlier = Vec::with_capacity(items.len());
        for item in items {
            earlier.push(self.definitions.items().present(item.id()).clone());
            self.definitions.put(item.clone());
        }
        earlier
    }

    pub(super) fn add_all(&mut self, pool: &Pool, batches: Vec<Batch<'s>>)
        requires given { IsLocated self.old }
        requires made { AreBatches self.old.definitions.items batches }
        ensures { Advances self.old self.new }
    {
        let is_plain = !batches.iter().any(|it| it.has_lang_item);
        let (mut homes, mut listings) = (Vec::with_capacity(steps::count_in(&batches)), Vec::new());
        for batch in batches {
            self.add_batch(batch, is_plain, &mut homes, &mut listings);
        }
        self.definitions.note_all(pool, &homes, &listings);
    }

    fn add_batch(
        &mut self,
        batch: Batch<'s>,
        is_plain: bool,
        homes: &mut Vec<(ItemId, Home)>,
        listings: &mut Vec<Listing>,
    )
        requires located { IsLocated self.old }
        requires made { AreMade self.old.definitions.items batch.made }
        ensures { Advances self.old self.new }
    {
        let (made, errors) = batch.into_parts();
        homes.reserve(count_new(self.definitions.items(), &made));
        self.add_each(made, is_plain, homes, listings);
        self.report_all(&errors);
    }

    fn add_each(
        &mut self,
        all: Vec<Made<'s>>,
        is_plain: bool,
        homes: &mut Vec<(ItemId, Home)>,
        listings: &mut Vec<Listing>,
    )
        requires given { IsLocated self.old }
        requires made { AreMade self.old.definitions.items all }
        ensures { Advances self.old self.new }
    {
        for it in all {
            self.add(it, is_plain, homes, listings);
        }
    }

    /// The usual item is new, and this doesn't read it, since another thread wrote it.
    #[inline]
    pub(super) fn add(
        &mut self,
        made: Made<'s>,
        is_plain: bool,
        homes: &mut Vec<(ItemId, Home)>,
        listings: &mut Vec<Listing>,
    )
        requires given { IsLocated self.old }
        requires names { HasItsTraits self.old.definitions.items made.item }
        ensures { Advances self.old self.new }
    {
        let Made {
            id,
            item,
            home,
            file,
            source,
            listing,
        } = made;
        if !is_plain {
            return self.add_slowly(file, item, home, source);
        }
        if let Err(item) = self.add_new(id, item) {
            return self.add_slowly(file, item, home, source);
        }

        homes.push((id, home));
        listings.extend(listing);
        self.locate(Place {
            id,
            module: home.module,
            file,
            item: source.item(),
            origin: source,
        });
    }

    #[inline]
    pub(super) fn add_new(&mut self, id: ItemId, item: Item) -> Result<(), Item>
        requires located { IsLocated self.old }
        requires id { id ≡ item.path.id }
        requires joins { CanJoin self.old.definitions.items item }
        ensures advances { Advances self.old self.new }
        ensures added { OnOk result (HasItem self.new.definitions.items id) }
        ensures taken { IfErr result (λ it. (it ≡ item) × (self.new.definitions.items ≡ self.old.definitions.items)) }
    {
        self.definitions.add_new(id, item)
    }

    fn locate(&mut self, location: Place<'s>)
        requires located { IsLocated self.old }
        requires item { HasItem self.old.definitions.items location.id }
        ensures keeps { Advances self.old self.new }
        ensures errors { self.new.errors ≡ self.old.errors }
    {
        self.locations.push(location);
    }

    fn add_slowly(&mut self, file: FileId, item: Item, home: Home, source: syntax::ItemIn<'s>)
        requires given { IsLocated self.old }
        requires joins { CanJoin self.old.definitions.items item }
        ensures { Advances self.old self.new }
    {
        if let Err(error) = check_allowed(&self.definitions, &item, source.item()) {
            return self.report(file, Err(error));
        }
        let outcome = self.define(file, item, home, source);
        self.report(file, outcome);
    }

    pub(super) fn define(
        &mut self,
        file: FileId,
        item: Item,
        home: Home,
        origin: syntax::ItemIn<'s>,
    ) -> Outcome<()>
        requires given { IsLocated self.old }
        requires joins { CanJoin self.old.definitions.items item }
        ensures advances { Advances self.old self.new }
        ensures defined { OnOk result (HasItem self.new.definitions.items item.path.id) }
        ensures errors { self.new.errors ≡ self.old.errors }
    {
        let place = Place {
            id: item.id(),
            module: home.module,
            file,
            item: origin.item(),
            origin,
        };
        match self.define_at(place, item, home) {
            Ok(()) => Ok(()),
            Err(error) => Err((origin.item().span(), error)),
        }
    }

    fn define_at(&mut self, place: Place<'s>, item: Item, home: Home) -> Result<(), Error>
        requires located { IsLocated self.old }
        requires joins { CanJoin self.old.definitions.items item }
        requires id { place.id ≡ item.path.id }
        ensures advances { Advances self.old self.new }
        ensures defined { OnOk result (HasItem self.new.definitions.items item.path.id) }
        ensures errors { self.new.errors ≡ self.old.errors }
    {
        let is_new = !self.definitions.is_local(place.id);
        self.put(item, home)?;
        if !is_new {
            return Ok(());
        }
        self.locate(place);
        Ok(())
    }

    pub(super) fn put(&mut self, item: Item, home: Home) -> Result<(), Error>
        requires located { IsLocated self.old }
        requires joins { CanJoin self.old.definitions.items item }
        ensures advances { Advances self.old self.new }
        ensures defined { OnOk result (HasItem self.new.definitions.items item.path.id) }
        ensures errors { self.new.errors ≡ self.old.errors }
    {
        self.definitions.define(item, home)
    }
}

/// These lookups overlap in the processor, and leave each slot cached for the insertions.
fn count_new(items: &Items, made: &[Made<'_>]) -> usize {
    let mut count = 0usize;
    for it in made {
        count = count.saturating_add(items.find(it.id).is_none() as usize);
    }
    count
}
