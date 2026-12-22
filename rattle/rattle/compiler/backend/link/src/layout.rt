// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Gives every symbol its address, counted from where the executable is loaded.
//!
//! Within a section, each item has a slot, in the order of the objects. A slot's size depends only
//! on its item, and leaves room to align it wherever the section turns out to start. Only
//! the thread local that `section::Widest` describes is out of order.

ghost { from RattleLemmas.Options use IsSome };
ghost { from RattleLemmas.Quantifiers use All };
ghost { from RattleLemmas.Results use IfOk, IsOk, OnErr };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from std.List use map };

mod measure;
mod table;

use crate::Error;
use crate::section::{Section, Site, Sizes};
use measure::Measure;
pub use measure::Placed;
use object::{Declaration, Marker, Object, Symbol};
use pool::Pool;
use table::{Entry, Table};

#[derive(Drop)]
pub struct Layout<'a> {
    table: Table<'a>,
    sizes: Sizes,
    items: Vec<Placed<'a>>,
}

/// An object and its items, the first of which has this index.
#[derive(Clone, Copy)]
pub struct Owner<'a> {
    pub(crate) object: &'a Object,
    pub(crate) first: usize,
    pub(crate) items: &'a [Placed<'a>],
}

impl<'a> Layout<'a> {
    ghost {
      from Rattle.link.specs.Internal.Layout use
        HasAddress, IsAt, IsLayoutOf, IsSiteOf, Owns, Provides, address_in, find
    };
    ghost { from Rattle.link.specs.Internal.Measure use IsMeasured, definitions_in };
    ghost { from Rattle.link.specs.Link use CanLayOut, definitions_of };

    #[partial]
    pub fn new_in(objects: &'a [Object], pool: &Pool) -> Result<Self, Error>
        ensures ok { IfOk result (λ it. IsLayoutOf it (definitions_of objects.now)) }
        ensures err { OnErr result (¬ CanLayOut (definitions_of objects.now)) }
    {
        let Measure { sizes, items } = Self::measure(objects)?;
        let table = Table::new(items.as_slice(), &sizes, pool)?;
        Ok(Layout {
            table,
            sizes,
            items,
        })
    }

    /// A symbol that is defined twice before the item that is refused is the first error.
    fn measure(objects: &'a [Object]) -> Result<Measure<'a>, Error>
        ensures ok {
            IfOk result
              λ it. IsMeasured it × (definitions_in it.items ≡ definitions_of objects.now)
        }
        ensures err { OnErr result (¬ CanLayOut (definitions_of objects.now)) }
    {
        let (measure, outcome) = Measure::of(objects);
        if let Err(refused) = outcome {
            Table::alone(measure.items.as_slice(), &measure.sizes)?;
            return Err(refused);
        }
        Ok(measure)
    }

    pub fn sizes(&self) -> &Sizes
        ensures { result.now ≡ self.now.sizes }
    {
        &self.sizes
    }

    /// Every item in order, so that a walk over them needn't look them up.
    pub fn items(&self) -> &[Placed<'a>]
        ensures { result.now ≡ self.now.items }
    {
        self.items.as_slice()
    }

    /// `objects` are those that were laid out.
    pub fn owners<'b>(&'b self, objects: &'b [Object]) -> Vec<Owner<'b>>
        requires { IsLayoutOf self.now (definitions_of objects.now) }
        ensures objects { map (λ it. it.object.now) result ≡ objects.now }
        ensures own { All (Owns self.now) result }
    {
        let mut owners = Vec::with_capacity(objects.len());
        let (mut first, mut rest) = (0, self.items.as_slice());
        for object in objects {
            let (items, after) = rest.split_at(definition_count(object));
            owners.push(Owner {
                object,
                first,
                items,
            });
            first += items.len();
            rest = after;
        }
        owners
    }

    pub fn item_count(&self) -> usize {
        self.items.len()
    }

    pub fn defines(&self, symbol: Symbol) -> bool
        ensures { IsTrue result ↔ IsSome (find self.now symbol) }
    {
        self.table.find(symbol).is_some()
    }

    #[inline(always)]
    pub fn find(&self, symbol: Symbol) -> Option<Entry<'a>>
        ensures { result ≡ find self.now symbol }
    {
        self.table.find(symbol)
    }

    /// Checks that some item has exactly this declaration.
    pub fn check_import(&self, import: &Declaration) -> Result<(), Error>
        ensures { IsOk result ↔ Provides self.now import.now }
    {
        let name = import.name();
        let Some(entry) = self.table.find(import.symbol()) else {
            return Err(Error::Undefined(name.clone()));
        };

        if entry.declaration.matches(import) {
            Ok(())
        } else if entry.declaration.name() == name {
            Err(Error::Stale(name.clone()))
        } else {
            // Another item has the same hash.
            Err(Error::Undefined(name.clone()))
        }
    }

    pub fn address(&self, symbol: Symbol) -> u64
        requires { HasAddress self.now symbol }
        ensures { result ≡ address_in self.now symbol }
    {
        if let Symbol::Marker(marker) = symbol {
            return match marker {
                Marker::LoadAddress => 0,
                Marker::PointersStart => self.sizes.start(Section::Pointers),
                Marker::PointersEnd => self.sizes.end(Section::Pointers),
                Marker::LocalsStart => self.sizes.start(Section::ThreadLocals),
                Marker::LocalsEnd => self.sizes.locals_end(),
                Marker::FirstLocal => self.sizes.first_local(),
                Marker::LocalsAlign => self.sizes.locals_align(),
            };
        }
        self.table.find(symbol).unwrap().site.address
    }

    #[inline]
    pub fn site(&self, item: Placed<'_>) -> Site
        requires { IsAt self.now item }
        ensures { IsSiteOf self.now item.definition.now result }
    {
        self.sizes.site(item.definition.contents(), item.slot)
    }
}

fn definition_count(object: &Object) -> usize
    requires { length object.now.definitions < 2 ^ 64 }
    ensures { result ≡ length object.now.definitions }
{
    let mut count = 0;
    for batch in object.batches() {
        count += batch.definitions().len();
    }
    count
}
