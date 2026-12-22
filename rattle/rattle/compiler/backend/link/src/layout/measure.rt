// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Gives each item its slot, and each section its size.

ghost { from Rattle.link.specs.Internal.Measure use IsMeasured, definitions_in };
ghost {
  from Rattle.link.specs.Link use CanLayOut, IsPlaceable, IsWellFormed, definitions_of, suits
};
ghost { from RattleLemmas.Lists use flat_map };
ghost { from RattleLemmas.Results use IsOk, OnErr, OnOk };
ghost { from RattleLemmas.Tests use IsTrue };

use crate::section::{Section, Sizes};
use crate::{Error, contents};
use base::ItemId;
use object::{Contents, Definition, Object, Runtime, Symbol};

/// An item, and how far into its section its slot is.
#[derive(Clone, Copy)]
pub struct Placed<'a> {
    pub(crate) definition: &'a Definition,
    pub(crate) slot: u64,
}

#[derive(Drop)]
pub struct Measure<'a> {
    pub(crate) sizes: Sizes,
    pub(crate) items: Vec<Placed<'a>>,
}

impl<'a> Measure<'a> {
    /// It stops at the first item that is refused.
    pub fn of(objects: &'a [Object]) -> (Self, Result<(), Error>)
        ensures measured { IsMeasured result.0 }
        ensures ok {
            OnOk result.1 (definitions_in result.0.items ≡ definitions_of objects.now)
        }
        ensures err { OnErr result.1 (¬ CanLayOut (definitions_of objects.now)) }
    {
        let batches = contents::batches(objects);
        let mut measure = Measure {
            sizes: Sizes::new(),
            items: Vec::with_capacity(definition_count(batches.as_slice())),
        };
        let outcome = measure.add_batches(batches.as_slice());
        (measure, outcome)
    }

    fn add_batches(&mut self, batches: &[&'a [Definition]]) -> Result<(), Error>
        requires { IsMeasured self.old }
        ensures measured { IsMeasured self.new }
        ensures ok {
            OnOk result (
              definitions_in self.new.items
              ≡ definitions_in self.old.items ++ flat_map (λ batch. batch.now) batches.now)
        }
        ensures err {
            OnErr result (
              ¬ CanLayOut
                (definitions_in self.old.items ++ flat_map (λ batch. batch.now) batches.now))
        }
    {
        for batch in batches {
            self.add_all(*batch)?;
        }
        Ok(())
    }

    fn add_all(&mut self, definitions: &'a [Definition]) -> Result<(), Error>
        requires { IsMeasured self.old }
        ensures measured { IsMeasured self.new }
        ensures ok {
            OnOk result (
              definitions_in self.new.items
              ≡ definitions_in self.old.items ++ definitions.now)
        }
        ensures err {
            OnErr result (¬ CanLayOut (definitions_in self.old.items ++ definitions.now))
        }
    {
        for definition in definitions {
            self.add(definition)?;
        }
        Ok(())
    }

    #[inline]
    fn add(&mut self, definition: &'a Definition) -> Result<(), Error>
        requires { IsMeasured self.old }
        ensures measured { IsMeasured self.new }
        ensures ok {
            OnOk result (
              definitions_in self.new.items
              ≡ definitions_in self.old.items ++ definition.now ∷ [])
        }
        ensures err {
            OnErr result (¬ CanLayOut (definitions_in self.old.items ++ definition.now ∷ []))
        }
    {
        check_placeable(definition)?;

        let contents = definition.contents();
        let Some(sizes) = self.sizes.with(contents) else {
            return Err(Error::TooLarge);
        };
        let slot = self.sizes.size(Section::of(contents));
        self.items.push(Placed { definition, slot });
        self.sizes = sizes;
        Ok(())
    }
}

fn definition_count(batches: &[&[Definition]]) -> usize {
    let mut count = 0usize;
    for batch in batches {
        count = count.saturating_add(batch.len());
    }
    count
}

fn check_placeable(definition: &Definition) -> Result<(), Error>
    ensures { IsOk result ↔ IsPlaceable definition.now }
{
    let name = definition.declaration().name();
    let align = definition.contents().align();

    if !is_well_formed(definition) {
        Err(Error::Malformed(name.clone()))
    } else if align == 0 || (1 << 63) % align != 0 {
        Err(Error::BadAlignment(name.clone()))
    } else {
        Ok(())
    }
}

fn is_well_formed(definition: &Definition) -> bool
    ensures { IsTrue result ↔ IsWellFormed definition.now }
{
    let contents = definition.contents();
    if !suits(definition.symbol(), contents) {
        return false;
    }

    let size = contents.size() as u128;
    contents.pointers().iter().all(|it| it.offset() as u128 + 8 <= size
        && it.addend() <= limits::MAX_IMAGE_BYTES)
}

fn suits(symbol: Symbol, contents: &Contents) -> bool
    ensures { result ≡ suits symbol contents.now }
{
    match symbol {
        Symbol::Marker(_) => false,
        Symbol::Static(id) if id.to_bits() == ItemId::input_bytes().to_bits() => false,
        Symbol::Static(id) if id.to_bits() == ItemId::input_pointers().to_bits() => false,
        Symbol::Function(_) | Symbol::Runtime(Runtime::Start) =>
            matches!(contents, Contents::Code(_)),
        Symbol::Shortcut(_) => matches!(contents, Contents::Cache(_, _)),
        Symbol::ThreadLocal(_) => matches!(contents, Contents::ThreadLocal(_, _)),
        _ => !matches!(contents, Contents::ThreadLocal(_, _)),
    }
}
