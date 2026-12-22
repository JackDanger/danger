// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! How types are kept, by term. The scalars' entries stay, and the others are one function's.

ghost {
  from Rattle.flat.specs.Internal.Code.Forms use AreLasting, AreLearned, HasRoomFor, Remembers
};
ghost { from Rattle.flat.types use from_code-Known as Entry };
ghost { from native.List use get_elem? as slice_get };

use crate::data::doubles::NO_DOUBLES;
use crate::data::{EMPTY, Lowerer};
use crate::from_code::Known;
use crate::table::Table;
use specializer::terms::{SCALAR_COUNT, TermId};
use std::marker::Model;

const UNKNOWN: Known = Known {
    ty: EMPTY,
    doubles: NO_DOUBLES,
};

#[derive(Drop)]
pub struct Forms {
    entries: Table<Known>,
    /// The terms whose entries have been set.
    learned: Table<TermId>,
    ghost invariant: {
        AreLearned entries learned
    },
}

impl Model for Forms {
    ghost Value = { List Entry };

    ghost Forms = {
        λ entries learned. entries
    };
}

impl Forms {
    pub fn new() -> Forms {
        Forms {
            entries: scalars(),
            learned: Table::new(),
        }
    }

    #[inline(always)]
    pub fn find(&self, term: TermId) -> Option<Known>
        ensures { result ≡ slice_get self.now term }
    {
        self.entries.find(term)
    }

    pub fn remember(&mut self, term: TermId, known: Known)
        ensures { Remembers self.old self.new term known }
    {
        remember(&mut self.entries, term, known);
        self.learned.push(term);
    }

    /// The next function may come from another specializer.
    pub fn forget(&mut self)
        ensures { AreLasting self.new }
    {
        forget(&mut self.entries, &mut self.learned);
    }
}

/// Every specializer numbers them alike.
fn scalars() -> Table<Known>
    ensures { AreLasting result }
{
    let (mut entries, mut l) = (Table::new(), Lowerer::new());
    for term in 0..SCALAR_COUNT {
        let ty = l.scalar_type(specializer::terms::scalar(term).unwrap());
        entries.push(Known { ty, ..UNKNOWN });
    }
    entries
}

fn remember(entries: &mut Table<Known>, term: TermId, known: Known)
    ensures meaning { Remembers entries.old entries.new term known }
    ensures room { HasRoomFor entries.old entries.new term }
{
    if entries.len() <= term {
        entries.grow(term, UNKNOWN);
        entries.push(UNKNOWN);
    }
    entries.put(term, known);
}

fn forget(entries: &mut Table<Known>, learned: &mut Table<TermId>)
    requires { AreLearned entries.old learned.old }
    ensures { AreLearned entries.new [] × (learned.new ≡ []) }
{
    while let Some(term) = learned.pop() {
        entries.put(term, UNKNOWN);
    }
}
