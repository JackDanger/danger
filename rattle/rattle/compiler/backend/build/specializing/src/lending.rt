// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What is lent to the specializer.

ghost { from Rattle.specializer.specs.Internal.Core use seen_entry };
ghost { from Rattle.specializer.specs.Lending use IsLender };
ghost { from Rattle.specializer.specs.Library use IsShelf };
ghost { from Rattle.specializing.specs.Internal.Kinds use AreAmong };
ghost { from Rattle.specializing.specs.Internal.Lending use AreCopiesOf, AreLentBy, ListsRead };
ghost { from std.List use map };

use crate::share::Entry;
use base::{ItemId, Name};
use codegen::{Named, Unit};
use layout::Item;
use mir::{PackedDeclaration, PackedFunction};
use specializer::{Declared, Defined, Hint, Lender, Read, Shelf};
use std::collections::HashMap;

type Hints = HashMap<u64, Hint>;

/// A function with no hint is unmarked.
pub fn shelf_of<'a>(crates: &'a [Unit], hints: &[(ItemId, Hint)]) -> Shelf<'a>
    ensures { IsShelf result }
{
    let (mut shelf, hints) = (Shelf::new(), by_id(hints));
    for unit in crates {
        define_all(&mut shelf, unit.functions(), &hints);
        declare_all(&mut shelf, unit.declarations());
    }
    shelf
}

fn by_id(hints: &[(ItemId, Hint)]) -> Hints {
    let mut by_id = HashMap::new();
    for entry in hints {
        by_id.insert(entry.0.to_bits(), entry.1);
    }
    by_id
}

fn define_all<'a>(shelf: &mut Shelf<'a>, functions: &'a [Named<PackedFunction>], hints: &Hints)
    ensures { IsShelf shelf.old → IsShelf shelf.new }
{
    for named in functions {
        let (id, body) = (named.id(), named.item());
        let defined = Defined {
            name: named.name(),
            header: None,
            body: Some(body),
            hint: hint_for(hints, id.to_bits()),
            is_generic: body.get().generics.parameter_count > 0,
        };
        shelf.define(id, defined);
    }
}

fn hint_for(hints: &Hints, id: u64) -> Hint {
    match hints.get(&id) {
        Some(hint) => *hint,
        None => Hint::Unmarked,
    }
}

fn declare_all<'a>(shelf: &mut Shelf<'a>, declarations: &'a [Named<PackedDeclaration>])
    ensures { IsShelf shelf.old → IsShelf shelf.new }
{
    for named in declarations {
        let declared = Declared {
            name: named.name(),
            declaration: named.item(),
        };
        shelf.declare(named.id(), declared);
    }
}

pub(crate) type Declarations = Vec<Named<PackedDeclaration>>;

/// They have no names, since a name takes a search through the crates below.
pub(crate) fn lent_by(lender: &Lender<'_, '_, '_>) -> Declarations
    ensures { IsLender lender.now → AreLentBy lender.now result }
{
    copy_all(lender.lent())
}

fn copy_all(lent: &[(ItemId, &Item)]) -> Declarations
    ensures { AreCopiesOf lent.now result }
{
    let mut copies = Vec::with_capacity(lent.len());
    for entry in lent {
        let declaration = PackedDeclaration::new(&entry.1.declaration());
        copies.push(Named::new(entry.0, Name::new(""), declaration));
    }
    copies
}

/// Gives the functions, and adds the statics to the declarations.
pub(crate) fn copy_read(read: &[(ItemId, Read<'_>)], declarations: &mut Declarations) -> Vec<Entry>
    ensures lists { ListsRead (map seen_entry read.now) result declarations.new }
    ensures keeps { AreAmong declarations.old declarations.new }
{
    let mut functions = Vec::with_capacity(read.len());
    for entry in read {
        match entry.1 {
            Read::Function(function) => functions.push((entry.0, function.clone())),
            Read::Static(item) => {
                declarations.push(Named::new(entry.0, Name::new(""), item.clone()));
            }
        }
    }
    functions
}
