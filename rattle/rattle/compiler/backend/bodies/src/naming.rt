// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A crate's MIR for a build with fuel, which reads only the hint and the size of a summary. The ids
//! that [`crate::wanted_by`] finds in the summaries come from the bodies.

ghost { from Rattle.mir.specs.Bodies use body_of };
ghost { from Rattle.mir.specs.Walks use all_in_body };
ghost {
  from Rattle.mir_library.specs.Mentions use Adds, in_reference, named_by, named_in, own_declaration
};
ghost { from RattleTables.Table use IsIn, gather };

use crate::bodies::{Bodies, Declared, Defined, Source};
use crate::mentions::{add_header, add_reference, add_terms};
use crate::reached::{add_needed, once_each};
use crate::summary::{Hint, Summary};
use base::{ItemId, Name};
use mir::{AllStatements, Body, PackedFunction, Statement};

/// Some functions, with their ids and those that they name.
#[derive(Drop)]
pub struct Naming {
    functions: Vec<Defined>,
    ids: Vec<ItemId>,
    ghost lists: { ids ≡ gather named_by functions },
}

impl Naming {
    pub fn new() -> Self {
        Naming {
            functions: Vec::new(),
            ids: Vec::new(),
        }
    }

    pub fn len(&self) -> usize {
        self.functions.len()
    }

    pub fn add(
        &mut self,
        id: ItemId,
        name: Name,
        header: Option<PackedFunction>,
        function: PackedFunction,
        hint: Hint,
    ) {
        let defined = named(id, name, header, function, hint, &mut self.ids);
        self.functions.push(defined);
    }

    pub fn append(&mut self, other: Naming) {
        let Naming {
            mut functions,
            mut ids,
        } = other;
        self.functions.append(&mut functions);
        self.ids.append(&mut ids);
    }

    /// The crate has no roots. The ids are in the order that `wanted_by` gives.
    pub fn finish(
        self,
        declarations: Vec<Declared>,
        foreign: Vec<Name>,
        linked: Vec<Defined>,
    ) -> (Bodies, Vec<ItemId>)
        ensures { (id : ℕ) → IsIn id (named_in result.0) → IsIn id result.1 }
    {
        let Naming { functions, mut ids } = self;
        add_declared(declarations.as_slice(), &mut ids);
        let bodies = Bodies::with_foreign(functions, declarations, Vec::new(), foreign);
        (bodies.with_linked(linked), once_each(ids))
    }
}

fn named(
    id: ItemId,
    name: Name,
    header: Option<PackedFunction>,
    function: PackedFunction,
    hint: Hint,
    out: &mut Vec<ItemId>,
) -> Defined
    ensures { Adds out.old (named_by result) out.new }
{
    out.push(id);
    add_header(&header, out);
    let read = function.get();
    add_terms(read.generics.terms.clone(), out);
    let count = add_named(read.body.clone(), out);
    let summary = Summary::of_count(&read, hint, count);
    drop(read);
    Defined {
        id,
        name,
        header,
        source: Some(Source { function, summary }),
    }
}

/// Gives the number of statements, unless the optimizer may leave the body alone for one of them.
fn add_named(body: Body<'_>, out: &mut Vec<ItemId>) -> Option<u32>
    ensures {
        Adds out.old (gather in_reference (all_in_body (body_of body) [])) out.new
    }
{
    let (mut all, mut count, mut is_simple) = (AllStatements::new(body), 0u32, true);
    while let Some(statement) = all.next() {
        count = count.saturating_add(1);
        is_simple &= is_ordinary(&statement);
        add_reference(&statement, out);
    }
    if is_simple { Some(count) } else { None }
}

#[inline(always)]
fn is_ordinary(statement: &Statement<'_>) -> bool {
    !matches!(
        statement,
        Statement::ReadConstant(..) | Statement::WithWitness(..)
    )
}

fn add_declared(declarations: &[Declared], out: &mut Vec<ItemId>)
    ensures { Adds out.old (gather own_declaration declarations.now) out.new }
{
    for declared in declarations {
        out.push(declared.id);
        add_needed(declared, out);
    }
}
