// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The queries from MIR to machine code. Each reads only the layouts and headers that it names.

pub mod foreign;
pub(crate) mod lasting;
pub mod lookup;
pub mod mentions;
pub(crate) mod own_mir;
pub mod pieces;
pub mod series;
pub mod used;

ghost { from Rattle.driver.specs.Inputs use HasBatch, IsOwner, IsShared, MayAsk, inputs_of };
ghost { from Rattle.driver.specs.Ranks use WaitsUpTo };
ghost { from Rattle.driver.types use query-Key as Key };
ghost { from Rattle.engine.specs.Inputs use AreInputs };
ghost { from Rattle.engine.specs.Reader use Extends };
ghost { from Rattle.std_lemmas.specs.Maps use values };
ghost { from RattleLemmas.Quantifiers use All };
ghost { from RattleLemmas.Results use IfErr, IfOk };

use crate::back::foreign::ForeignHeaders;
use crate::back::lookup::{Lookup, record_reads};
use crate::checked::{Checked, name_of};
use crate::error::{Error, Failure};
use crate::imports::Outside;
use crate::passes::IllFormed;
use crate::query::{Db, Key, Passes, Read, read};
use base::ItemId;
use codegen::{Header, Named, Unit};
use engine::Mode;
use layout::Missing;
use mir::{PackedDeclaration, PackedFunction};
use object::Symbol;
use parallel::Reached;
use std::collections::HashMap;
use std::sync::Arc;
use types::Tested;

/// A batch's code.
#[derive(Drop)]
pub struct Compiled {
    pub(crate) functions: object::Batch,
    pub(crate) declarations: object::Batch,
    /// What it refers to that may be in another crate.
    pub(crate) outside: Vec<(ItemId, Symbol)>,
    pub(crate) failures: Vec<Failure>,
    /// The items whose layouts and headers it read. A one-shot build records none.
    pub(crate) layouts: Vec<ItemId>,
    pub(crate) headers: Vec<ItemId>,
}

/// The generator that has each made-up part.
pub type MadeUp = HashMap<ItemId, Arc<Checked>>;

pub fn owners(db: &mut Db<'_>) -> Read<HashMap<ItemId, ItemId>>
    requires { MayAsk (inputs_of db.old) Key.Generators }
    ensures reader { Extends db.old db.new }
    ensures batches { IfOk result (λ owners. All (HasBatch (inputs_of db.old)) (values owners)) }
    ensures waits { WaitsUpTo 2 result }
    ensures next { IfErr result (MayAsk (inputs_of db.old)) }
{
    let mut owners = HashMap::new();
    'batches: for (batch, checked) in generators(db)? {
        'parts: for id in checked.ids() {
            owners.insert(id, batch);
        }
    }
    Ok(owners)
}

pub fn made_up(db: &mut Db<'_>) -> Read<MadeUp>
    requires { MayAsk (inputs_of db.old) Key.Generators }
    ensures reader { Extends db.old db.new }
    ensures waits { WaitsUpTo 2 result }
    ensures next { IfErr result (MayAsk (inputs_of db.old)) }
{
    let mut made_up = HashMap::new();
    for (_, checked) in generators(db)? {
        for id in checked.ids() {
            made_up.insert(id, checked.clone());
        }
    }
    Ok(made_up)
}

fn generators(db: &mut Db<'_>) -> Read<Vec<(ItemId, Arc<Checked>)>>
    requires { MayAsk (inputs_of db.old) Key.Generators }
    ensures reader { Extends db.old db.new }
    ensures batches { IfOk result (λ all. All (λ it. HasBatch (inputs_of db.old) it.0) all) }
    ensures waits { WaitsUpTo 2 result }
    ensures next { IfErr result (MayAsk (inputs_of db.old)) }
{
    let ids = read(db, Key::Generators)?.ids();
    'prefetch: for id in ids {
        db.prefetch(Key::Mir(*id));
    }

    let mut generators = Vec::with_capacity(ids.len());
    'read: for id in ids {
        generators.push((*id, read(db, Key::Mir(*id))?.mir().clone()));
    }
    Ok(generators)
}

pub fn layout(context: &Passes, db: &mut Db<'_>, id: ItemId) -> Read<Option<Box<layout::Item>>>
    requires shared { AreInputs (inputs_of db.old) IsShared }
    requires owners { AreInputs (inputs_of db.old) (IsOwner context.now.batch_of) }
    ensures reader { Extends db.old db.new }
    ensures waits { WaitsUpTo 4 result }
    ensures next { IfErr result (MayAsk (inputs_of db.old)) }
{
    let Some(declaration) = find_declaration(context, db, id)? else {
        return Ok(None);
    };
    let mut item = layout::Item::from_packed(id, declaration.item().clone());

    let mut lookup = Lookup::new(db, context.limits, None);
    let outcome = item.lay_out(&mut lookup);
    let keys = lookup.into_keys();
    record_reads(db, &keys)?;
    Ok(if outcome.is_ok() {
        Some(Box::new(item))
    } else {
        None
    })
}

pub fn header(
    context: &Passes,
    foreign: &ForeignHeaders,
    tested: &mut Tested<'_>,
    db: &mut Db<'_>,
    id: ItemId,
) -> Read<Result<Option<Box<Header>>, IllFormed>>
    requires shared { AreInputs (inputs_of db.old) IsShared }
    requires owners { AreInputs (inputs_of db.old) (IsOwner context.now.batch_of) }
    ensures reader { Extends db.old db.new }
    ensures waits { WaitsUpTo 4 result }
    ensures next { IfErr result (MayAsk (inputs_of db.old)) }
{
    let function = match find_header(context, foreign, tested, db, id)? {
        Ok(Some(function)) => function,
        Ok(None) => return Ok(Ok(None)),
        Err(IllFormed) => return Ok(Err(IllFormed)),
    };

    let mut lookup = Lookup::new(db, context.limits, None);
    let outcome = Header::new(function, &mut lookup);
    let keys = lookup.into_keys();
    record_reads(db, &keys)?;
    Ok(Ok(outcome.ok().map(|header| Box::new(header))))
}

pub fn code(
    context: &Passes,
    scratch: &mut codegen::Scratch,
    db: &mut Db<'_>,
    id: ItemId,
) -> Read<Compiled>
    requires { MayAsk (inputs_of db.old) (Key.Code id) }
    ensures reader { Extends db.old db.new }
    ensures waits { WaitsUpTo 4 result }
    ensures next { IfErr result (MayAsk (inputs_of db.old)) }
{
    let checked = read(db, Key::Mir(id))?.mir();
    let mut definitions = codegen::Definitions::new();

    let mut lookup = Lookup::new(db, context.limits, Some(checked));
    let outcome = codegen::compile(
        &checked.items(),
        &checked.callees,
        &mut lookup,
        scratch,
        &mut definitions,
    );
    let keys = lookup.into_keys();
    record_reads(db, &keys)?;

    let failures = failures_of(context, id, checked, outcome);
    let (layouts, headers) = items_read(context, &keys);
    let (functions, declarations) = definitions.into_parts();
    let outside = Outside::new().of_batch(context, &checked.unit, [&functions, &declarations]);
    Ok(Compiled {
        functions: object::Batch::new(functions),
        declarations: object::Batch::new(declarations),
        outside,
        failures,
        layouts,
        headers,
    })
}

fn items_read(context: &Passes, keys: &[Key]) -> (Vec<ItemId>, Vec<ItemId>) {
    let (mut layouts, mut headers) = (Vec::new(), Vec::new());
    if matches!(context.mode, Mode::Incremental) {
        for key in keys {
            match *key {
                Key::Layout(id) => layouts.push(id),
                Key::Header(id) => headers.push(id),
                _ => {}
            }
        }
    }
    Reached::with_capacity(0).keep_new(&mut layouts);
    Reached::with_capacity(0).keep_new(&mut headers);
    (layouts, headers)
}

/// A batch that compiles gives the positions of the items that the backend refuses.
fn failures_of(
    context: &Passes,
    batch: ItemId,
    checked: &Checked,
    outcome: Result<Vec<(usize, codegen::Refusal)>, Missing>,
) -> Vec<Failure>
    requires {
        IfOk outcome λ refused. All (λ it. it.0 < length checked.now.parts) refused
    }
{
    let mut failures = Vec::new();
    match outcome {
        Ok(refused) => {
            for (position, refusal) in refused {
                let error = match refusal {
                    codegen::Refusal::LargeType => Error::TypeTooLarge,
                    other => Error::Refused(other),
                };
                failures.push(failure_at(checked, position, error));
            }
        }
        Err(Missing(id)) => {
            let name = name_of(context.scope.definitions.items(), &[], id);
            failures.push(Failure::at_item(batch, Error::Undeclared(name)));
        }
    }
    failures
}

fn failure_at(checked: &Checked, position: usize, error: Error) -> Failure
    requires { position < length checked.now.parts }
{
    Failure::at_item(checked.parts[position].id, error)
}

fn own_batch<'a>(context: &Passes, db: &mut Db<'a>, id: ItemId) -> Read<Option<&'a Checked>>
    requires { AreInputs (inputs_of db.old) (IsOwner context.now.batch_of) }
    ensures reader { Extends db.old db.new }
    ensures waits { WaitsUpTo 2 result }
    ensures next { IfErr result (MayAsk (inputs_of db.old)) }
{
    match context.batch_with(id) {
        Some(batch) => Ok(Some(read(db, Key::Mir(batch))?.mir())),
        None => Ok(None),
    }
}

fn generator<'a>(db: &mut Db<'a>, id: ItemId) -> Read<Option<&'a Checked>>
    requires { MayAsk (inputs_of db.old) Key.Owners }
    ensures reader { Extends db.old db.new }
    ensures waits { WaitsUpTo 3 result }
    ensures next { IfErr result (MayAsk (inputs_of db.old)) }
{
    match read(db, Key::Owners)?.owners().get(&id) {
        Some(batch) => Ok(Some(read(db, Key::Mir(*batch))?.mir())),
        None => Ok(None),
    }
}

fn find_declaration<'a, 'd: 'a>(
    context: &'a Passes,
    db: &mut Db<'d>,
    id: ItemId,
) -> Read<Option<&'a Named<PackedDeclaration>>>
    requires shared { AreInputs (inputs_of db.old) IsShared }
    requires owners { AreInputs (inputs_of db.old) (IsOwner context.now.batch_of) }
    ensures reader { Extends db.old db.new }
    ensures waits { WaitsUpTo 3 result }
    ensures next { IfErr result (MayAsk (inputs_of db.old)) }
{
    if let Some(batch) = own_batch(context, db, id)?
        && let Some(found) = batch.declaration(id)
    {
        return Ok(Some(found));
    }
    read(db, Key::Imported)?;
    if let Some(found) = context.scope.computing.imported.declaration(id) {
        return Ok(Some(found));
    }
    match generator(db, id)? {
        Some(batch) => Ok(batch.declaration(id)),
        None => Ok(None),
    }
}

fn find_header(
    context: &Passes,
    foreign: &ForeignHeaders,
    tested: &mut Tested<'_>,
    db: &mut Db<'_>,
    id: ItemId,
) -> Read<Result<Option<Named<PackedFunction>>, IllFormed>>
    requires shared { AreInputs (inputs_of db.old) IsShared }
    requires owners { AreInputs (inputs_of db.old) (IsOwner context.now.batch_of) }
    ensures reader { Extends db.old db.new }
    ensures waits { WaitsUpTo 3 result }
    ensures next { IfErr result (MayAsk (inputs_of db.old)) }
{
    if let Some(batch) = own_batch(context, db, id)?
        && let Some(found) = batch.named_header(id)
    {
        return Ok(Ok(Some(found)));
    }

    read(db, Key::Imported)?;
    match foreign.get(context, tested, &context.scope.computing.imported, id) {
        Ok(None) => {}
        found => return Ok(found),
    }

    if let Some(batch) = generator(db, id)?
        && let Some(found) = batch.named_header(id)
    {
        return Ok(Ok(Some(found)));
    }
    Ok(Ok(None))
}
