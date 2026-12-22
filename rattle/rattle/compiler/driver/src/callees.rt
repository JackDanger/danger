// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The headers of the generic functions that a proved program's pieces call.
//!
//! No edit reuses a piece, so these skip the engine, where each key costs serial time.

mod layouts;

ghost { from Rattle.driver.specs.Ranks use IsOfAnItem };

use crate::back::foreign::ForeignHeaders;
use crate::back::mentions::outside_mentions;
use crate::back::own_mir::OwnMir;
use crate::back::used::Used;
use crate::checked::Checked;
use crate::passes::frames::check_frames;
use crate::results::{self, build_headers, build_items};
use crate::scratch::SpareTested;
use crate::{Diagnostic, Key, Session};
use base::{ItemId, ItemIndex};
use codegen::{Header, Named};
use layouts::Finished;
use limits::{BATCHES_PER_TASK, HEADERS_PER_TASK};
use mir::{Declaration, PackedDeclaration, PackedFunction};
use parallel::Reached;
use pool::Pool;
use std::collections::HashSet;
use std::sync::Arc;
use types::Tested;

#[derive(Drop)]
pub struct Callees {
    /// In lists of `HEADERS_PER_TASK`. The engine has any that needed an impl.
    headers: Vec<Vec<Option<Header>>>,
    positions: ItemIndex,
    /// A one-shot build never frees a session, so keeping these saves time.
    _layouts: Option<Finished>,
}

impl Callees {
    pub fn new() -> Self {
        Callees {
            headers: Vec::new(),
            positions: ItemIndex::new(),
            _layouts: None,
        }
    }

    pub fn header(&self, id: ItemId) -> Option<&Header> {
        let position = self.positions.get(id)?;
        self.headers
            .get(position / HEADERS_PER_TASK)?
            .get(position % HEADERS_PER_TASK)?
            .as_ref()
    }
}

/// It also finds the types that contain themselves.
pub fn prepare(
    session: &mut Session,
    foreign: &ForeignHeaders,
    batches: &[Arc<Checked>],
    pool: &Pool,
) -> Result<Used, Vec<Diagnostic>> {
    let Needs {
        outside,
        mut types,
        callees,
    } = Needs::of_all(session, batches, pool);
    let used = Used::of(session, foreign, outside, &HashSet::new())?;

    let mut pending = foreign_types(session, &used);
    pending.append(&mut types);
    check_frames(session, pool)?;
    let made_up = results::made_up(session, pool)?;
    let (finished, left) = layouts::lay_out(&OwnMir::new(session, made_up.clone()), pending, pool);
    let keys: Vec<Key> = left
        .iter()
        .map(
            |id|
                ensures { IsOfAnItem result }
            { Key::Layout(*id) },
        )
        .collect();
    build_items(session, &keys, pool)?;

    let (found, rest) = find_headers(
        &OwnMir::new(session, made_up),
        foreign,
        finished,
        &callees,
        pool,
    );
    session.callees = found;
    let keys: Vec<Key> = rest
        .iter()
        .map(
            |id|
                ensures { IsOfAnItem result }
            { Key::Header(*id) },
        )
        .collect();
    build_headers(session, foreign, &keys, pool)?;
    Ok(used)
}

/// What some batches name, and the types that they define.
#[derive(Drop)]
struct Needs {
    outside: Vec<ItemId>,
    callees: Vec<ItemId>,
    types: Vec<ItemId>,
}

impl Needs {
    fn new() -> Self {
        Needs {
            outside: Vec::new(),
            callees: Vec::new(),
            types: Vec::new(),
        }
    }

    fn of_all(session: &Session, batches: &[Arc<Checked>], pool: &Pool) -> Self {
        let mut all = Needs::new();
        for some in pool.map(&parallel::pieces(batches, BATCHES_PER_TASK), |task| {
            Needs::of(session, task)
        }) {
            all.outside.extend_from_slice(&some.outside);
            all.callees.extend_from_slice(&some.callees);
            all.types.extend_from_slice(&some.types);
        }
        all
    }

    fn of(session: &Session, batches: &[Arc<Checked>]) -> Self {
        let (mut needs, none) = (Needs::new(), Reached::with_capacity(0));
        for batch in batches {
            needs.add(session, batch);
        }
        none.keep_new(&mut needs.outside);
        none.keep_new(&mut needs.callees);
        needs
    }

    fn add(&mut self, session: &Session, checked: &Checked) {
        self.outside
            .append(&mut outside_mentions(&session.passes, checked));
        self.callees.extend_from_slice(&checked.callees);
        for declaration in checked.unit.declarations() {
            push_if_type(declaration, &mut self.types);
        }
    }
}

fn push_if_type(declaration: &Named<PackedDeclaration>, types: &mut Vec<ItemId>) {
    if let Declaration::Type(_) = declaration.item().get() {
        types.push(declaration.id());
    }
}

fn foreign_types(session: &Session, used: &Used) -> Vec<ItemId> {
    let (imported, mut types) = (&session.imported, Vec::new());
    for id in &used.declarations {
        if let Some(declaration) = imported.declaration(*id) {
            push_if_type(declaration, &mut types);
        }
    }
    types
}

/// Also gives the ids of those that it couldn't make from the types' layouts.
fn find_headers(
    own: &OwnMir<'_>,
    foreign: &ForeignHeaders,
    layouts: Finished,
    callees: &[ItemId],
    pool: &Pool,
) -> (Callees, Vec<ItemId>) {
    let (mut positions, mut ids) = (ItemIndex::new(), Vec::new());
    positions.reserve(callees.len());
    for &id in callees {
        if positions.get(id).is_none() {
            positions.insert(id, ids.len());
            ids.push(id);
        }
    }

    let (known, spare) = (
        &layouts,
        &SpareTested::new(own.session.items(), &own.session.passes.marks),
    );
    let (headers, rest) = parallel::unzip(pool.map(
        &parallel::pieces(&ids, HEADERS_PER_TASK),
        |task| {
            headers_of(own, foreign, spare, known, task)
        },
    ));
    (
        Callees {
            headers,
            positions,
            _layouts: Some(layouts),
        },
        parallel::concat(rest),
    )
}

fn headers_of(
    own: &OwnMir<'_>,
    foreign: &ForeignHeaders,
    spare: &SpareTested<'_>,
    layouts: &Finished,
    ids: &[ItemId],
) -> (Vec<Option<Header>>, Vec<ItemId>) {
    let (mut headers, mut rest) = (Vec::with_capacity(ids.len()), Vec::new());
    let mut tested = spare.take();
    for &id in ids {
        let header = header_of(own, foreign, &mut tested, layouts, id);
        if header.is_none() {
            rest.push(id);
        }
        headers.push(header);
    }
    spare.give_back(tested);
    (headers, rest)
}

fn header_of(
    own: &OwnMir<'_>,
    foreign: &ForeignHeaders,
    tested: &mut Tested<'_>,
    mut layouts: &Finished,
    id: ItemId,
) -> Option<Header> {
    Header::new(function_of(own, foreign, tested, id)?, &mut layouts).ok()
}

fn function_of(
    own: &OwnMir<'_>,
    foreign: &ForeignHeaders,
    tested: &mut Tested<'_>,
    id: ItemId,
) -> Option<Named<PackedFunction>> {
    if let Some(batch) = own.batch_with(id)
        && let Some(found) = batch.named_header(id)
    {
        return Some(found);
    }
    match foreign.get(&own.session.passes, tested, &own.session.imported, id) {
        Ok(Some(found)) => Some(found),
        Ok(None) => own.generator_of(id)?.named_header(id),
        // It is left to the engine, whose result is then refused.
        Err(_) => None,
    }
}
