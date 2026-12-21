// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Compiling in parallel. Threads take parts from a queue, and then finish them in lanes, which are
//! runs of parts.

ghost { from Rattle.codegen.specs.Internal.Index use Every };
ghost { from Rattle.codegen.specs.Internal.Pieces use IsDraft, IsPiece };
ghost { from RattleLemmas.Results use IfOk };

use crate::context::Context;
use crate::queue::Queue;
use base::ItemId;
use codegen::{
    BuildError, Declarations, Draft, Header, Neighbors, NoBackend, Piece, Pieces, ProvedBackend,
    Scratch, Unit, Wanted, draft_piece,
};
use evidence::{Claim, Proved};
use pool::Pool;
use std::collections::HashSet;
use std::sync::{Arc, Mutex};
use x64_backend::generic_callees;

const LANES_PER_THREAD: usize = 4;

/// With every thunk and recipe, since other crates may need them.
pub fn each_crate<B: ProvedBackend + Send + Drop>(
    parts: &[Arc<Unit>],
    context: &Context,
    backends: &mut Vec<B>,
    pool: &Pool,
) -> Result<Vec<Piece>, BuildError>
    requires never_panics { (call : _) → (it : _) → (id : _) → (function : _) → (layouts : _) → (signatures : _) → B-ProvedBackend.compile_proved-allows call it id function layouts signatures panic → ⊥ }
    ensures { IfOk result (λ it. Every IsPiece it) }
{
    let drafts = drafts(parts, context, backends, pool)?;
    Ok(finish(drafts, &Wanted::all(), pool))
}

/// With only the thunks and recipes that these parts need.
pub fn whole_program<B: ProvedBackend + Send + Drop>(
    parts: &[Arc<Unit>],
    copies: &[ItemId],
    context: &Context,
    backends: &mut Vec<B>,
    pool: &Pool,
) -> Result<Vec<Piece>, BuildError>
    requires never_panics { (call : _) → (it : _) → (id : _) → (function : _) → (layouts : _) → (signatures : _) → B-ProvedBackend.compile_proved-allows call it id function layouts signatures panic → ⊥ }
    ensures { IfOk result (λ it. Every IsPiece it) }
{
    let drafts = drafts(parts, context, backends, pool)?;
    let wanted = reached(&drafts, copies, pool);
    Ok(finish(drafts, &wanted, pool))
}

/// The same, with what they need, which other code may have to supply.
pub fn with_wanted<B: ProvedBackend + Send + Drop>(
    parts: &[Arc<Unit>],
    copies: &[ItemId],
    context: &Context,
    backends: &mut Vec<B>,
    pool: &Pool,
) -> Result<(Vec<Piece>, Wanted), BuildError>
    requires never_panics { (call : _) → (it : _) → (id : _) → (function : _) → (layouts : _) → (signatures : _) → B-ProvedBackend.compile_proved-allows call it id function layouts signatures panic → ⊥ }
    ensures { IfOk result (λ it. Every IsPiece it.0) }
{
    let drafts = drafts(parts, context, backends, pool)?;
    let wanted = reached(&drafts, copies, pool);
    let pieces = finish(drafts, &wanted, pool);
    Ok((pieces, wanted))
}

/// If there are backends, there are no more turns at the queue than backends, so each turn gets one.
fn drafts<B: ProvedBackend + Send + Drop>(
    parts: &[Arc<Unit>],
    context: &Context,
    backends: &mut Vec<B>,
    pool: &Pool,
) -> Result<Vec<Drafts>, BuildError>
    requires never_panics { (call : _) → (it : _) → (id : _) → (function : _) → (layouts : _) → (signatures : _) → B-ProvedBackend.compile_proved-allows call it id function layouts signatures panic → ⊥ }
{
    let count = if !backends.is_empty() {
        backends.len()
    } else {
        pool.threads()
    };
    let queue = Queue::largest_first(parts);
    let turns: Vec<usize> = (0..count.min(queue.turns())).collect();

    let mut all = Vec::new();
    all.append(backends);
    let spare = Mutex::new(all);
    let results = pool.map(
        &turns,
        |_turn: &usize|
            panics_only_if { (call : _) × (it : _) × (id : _) × (function : _) × (layouts : _) × (signatures : _) × B-ProvedBackend.compile_proved-allows call it id function layouts signatures panic }
        { take_turn(&queue, context, &spare) },
    );
    backends.append(&mut spare.lock());

    let mut outcomes = parallel::concat(results);
    outcomes.sort_unstable_by_key(|it| it.position);
    let lanes = pool.threads().saturating_mul(LANES_PER_THREAD);
    in_lanes(outcomes, parts.len().div_ceil(lanes.max(1)))
}

/// The error is that of the first part that has one, whichever thread met it.
fn in_lanes(outcomes: Vec<Outcome>, size: usize) -> Result<Vec<Drafts>, BuildError> {
    let (mut lanes, mut lane) = (Vec::new(), Vec::new());
    for it in outcomes {
        let Outcome { position: _, draft } = it;
        lane.push(draft?);
        if lane.len() >= size {
            lanes.push(std::mem::take(&mut lane));
        }
    }
    lanes.push(lane);
    Ok(lanes)
}

fn reached(lanes: &[Drafts], copies: &[ItemId], pool: &Pool) -> Wanted {
    let mut all = Vec::new();
    'lanes: for lane in lanes {
        'drafts: for draft in lane {
            all.push(draft.get());
        }
    }
    let mut roots = copies.to_vec();
    'needs: for mut needs in pool.map(&all, |draft: &&Draft| draft.needs()) {
        roots.append(&mut needs);
    }
    Wanted::reached_from(&all, roots)
}

fn finish<level l>(lanes: Vec<Drafts>, wanted: &Wanted, pool: &Pool) -> Vec<Piece>
where
    l >= 1,
    logic l
    ensures { Every IsPiece result }
{
    let mut held = Vec::new();
    for lane in lanes {
        held.push(Mutex::new(lane));
    }
    joined(pool.map(&held, |lane| finish_lane(lane, wanted)))
}

/// What is proved of a piece is above `Type 0`, so it has to leave its thread inside the value.
#[derive(Drop)]
struct AreCompiled;

impl Claim<Pieces> for AreCompiled {
    ghost holds = { Every IsPiece };
}

#[derive(Drop)]
struct IsDrafted;

impl Claim<Draft> for IsDrafted {
    ghost holds = { IsDraft };
}

type Drafts = Vec<Proved<Draft, IsDrafted>>;

type Lane = Proved<Pieces, AreCompiled>;

/// What came of the part at `position`.
#[derive(Drop)]
struct Outcome {
    position: usize,
    draft: Result<Proved<Draft, IsDrafted>, BuildError>,
}

fn joined<level l>(lanes: Vec<Lane>) -> Vec<Piece>
where
    l >= 1,
    logic l
    ensures { Every IsPiece result }
{
    let mut all = Vec::new();
    for it in lanes {
        let mut more = it.into_inner().into_vec();
        all.append(&mut more);
    }
    all
}

fn take_turn<B: ProvedBackend>(
    queue: &Queue,
    context: &Context,
    spare: &Mutex<Vec<B>>,
) -> Vec<Outcome> {
    let taken = spare.lock().pop();
    let Some(mut backend) = taken else {
        return drain(queue, context, &mut NoBackend);
    };
    let outcomes = drain(queue, context, &mut backend);
    spare.lock().push(backend);
    outcomes
}

fn finish_lane(lane: &Mutex<Drafts>, wanted: &Wanted) -> Lane {
    let mut drafts = Vec::new();
    drafts.append(&mut lane.lock());
    Proved::new(Pieces::new(pieces(drafts, wanted)))
}

fn pieces<level l>(drafts: Drafts, wanted: &Wanted) -> Vec<Piece>
where
    l >= 1,
    logic l
    ensures { Every IsPiece result }
{
    let mut all = Vec::new();
    for draft in drafts {
        all.push(draft.into_inner().finish(wanted));
    }
    all
}

fn drain<B: ProvedBackend>(queue: &Queue, context: &Context, backend: &mut B) -> Vec<Outcome> {
    let (mut all, mut scratch) = (Vec::new(), Scratch::with_copies(context.copies.clone()));
    while let Some(next) = queue.claim() {
        all.push(Outcome {
            position: next.position,
            draft: draft(next.part.clone(), context, backend, &mut scratch),
        });
    }
    all
}

fn draft<B: ProvedBackend>(
    part: Arc<Unit>,
    context: &Context,
    backend: &mut B,
    scratch: &mut Scratch,
) -> Result<Proved<Draft, IsDrafted>, BuildError> {
    let callees = callees_of(&part);
    let draft = draft_piece(part, &Around { context, callees }, backend, scratch)?;
    Ok(Proved::new(draft))
}

/// What one part sees of the rest.
#[derive(Drop)]
struct Around<'a> {
    context: &'a Context,
    callees: Vec<ItemId>,
}

impl<'a> Neighbors for Around<'a> {
    fn declarations(&self) -> &Declarations {
        &self.context.declarations
    }

    fn callees(&self, _unit: &Unit) -> &[ItemId] {
        &self.callees
    }

    fn header(&self, id: ItemId) -> Option<&Header> {
        self.context.header(id)
    }
}

fn callees_of(unit: &Unit) -> Vec<ItemId> {
    let (mut callees, mut seen) = (Vec::new(), HashSet::new());
    'functions: for named in unit.functions() {
        'callees: for id in generic_callees(&named.item().get()) {
            if seen.insert(id.to_bits()) {
                callees.push(id);
            }
        }
    }
    callees
}
