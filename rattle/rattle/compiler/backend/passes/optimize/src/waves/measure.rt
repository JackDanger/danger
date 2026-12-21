// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Reads an optimized function once, for all that its limits and its callers ask of it.

ghost { from Rattle.mir.specs.Bodies use body_of, statement_of };
ghost { from Rattle.mir.specs.Items use function_of };
ghost { from Rattle.mir_optimizer.specs.Checks.Mentions use AddsMentions, of_body, of_mentions };
ghost {
  from Rattle.mir_optimizer.specs.Traversal.Bodies.Typing use
    AreTyped, HasItsTerms, IsTyped, StatementIn, terms_of
};
ghost { from Rattle.mir_optimizer.specs.Traversal.Scoping use HasItsLocals };
ghost { from Rattle.mir_optimizer.specs.Traversal.Taming use IsPlain };
ghost { from RattleLemmas.Options use IfSome };

use crate::checks::{Depth, Homes, Mention, add_leaf, frame_estimate};
use crate::heuristics::{Cost, Part, excess, excess_of_spares, frame_weight};
use crate::terms::{Sizes, Terms};
use crate::walk::holds_bodies;
use base::ItemId;
use limits::{MAX_OPTIMIZED_NESTING, MAX_OPTIMIZED_STATEMENTS, MAX_ORDINARY_STATEMENTS};
use mir::{Body, BodyList, Function, FunctionRef, List, Statement, Ty};
use std::mem::take;

#[derive(Drop)]
pub struct Measured<'a> {
    pub mentions: Vec<Mention<'a>>,
    pub cost: u32,
    /// Its statements, or `None` if the optimizer would leave it alone.
    pub size: Option<u32>,
    pub loop_depth: u32,
    /// An estimate of its own frame.
    pub frame_bytes: u64,
    /// The bytes of all its storages, less those of its parameters, which it may store to drop them.
    pub storage_bytes: u64,
    /// The bytes of its largest storage.
    pub buffer_bytes: u64,
    /// The functions that it calls in loops.
    pub looped: Vec<u64>,
    /// What it adds to a caller's, in statements.
    pub frame_weight: Option<u32>,
}

/// `None` if a local's type has no size. The function isn't generic.
pub fn measure<'a>(
    function: &Function<'a>,
    id: ItemId,
    spare: &mut Terms<'_>,
) -> Option<Measured<'a>>
    requires locals { HasItsLocals function.now }
    requires typed { HasItsTerms function.now }
    requires plain { IsPlain function.now }
    ensures { IfSome result λ it. of_mentions it.mentions ≡ of_body (function_of function.now).body }
{
    let instance = spare.function(id);
    let mut sizes = Sizes::take(spare, &function.generics, instance)?;
    let measured = measure_with(function, &mut sizes);
    sizes.give_back(spare);
    measured
}

fn measure_with<'a>(function: &Function<'a>, sizes: &mut Sizes<'_>) -> Option<Measured<'a>>
    requires locals { HasItsLocals function.now }
    requires typed {
        HasItsTerms function.now × (length sizes.old.environment ≡ terms_of function.now)
    }
    requires plain { IsPlain function.now }
    ensures { IfSome result λ it. of_mentions it.mentions ≡ of_body (function_of function.now).body }
{
    let (parameters, _) = locals(function.parameters.clone(), sizes)?;
    let (variables, large) = locals(function.variables.clone(), sizes)?;
    // The caller has room for the result already.
    let returned = excess(sizes.of(function.result).unwrap_or(0));
    let mut tally = Tally {
        cost: Cost::NOTHING,
        statements: 0,
        nesting: 0,
        loop_depth: 0,
        deepest: Depth::NOTHING,
        excess: large.saturating_sub(returned),
        storage: 0,
        buffer: 0,
        looped: Vec::new(),
    };
    let mut mentions = Vec::new();
    read(function.body.clone(), sizes, &mut tally, &mut mentions);

    let count = function.parameters.len();
    Some(Measured {
        mentions,
        cost: tally.cost.total,
        size: tally.size(),
        loop_depth: tally.loop_depth,
        frame_bytes: frame_estimate(count, parameters, variables, tally.deepest),
        storage_bytes: tally.storage.saturating_sub(parameters.all_bytes()),
        buffer_bytes: tally.buffer,
        looped: take(&mut tally.looped),
        frame_weight: frame_weight(unshared(tally.excess, function, sizes)),
    })
}

fn unshared(excess: u64, function: &Function<'_>, sizes: &mut Sizes<'_>) -> u64
    requires locals { HasItsLocals function.now }
    requires typed {
        HasItsTerms function.now × (length sizes.old.environment ≡ terms_of function.now)
    }
{
    if excess == 0 {
        return 0;
    }
    excess.saturating_sub(excess_of_spares(function, sizes))
}

fn locals(mut tys: List<'_, Ty>, sizes: &mut Sizes<'_>) -> Option<(Homes, u64)>
    requires { AreTyped (length sizes.old.environment) tys }
    ensures { sizes.new.environment ≡ sizes.old.environment }
{
    let (mut homes, mut large) = (Homes::NONE, 0u64);
    while let Some(ty) = tys.next() {
        let bytes = sizes.of(ty)?;
        homes.add(bytes, sizes.is_vector(ty));
        large = large.saturating_add(excess(bytes));
    }
    Some((homes, large))
}

#[derive(Drop)]
struct Tally {
    cost: Cost,
    statements: u32,
    /// The sum of the statements' levels.
    nesting: u64,
    loop_depth: u32,
    deepest: Depth,
    excess: u64,
    storage: u64,
    buffer: u64,
    looped: Vec<u64>,
}

/// What lies around a body.
#[derive(Clone, Copy)]
struct Around {
    part: Part,
    depth: Depth,
    loops: u32,
    /// The blocks, loops and branches.
    level: u32,
}

const TOP: Around = Around {
    part: Part::Plain,
    depth: Depth::NOTHING,
    loops: 0,
    level: 0,
};

impl Tally {
    /// Gives the statement's depth.
    #[inline]
    fn add(&mut self, statement: &Statement<'_>, around: Around, sizes: &mut Sizes<'_>) -> Depth
        requires { StatementIn (length sizes.old.environment) (statement_of statement.now) }
        ensures { sizes.new.environment ≡ sizes.old.environment }
    {
        let storage = storage_of(statement, sizes);
        let depth = around.depth.with(statement, storage);
        self.cost.add(statement);
        self.statements = self.statements.saturating_add(1);
        self.nesting = self.nesting.saturating_add(around.level as u64);
        self.deepest = self.deepest.max(depth);
        self.excess = self.excess.saturating_add(excess(storage));
        self.storage = self.storage.saturating_add(storage);
        self.buffer = self.buffer.max(storage);
        if around.loops > 0
            && let Statement::Call(_, FunctionRef::Function(id, _), _) = statement
        {
            self.looped.push(id.to_bits());
        }
        depth
    }

    /// What lies around the statement's bodies, and around what follows it.
    #[inline]
    fn enter(
        &mut self,
        statement: &Statement<'_>,
        around: Around,
        depth: Depth,
    ) -> (Around, Around) {
        let (part, after) = self.cost.enter(statement);
        let is_loop = matches!(statement, Statement::Loop(_));
        let is_storage = matches!(statement, Statement::WithStorage(..));
        let inside = Around {
            part,
            depth,
            loops: around.loops.saturating_add(is_loop as u32),
            level: around.level.saturating_add(!is_storage as u32),
        };
        self.loop_depth = self.loop_depth.max(inside.loops);
        (
            inside,
            Around {
                part: after,
                ..around
            },
        )
    }

    fn size(&self) -> Option<u32> {
        let fits = self.statements <= MAX_OPTIMIZED_STATEMENTS
            && (self.statements <= MAX_ORDINARY_STATEMENTS
                || self.nesting <= MAX_OPTIMIZED_NESTING);
        if fits { Some(self.statements) } else { None }
    }
}

/// A type that has no size counts as empty.
#[inline]
fn storage_of(statement: &Statement<'_>, sizes: &mut Sizes<'_>) -> u64
    requires { StatementIn (length sizes.old.environment) (statement_of statement.now) }
    ensures { sizes.new.environment ≡ sizes.old.environment }
{
    match statement {
        Statement::WithStorage(_, ty, _) => sizes.of(*ty).unwrap_or(0),
        _ => 0,
    }
}

fn read<'a>(body: Body<'a>, sizes: &mut Sizes<'_>, tally: &mut Tally, out: &mut Vec<Mention<'a>>)
    requires { IsTyped (length sizes.old.environment) (body_of body) }
    ensures adds { AddsMentions out.old out.new (of_body (body_of body)) }
    ensures same { sizes.new.environment ≡ sizes.old.environment }
{
    let mut later = BodyList::new();
    later.push(body, TOP);
    while let Some((mut next, around)) = later.pop() {
        tally.cost.go_on(around.part);
        while let Some(statement) = next.next() {
            let depth = tally.add(&statement, around, sizes);
            if holds_bodies(&statement) {
                let (inside, after) = tally.enter(&statement, around, depth);
                later.push(next, after);
                later.enter(&statement, inside);
                break;
            }
            add_leaf(statement, out);
        }
    }
}
