// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The one walk over a body, which keeps a context and applies a rule to it for each statement.
//!
//! If a rule's condition fails and a ghost step would fix that, the step goes first. If none would, the
//! statement is proved by hand.

ghost { from Rattle.body.specs.Ranges use CanStart, HasPoint };
ghost { from Rattle.derivation.specs.Handles.Input use body_of };
ghost { from Rattle.derivation.specs.Handles.Steps use AreSteps, HasRule };
ghost {
  from Rattle.derivation.specs.Handles.Walk use
    AreLate, HasArrival, HasContext, HasInsertion, IsAbout
};
ghost { from RattleLemmas.Options use ForSome };
ghost { from RattleLemmas.Quantifiers use All };
ghost { from RattleLemmas.Results use IfErr, IfOk };
ghost { from native.List use length as vec_len };

mod by_hand;
mod control;
mod input;
mod joins;
mod lenders;
mod lifetimes;
mod losses;
mod nesting;
mod pins;
mod places;
mod statements;

use crate::Derivation;
use crate::changes::{Change, Changes};
use crate::context::{Context, State};
use crate::last_uses::LastUses;
use crate::names::name_steps;
use crate::path::Paths;
use crate::set::Set;
use crate::step::{Cause, Reason, Rule, Step};
use base::{Id, IdVec};
use body::{Point, Statement, Variable};
use borrowck::{Atom, LocalLifetime, Moment};
pub(crate) use input::Input;
use joins::{Arrival, Insertion};
use types::{Table, Ty};

/// An enclosing block or loop.
#[derive(Clone, Copy)]
struct Target {
    point: Point,
    /// Where an exit to it leads.
    arrival: Moment,
    /// How many variables are in scope there.
    scope_height: usize,
}

#[derive(Drop)]
pub(crate) struct Chooser {
    out: Derivation,
    steps: Vec<Step>,
    changes: Changes,
    /// Each lifetime so far, whenever it began.
    begun: Vec<LocalLifetime>,

    // What holds at this point
    point: Point,
    context: Context,
    last_change: Id<Change>,
    is_reachable: bool,
    /// The first condition of this statement's rule that has failed.
    stuck: Option<Reason>,

    // What encloses it
    in_scope: Vec<Variable>,
    targets: Vec<Target>,

    // Joins
    arrivals: Vec<Arrival>,
    /// The head that each walk over a loop ended with.
    loop_heads: Vec<(Point, Context)>,
    insertions: Vec<Insertion>,

    // Proofs by hand
    by_hand: Vec<(Point, Cause)>,
    /// One that has to cover more than the statements that have ended so far.
    unplaced: Option<Cause>,
    /// One that no statement may cover.
    failure: Option<Cause>,
    /// The variables that weren't whole where each enclosing statement began.
    busy: Vec<(Variable, State)>,
    /// Inside a proof by hand, how many lifetimes were alive at its start.
    outer_lifetimes: Option<usize>,

    // Facts about the whole body
    point_count: u32,
    has_lifetimes: IdVec<Ty, bool>,
    dropped: Set<Variable>,
    /// The dropped variables whose lifetimes can't last until their drop. One walk finds them for the next.
    released: Vec<Variable>,
    /// Those of them that have to stay even while partly lent or moved. They are found in the same way.
    kept: Vec<Variable>,
    last_uses: LastUses,

    // Scratch space
    atoms: Vec<Atom>,

    // Each handle is in its table
    ghost has_static: { 0 < out.lifetimes },
    ghost has_context: { HasContext out context },
    ghost has_changes: { changes.paths ≤ out.paths.len },
    ghost has_last_change: { last_change < changes.len },
    ghost has_arrivals: {
        All (HasArrival out point_count (vec_len steps) changes.len) arrivals
    },
    ghost has_heads: { All (λ head. HasContext out head.1) loop_heads },
    ghost has_routes: { out.paths.routes ≡ out.paths.places },
    ghost has_point: { point.field-0 < point_count },
    ghost has_steps: { AreSteps point_count out.paths steps },
    ghost has_late_steps: { AreLate point_count out.paths insertions },
    ghost has_causes: { All (λ it. it.1.point.field-0 < point_count) by_hand },
    ghost has_unplaced: { ForSome unplaced λ it. it.point.field-0 < point_count },
    ghost has_failure: { ForSome failure λ it. it.point.field-0 < point_count },
    ghost has_scope: { All (λ it. it.field-0 < out.paths.variables) in_scope },
    ghost has_uses: { length last_uses.variables ≡ out.paths.variables },
    ghost has_insertions: { All (HasInsertion (vec_len steps)) insertions },
}

pub(crate) fn choose(input: &Input<'_>) -> Result<Derivation, Cause>
    requires { CanStart (body_of input.now) }
    ensures steps { IfOk result (IsAbout (body_of input.now)) }
    ensures cause { IfErr result λ it. HasPoint (body_of input.now) it.point }
{
    let (mut by_hand, mut released, mut kept) = (Vec::new(), Vec::new(), Vec::new());
    loop {
        let mut chooser = Chooser::new(input, by_hand.clone(), released.clone(), kept.clone());
        chooser.set_parameter_flags(input);
        chooser.cancel(input, input.ranged().on_cancel());
        chooser.body(input, input.ranged().body());
        if chooser.is_reachable {
            return Err(Cause::new(Reason::IllFormed, Point::from_index(0)));
        }

        if chooser.released.len() > released.len() || chooser.kept.len() > kept.len() {
            released = chooser.released.clone();
            kept = chooser.kept.clone();
        } else if let Some(cause) = chooser.failure.or(chooser.unplaced) {
            return Err(cause);
        } else if chooser.by_hand.len() == by_hand.len() {
            return Ok(chooser.finish(input));
        } else {
            by_hand = chooser.causes(input);
        }
    }
}

impl Chooser {
    ghost { from Rattle.derivation.specs.Handles.Chooser use Grows, IsFor, KeepsEdges };
    ghost { from native.List use length as vec_len };

    fn new(
        input: &Input<'_>,
        by_hand: Vec<(Point, Cause)>,
        released: Vec<Variable>,
        kept: Vec<Variable>,
    ) -> Self
        requires { All (λ it. HasPoint (body_of input.now) it.1.point) by_hand }
        ensures input { IsFor input.now result }
        ensures targets { vec_len result.targets ≡ 0 }
    {
        let function = input.ranged();
        Chooser {
            out: Derivation::empty(input),
            steps: Vec::with_capacity(input.point_count() as usize * 2),
            point: Point::from_index(0),
            context: Context::at_start(function.parameter_count()),
            last_change: Id::new(0),
            is_reachable: true,
            stuck: None,
            in_scope: Vec::with_capacity(function.variable_count() as usize),
            targets: Vec::new(),
            changes: Changes::with_capacity(input.point_count() as usize + 1),
            begun: Vec::new(),
            arrivals: Vec::new(),
            loop_heads: Vec::new(),
            insertions: Vec::new(),
            by_hand,
            unplaced: None,
            failure: None,
            busy: Vec::new(),
            outer_lifetimes: None,
            point_count: input.point_count(),
            has_lifetimes: types_with_lifetimes(function.table()),
            dropped: dropped_variables(input),
            released,
            kept,
            last_uses: LastUses::new(function),
            atoms: Vec::new(),
        }
    }

    fn causes(&self, _input: &Input<'_>) -> Vec<(Point, Cause)>
        requires { IsFor _input.now self.now }
        ensures { All (λ it. HasPoint (body_of _input.now) it.1.point) result }
    {
        self.by_hand.clone()
    }

    #[inline]
    fn emit(&mut self, rule: Rule)
        requires { HasRule self.old.point_count self.old.out.paths rule }
        ensures grows { KeepsEdges self.old self.new }
        ensures steps { vec_len self.old.steps < vec_len self.new.steps }
    {
        self.emit_with(rule, true);
    }

    #[inline]
    fn emit_with(&mut self, rule: Rule, has_facts: bool)
        requires { HasRule self.old.point_count self.old.out.paths rule }
        ensures grows { KeepsEdges self.old self.new }
        ensures steps { vec_len self.old.steps < vec_len self.new.steps }
    {
        let step = Step::new(
            self.point_count,
            &self.out.paths,
            rule,
            self.point,
            has_facts,
        );
        self.steps.push(step);
    }

    #[inline]
    fn require(&mut self, condition: bool, otherwise: Reason)
        ensures { Grows self.old self.new }
    {
        if !condition {
            self.give_up(otherwise);
        }
    }

    #[cold]
    fn give_up(&mut self, reason: Reason)
        ensures { Grows self.old self.new }
    {
        self.stuck = self.stuck.or(Some(reason));
    }

    fn finish(self, input: &Input<'_>) -> Derivation
        requires input { IsFor input.now self }
        requires starts { CanStart (body_of input.now) }
        ensures { IsAbout (body_of input.now) result }
    {
        let Chooser {
            mut out,
            steps,
            insertions,
            point_count,
            ..
        } = self;
        out.steps = with_insertions(point_count, &out.paths, steps, insertions);
        name_steps(&input.source(), &mut out);
        out
    }
}

fn with_insertions(
    _point_count: u32,
    _paths: &Paths,
    steps: Vec<Step>,
    mut insertions: Vec<Insertion>,
) -> Vec<Step>
    requires places { All (HasInsertion (vec_len steps)) insertions }
    requires steps { AreSteps _point_count _paths.now steps }
    requires late { AreLate _point_count _paths.now insertions }
    ensures { AreSteps _point_count _paths.now result }
{
    if insertions.is_empty() {
        return steps;
    }

    let mut inserted = Vec::with_capacity(steps.len());
    while inserted.len() < steps.len() {
        inserted.push(Vec::new());
    }
    while let Some(Insertion { before, late }) = insertions.pop() {
        inserted[before] = late;
    }

    let mut all = Vec::with_capacity(steps.capacity());
    for (mut late, step) in inserted.into_iter().zip(steps) {
        all.append(&mut late);
        all.push(step);
    }
    all
}

fn types_with_lifetimes(table: &Table) -> IdVec<Ty, bool>
    ensures { length result ≡ length table.now.entries }
{
    let mut found = IdVec::with_capacity(table.len() as usize);

    for index in 0..table.len() {
        let ty = Ty::from_index(index);
        let mut has_lifetimes = !table.lifetimes_at(ty).is_empty();
        for part in table.children_at(ty) {
            has_lifetimes |= *found.at(Id::new(part.index()));
        }
        found.push(has_lifetimes);
    }
    found
}

fn dropped_variables(input: &Input<'_>) -> Set<Variable> {
    let function = input.ranged();
    let mut found = Set::new();

    for index in 0..input.point_count() {
        if let Statement::Drop(place, _) = *function.statement(Point::from_index(index)) {
            found.insert(function.places().root(place));
        }
    }
    found
}
