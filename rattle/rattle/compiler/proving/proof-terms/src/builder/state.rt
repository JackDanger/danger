// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What one path of the proof knows.

use crate::certificate::bundles::Bundled;
use crate::certificate::entry::{Original, Parameter};
use crate::certificate::known::{Entry, Record};
use crate::certificate::paths::Path;
use crate::flow::flags::Flag;
use crate::flow::leftovers::Leftover;
use crate::flow::refuted::Refuted;
use crate::flow::retested::Retested;
use crate::flow::tags::KnownTag;
use crate::handles::{Place, Variable};
use crate::ownership::checked::Checked;
use crate::ownership::indices::Indices;
use crate::ownership::invariants::Guard;
use crate::ownership::matched::Matched;
use crate::ownership::patterns::splits::variants::Carried;
use crate::ownership::shared::Loan;
use crate::ownership::values::{KnownVariant, Typed, Value};
use crate::resources::hands::AsPassed;
use crate::resources::io::Io;
use crate::resources::locks::Debts;
use crate::terms::expr::{Expr, Exprs, Hole};
use crate::terms::instances::Type;
use std::sync::Arc;

/// A variable in the context.
#[derive(Clone, Drop)]
pub(crate) struct Binding<'a> {
    pub(crate) variable: Variable<'a>,
    pub(crate) ty: Type<'a>,
    pub(crate) value: Value<'a>,
    /// A variable in memory is in the context from the start of its scope.
    pub(crate) has_value: bool,
}

/// The statements that one lemma proves.
#[derive(Clone, Drop)]
pub(crate) struct SinceCut<'a> {
    /// What is known at its start.
    pub(crate) record: Option<Arc<Record<'a>>>,
    pub(crate) bundled: Arc<Bundled<'a>>,
    /// The position of its cut among those whose ties are listed.
    pub(crate) ties: usize,
    /// The records that its proof has named so far, by their numbers.
    pub(crate) bound: Vec<(u32, Expr<'a>)>,
    pub(crate) step_count: u32,
    /// How many times they change a part of a variable.
    pub(crate) change_count: u32,
    pub(crate) ruled_out: Option<RuledOut<'a>>,
}

/// What the last default arm for several variants knows.
#[derive(Clone, Drop)]
pub(crate) struct RuledOut<'a> {
    pub(crate) model: Expr<'a>,
    pub(crate) variants: Vec<u64>,
    /// That the model is none of them.
    pub(crate) proof: Expr<'a>,
}

/// Where the rest of a path goes.
#[derive(Clone, Copy)]
pub(crate) struct Holes {
    pub(crate) steps: Hole,
    /// The proof of their goals, as far as the next cut.
    pub(crate) proof: Hole,
    /// The lemmas of the cuts among them.
    pub(crate) lemmas: Hole,
}

impl Holes {
    pub(crate) fn new(x: &Exprs) -> Self {
        Holes {
            steps: x.hole(),
            proof: x.hole(),
            lemmas: x.hole(),
        }
    }
}

/// A loop's measure at the start of this turn.
#[derive(Clone, Copy)]
pub(crate) struct Measure<'a> {
    pub(crate) term: Expr<'a>,
    /// Whether the turn has surely suspended, once it has awaited a future that can say so.
    pub(crate) has_suspended: Option<Expr<'a>>,
    pub(crate) bound: Option<Expr<'a>>,
    /// The checker's `InTurn` for these, or with a bound its `InCountdown`.
    pub(crate) is_size: Expr<'a>,
}

/// Where one path of the proof has got to.
pub(crate) struct State<'a> {
    pub(crate) rest: Holes,
    pub(crate) since_cut: SinceCut<'a>,
    pub(crate) record: Option<Arc<Record<'a>>>,
    /// Those since that record.
    pub(crate) new_entries: Vec<Entry<'a>>,
    /// That record's entries and those.
    pub(crate) path: Path,
    pub(crate) arguments: Entry<'a>,

    pub(crate) this_call: Original<'a>,
    /// In an `async fn`, the poll or drop that the latest goal about a guarantee is in.
    pub(crate) this_poll: Option<Typed<'a>>,
    pub(crate) parameters: Vec<Parameter<'a>>,
    pub(crate) variables: Vec<Binding<'a>>,
    /// The keys of the derivation's lifetimes that have begun and not ended.
    pub(crate) alive: Vec<Expr<'a>>,
    pub(crate) maybe_moved: Vec<Place<'a>>,
    /// Each may have given up the fields that have no place of their own.
    pub(crate) partly_spent: Vec<Place<'a>>,
    pub(crate) loans: Vec<Loan<'a>>,
    pub(crate) pinned: Vec<Place<'a>>,
    /// Where an invariant may not hold.
    pub(crate) broken: Vec<Place<'a>>,
    pub(crate) guards: Vec<Guard<'a>>,
    /// Once a way into a join has ended, more steps can still go here.
    pub(crate) before_jump: Hole,
    pub(crate) flags: Vec<(Flag<'a>, Typed<'a>)>,
    pub(crate) variants: Vec<KnownVariant<'a>>,
    /// Those of enums that have no place, while a pattern splits their slice.
    pub(crate) carried: Vec<Carried<'a>>,
    pub(crate) tags: Vec<KnownTag<'a>>,
    /// The arms on the way here that can't run, in order.
    pub(crate) refuted: Vec<Refuted<'a>>,
    /// An element comes after any that it is inside.
    pub(crate) matched: Vec<Matched<'a>>,
    /// Says which of those places are the same. Every path has the same one.
    pub(crate) indices: Arc<Indices<'a>>,
    pub(crate) checked: Vec<Checked<'a>>,
    pub(crate) leftovers: Vec<Leftover<'a>>,
    pub(crate) retested: Vec<Retested<'a>>,
    /// The variables that are past their last use. Only their types and terms still mean anything.
    pub(crate) unused: Vec<Binding<'a>>,
    /// One for each enclosing loop, outermost first.
    pub(crate) measures: Vec<Option<Measure<'a>>>,
    /// Only a function with a `usize` or an `isize` has it.
    pub(crate) machine: Option<Typed<'a>>,
    pub(crate) io: Option<Io<'a>>,
    pub(crate) passed: Vec<AsPassed<'a>>,
    pub(crate) debts: Debts<'a>,
    /// The model of "rest", once a call with starred clauses has given it one.
    pub(crate) rest_model: Option<Typed<'a>>,
}

/// It isn't derived, so that a proof sees one call and not each field's drop.
impl<'a> Drop for State<'a> {
    fn drop(&mut self);
}

impl<'a> State<'a> {
    pub(crate) fn copy(&self) -> Self {
        State {
            rest: self.rest,
            since_cut: self.since_cut.clone(),
            record: self.record.clone(),
            new_entries: self.new_entries.clone(),
            path: self.path.clone(),
            arguments: self.arguments,
            this_call: self.this_call,
            this_poll: self.this_poll,
            parameters: self.parameters.clone(),
            variables: self.variables.clone(),
            alive: self.alive.clone(),
            maybe_moved: self.maybe_moved.clone(),
            partly_spent: self.partly_spent.clone(),
            loans: self.loans.clone(),
            pinned: self.pinned.clone(),
            broken: self.broken.clone(),
            guards: self.guards.clone(),
            before_jump: self.before_jump,
            flags: self.flags.clone(),
            variants: self.variants.clone(),
            carried: self.carried.clone(),
            tags: self.tags.clone(),
            refuted: self.refuted.clone(),
            matched: self.matched.clone(),
            indices: self.indices.clone(),
            checked: self.checked.clone(),
            leftovers: self.leftovers.clone(),
            retested: self.retested.clone(),
            unused: self.unused.clone(),
            measures: self.measures.clone(),
            machine: self.machine,
            io: self.io,
            passed: self.passed.clone(),
            debts: self.debts.clone(),
            rest_model: self.rest_model,
        }
    }

    pub(crate) fn binding(&self, variable: Variable<'a>) -> Option<&Binding<'a>> {
        self.variables.iter().find(|it| it.variable == variable)
    }
}
