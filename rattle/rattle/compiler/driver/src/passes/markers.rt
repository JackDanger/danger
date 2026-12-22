// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Tests what the bodies assumed of the crate's futures and returned `impl Trait`s, and exports their markers.

use crate::batch::Kind;
use crate::checked::Checked;
use crate::error::{Error, Failure, Rule};
use crate::macros::ExpandedBody;
use crate::outputs::Errors;
use crate::results;
use crate::scope::Scope;
use crate::session::Session;
use base::{ItemId, Name, Span};
use held::{Conditions, Crate, Holdings, Lack, Reason, Rules, Verdict};
use pool::Pool;
use resolve::{HiddenMarker, HiddenMarkers};
use std::sync::Arc;
use types::{Head, Inference, Item, LangItem, Table};

/// A body's holdings, with what it takes to report a wrong assumption.
#[derive(Drop)]
pub struct Holder {
    pub(crate) holdings: Holdings,
    pub(crate) spans: Vec<Span>,
    /// Where the item started, when it was checked.
    pub(crate) start: u32,
    /// As a failure has them.
    pub(crate) bodies: Vec<Arc<ExpandedBody>>,
}

/// An impl, a hidden type of one of its methods, and a marker that its trait asks of that.
pub type Promise = (ItemId, ItemId, ItemId);

impl Holder {
    #[total]
    pub fn is_same(&self, other: &Holder) -> bool {
        self.spans.is_empty() && self.holdings.is_same(&other.holdings)
    }

    fn failure(&self, position: usize, error: Error) -> Failure {
        let span = self.spans.get(position).copied().unwrap_or(Span::new(0, 0));
        let mut failure = Failure::new(self.holdings.item(), span, error).counted_from(self.start);
        failure.bodies = self.bodies.clone();
        failure
    }
}

#[derive(Drop)]
pub struct Markers {
    /// The batches with hidden types, as they were when the rules were found.
    batches: Vec<Arc<Checked>>,
    rules: Rules,
    /// For the interface.
    pub(crate) exported: HiddenMarkers,
    is_exported: bool,
}

impl Markers {
    pub fn new() -> Self {
        Markers {
            batches: Vec::new(),
            rules: Rules::new(),
            exported: HiddenMarkers::new(),
            is_exported: false,
        }
    }

    /// For when a definition has changed.
    pub fn forget(&mut self) {
        (self.rules, self.is_exported) = (Rules::new(), false);
    }

    fn set_batches(&mut self, batches: Vec<Arc<Checked>>) {
        if batches.len() != self.batches.len()
            || !batches
                .iter()
                .zip(self.batches.iter())
                .all(|(a, b)| hold_the_same(a, b))
        {
            self.forget();
        }
        self.batches = batches;
    }

    fn refute(&mut self, scope: &Scope, checked: &[Arc<Checked>]) -> Vec<Failure> {
        let (krate, mut failures) = (crate_of(scope, &self.batches), Vec::new());
        for batch in checked {
            refute_batch(scope, &krate, &mut self.rules, batch, &mut failures);
        }

        // A body with an error may have left no holdings.
        if self.batches.iter().any(|it| !it.failures.is_empty()) {
            failures.retain(|it| !it.is_internal());
        }
        failures
    }

    /// Says whether they changed.
    fn export(&mut self, scope: &Scope) -> bool {
        if self.is_exported {
            return false;
        }
        let (krate, mut all, mut is_same) = (
            crate_of(scope, &self.batches),
            HiddenMarkers::new(),
            true,
        );
        for id in krate.hidden_types() {
            if let Some(item) = scope.definitions.items().find(id) {
                let found = markers_of(scope, &krate, &mut self.rules, item);
                is_same &= matches!(self.exported.get(&id), Some(old) if are_same(old, &found));
                all.insert(id, found);
            }
        }
        is_same &= all.len() == self.exported.len();
        (self.exported, self.is_exported) = (all, true);
        !is_same
    }
}

fn hold_the_same(new: &Arc<Checked>, old: &Arc<Checked>) -> bool {
    Arc::ptr_eq(new, old)
        || (new.holders.len() == old.holders.len()
            && new
                .holders
                .iter()
                .zip(old.holders.iter())
                .all(|(a, b)| a.holdings.is_same(&b.holdings)))
}

fn are_same(these: &[HiddenMarker], those: &[HiddenMarker]) -> bool {
    these.len() == those.len() && these.iter().zip(those.iter()).all(|(a, b)| a.is_same(b))
}

fn crate_of<'a>(scope: &'a Scope, batches: &'a [Arc<Checked>]) -> Crate<'a> {
    let mut krate = Crate::new(scope.definitions.items(), &scope.impls);
    for batch in batches {
        for holder in &batch.holders {
            krate.add(&holder.holdings);
        }
    }
    krate
}

/// A body with an error leaves no holdings, and is reported by the steps that need its code.
fn read_holders(session: &mut Session, pool: &Pool) -> Result<(), Errors>
    ensures { session.new.engine.inputs ≡ session.old.engine.inputs }
{
    let batches = session.batches_of(&[Kind::AsyncFunctions]);
    let checked = results::mir(session, &batches, pool)?;
    session.markers.set_batches(checked);
    Ok(())
}

/// The failures of the items in these batches that assumed wrongly.
pub fn refute_assumed(
    session: &mut Session,
    checked: &[Arc<Checked>],
    pool: &Pool,
) -> Result<Vec<Failure>, Errors>
    ensures { session.new.engine.inputs ≡ session.old.engine.inputs }
{
    if !checked.iter().any(|it| assumes(it)) {
        return Ok(Vec::new());
    }
    read_holders(session, pool)?;
    Ok(session.markers.refute(&session.passes.scope, checked))
}

/// Call this before making the crate's interface.
pub fn export_markers(session: &mut Session, pool: &Pool) -> Result<(), Errors>
    ensures { session.new.engine.inputs ≡ session.old.engine.inputs }
{
    read_holders(session, pool)?;
    session.is_interface_stale |= session.markers.export(&session.passes.scope);
    Ok(())
}

fn assumes(batch: &Checked) -> bool {
    !batch.promises.is_empty() || batch.holders.iter().any(|it| !it.spans.is_empty())
}

fn refute_batch(
    scope: &Scope,
    krate: &Crate<'_>,
    rules: &mut Rules,
    batch: &Checked,
    failures: &mut Vec<Failure>,
) {
    for holder in &batch.holders {
        if !holder.spans.is_empty()
            && let Some((position, verdict)) = rules.refute_assumed(krate, &holder.holdings)
            && let Some(error) = error_of(scope, &verdict)
        {
            failures.push(holder.failure(position, error));
        }
    }
    for &(item, hidden, marker) in &batch.promises {
        if let Some(verdict) = rules.refute_promise(krate, hidden, marker)
            && let Some(error) = error_of(scope, &verdict)
        {
            failures.push(Failure::at_item(item, error));
        }
    }
}

fn error_of(scope: &Scope, verdict: &Verdict) -> Option<Error> {
    match verdict {
        Verdict::Holds(_) => None,
        Verdict::Unchecked => Some(Error::Internal(Rule::HiddenTypesHaveHoldings)),
        Verdict::Lacks(lack) => Some(explained(scope, lack).unwrap_or(Error::UndecidedMarker)),
        Verdict::Undecided => Some(Error::UndecidedMarker),
    }
}

fn explained(scope: &Scope, lack: &Lack) -> Option<Error> {
    let (items, mut inference) = (scope.definitions.items(), Inference::new());
    let ty = lack.copy_into(inference.proved_mut())?;
    if !items.knows_table(inference.inner.table()) {
        return Some(Error::Internal(Rule::HeldTypesAreKnown));
    }

    let function = Name::new(items.find(lack.item)?.name());
    Some(match lack.reason {
        Reason::Unimplemented => Error::Holds {
            function,
            reason: typeck::unimplemented(
                items,
                &scope.impls,
                &mut inference,
                lack.item,
                lack.needed,
                ty,
            )?,
        },
        Reason::Lifetimes => Error::HoldsAtSomeLifetimes {
            function,
            ty: typeck::name_of_type(items, &inference.inner, lack.item, ty)?,
            marker: Name::new(items.find(lack.needed)?.name()),
        },
    })
}

/// It leaves out a marker that a returned type promises, since it has an impl of that.
fn markers_of(
    scope: &Scope,
    krate: &Crate<'_>,
    rules: &mut Rules,
    hidden: &Item,
) -> Vec<HiddenMarker> {
    let (items, mut found) = (scope.definitions.items(), Vec::new());
    for lang in [LangItem::Sync, LangItem::Send] {
        if let Some(marker) = items.lang(lang)
            && items.is_closed()
            && !scope
                .impls
                .has_for_head(items, marker, Head::Named(hidden.id()))
            && let Some(Verdict::Holds(conditions)) = rules.verdict(krate, hidden, marker)
        {
            found.extend(stated(scope, hidden, marker, conditions));
        }
    }
    found
}

fn stated(
    scope: &Scope,
    hidden: &Item,
    marker: ItemId,
    conditions: &Conditions,
) -> Option<HiddenMarker> {
    if let Some(rule) = conditions.on_parameters() {
        return Some(HiddenMarker::Rule(marker, rule));
    }
    let mut table = Table::new();
    let bounds = conditions.as_bounds(&mut table)?;
    HiddenMarker::by_impl(&scope.definitions, hidden.id(), marker, &table, &bounds)
}
