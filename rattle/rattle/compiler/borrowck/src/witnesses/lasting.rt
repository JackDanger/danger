// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Evidence that has only the caller's origins. An inferred origin's flows hold at one step, so evidence
//! that has one can't serve a later step, even if finding it added none.

ghost { from Rattle.borrowck.specs.Ids.Tables use HasEvidence, IsInstance, IsSource };
ghost { from RattleLemmas.Quantifiers use All };

use crate::ids::{EvidenceId, key};
use crate::origins::Holder;
use crate::range::IdRange;
use crate::regions::{Argument, Instance, Region, Regions};
use crate::tables::Tables;
use crate::witnesses::Source;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Mark {
    Unknown,
    Lasts,
    Lapses,
}

/// What is known of each row of evidence.
#[derive(Drop)]
pub struct Lasting {
    marks: Vec<Mark>,
    /// Then none lasts, since an opened `dyn`'s origins are the caller's only until the walk ends.
    pub has_openings: bool,
}

impl Lasting {
    pub fn new() -> Self {
        Lasting {
            marks: Vec::new(),
            has_openings: false,
        }
    }

    pub fn clear(&mut self) {
        self.marks.clear();
        self.has_openings = false;
    }

    /// Whether this evidence lasts, with all that it leads to.
    pub fn includes(&mut self, tables: &Tables, id: EvidenceId) -> bool
        requires { HasEvidence tables.now id }
    {
        let (mut pending, mut met) = (vec![id], Vec::new());
        while let Some(next) = pending.pop() {
            let known = self.mark(next, Mark::Lasts);
            if known == Mark::Lasts {
                continue;
            }
            met.push(next);
            if known == Mark::Lapses || !lasts_by_parts(tables, next, &mut pending) {
                for &taken_back in met.as_slice() {
                    self.mark(taken_back, Mark::Unknown);
                }
                // A row never loses an origin.
                self.mark(next, Mark::Lapses);
                self.mark(id, Mark::Lapses);
                return false;
            }
        }
        true
    }

    /// Gives the mark that it had.
    #[inline]
    fn mark(&mut self, id: EvidenceId, mark: Mark) -> Mark {
        let index = id.index() as usize;
        if self.marks.len() <= index {
            self.marks.resize(index + 1, Mark::Unknown);
        }
        std::mem::replace(&mut self.marks[index], mark)
    }
}

/// Whether it lasts if the evidence that it has does, which is added to `pending`.
fn lasts_by_parts(tables: &Tables, id: EvidenceId, pending: &mut Vec<EvidenceId>) -> bool
    requires id { HasEvidence tables.now id }
    requires pending { All (HasEvidence tables.now) pending.old }
    ensures { All (HasEvidence tables.now) pending.new }
{
    let it = tables.evidence(id);
    it.opened.is_empty()
        && instance_lasts(tables, it.of, pending)
        && arguments_last(tables, it.fixed, pending)
        && source_lasts(tables, it.source, pending)
}

fn source_lasts(tables: &Tables, source: Source, pending: &mut Vec<EvidenceId>) -> bool
    requires source { IsSource tables.now source }
    requires pending { All (HasEvidence tables.now) pending.old }
    ensures { All (HasEvidence tables.now) pending.new }
{
    match source {
        Source::Impl(_, instance) => instance_lasts(tables, instance, pending),
        Source::Pointer { output } => are_callers(tables, output),
        Source::Opaque(_) | Source::Other => true,
        Source::Applied { .. } | Source::General { .. } => false,
    }
}

fn instance_lasts(tables: &Tables, instance: Instance, pending: &mut Vec<EvidenceId>) -> bool
    requires instance { IsInstance tables.now instance }
    requires pending { All (HasEvidence tables.now) pending.old }
    ensures { All (HasEvidence tables.now) pending.new }
{
    instance.binder.is_empty()
        && are_callers(tables, instance.lifetimes)
        && arguments_last(tables, instance.arguments, pending)
}

fn arguments_last(
    tables: &Tables,
    arguments: IdRange<key::Argument>,
    pending: &mut Vec<EvidenceId>,
) -> bool
    requires arguments { arguments.end ≤ tables.now.arguments }
    requires pending { All (HasEvidence tables.now) pending.old }
    ensures { All (HasEvidence tables.now) pending.new }
{
    for index in 0..arguments.len() {
        let mut argument = tables.argument(arguments.at(index));
        while let Argument::FixedIn(_, inner) = argument {
            argument = tables.argument(inner);
        }
        match argument {
            Argument::Type(regions) | Argument::Fixed(_, regions) if are_callers(tables, regions) =>
                {}
            Argument::Witness(id) | Argument::FixedWitness(_, id) => pending.push(id),
            Argument::Assumed(..) => {}
            _ => return false,
        }
    }
    true
}

pub fn are_callers(tables: &Tables, regions: Regions) -> bool
    requires { regions.end ≤ tables.now.regions }
{
    for index in 0..regions.len() {
        if let Region::Origin(origin) | Region::Applied { family: origin, .. } = tables.region(
            regions.at(index),
        )
            && !matches!(tables.holder(origin), Holder::Caller)
        {
            return false;
        }
    }
    true
}
