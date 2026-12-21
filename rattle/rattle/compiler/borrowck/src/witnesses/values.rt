// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The values that witnesses give to associated types.

ghost { from Rattle.borrowck.specs.Ids.Tables use Grows, HasEvidence };
ghost { from Rattle.borrowck.specs.Internal.Known.Scopes use Serves };
ghost { from Rattle.borrowck.specs.Internal.Terms.Machine use Leads };
ghost { from Rattle.borrowck.specs.Internal.Terms.Outcomes use some_regions };
ghost { from Rattle.borrowck.specs.Internal.Terms.Types use Reads };
ghost { from RattleLemmas.Options use IfSome };

use crate::context::{Scope, homes};
use crate::families::{Clauses, hidden_type};
use crate::ids::EvidenceId;
use crate::regions::renaming::Renaming;
use crate::regions::terms::{Frame, Next, OnRegions, Task, Term, Value};
use crate::regions::{Regions, Relations};
use crate::witnesses::reading::header_of;
use crate::witnesses::{Source, type_as_shown};
use stack::Step;
use types::Head;

impl Relations {
    /// The regions of a witness's part. A part that is itself a witness has none.
    pub fn associated_type(&mut self, scope: &Scope<'_>, id: EvidenceId, index: u32) -> Regions
        requires serves { Serves scope.now self.old.tables }
        requires ids { HasEvidence self.old.tables id }
        ensures grows { Grows self.old.tables self.new.tables }
        ensures valid { result.end ≤ self.new.tables.regions }
    {
        self.run(scope, Task::Value(id, index)).regions()
    }
}

pub fn read_value<'a>(
    relations: &mut Relations,
    scope: &Scope<'a>,
    id: EvidenceId,
    index: u32,
) -> Next<'a>
    requires serves { Serves scope.now relations.old.tables }
    requires ids { HasEvidence relations.old.tables id }
    ensures { Leads scope.now (some_regions relations.old.tables) relations.new.tables result }
{
    let shown = as_shown(relations, id);
    if let Some(binding) = unread_value(relations, scope, shown, index) {
        let outer = relations.families.enter(Clauses::Required);
        return Step::Call(
            Task::Regions(binding),
            Frame::Regions(OnRegions::Value(id, outer)),
        );
    }
    Step::Done(Value::Regions(ready_value(relations, scope, id, index)))
}

/// Whether finding the value takes the machine.
#[inline]
pub fn is_unread(relations: &Relations, scope: &Scope<'_>, id: EvidenceId, index: u32) -> bool
    requires serves { Serves scope.now relations.now.tables }
    requires ids { HasEvidence relations.now.tables id }
{
    unread_value(relations, scope, as_shown(relations, id), index).is_some()
}

/// For one that isn't unread.
pub fn ready_value(
    relations: &mut Relations,
    scope: &Scope<'_>,
    id: EvidenceId,
    index: u32,
) -> Regions
    requires serves { Serves scope.now relations.old.tables }
    requires ids { HasEvidence relations.old.tables id }
    ensures grows { Grows relations.old.tables relations.new.tables }
    ensures valid { result.end ≤ relations.new.tables.regions }
{
    let shown = as_shown(relations, id);
    let value = type_as_shown(relations, scope, shown, index);
    renamed(relations, id, value)
}

pub fn after_value<'a>(
    relations: &mut Relations,
    scope: &Scope<'a>,
    id: EvidenceId,
    outer: Clauses,
    value: Regions,
) -> Next<'a>
    requires ids { HasEvidence relations.old.tables id }
    requires value { value.end ≤ relations.old.tables.regions }
    ensures { Leads scope.now (some_regions relations.old.tables) relations.new.tables result }
{
    relations.families.clauses = outer;
    Step::Done(Value::Regions(renamed(relations, id, value)))
}

fn as_shown(relations: &Relations, id: EvidenceId) -> EvidenceId
    requires { HasEvidence relations.now.tables id }
    ensures { HasEvidence relations.now.tables result }
{
    match relations.tables.evidence(id).source {
        Source::General { shown, .. } => shown,
        _ => id,
    }
}

/// At the lifetimes that the witness has now.
fn renamed(relations: &mut Relations, id: EvidenceId, value: Regions) -> Regions
    requires ids { HasEvidence relations.old.tables id }
    requires value { value.end ≤ relations.old.tables.regions }
    ensures grows { Grows relations.old.tables relations.new.tables }
    ensures valid { result.end ≤ relations.new.tables.regions }
{
    let Source::General { shown, first } = relations.tables.evidence(id).source else {
        return value;
    };
    let (old, new) = (hidden_type(relations, shown), hidden_type(relations, id));
    Renaming { old, new, first }.regions(relations, value)
}

/// The binding in an impl's header, if the header was read without its values.
fn unread_value<'a>(
    relations: &Relations,
    scope: &Scope<'a>,
    id: EvidenceId,
    index: u32,
) -> Option<Term<'a>>
    requires serves { Serves scope.now relations.now.tables }
    requires ids { HasEvidence relations.now.tables id }
    ensures { IfSome result (Reads scope.now relations.now.tables) }
{
    let evidence = relations.tables.evidence(id);
    let Source::Impl(of_trait, instance) = evidence.source else {
        return None;
    };
    if !evidence.fixed.is_empty() {
        return None;
    }
    let (home, header) = header_of(scope, of_trait);
    for &ty in homes::parts(home, header, &instance) {
        if matches!(scope.head(home, ty), Head::Binding(part) if part == index) {
            return Some(Term { home, ty, instance });
        }
    }
    None
}
