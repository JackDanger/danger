// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Takes one member out of a cycle of small functions, so that it may inline the others.
//!
//! The members aren't finished. Their callers enter them again, and find what is left of the cycle.

ghost { from Rattle.specializer.specs.Internal.Results use Adjusts, IsIndexed };

use super::{NEVER, Visit, close, set_plan};
use crate::graph::{Graph, Plan, RecordId};
use crate::table::NONE;
use crate::terms::Terms;
use crate::{graph, policy};
use limits::MAX_CYCLE_BREAKS;

/// Whether it is in a cycle with others, which may still be broken.
#[never_panics]
pub(super) fn waits(g: &Graph<'_>, visit: Visit) -> bool
    requires { visit.«record» < length g.now.records }
{
    let is_alone = visit.least >= visit.position
        && g.open.len().saturating_sub(1) <= visit.position;
    visit.least != NONE && !is_alone && g.plan(visit.record).breaks < MAX_CYCLE_BREAKS
}

/// The first member to be entered is the last to come here, when all of them are known.
#[never_panics]
pub(super) fn put_off<level l>(terms: &Terms<'_>, g: &mut Graph<'_>, visit: Visit)
where
    l >= 1,
    logic l
    requires { (visit.«record» < length g.old.records) × IsIndexed terms.now g.old }
    ensures adjusts { Adjusts g.old g.new }
    ensures records { g.new.records ≡ g.old.records }
{
    if visit.least < visit.position {
        return close(g, visit, NEVER);
    }
    let breaker = bulkiest(terms, g, visit);
    take_out(g, breaker, visit.position);
    close(g, visit, NEVER);
}

/// Hashes settle a tie, so the choice doesn't depend on the order of the members.
#[never_panics]
fn bulkiest(terms: &Terms<'_>, g: &Graph<'_>, first: Visit) -> RecordId
    requires { (first.«record» < length g.now.records) × IsIndexed terms.now g.now }
{
    let (mut best, mut most) = (first.record, rank(terms, g, first.record));
    'choosing: for position in first.position..g.open.len() {
        let member = member_at(g, position);
        let own = rank(terms, g, member);
        if own > most {
            best = member;
            most = own;
        }
    }
    best
}

#[never_panics]
fn member_at(g: &Graph<'_>, position: u32) -> RecordId
    requires { position < length g.now.«open» }
    ensures { result < length g.now.records }
{
    g.open.item(position)
}

#[never_panics]
fn rank(terms: &Terms<'_>, g: &Graph<'_>, id: RecordId) -> u128
    requires { (id < length g.now.records) × IsIndexed terms.now g.now }
{
    let bulk = policy::bulk(graph::template_of(terms, g, id));
    let hash = terms.look(g.records.item(id).term).hash;
    (bulk as u128) << 64 | hash as u128
}

/// The members are open from this position on.
#[never_panics]
fn take_out<level l>(g: &mut Graph<'_>, breaker: RecordId, first: u32)
where
    l >= 1,
    logic l
    ensures adjusts { Adjusts g.old g.new }
    ensures records { g.new.records ≡ g.old.records }
{
    let mut position = first;
    'marking: while position < g.open.len() {
        let member = member_at(g, position);
        let plan = g.plan(member);
        let marked = Plan {
            cycle: if plan.cycle == NONE {
                breaker
            } else {
                plan.cycle
            },
            breaks: plan.breaks.saturating_add(1),
            is_breaker: member == breaker,
            ..plan
        };
        set_plan(g, member, marked);
        position += 1;
    }
}
