//===--- Generics.cpp ---- Utilities for transforming generics ------------===//
//
// This source file is part of the Swift.org open source project
//
// Copyright (c) 2014 - 2017 Apple Inc. and the Swift project authors
// Licensed under Apache License v2.0 with Runtime Library Exception
//
// See https://swift.org/LICENSE.txt for license information
// See https://swift.org/CONTRIBUTORS.txt for the list of Swift project authors
//
//===----------------------------------------------------------------------===//
// Modified by Anthropic, 2026-12-14

//! How an instance's claim is split among its callees.

ghost { from Rattle.specializer.specs.Internal.Ids use IsLink };
ghost { from Rattle.specializer.specs.Internal.Results use IsIndexed };

use super::HALVING;
use crate::graph::{self, Edge, Graph, RecordId};
use crate::policy::ledger::{Ledger, Offer};
use crate::table::NONE;
use crate::terms::Terms;
use limits::{FUEL_LOOP_BITS, MAX_GROWING_CYCLE, MAX_WEIGHED_LOOPS};

/// Polymorphic recursion would use up any amount of fuel, so it gets only two turns.
#[never_panics]
pub(super) fn keeps_growing(
    terms: &Terms<'_>,
    g: &Graph<'_>,
    ledger: &Ledger,
    id: RecordId,
    mut caller: u32,
) -> bool
    requires records { (id < length g.now.records) × IsIndexed terms.now g.now }
    requires accounts { length ledger.now.accounts ≡ length g.now.records }
    requires caller { IsLink caller (length ledger.now.offers) }
{
    let (own, mut count) = (graph::instance_of(terms, g, id), 0u32);
    for _ in 0..MAX_GROWING_CYCLE {
        if caller == NONE {
            break;
        }
        let earlier = ledger.offer(caller);
        let other = graph::instance_of(terms, g, earlier.instance);
        count = count.saturating_add(
            (other.payload == own.payload && other.depth < own.depth) as u32,
        );
        caller = earlier.caller;
    }
    count >= 2
}

#[never_panics]
pub(super) fn offer_callees(
    terms: &Terms<'_>,
    g: &Graph<'_>,
    ledger: &mut Ledger,
    id: RecordId,
    rank: u32,
    caller: u32,
    is_below_large: bool,
)
    requires records { (id < length g.now.records) × IsIndexed terms.now g.now }
    requires accounts { length ledger.old.accounts ≡ length g.now.records }
    requires caller { IsLink caller (length ledger.old.offers) }
    ensures { length ledger.new.accounts ≡ length g.now.records }
{
    let (edges, mut total) = (g.plan(id).edges, 0u32);
    'weights: for index in edges.start..g.edges.end_of(edges) {
        let edge = g.edge(index);
        total = total.saturating_add(weight_of(terms, g, edge));
    }

    'offers: for index in edges.start..g.edges.end_of(edges) {
        let edge = g.edge(index);
        let (price, weight) = (g.plan(edge.callee).price, weight_of(terms, g, edge));
        // One that is too deep can't be copied, so its caller has to call the shared code.
        if price > 0 && !graph::is_too_deep(terms, g, edge.callee) {
            // Even an only call loses a little, so that a long chain doesn't take everything.
            let loss = if weight == 0 {
                0
            } else {
                logarithm(total)
                    .saturating_sub(logarithm(weight))
                    .saturating_add(1)
            };
            let own = rank.saturating_add(loss);
            let offer = Offer {
                instance: edge.callee,
                rank: own,
                caller,
                is_below_large,
            };
            ledger.add_offer(offer, own.saturating_add(logarithm(price)));
        }
    }
}

/// A callee that calls nothing can't lead to more, so it takes no part of its caller's claim.
#[never_panics]
fn weight_of(terms: &Terms<'_>, g: &Graph<'_>, edge: Edge) -> u32
    requires { (edge.callee < length g.now.records) × IsIndexed terms.now g.now }
{
    if g.plan(edge.callee).price == 0 || graph::is_leaf(terms, g, edge.callee) {
        return 0;
    }
    1 << (edge.loops.min(MAX_WEIGHED_LOOPS) * FUEL_LOOP_BITS)
}

/// To base 2, in steps of a quarter.
#[never_panics]
fn logarithm(number: u32) -> u32 {
    let whole = 31u32.saturating_sub(number.leading_zeros());
    let fraction = (((number as u64) << 2) >> whole) & 3;
    whole * HALVING | fraction as u32
}
