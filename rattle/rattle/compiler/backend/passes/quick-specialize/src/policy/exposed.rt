// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A function *exposes* a callee by taking a pointer to it, by making a `dyn` that has it as a method,
//! or by naming a static that holds either.
//!
//! It may buy a copy of that callee, which changes no other code. The copy is *declared*, and goes
//! behind the callee's descriptor before `main`.

ghost { from Rattle.specializer.specs.Internal.Core use core_of };
ghost { from Rattle.specializer.specs.Internal.Graph use Goes };
ghost {
  from Rattle.specializer.specs.Internal.Ids use
    AreBelow, IsAtHome, IsNeed, IsQuestion, Knows, WantsExplored
};
ghost { from Rattle.specializer.specs.Internal.Ready use AreBought, ServesOpen };
ghost { from Rattle.specializer.specs.Internal.Results use Adjusts, Becomes };
ghost { from Rattle.specializer.specs.Lending use LendsMore };
ghost { from Rattle.specializer.specs.Valid.Lender use IsValidLender };
ghost { from RattleLemmas.Options use IfSome };

mod questions;
mod shopper;
mod statics;

use crate::finish::guards;
use crate::graph::reads::Use;
use crate::graph::{Graph, RecordId};
use crate::lender::Lender;
use crate::terms::{closed, own};
use crate::{Specializer, graph};
use base::ItemId;
use mir::Generics;
use questions::Origin;
pub(crate) use questions::{Head, Members, Question};
use shopper::Need;
pub(crate) use shopper::Shopper;

/// A copy that is to be declared.
#[derive(Clone, Copy)]
pub struct Exposed {
    pub id: ItemId,
    pub(crate) record: RecordId,
}

/// A shopper between trips.
#[derive(Drop)]
pub(crate) struct Home {
    shopper: Shopper,
    ghost is_idle: { IsAtHome shopper },
}

impl Home {
    #[never_panics]
    pub(crate) fn new() -> Self {
        Home {
            shopper: Shopper::new(),
        }
    }

    #[never_panics]
    pub(crate) fn add_wanted(&self, out: &mut Vec<Use>, by_statics: &mut Vec<Use>) {
        out.extend_from_slice(&self.shopper.wanted.by_code);
        by_statics.extend_from_slice(&self.shopper.wanted.by_statics);
    }
}

/// For each function that has spent its fuel since the last time.
#[never_panics]
pub(crate) fn buy<'s, level l>(
    s: &mut Specializer<'s>,
    lender: &mut Lender<'_, 's, '_>,
    home: &mut Home,
    bought: &mut Vec<Exposed>,
)
where
    l >= 1,
    logic l
    requires serves { ServesOpen lender.old (core_of s.old) }
    requires bought { AreBought (core_of s.old) bought.old }
    ensures goes { Goes lender.new s.old s.new λ _. ⊤ }
    ensures lends { LendsMore lender.old lender.new }
    ensures valid { IsValidLender lender.new }
    ensures bought { AreBought (core_of s.new) bought.new }
{
    if !s.graph.policy.buys_exposed {
        return;
    }
    while let Some(buyer) = take_buyer(&mut s.graph) {
        try_reached(s, lender, buyer);
        home.shopper.start_trip(&s.b, &s.graph, lender, buyer);
        finish_trip(s, lender, &mut home.shopper, bought);
    }
}

/// Tries the guards of the copies that it calls, so that it buys nothing for code that is dropped.
#[never_panics]
fn try_reached<'s, level l>(
    s: &mut Specializer<'s>,
    lender: &mut Lender<'_, 's, '_>,
    buyer: RecordId,
)
where
    l >= 1,
    logic l
    requires { (buyer < length s.old.graph.records) × ServesOpen lender.old (core_of s.old) }
    ensures goes { Goes lender.new s.old s.new λ _. ⊤ }
    ensures more { length s.old.graph.records ≤ length s.new.graph.records }
    ensures lends { LendsMore lender.old lender.new }
    ensures valid { IsValidLender lender.new }
{
    let mut pending = vec![buyer];
    while let Some(id) = pending.pop() {
        guards::try_alone(s, lender, id);
        add_uncombed(&mut s.graph, id, &mut pending);
    }
}

#[never_panics]
fn add_uncombed<level l>(g: &mut Graph<'_>, id: RecordId, pending: &mut Vec<RecordId>)
where
    l >= 1,
    logic l
    requires is_record { id < length g.old.records }
    requires pending { AreBelow pending.old (length g.old.records) }
    ensures adjusts { Adjusts g.old g.new }
    ensures records { g.new.records ≡ g.old.records }
    ensures pending { AreBelow pending.new (length g.new.records) }
{
    let plan = g.plan(id);
    for index in plan.edges.start..g.edges.end_of(plan.edges) {
        let target = g.edge(index).target;
        if !plan.drops(index) && guards::comb(g, target) {
            pending.push(target);
        }
    }
}

#[never_panics]
fn explore<'s, level l>(s: &mut Specializer<'s>, lender: &mut Lender<'_, 's, '_>, id: RecordId)
where
    l >= 1,
    logic l
    requires { (id < length s.old.graph.records) × ServesOpen lender.old (core_of s.old) }
    ensures goes { Goes lender.new s.old s.new λ _. ⊤ }
    ensures more { length s.old.graph.records ≤ length s.new.graph.records }
    ensures lends { LendsMore lender.old lender.new }
    ensures valid { IsValidLender lender.new }
{
    graph::explore(s, lender, id);
    guards::try_alone(s, lender, id);
}

#[never_panics]
pub(crate) fn add_buyer(g: &mut Graph<'_>, id: RecordId)
    requires { id < length g.old.records }
    ensures same { Becomes g.old g.new λ it. it }
    ensures records { g.new.records ≡ g.old.records }
{
    g.buyers.push(id);
}

#[never_panics]
fn take_buyer(g: &mut Graph<'_>) -> Option<RecordId>
    ensures same { Becomes g.old g.new λ it. it }
    ensures is_record { IfSome result λ it. it < length g.new.records }
{
    g.buyers.pop()
}

#[never_panics]
fn finish_trip<'s, level l>(
    s: &mut Specializer<'s>,
    lender: &mut Lender<'_, 's, '_>,
    shopper: &mut Shopper,
    bought: &mut Vec<Exposed>,
)
where
    l >= 1,
    logic l
    requires serves { ServesOpen lender.old (core_of s.old) }
    requires knows { Knows shopper.old (length s.old.graph.records) (length s.old.b.terms.nodes) }
    requires wants { WantsExplored shopper.old.basket s.old.graph.records }
    requires bought { AreBought (core_of s.old) bought.old }
    ensures goes { Goes lender.new s.old s.new λ _. ⊤ }
    ensures lends { LendsMore lender.old lender.new }
    ensures valid { IsValidLender lender.new }
    ensures bought { AreBought (core_of s.new) bought.new }
    ensures home { IsAtHome shopper.new }
{
    while let Some(need) = shopper.next_need(&s.b, &s.graph, lender, bought) {
        meet(s, lender, shopper, &need);
    }
}

#[never_panics]
fn meet<'s, level l>(
    s: &mut Specializer<'s>,
    lender: &mut Lender<'_, 's, '_>,
    shopper: &mut Shopper,
    need: &Need,
)
where
    l >= 1,
    logic l
    requires serves { ServesOpen lender.old (core_of s.old) }
    requires knows { Knows shopper.old (length s.old.graph.records) (length s.old.b.terms.nodes) }
    requires wants { WantsExplored shopper.old.basket s.old.graph.records }
    requires need { IsNeed (length s.old.graph.records) (length s.old.b.terms.nodes) need.now }
    ensures goes { Goes lender.new s.old s.new λ _. ⊤ }
    ensures lends { LendsMore lender.old lender.new }
    ensures valid { IsValidLender lender.new }
    ensures knows { Knows shopper.new (length s.new.graph.records) (length s.new.b.terms.nodes) }
    ensures wants { WantsExplored shopper.new.basket s.new.graph.records }
{
    match need {
        Need::Callees(id) => explore(s, lender, *id),
        Need::Answer(question) => match question.head {
            Head::Static(id) => open(s, lender, shopper, id, question.origin),
            _ => ask(s, lender, shopper, question),
        },
    }
}

/// Asks about what the static points to, with an allowance of the static's own.
#[never_panics]
fn open<'s, level l>(
    s: &mut Specializer<'s>,
    lender: &mut Lender<'_, 's, '_>,
    shopper: &mut Shopper,
    id: ItemId,
    origin: Origin,
)
where
    l >= 1,
    logic l
    requires serves { ServesOpen lender.old (core_of s.old) }
    requires knows { Knows shopper.old (length s.old.graph.records) (length s.old.b.terms.nodes) }
    requires wants { WantsExplored shopper.old.basket s.old.graph.records }
    requires origin { origin.instance < length s.old.b.terms.nodes }
    ensures goes { Goes lender.new s.old s.new λ _. ⊤ }
    ensures lends { LendsMore lender.old lender.new }
    ensures valid { IsValidLender lender.new }
    ensures knows { Knows shopper.new (length s.new.graph.records) (length s.new.b.terms.nodes) }
    ensures wants { WantsExplored shopper.new.basket s.new.graph.records }
{
    let Some(it) = statics::static_of(lender, id) else {
        return;
    };
    let generics = Generics {
        parameter_count: 0,
        terms: it.terms,
    };
    let first_item = s.b.terms.items.len();
    own::read(&mut s.b.terms, &generics);
    lender.lend_items(&mut s.b.terms, first_item);
    let questions = statics::raised_by(&s.b.terms, &it.initial, origin);
    shopper.add_funds(s.graph.policy.allowance(statics::price_of(&questions)));
    shopper.ask_all(lender, questions);
}

#[never_panics]
fn ask<'s, level l>(
    s: &mut Specializer<'s>,
    lender: &mut Lender<'_, 's, '_>,
    shopper: &mut Shopper,
    question: &Question,
)
where
    l >= 1,
    logic l
    requires serves { ServesOpen lender.old (core_of s.old) }
    requires knows { Knows shopper.old (length s.old.graph.records) (length s.old.b.terms.nodes) }
    requires wants { WantsExplored shopper.old.basket s.old.graph.records }
    requires question { IsQuestion (length s.old.b.terms.nodes) question.now }
    ensures goes { Goes lender.new s.old s.new λ _. ⊤ }
    ensures lends { LendsMore lender.old lender.new }
    ensures valid { IsValidLender lender.new }
    ensures knows { Knows shopper.new (length s.new.graph.records) (length s.new.b.terms.nodes) }
    ensures wants { WantsExplored shopper.new.basket s.new.graph.records }
{
    let Some(callee) = closed::answer(&mut s.b.terms, question, shopper) else {
        return;
    };
    if !questions::is_worth_a_copy(&s.b.terms, lender, question, callee) {
        return;
    }
    let id = graph::record_of(s, lender, callee);
    want(s, lender, shopper, id, question.origin);
}

#[never_panics]
fn want<'s, level l>(
    s: &mut Specializer<'s>,
    lender: &mut Lender<'_, 's, '_>,
    shopper: &mut Shopper,
    id: RecordId,
    origin: Origin,
)
where
    l >= 1,
    logic l
    requires serves { (id < length s.old.graph.records) × ServesOpen lender.old (core_of s.old) }
    requires knows { Knows shopper.old (length s.old.graph.records) (length s.old.b.terms.nodes) }
    requires wants { WantsExplored shopper.old.basket s.old.graph.records }
    ensures goes { Goes lender.new s.old s.new λ _. ⊤ }
    ensures lends { LendsMore lender.old lender.new }
    ensures valid { IsValidLender lender.new }
    ensures knows { Knows shopper.new (length s.new.graph.records) (length s.new.b.terms.nodes) }
    ensures wants { WantsExplored shopper.new.basket s.new.graph.records }
{
    if !shopper.want(&s.b.terms, &s.graph, id, origin) {
        return;
    }
    graph::explore(s, lender, id);
}
