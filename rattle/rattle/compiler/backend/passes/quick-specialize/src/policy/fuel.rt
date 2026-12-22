// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Spends one function's fuel on the instances that it reaches.
//!
//! It pays once for each, whether or not another function has. So what it buys depends only on its
//! own code and on what that calls.
//!
//! An instance's claim on the fuel is split among its calls, most of it going to those in loops. So
//! a large tree of cold code thins out its own claim, and leaves its neighbors theirs.
//!
//! Where a callee reaches more than the fuel buys, or a cycle does, its claim is rounded down to a
//! power of two, its *class*. All that have the same class share one purchase, and so its copies. A
//! callee that only wraps a few such is bought as usual. So is one that its class can't pay for,
//! unless it is known to be in a cycle.

ghost { from Rattle.specializer.specs.Internal.Core use core_of };
ghost { from Rattle.specializer.specs.Internal.Ids use IsLink, IsOffer };
ghost { from Rattle.specializer.specs.Internal.Ready use ServesOpen };
ghost { from Rattle.specializer.specs.Internal.Results use IsIndexed, Surveys, Went };
ghost { from Rattle.specializer.specs.Valid.Lender use IsValidLender };
ghost { from RattleLemmas.Options use IfSome };

mod offers;

use crate::graph::{Graph, RecordId};
use crate::lender::Lender;
use crate::policy::ledger::{Ledger, Offer, Purchase, Share};
use crate::table::NONE;
use crate::terms::Terms;
use crate::{Specializer, graph};
use limits::{FUEL_SURVEY_BITS, MAX_SURVEYED_PRICE, MAX_WRAPPED_CALLEES};
use offers::{keeps_growing, offer_callees};

/// A claim's *rank* goes up by this much each time that it is halved.
const HALVING: u32 = 4;

#[never_panics]
fn allowance(terms: &Terms<'_>, g: &Graph<'_>, root: RecordId) -> u32
    requires { (root < length g.now.records) × IsIndexed terms.now g.now }
{
    g.policy.allowance(graph::template_of(terms, g, root).price)
}

/// Says whether the function gets everything that it reaches.
#[never_panics]
pub(crate) fn affords<'s, level l>(
    s: &mut Specializer<'s>,
    lender: &mut Lender<'_, 's, '_>,
    root: RecordId,
) -> bool
where
    l >= 1,
    logic l
    requires { (root < length s.old.graph.records) × ServesOpen lender.old (core_of s.old) }
    ensures went { Went lender.old lender.new (core_of s.old) (core_of s.new) }
    ensures valid { IsValidLender lender.new }
{
    let allowance = allowance(&s.b.terms, &s.graph, root);
    if affords_all(s, lender, root, allowance, true) {
        return true;
    }
    affords_all(s, lender, root, allowance, false)
}

/// Whether it is known to reach more.
#[never_panics]
fn exceeds(g: &Graph<'_>, id: RecordId, price: u32) -> bool {
    g.survey.exceeds(id, price)
}

/// With ceilings it is faster, and says yes only where it would without. Without them, the first
/// copies of functions have some fuel of their own. It goes depth first, and
/// so soon finds the arguments that polymorphic recursion makes too deep.
#[never_panics]
fn affords_all<'s, level l>(
    s: &mut Specializer<'s>,
    lender: &mut Lender<'_, 's, '_>,
    root: RecordId,
    allowance: u32,
    has_ceilings: bool,
) -> bool
where
    l >= 1,
    logic l
    requires { (root < length s.old.graph.records) × ServesOpen lender.old (core_of s.old) }
    ensures went { Went lender.old lender.new (core_of s.old) (core_of s.new) }
    ensures valid { IsValidLender lender.new }
    ensures accounts { length s.new.ledger.accounts ≡ length s.new.graph.records }
{
    let count = s.graph.records.len();
    s.ledger.start(count);
    let most = if has_ceilings {
        allowance
    } else {
        allowance.saturating_add(s.graph.policy.first_copies())
    };
    let mut total = add_callees(&s.graph, &mut s.ledger, root, has_ceilings);
    let mut repeated = 0u32;
    while let Some(id) = s.ledger.next_pending() {
        if total > most || exceeds(&s.graph, id, most) {
            return false;
        }
        let again = price_of_another(&s.b.terms, &s.graph, &mut s.ledger, id);
        repeated = repeated.saturating_add(again);
        if repeated > allowance || graph::is_too_deep(&s.b.terms, &s.graph, id) {
            return false;
        }
        graph::explore(s, lender, id);
        let count = s.graph.records.len();
        s.ledger.open_accounts(count);
        total = total.saturating_add(add_callees(&s.graph, &mut s.ledger, id, has_ceilings));
    }

    if total > most {
        return false;
    }
    note_ceilings(&s.graph, &mut s.ledger, total);
    true
}

/// Nothing for the first copy of a function that the search meets.
#[never_panics]
fn price_of_another(terms: &Terms<'_>, g: &Graph<'_>, ledger: &mut Ledger, id: RecordId) -> u32
    requires { (id < length g.now.records) × IsIndexed terms.now g.now }
    ensures { ledger.new.accounts ≡ ledger.old.accounts }
{
    let function = graph::instance_of(terms, g, id).payload;
    if ledger.meet(function, g.templates.len()) {
        0
    } else {
        g.plan(id).price
    }
}

/// Gives at least what they add to the total.
#[never_panics]
fn add_callees(g: &Graph<'_>, ledger: &mut Ledger, caller: RecordId, has_ceilings: bool) -> u32
    requires caller { caller < length g.now.records }
    requires accounts { length ledger.old.accounts ≡ length g.now.records }
    ensures { length ledger.new.accounts ≡ length g.now.records }
{
    let (edges, mut total) = (g.plan(caller).edges, 0u32);
    for index in edges.start..g.edges.end_of(edges) {
        let callee = g.edge(index).callee;
        let price = g.plan(callee).price;
        if price == 0 || !ledger.reach(callee) {
            continue;
        }

        let ceiling = if has_ceilings {
            ledger.ceiling(callee)
        } else {
            NONE
        };
        if ceiling == NONE {
            ledger.buy_unexplored(callee);
        }
        total = total.saturating_add(if ceiling == NONE { price } else { ceiling });
    }
    total
}

#[never_panics]
fn note_ceilings(g: &Graph<'_>, ledger: &mut Ledger, total: u32)
    requires { length ledger.old.accounts ≡ length g.now.records }
    ensures { length ledger.new.accounts ≡ length g.now.records }
{
    for later in 0..ledger.bought.len() {
        let id = ledger.bought.item(ledger.bought.from_end(later));
        let ceiling = sum_of_ceilings(g, ledger, id).min(total);
        ledger.lower_ceiling(id, ceiling);
    }
}

#[never_panics]
fn sum_of_ceilings(g: &Graph<'_>, ledger: &Ledger, id: RecordId) -> u32
    requires id { id < length g.now.records }
    requires accounts { length ledger.now.accounts ≡ length g.now.records }
{
    let plan = g.plan(id);
    let mut sum = plan.price;
    for index in plan.edges.start..g.edges.end_of(plan.edges) {
        let callee = g.edge(index).callee;
        if g.plan(callee).price > 0 {
            sum = sum.saturating_add(ledger.ceiling(callee));
        }
    }
    sum
}

/// A purchase in progress.
#[derive(Clone, Copy)]
struct Budget {
    purchase: Purchase,
    total: u32,
    left: u32,
    /// Whether the cycles among all that it may buy are known.
    knows_cycles: bool,
}

/// Leaves what it gets in the ledger's `bought` and `shares`, and says whether it is a cycle's.
#[never_panics]
pub(crate) fn buy<'s, level l>(
    s: &mut Specializer<'s>,
    lender: &mut Lender<'_, 's, '_>,
    purchase: Purchase,
) -> bool
where
    l >= 1,
    logic l
    requires {
        (purchase.buyer < length s.old.graph.records) × ServesOpen lender.old (core_of s.old)
    }
    ensures went { Went lender.old lender.new (core_of s.old) (core_of s.new) }
    ensures valid { IsValidLender lender.new }
    ensures accounts { length s.new.ledger.accounts ≡ length s.new.graph.records }
{
    let mut budget = begin(s, lender, purchase);
    while let Some(index) = s.ledger.take_best() {
        let offer = s.ledger.offer(index);
        if s.ledger.reach(offer.instance) {
            budget.left = consider(s, lender, budget, offer, index);
        }
    }
    budget.knows_cycles
}

/// A function offers its callees, and any other buyer itself.
#[never_panics]
fn begin<'s, level l>(
    s: &mut Specializer<'s>,
    lender: &mut Lender<'_, 's, '_>,
    purchase: Purchase,
) -> Budget
where
    l >= 1,
    logic l
    requires {
        (purchase.buyer < length s.old.graph.records) × ServesOpen lender.old (core_of s.old)
    }
    ensures went { Went lender.old lender.new (core_of s.old) (core_of s.new) }
    ensures valid { IsValidLender lender.new }
    ensures accounts { length s.new.ledger.accounts ≡ length s.new.graph.records }
{
    let Purchase { buyer, class } = purchase;
    if class == NONE {
        let count = s.graph.records.len();
        s.ledger.start(count);
        offer_callees(&s.b.terms, &s.graph, &mut s.ledger, buyer, 0, NONE, false);
        let total = allowance(&s.b.terms, &s.graph, buyer);
        return Budget {
            purchase,
            total,
            left: total,
            knows_cycles: true,
        };
    }
    let total = 1u32.wrapping_shl(class);
    let knows_cycles = survey(s, lender, buyer, total) != NONE;
    let count = s.graph.records.len();
    s.ledger.start(count);
    let offer = Offer {
        instance: buyer,
        rank: 0,
        caller: NONE,
        is_below_large: false,
    };
    s.ledger.add_offer(offer, 0);
    Budget {
        purchase,
        total,
        left: total,
        knows_cycles,
    }
}

/// Gives what is left.
#[never_panics]
fn consider<'s, level l>(
    s: &mut Specializer<'s>,
    lender: &mut Lender<'_, 's, '_>,
    budget: Budget,
    offer: Offer,
    index: u32,
) -> u32
where
    l >= 1,
    logic l
    requires serves { ServesOpen lender.old (core_of s.old) }
    requires accounts { length s.old.ledger.accounts ≡ length s.old.graph.records }
    requires offer {
        IsOffer (length s.old.ledger.accounts) (length s.old.ledger.offers) offer
        × (index < length s.old.ledger.offers)
    }
    ensures went { Went lender.old lender.new (core_of s.old) (core_of s.new) }
    ensures valid { IsValidLender lender.new }
    ensures accounts { length s.new.ledger.accounts ≡ length s.new.graph.records }
{
    let id = offer.instance;
    let claim = budget
        .total
        .wrapping_shr((offer.rank / HALVING).min(31))
        .min(budget.left);
    let reach = weigh(s, lender, budget, offer, claim);
    let is_in_cycle = is_in_other_cycle(&mut s.graph, id, budget.purchase.buyer);
    if reach > budget.total {
        if is_above_class(&s.graph, id, claim) & !(is_in_cycle & (reach != NONE)) {
            return buy_one(s, lender, budget.left, offer, index, true);
        }
        return budget.left - share(s, lender, id, reach != NONE, claim);
    }
    if is_in_cycle & budget.knows_cycles {
        if search(s, lender, id, budget.left) == NONE {
            return budget.left - share(s, lender, id, true, claim);
        }
        let count = s.graph.records.len();
        s.ledger.open_accounts(count);
        return budget
            .left
            .saturating_sub(buy_reached(&s.graph, &mut s.ledger, id));
    }
    buy_one(s, lender, budget.left, offer, index, false)
}

/// Whether its own code costs more than the claim's class, whose purchase would then buy nothing.
#[never_panics]
fn is_above_class(g: &Graph<'_>, id: RecordId, claim: u32) -> bool
    requires { id < length g.now.records }
{
    claim == 0 || 1u32.wrapping_shl(claim.ilog2()) < g.plan(id).price
}

/// More than the fuel if it is to be shared. Only a function's own purchase asks, and only about its
/// callees and those of wrappers. The others reach little, and their cycles are known by then.
///
/// A search isn't paid for. Below a large callee there may be many, so each goes by its own claim.
#[never_panics]
fn weigh<'s, level l>(
    s: &mut Specializer<'s>,
    lender: &mut Lender<'_, 's, '_>,
    budget: Budget,
    offer: Offer,
    claim: u32,
) -> u32
where
    l >= 1,
    logic l
    requires serves {
        (offer.instance < length s.old.graph.records) × ServesOpen lender.old (core_of s.old)
    }
    requires caller { IsLink offer.caller (length s.old.ledger.offers) }
    ensures went { Went lender.old lender.new (core_of s.old) (core_of s.new) }
    ensures valid { IsValidLender lender.new }
    ensures ledger { s.new.ledger ≡ s.old.ledger }
{
    if offer.is_below_large & (budget.purchase.class == NONE) {
        return survey(s, lender, offer.instance, claim);
    }
    if budget.purchase.class != NONE || is_below_small(&s.graph, &s.ledger, offer, budget.total) {
        return 0;
    }
    let most = if offer.caller == NONE {
        MAX_WRAPPED_CALLEES
    } else {
        1
    };
    if is_wrapper(s, lender, offer.instance, budget.total, most) {
        return 0;
    }
    survey(s, lender, offer.instance, budget.total)
}

#[never_panics]
fn is_below_small(g: &Graph<'_>, ledger: &Ledger, offer: Offer, fuel: u32) -> bool
    requires { IsLink offer.caller (length ledger.now.offers) }
{
    offer.caller != NONE && !exceeds(g, ledger.offer(offer.caller).instance, fuel)
}

/// It reaches more than the fuel through a few callees that do, and little through the others. None
/// leads back to it. Many functions may each have their own, so what is shared is those callees.
#[never_panics]
fn is_wrapper<'s, level l>(
    s: &mut Specializer<'s>,
    lender: &mut Lender<'_, 's, '_>,
    id: RecordId,
    fuel: u32,
    most: u32,
) -> bool
where
    l >= 1,
    logic l
    requires { (id < length s.old.graph.records) × ServesOpen lender.old (core_of s.old) }
    ensures went { Went lender.old lender.new (core_of s.old) (core_of s.new) }
    ensures valid { IsValidLender lender.new }
    ensures ledger { s.new.ledger ≡ s.old.ledger }
{
    if recall_or_search(s, lender, id, fuel) <= fuel {
        return false;
    }
    graph::explore(s, lender, id);
    let (mut position, mut count, mut rest) = (0u32, 0u32, 0u32);
    while let Some(callee) = callee_at(&s.graph, id, position) {
        let reach = reach_of(s, lender, callee, fuel);
        count = count.saturating_add((reach > fuel) as u32);
        rest = rest.saturating_add(if reach > fuel { 0 } else { reach });
        if (reach == NONE) | (count > most) | (rest > fuel >> FUEL_SURVEY_BITS) {
            return false;
        }
        position = position.saturating_add(1);
    }
    !is_in_other_cycle(&mut s.graph, id, NONE) & (count > 0)
}

#[never_panics]
fn callee_at(g: &Graph<'_>, caller: RecordId, position: u32) -> Option<RecordId>
    requires { caller < length g.now.records }
    ensures { IfSome result λ id. id < length g.now.records }
{
    let edges = g.plan(caller).edges;
    let index = edges.start.saturating_add(position);
    if index >= g.edges.end_of(edges) {
        return None;
    }
    Some(g.edge(index).callee)
}

/// As `survey`, but the cycles may be unknown if the fuel covers it.
#[never_panics]
fn reach_of<'s, level l>(
    s: &mut Specializer<'s>,
    lender: &mut Lender<'_, 's, '_>,
    id: RecordId,
    fuel: u32,
) -> u32
where
    l >= 1,
    logic l
    requires { (id < length s.old.graph.records) × ServesOpen lender.old (core_of s.old) }
    ensures went { Went lender.old lender.new (core_of s.old) (core_of s.new) }
    ensures valid { IsValidLender lender.new }
    ensures ledger { s.new.ledger ≡ s.old.ledger }
{
    if s.graph.plan(id).price == 0 {
        return 0;
    }
    let reach = recall_or_search(s, lender, id, fuel);
    if reach <= fuel {
        return reach;
    }
    survey(s, lender, id, fuel)
}

#[never_panics]
fn is_in_other_cycle(g: &mut Graph<'_>, id: RecordId, leader: RecordId) -> bool
    requires { id < length g.old.records }
    ensures { Surveys g.old g.new }
{
    g.survey.cover(g.records.len());
    g.survey.is_in_other_cycle(id, leader)
}

#[never_panics]
fn buy_one<'s, level l>(
    s: &mut Specializer<'s>,
    lender: &mut Lender<'_, 's, '_>,
    left: u32,
    offer: Offer,
    index: u32,
    is_large: bool,
) -> u32
where
    l >= 1,
    logic l
    requires serves { ServesOpen lender.old (core_of s.old) }
    requires accounts { length s.old.ledger.accounts ≤ length s.old.graph.records }
    requires offer {
        IsOffer (length s.old.ledger.accounts) (length s.old.ledger.offers) offer
        × (index < length s.old.ledger.offers)
    }
    ensures went { Went lender.old lender.new (core_of s.old) (core_of s.new) }
    ensures valid { IsValidLender lender.new }
    ensures accounts { length s.new.ledger.accounts ≡ length s.new.graph.records }
{
    let id = offer.instance;
    let count = s.graph.records.len();
    s.ledger.open_accounts(count);
    let price = s.graph.plan(id).price;
    if price > left || keeps_growing(&s.b.terms, &s.graph, &s.ledger, id, offer.caller) {
        return left;
    }
    s.ledger.buy(id);
    graph::explore(s, lender, id);
    let count = s.graph.records.len();
    s.ledger.open_accounts(count);
    offer_callees(
        &s.b.terms,
        &s.graph,
        &mut s.ledger,
        id,
        offer.rank,
        index,
        is_large,
    );
    left - price
}

/// Buys `first`, and what else the latest search has reached. Gives the price.
#[never_panics]
fn buy_reached(g: &Graph<'_>, ledger: &mut Ledger, first: RecordId) -> u32
    requires { length ledger.old.accounts ≡ length g.now.records }
    ensures { length ledger.new.accounts ≡ length g.now.records }
{
    let mut total = 0u32;
    for id in g.survey.reached.as_slice() {
        if ledger.reach(*id) || *id == first {
            ledger.buy(*id);
            total = total.saturating_add(g.plan(*id).price);
        }
    }
    total
}

/// Leaves it to the purchase for its claim's class. Gives the price, which is paid once for each
/// purchase.
#[never_panics]
fn share<'s, level l>(
    s: &mut Specializer<'s>,
    lender: &mut Lender<'_, 's, '_>,
    id: RecordId,
    knows_cycle: bool,
    claim: u32,
) -> u32
where
    l >= 1,
    logic l
    requires serves { (id < length s.old.graph.records) × ServesOpen lender.old (core_of s.old) }
    requires accounts { length s.old.ledger.accounts ≤ length s.old.graph.records }
    ensures went { Went lender.old lender.new (core_of s.old) (core_of s.new) }
    ensures valid { IsValidLender lender.new }
    ensures accounts { length s.new.ledger.accounts ≡ length s.new.graph.records }
    ensures price { result ≤ claim }
{
    let payer = s.ledger.search();
    let class = choose_class(&mut s.graph, id, knows_cycle, claim, payer);
    if class == NONE {
        let count = s.graph.records.len();
        s.ledger.open_accounts(count);
        return 0;
    }
    let reach = survey(s, lender, id, 1u32.wrapping_shl(class));
    let buyer = leader_if(&s.graph, reach != NONE, id);
    let purchase = Purchase { buyer, class };
    let count = s.graph.records.len();
    s.ledger.open_accounts(count);
    let Some(price) = pay(&mut s.graph, purchase, claim, payer) else {
        return 0;
    };
    s.ledger.share(Share {
        instance: id,
        purchase,
    });
    price
}

/// The members of a cycle get the class that has been paid for.
#[never_panics]
fn choose_class(g: &mut Graph<'_>, id: RecordId, knows_cycle: bool, claim: u32, payer: u32) -> u32
    requires { id < length g.old.records }
    ensures { Surveys g.old g.new }
{
    g.survey.cover(g.records.len());
    let paid = g
        .survey
        .class_paid(g.survey.leader_if(knows_cycle, id), payer);
    if paid != NONE || claim == 0 {
        return paid;
    }
    claim.ilog2()
}

#[never_panics]
fn leader_if(g: &Graph<'_>, knows_cycle: bool, id: RecordId) -> RecordId
    requires { id < length g.now.survey.marks }
    ensures { result < length g.now.records }
{
    g.survey.leader_if(knows_cycle, id)
}

/// `None` if the claim is too small.
#[never_panics]
fn pay(g: &mut Graph<'_>, purchase: Purchase, claim: u32, payer: u32) -> Option<u32>
    requires { purchase.buyer < length g.old.records }
    ensures surveys { Surveys g.old g.new }
    ensures price { IfSome result λ price. price ≤ claim }
{
    g.survey.cover(g.records.len());
    if g.survey.class_paid(purchase.buyer, payer) == purchase.class {
        return Some(0);
    }
    let price = 1u32.wrapping_shl(purchase.class);
    if price > claim {
        return None;
    }
    g.survey.note_paid(purchase.buyer, payer, purchase.class);
    Some(price)
}

/// The price of all that it reaches, with their cycles found. `NONE` if that is far more than the fuel.
#[never_panics]
fn survey<'s, level l>(
    s: &mut Specializer<'s>,
    lender: &mut Lender<'_, 's, '_>,
    id: RecordId,
    fuel: u32,
) -> u32
where
    l >= 1,
    logic l
    requires { (id < length s.old.graph.records) × ServesOpen lender.old (core_of s.old) }
    ensures went { Went lender.old lender.new (core_of s.old) (core_of s.new) }
    ensures valid { IsValidLender lender.new }
    ensures ledger { s.new.ledger ≡ s.old.ledger }
    ensures marks { length s.new.graph.survey.marks ≡ length s.new.graph.records }
{
    let limit = fuel
        .saturating_mul(1 << FUEL_SURVEY_BITS)
        .min(fuel.saturating_mul(2).max(MAX_SURVEYED_PRICE))
        .min(NONE - 1);
    let reach = recall_or_search(s, lender, id, limit);
    if reach > limit {
        return NONE;
    }
    find_cycles(&mut s.graph, id);
    reach
}

#[never_panics]
fn recall_or_search<'s, level l>(
    s: &mut Specializer<'s>,
    lender: &mut Lender<'_, 's, '_>,
    id: RecordId,
    limit: u32,
) -> u32
where
    l >= 1,
    logic l
    requires { (id < length s.old.graph.records) × ServesOpen lender.old (core_of s.old) }
    ensures went { Went lender.old lender.new (core_of s.old) (core_of s.new) }
    ensures valid { IsValidLender lender.new }
    ensures ledger { s.new.ledger ≡ s.old.ledger }
    ensures marks { length s.new.graph.survey.marks ≡ length s.new.graph.records }
{
    let known = known_reach(&mut s.graph, id);
    if known != NONE {
        return known;
    }
    search(s, lender, id, limit)
}

#[never_panics]
fn known_reach(g: &mut Graph<'_>, id: RecordId) -> u32
    requires { id < length g.old.records }
    ensures { Surveys g.old g.new }
{
    g.survey.cover(g.records.len());
    g.survey.reach(id)
}

#[never_panics]
fn find_cycles(g: &mut Graph<'_>, first: RecordId)
    requires { first < length g.old.records }
    ensures { Surveys g.old g.new }
{
    g.survey.cover(g.records.len());
    g.survey.find_cycles(&g.plans, &g.edges, first);
}

/// Lists all that it reaches, and gives their price. `NONE` if that is more than `limit`.
#[never_panics]
fn search<'s, level l>(
    s: &mut Specializer<'s>,
    lender: &mut Lender<'_, 's, '_>,
    first: RecordId,
    limit: u32,
) -> u32
where
    l >= 1,
    logic l
    requires { (first < length s.old.graph.records) × ServesOpen lender.old (core_of s.old) }
    ensures went { Went lender.old lender.new (core_of s.old) (core_of s.new) }
    ensures valid { IsValidLender lender.new }
    ensures ledger { s.new.ledger ≡ s.old.ledger }
    ensures marks { length s.new.graph.survey.marks ≡ length s.new.graph.records }
{
    if !start_search(&mut s.graph, first, limit) {
        return NONE;
    }
    let mut total = s.graph.plan(first).price;
    while let Some(id) = next_reached(&mut s.graph) {
        let is_over = (total > limit) | exceeds(&s.graph, id, limit);
        if is_over || graph::is_too_deep(&s.b.terms, &s.graph, id) {
            total = NONE;
            break;
        }
        graph::explore(s, lender, id);
        let hash = graph::instance_of(&s.b.terms, &s.graph, id).hash;
        total = total.saturating_add(add_reached(&mut s.graph, id, hash));
    }
    end_search(&mut s.graph, first, total, limit)
}

/// Says whether it is worth it.
#[never_panics]
fn start_search(g: &mut Graph<'_>, first: RecordId, limit: u32) -> bool
    requires { first < length g.old.records }
    ensures { Surveys g.old g.new }
{
    g.survey.cover(g.records.len());
    if g.survey.exceeds(first, limit) {
        return false;
    }
    g.survey.start(first);
    true
}

#[never_panics]
fn next_reached(g: &mut Graph<'_>) -> Option<RecordId>
    ensures surveys { Surveys g.old g.new }
    ensures is_record { IfSome result λ id. id < length g.old.records }
{
    g.survey.cover(g.records.len());
    g.survey.next_pending()
}

#[never_panics]
fn add_reached(g: &mut Graph<'_>, caller: RecordId, hash: u64) -> u32
    requires { caller < length g.old.records }
    ensures { Surveys g.old g.new }
{
    g.survey.cover(g.records.len());
    g.survey.add_callees(&g.plans, &g.edges, caller, hash)
}

#[never_panics]
fn end_search(g: &mut Graph<'_>, first: RecordId, total: u32, limit: u32) -> u32
    requires { first < length g.old.records }
    ensures { Surveys g.old g.new }
{
    let reach = if total > limit { NONE } else { total };
    g.survey.cover(g.records.len());
    g.survey.note_reach(first, reach, limit);
    reach
}
