// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Spends one function's fuel.

ghost { from Rattle.mir.specs.Bodies use body_of };
ghost { from Rattle.mir_optimizer.specs.Traversal.Scoping use IsScoped };

mod again;
mod levels;
mod pricing;
mod unlikely;

use super::cost::cost_of;
use super::endings::add_usual_calls;
use super::lending::{hands_on, ignores_first};
use super::readings::Readings;
use super::sites::{LOOP_STEPS, Site, sites_in};
use super::turns::Turns;
use super::{NodeId, Plan};
use crate::finished::Finished;
use crate::passes::inline::Advice;
use crate::table::at;
use base::ItemId;
use limits::{
    FREE_SPLIT_LOCALS, MAX_SEPARATED_BYTES, MAX_SPLIT_FIELDS, MAX_SPLIT_GROWTH, MAX_SPLIT_LOCALS,
};
use mir::Body;
use std::collections::HashSet;

/// A function with several callers leaves its late calls if it costs no more than this without them.
const LEAN_COST: u32 = 45;

/// A function with more statements costs more.
const MOST_LEAN_STATEMENTS: usize = 128;

/// What a lean function may cost before it is simplified.
const UNSIMPLIFIED_LEAN_COST: u32 = 300;

/// For a late callee with a loop or a call.
const SLOW_WAY_COST: u32 = 20;

/// A function that does little but make a call.
const WRAPPER_COST: u32 = 16;

/// A function that costs more before inlining is seldom inlined itself.
const LARGE_COST: u32 = 60;

/// The dearest callee that is priced by its arguments.
const MOST_TOLD: u32 = 1000;

/// The dearest callee that is inlined since a profile has the call as hot.
const MOST_HOT: u32 = 400;

/// The most that a call adds to a loop's turn.
const MOST_IN_TURN: u32 = 500;

/// The dearest callee that is read for its calls.
const MOST_LEAF: u32 = 200;

/// The most that one only call may bring into the loop that makes it, where the room is too small.
const MOST_MOVED: u32 = 20_000;

/// How much fuel each unit of a function's own cost adds.
const FUEL_PER_COST: u32 = 1;

/// How many times its fuel a function may take in, with the code that is only moved there.
const ROOM_PER_FUEL: u32 = 2;

/// Fuel is spent only until a body takes this many bytes, which is well within what O3 compiles.
const MAX_GROWN_BYTES: usize = 200_000;

/// For a body in work. Its own bytes name the worker's terms, so their number differs by thread.
const BYTES_PER_STATEMENT: usize = 19;

/// What a larger body may still take in.
const SPARE_BYTES: usize = 40_000;

/// The most that a way that seldom runs takes of a callee that asks always to be inlined.
const SELDOM_FORCED_COST: u32 = 200;

/// Storage that a loop of a recursion leaves to its callee.
const LEVEL_BYTES: u64 = 256;

/// A callee that costs more is slow to simplify again in each function that it moves to.
const FINISHED_COST: u32 = 600;

const RANKS: u32 = 32;

/// How many times its size a function may grow by calls that have to be inlined.
const FORCED_GROWTH: u32 = 8;

/// What a call would add to its caller.
#[derive(Clone, Copy)]
struct Offer {
    growth: u32,
    /// The size of the callee's body.
    bytes: usize,
    /// Lower ranks are served first.
    rank: u32,
    /// The callee has no other call or asks to be inlined, or the call is hot.
    is_moved: bool,
    /// The callee asks to be inlined, or keeps the state of a loop in memory.
    is_forced: bool,
    /// It is that only call, and each turn of a loop makes it.
    is_turn: bool,
    /// It is a dear call on a way that the function may not take.
    is_late: bool,
    /// What the call itself costs, and the callee.
    call: u32,
    price: u32,
    callee: u64,
    is_taken: bool,
}

const REFUSED: Offer = Offer {
    growth: 0,
    bytes: 0,
    rank: RANKS,
    is_moved: false,
    is_forced: false,
    is_turn: false,
    is_late: false,
    call: 0,
    price: 0,
    callee: 0,
    is_taken: false,
};

/// Each level of a recursion would hold it.
fn holds_buffer(source: &Finished) -> bool {
    source.summary.storage_bytes >= LEVEL_BYTES && !source.summary.hint.is_always()
}

/// What adds nothing comes first, and then what adds the least for how often it runs.
fn rank(growth: u32, rarity: u32) -> u32 {
    if growth == 0 {
        return 0;
    }
    let bits = u32::BITS - growth.leading_zeros();
    bits.saturating_add(rarity).min(RANKS - 1)
}

/// It comes right after what adds nothing, and may take up room as well as fuel.
fn hot_offer(site: &Site, source: &Finished, price: u32) -> Offer {
    Offer {
        growth: price.saturating_sub(site.cost),
        bytes: source.function.get().body.byte_len(),
        rank: 1,
        is_moved: true,
        is_forced: false,
        is_late: false,
        call: site.cost,
        price,
        callee: site.callee.to_bits(),
        is_taken: false,
        is_turn: false,
    }
}

#[derive(Drop)]
pub struct Advisor<'p, 'l> {
    plan: &'p Plan<'l>,
    /// The functions of earlier waves, as they were optimized.
    finished: &'p [Option<&'p Finished>],
    node: NodeId,
    /// How many calls of each node are left, if the function has been optimized before.
    callers: &'p [u32],
    may_inline: bool,
    has_fuel: bool,
    may_split_large: bool,
    may_pick: bool,
    /// How many locals splitting has added.
    split_locals: u32,
    inlining_fuel: u32,
    passes: u32,
    /// Those that a second run takes only if it moves storage into locals.
    passes_held: u32,
    /// What else may be added, fuel or not.
    room: u32,
    spare_bytes: usize,
    /// What calls that have to be inlined may add besides, in cost and in bytes.
    forced_room: u32,
    forced_bytes: usize,
    has_surveyed: bool,
    /// It costs little more than a call and drops an argument, so its callers should see through it.
    is_wrapper: bool,
    /// No caller will inline it, so it can't grow past their prices.
    stays: bool,
    /// After its first round it costs little, and its callers may inline it.
    is_lean: bool,
    is_large: bool,
    /// The callees that learn nothing from their only call, so they come in after the passes.
    moved_last: HashSet<u64>,
    has_news: bool,
    pub readings: Readings,
    /// The callees that the first survey put off.
    put_off: HashSet<u64>,
    /// Those that the callees of calls in loops call on their usual way.
    brought: HashSet<u64>,
    /// Those that a mere wrapper handed on to, which are priced as this function's own calls.
    handed: HashSet<u64>,
    /// The callees that have been read for them.
    bringing: HashSet<u64>,
    /// Those that it left in arms that return early.
    left: HashSet<u64>,
    /// The calls that are still to be asked about, last first.
    offers: Vec<Offer>,
    ghost planned: { node < length plan.now.choices },
    ghost has_each: { length finished.now ≡ length plan.now.choices },
}

impl<'p, 'l> Advisor<'p, 'l> {
    pub fn new(plan: &'p Plan<'l>, finished: &'p [Option<&'p Finished>], node: NodeId) -> Self
        requires node { node < length plan.now.choices }
        requires finished { length finished.now ≡ length plan.now.choices }
    {
        let budget = plan.budget();
        Advisor {
            plan,
            finished,
            node,
            callers: &[],
            may_inline: true,
            has_fuel: true,
            may_split_large: true,
            may_pick: true,
            split_locals: 0,
            inlining_fuel: budget.inlining_fuel,
            passes: budget.passes,
            passes_held: 0,
            room: 0,
            spare_bytes: SPARE_BYTES,
            forced_room: 0,
            forced_bytes: 0,
            has_surveyed: false,
            is_wrapper: false,
            stays: false,
            is_lean: false,
            is_large: false,
            moved_last: HashSet::new(),
            has_news: false,
            readings: Readings::new(),
            put_off: HashSet::new(),
            brought: HashSet::new(),
            handed: HashSet::new(),
            bringing: HashSet::new(),
            left: HashSet::new(),
            offers: Vec::new(),
        }
    }

    /// For another try at a function that broke a limit.
    pub fn without_fuel(
        plan: &'p Plan<'l>,
        finished: &'p [Option<&'p Finished>],
        node: NodeId,
    ) -> Self
        requires node { node < length plan.now.choices }
        requires finished { length finished.now ≡ length plan.now.choices }
    {
        let mut advisor = Advisor::new(plan, finished, node);
        advisor.has_fuel = false;
        advisor.inlining_fuel = 0;
        advisor
    }

    /// For the last try.
    pub fn without_inlining(
        plan: &'p Plan<'l>,
        finished: &'p [Option<&'p Finished>],
        node: NodeId,
    ) -> Self
        requires node { node < length plan.now.choices }
        requires finished { length finished.now ≡ length plan.now.choices }
    {
        let mut advisor = Advisor::new(plan, finished, node);
        advisor.may_inline = false;
        advisor
    }

    /// Splitting a large value may add a copy of it to the frame for each use.
    pub fn allow_large_splits(&mut self, is_allowed: bool) {
        self.may_split_large = is_allowed;
    }

    pub fn allow_picks(&mut self, is_allowed: bool) {
        self.may_pick = is_allowed;
    }

    pub fn may_pick(&self) -> bool {
        self.may_pick
    }

    /// A local for each value may be too much for a large function's frame.
    pub fn may_separate(&self) -> bool {
        self.may_split_large || !self.plan.is_large(self.node)
    }

    pub fn plan(&self) -> &'p Plan<'l> {
        self.plan
    }

    /// Whether the last survey took a call that the passes may gain from.
    pub fn has_news(&self) -> bool {
        self.has_news
    }

    pub fn has_calls(&self) -> bool {
        self.may_inline && self.plan.node(self.node).edges.len() > 0
    }

    pub fn most_split_bytes(&self) -> u64 {
        if self.may_split_large {
            u64::MAX
        } else {
            MAX_SEPARATED_BYTES
        }
    }

    /// A split stops at so many locals, if the function has `count` now.
    pub fn most_split_locals(&self, count: u32) -> u32 {
        let others = count.saturating_sub(self.split_locals);
        let added = others
            .saturating_mul(MAX_SPLIT_GROWTH)
            .saturating_add(FREE_SPLIT_LOCALS);
        others
            .saturating_add(added)
            .min(MAX_SPLIT_LOCALS - MAX_SPLIT_FIELDS)
    }

    pub fn charge_split(&mut self, before: u32, after: u32) {
        self.split_locals = self
            .split_locals
            .saturating_add(after.saturating_sub(before));
    }

    pub fn allows_pass(&mut self) -> bool {
        let is_allowed = self.passes > 0;
        self.passes = self.passes.saturating_sub(1);
        is_allowed
    }

    /// Says whether there may be calls to inline.
    pub fn survey(&mut self, body: Body<'_>, locals: u32) -> bool
        requires { IsScoped locals (body_of body) }
    {
        let is_first = !self.has_surveyed;
        self.has_surveyed = true;
        if !self.has_calls() || (!is_first && self.is_again()) {
            return false;
        }

        let is_over = !is_first && self.put_off.is_empty() && self.moved_last.is_empty();
        if is_over && self.plan.is_shallow(self.node) {
            return false;
        }

        // The second survey asks only whether the calls that were put off may stay out.
        let is_asked = is_first || !self.put_off.is_empty();
        let own = if is_asked {
            self.own_cost(body.clone())
        } else {
            0
        };
        if is_first && self.has_fuel {
            self.room = self.inlining_fuel.saturating_mul(ROOM_PER_FUEL);
            if !self.is_again() {
                let more = own.saturating_mul(FUEL_PER_COST);
                self.inlining_fuel = self.inlining_fuel.saturating_add(more);
            }
            self.leave_room_for_callers(own);
        } else if !is_first && own <= LEAN_COST {
            self.put_off = HashSet::new();
        }

        self.is_large = own > LARGE_COST;
        self.stays = own > MOST_LEAF || self.plan.node(self.node).hint.is_never();
        self.is_wrapper = is_first && own <= WRAPPER_COST && ignores_first(body.clone());
        let (mut sites, turns, statements) = sites_in(body.clone(), locals);
        self.is_lean = !is_first
            && statements <= MOST_LEAN_STATEMENTS
            && self.plan.may_be_inlined(self.node)
            && cost_of(body) <= LEAN_COST;
        self.note_unseen(&sites);
        self.weigh_turns(turns, &mut sites);
        self.find_leaves(&mut sites);
        self.give_up_kept(&mut sites);
        let mut offers = Vec::new();
        for site in sites {
            offers.push(self.offer(site, is_first).unwrap_or(REFUSED));
        }
        if is_first && !self.is_again() && self.plan.is_shared(self.node) {
            self.put_off_late(&mut offers, own);
        }
        let bytes = statements.saturating_mul(BYTES_PER_STATEMENT);
        // A chain of such callees would multiply it.
        if is_first && !self.is_again() && !self.plan.node(self.node).hint.is_always() {
            let times = FORCED_GROWTH / if self.has_fuel { 1 } else { 4 };
            self.forced_room = own.saturating_mul(times);
            self.forced_bytes = bytes.saturating_mul(times as usize);
        }
        let has_taken = self.take(&mut offers, bytes) && self.is_worth_run(&offers, own);
        self.has_news = false;
        'news: for offer in offers.iter() {
            self.has_news |= offer.is_taken && !self.moved_last.contains(&offer.callee);
        }
        offers.reverse();
        self.offers = offers;
        has_taken
    }

    /// `None` if the call isn't worth inlining.
    fn offer(&mut self, mut site: Site, is_first: bool) -> Option<Offer> {
        let callee = self.plan.find(site.callee)?;
        let source = (*at(self.finished, callee as usize))?;
        if self.is_again() && (site.loops == 0 || site.is_cold || callee == self.node) {
            return None;
        }
        let (whole, hint) = (self.size_of(source)?, source.summary.hint);
        let is_dear = whole > SELDOM_FORCED_COST && site.is_seldom();
        if hint.is_never() || (hint.is_always() && is_dear) {
            return None;
        }
        let calls = self.calls_of(callee);
        let is_moved = calls == 1;
        let is_marked_once = hint.is_inline && self.plan.is_imported_once(callee);
        let has_loop = source.summary.loop_depth > 0;
        site.weigh(
            self.plan.is_instance(callee),
            has_loop,
            self.plan.is_shared(self.node),
        );
        // Its own crate would take it in here.
        let is_only_call = is_moved
            || (is_marked_once && site.is_on_main_way() && !self.calls_on(&site, source));
        let price = self.price_at(&site, source, whole);
        if hint.is_cold && !hint.is_always() && price > site.cost {
            return None;
        }
        if !site.is_cold && price <= MOST_HOT && self.plan.is_hot_call(self.node, site.callee) {
            return Some(hot_offer(&site, source, price));
        }

        if self.widens_levels(&site, source) || self.deepens_recursion(&site, source, price) {
            return None;
        }

        if self.is_again() && self.stays_again(&site, source, price) {
            return None;
        }
        let key = site.callee.to_bits();
        let as_slow_way = price.saturating_add(self.slowness(&site, source, price));
        let mut is_late = false;
        if is_first {
            let of_few = site.dearest_of_few(calls);
            let is_over = price > site.dearest(hint, is_only_call).max(of_few);
            if is_over && !self.is_short_leaf(&site, source, price) {
                return None;
            }
            if !(hint.is_always() || is_only_call) && self.is_unlikely(&site, source, price) {
                return None;
            }
            let is_plain = !(hint.is_always() || site.lends) && site.told.is_empty();
            if is_only_call && is_plain && price > FINISHED_COST {
                self.moved_last.insert(key);
                return None;
            }
            let is_kept = hint.is_always() || is_only_call || site.lends_to_loop;
            if site.is_parting && !is_kept && price > site.dearest_parting() {
                self.left.insert(key);
                return None;
            }
            let is_dear = !hint.is_always() && as_slow_way > site.dearest_told(hint);
            is_late = is_dear
                && (site.is_late || (self.is_wrapper && !site.lends))
                && site.loops == 0;
        } else if self.moved_last.contains(&key) {
            // The first survey has accepted it.
        } else if hint.is_always() && is_only_call && site.loops > 0 && !site.is_cold {
            // Its caller left it on a way that seemed seldom, which is now in a loop.
        } else if self.is_lean
            && site.loops == 0
            && price > LEAN_COST
            && price < whole
            && !hint.is_always()
        {
            // Its callers would leave it then, with what they lend to it.
            return None;
        } else if price > site.dearest_parting() && self.stays_left(&site) {
            return None;
        } else if price == whole && is_only_call && !site.lends_touched && !self.is_waiting(key) {
            // Its one caller left it as a slow way.
            return None;
        } else if price == whole && !self.is_wanted_again(&site, source, price, as_slow_way) {
            return None;
        }
        let is_wrapper = price <= WRAPPER_COST;
        if is_first && (is_wrapper || site.loops > 0) && self.bringing.insert(key) {
            let body = source.function.get().body.clone();
            if is_wrapper {
                add_usual_calls(body, &mut self.handed);
            } else {
                add_usual_calls(body, &mut self.brought);
            }
        }

        let kept = if price < whole {
            self.kept_at(&site, source, whole)
        } else {
            whole
        };
        let growth = if kept > self.plan.budget().tiny_size {
            kept.saturating_sub(site.cost)
        } else {
            0
        };
        Some(Offer {
            growth,
            bytes: source.function.get().body.byte_len(),
            rank: rank(growth, site.rarity),
            is_moved: is_only_call || hint.is_always(),
            is_forced: hint.is_always() || site.steps_loop(price),
            is_turn: is_only_call && site.runs_each_turn(),
            is_late,
            call: site.cost,
            price,
            callee: key,
            is_taken: false,
        })
    }

    /// A call that came with an inlined callee may be the slow way that the callee left.
    fn is_wanted_again(
        &mut self,
        site: &Site,
        source: &Finished,
        price: u32,
        as_slow_way: u32,
    ) -> bool {
        let (key, hint) = (site.callee.to_bits(), source.summary.hint);
        if self.put_off.contains(&key) || as_slow_way <= site.dearest_told(hint) {
            return true;
        }
        if price > site.dearest(hint, false) {
            return false;
        }
        if (site.is_leaf || (site.calls_nothing && site.lends_to_loop)) && site.loops > 0 {
            return true;
        }
        // It frees the loop's variable, or a recursion runs it as often again.
        let recurses = self.plan.shares_recursion(self.node) && !holds_buffer(source);
        let frees_turn = site.lends_touched && !site.is_leisurely(source.summary.loop_depth);
        if site.runs_each_turn() && (frees_turn || recurses) {
            return true;
        }
        if self.handed.contains(&key) {
            return !site.is_late || site.loops > 0;
        }
        if !self.brought.contains(&key) {
            // A slow way makes calls of its own.
            let frees = site.lends_touched && site.loops > 0;
            return frees && !self.calls_on(site, source);
        }
        price <= site.dearest_brought(hint) || !self.calls_on(site, source)
    }

    /// What makes the callee look more like a slow way, where that may tell.
    fn slowness(&mut self, site: &Site, source: &Finished, price: u32) -> u32 {
        let is_asked = site.is_late && price > site.dearest_parting() && price <= MOST_TOLD;
        if site.lends_to_loop {
            0
        } else if source.summary.loop_depth > 0 || (is_asked && self.calls_on(site, source)) {
            SLOW_WAY_COST
        } else {
            0
        }
    }

    fn calls_on(&mut self, site: &Site, source: &Finished) -> bool {
        self.readings.makes_calls(site.callee, source, self.plan)
    }

    fn is_waiting(&self, callee: u64) -> bool {
        self.put_off.contains(&callee) || self.handed.contains(&callee)
    }

    /// The passes may have reshaped the arm that returns early.
    fn stays_left(&self, site: &Site) -> bool {
        (site.is_parting && !site.lends_to_loop)
            || (site.loops == 0 && self.left.contains(&site.callee.to_bits()))
    }

    /// A function that each caller is to inline has to fit their room, unless it only hands on another.
    fn leave_room_for_callers(&mut self, own: u32) {
        if self.plan.node(self.node).hint.is_always() && own > LEAN_COST {
            let left = self.room.saturating_sub(own);
            self.inlining_fuel = self.inlining_fuel.min(left / 4);
            self.room = left / 2;
        }
    }

    fn source(&self, callee: ItemId) -> Option<&'p Finished> {
        let node = self.plan.find(callee)?;
        *at(self.finished, node as usize)
    }

    fn note_unseen(&mut self, sites: &[Site]) {
        for site in sites {
            if let Some(node) = self.plan.find(site.callee)
                && at(self.finished, node as usize).is_none()
            {
                self.readings.unseen.push(node);
            }
        }
    }

    fn weigh_turns(&self, mut turns: Turns, sites: &mut [Site]) {
        'calls: for site in sites.iter() {
            let source = self.source(site.callee);
            let is_cold = site.is_cold || matches!(source, Some(it) if it.summary.hint.is_cold);
            if site.home > 0 && !is_cold {
                let size = source.and_then(|it| self.size_of(it));
                let cost = size.unwrap_or(MOST_IN_TURN).min(MOST_IN_TURN);
                turns.add(site.home, cost, site.rarity);
            }
        }
        turns.tell(sites);

        // Each call is weighed against the rest of its turn.
        'rest: for site in sites.iter_mut() {
            let size = self.source(site.callee).and_then(|it| self.size_of(it));
            site.turn = site
                .turn
                .saturating_sub(size.unwrap_or(0).min(MOST_IN_TURN));
        }
    }

    /// A callee that calls nothing pays the most for being called, in a long turn too. A recursion
    /// runs it as a loop would.
    fn find_leaves(&mut self, sites: &mut [Site]) {
        let recurses = self.plan.may_recurse(self.node);
        for site in sites.iter_mut() {
            if !site.is_cold
                && let Some(source) = self.source(site.callee)
                && let Some(size) = source.summary.size
                && size > site.dearest_parting()
                && size <= MOST_LEAF
                && !self.calls_on(site, source)
            {
                site.turn = 0;
                site.calls_nothing = true;
                site.is_leaf = source.summary.loop_depth == 0;
                if site.is_leaf && recurses {
                    site.rarity = site.rarity.saturating_sub(LOOP_STEPS);
                }
            }
        }
    }

    /// A variable stays in memory if one call that it is lent to stays, or hands it on.
    fn give_up_kept(&self, sites: &mut [Site]) {
        let (mut kept, runs_once) = (HashSet::new(), !self.plan.is_in_loop(self.node));
        let is_shallow = self.plan.is_shallow(self.node);
        let is_moved = self.calls_of(self.node) == 1;
        'dear: for site in sites.iter() {
            if site.lends_to_loop && !self.may_free(site) {
                kept.insert(site.lent);
            }
        }
        'others: for site in sites.iter_mut() {
            if site.loops == 0 || site.is_parting {
                site.lends_to_loop &= !kept.contains(&site.lent);
            }
            site.lends_touched &= !kept.contains(&site.lent);
            (site.runs_once, site.is_shallow) = (runs_once, is_shallow);
            (site.is_in_large, site.is_in_moved) = (self.is_large, is_moved);
        }
    }

    fn may_free(&self, site: &Site) -> bool {
        let Some(callee) = self.plan.find(site.callee) else {
            return false;
        };
        let Some(source) = *at(self.finished, callee as usize) else {
            return false;
        };
        let most = site.dearest(source.summary.hint, self.calls_of(callee) == 1);
        let is_cheap = matches!(self.size_of(source), Some(it) if it <= most);
        !source.summary.hint.is_never() && is_cheap && !hands_on(&source.function.get())
    }

    /// Only if the function may turn out small without them.
    fn put_off_late(&mut self, offers: &mut [Offer], own: u32) {
        let (mut added, mut saved) = (own, 0u32);
        'sum: for offer in offers.iter() {
            if !offer.is_late {
                added = added.saturating_add(offer.price);
                saved = saved.saturating_add(offer.call);
            }
        }
        if added.saturating_sub(saved) > UNSIMPLIFIED_LEAN_COST {
            return;
        }
        'late: for offer in offers.iter_mut() {
            if offer.is_late {
                self.put_off.insert(offer.callee);
                *offer = REFUSED;
            }
        }
    }

    /// Spends the fuel on the best offers first, and says whether it took any.
    fn take(&mut self, offers: &mut [Offer], mut bytes: usize) -> bool {
        let mut has_taken = false;
        'ranks: for rank in 0..RANKS {
            'offers: for offer in offers.iter_mut() {
                let grown = bytes.saturating_add(offer.bytes);
                if offer.rank == rank && self.fits(offer, grown) && self.pay(offer) {
                    if offer.growth > 0 && grown > MAX_GROWN_BYTES {
                        self.spare_bytes = self.spare_bytes.saturating_sub(offer.bytes);
                    }
                    bytes = grown;
                    offer.is_taken = true;
                    has_taken = true;
                }
            }
        }
        has_taken
    }

    fn fits(&self, offer: &Offer, grown: usize) -> bool {
        let more = if offer.is_forced {
            self.forced_bytes
        } else {
            0
        };
        let most = MAX_GROWN_BYTES.saturating_add(more);
        offer.growth == 0 || grown <= most || offer.bytes <= self.spare_bytes
    }

    fn pay(&mut self, offer: &Offer) -> bool {
        if offer.is_forced && offer.growth <= self.forced_room {
            self.forced_room -= offer.growth;
            return true;
        }
        if offer.is_moved && offer.growth <= self.room {
            self.room -= offer.growth;
            return true;
        }
        if offer.growth <= self.inlining_fuel {
            self.inlining_fuel -= offer.growth;
            return true;
        }
        if offer.is_turn && self.has_fuel && self.room > 0 && offer.growth <= MOST_MOVED {
            self.room = 0;
            return true;
        }
        false
    }

    /// The answer for the next call of the last survey.
    pub fn inlines(&mut self) -> bool {
        matches!(self.offers.pop(), Some(offer) if offer.is_taken)
    }
}

impl<'p, 'l> Advice for Advisor<'p, 'l> {
    fn inlines(&mut self) -> bool {
        Advisor::inlines(self)
    }
}
