// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A hover's type whose text is too long is shown with parts that stand at several places bound once: `let t1 : _ = e in …`. A type is a graph, and its tree can be
//! exponentially larger: a chain of proof steps, each of which names the state before it three times.
//!
//! A part is bound if antt finds its type ([`Sharing::may_be_bound`]) and it weighs [`LEAST`]. Its `let` stands at the root, or under the innermost binder that a shared node of
//! [`LEAST_UNDER_A_BINDER`] names. No cubical form is entered: beneath a face a term may have its type by that face alone.

use super::by_number::ByNumber;
use super::seen::Seen;
use super::shown_as_variables::declared_type;
use super::termmap::{self, Answered, Steps};
use crate::fillings::tree::{TreeDigest, Walk, unrenamed};
use crate::hash::Map;
use antt_terms::quote::LEFT_OUT;
use antt_terms::syntax::{Ix, Terms, Tm, TmId};

/// The least weight ([`Facts`]) of a part that is bound, and of a shared node for which parts are sought under a binder.
const LEAST: u64 = 3;
const LEAST_UNDER_A_BINDER: u64 = 32;

/// While parts are sought, the variable of index `MARK + k` is the free variable `k`, under however many binders: so one part is one tree wherever it stands.
const MARK: u32 = u32::MAX / 2;

#[derive(Clone, Copy)]
struct Facts {
    /// the tree's nodes, without applications and unapplied variables (a `module _` block's variables are not printed)
    weight: u64,
    /// a bit for each free index below [`MARK`]. Bit 63 stands for 63 and above, and is never cleared
    free: u64,
    pretype: bool,
}

struct Sharing<'t> {
    seen: Seen<'t>,
    ts: &'t Terms,
    trees: Walk<'t>,
    facts: Map<TmId, Facts>,
    /// how many `let`s have been made
    made: u32,
    /// how many more nodes may be searched under binders
    room: usize,
}

/// `t` by the module's rule, in work that is linear in its graph. `None`: no part is bound.
pub(super) fn bound_once(seen: Seen<'_>, t: TmId) -> Option<TmId> {
    let (ts, mut nodes) = (seen.terms(), 0);
    ts.for_each_reachable(&[t], |_, _| nodes += 1);
    let mut on = Sharing {
        seen,
        ts,
        trees: Walk::over(ts, &ByNumber, &unrenamed),
        facts: Map::default(),
        made: 0,
        room: 16 * nodes,
    };
    let shared = termmap::visiting_at_most(seen.stack(), 128 * nodes as u64, |s| on.here(s, t));
    shared.filter(|_| on.made > 0)
}

/// The children of `t` in which a part may be bound, each with whether a variable may stand for it there.
fn within(ts: &Terms, t: TmId) -> Vec<(TmId, bool)> {
    match ts.get(t) {
        Tm::App(f, u) => vec![(f, false), (u, true)],
        Tm::Pi(_, a, _) if matches!(ts.get(a), Tm::PrfType(_)) => Vec::new(),
        Tm::Pi(..)
        | Tm::Lam(..)
        | Tm::Let(..)
        | Tm::The(..)
        | Tm::Proj(..)
        | Tm::Rec(_)
        | Tm::RecTy(_)
        | Tm::Con(..) => Vec::from_iter(ts.children(t).into_iter().map(|part| (part, true))),
        _ => Vec::new(),
    }
}

impl Sharing<'_> {
    /// Whether antt finds the type of `t` from its text, and `_` can stand for it: neither `t` nor its type is a pretype. That holds for a record or function type, and for an
    /// application of an item or a field. A variable's type is not at hand, so its application is not bound.
    fn may_be_bound<S: Steps>(&mut self, s: &mut S, t: TmId) -> bool {
        let (ts, mut head, mut given) = (self.ts, t, 0);
        while let Tm::App(f, _) = ts.get(head) {
            (head, given) = (f, given + 1);
        }
        match ts.get(head) {
            Tm::RecTy(_) | Tm::Pi(..) => !self.facts(s, t).pretype,
            _ if given == 0 => false,
            // (a field's type is no pretype)
            Tm::Proj(..) => {
                while let Tm::App(inner, _) | Tm::Proj(inner, _) = ts.get(head) {
                    head = inner;
                }
                matches!(ts.get(head), Tm::Var(_) | Tm::Def(..))
            }
            _ => declared_type(self.seen, head).is_some_and(|(mut ty, _)| {
                for _ in 0..given {
                    if let Tm::Pi(_, _, rest) = ts.get(ty) {
                        ty = rest;
                    }
                }
                !self.facts(s, ty).pretype
            }),
        }
    }

    fn facts<S: Steps>(&mut self, s: &mut S, t: TmId) -> Facts {
        if let Some(known) = self.facts.get(&t) {
            return *known;
        }
        s.step();
        let ts = self.ts;
        let (mut weight, mut free) = match ts.get(t) {
            Tm::Var(i) if i.0 < MARK => (0, 1 << i.0.min(63)),
            Tm::Var(_) => (0, 0),
            Tm::App(f, _) => (u64::from(matches!(ts.get(f), Tm::Var(_))), 0),
            _ => (1u64, 0u64),
        };
        let (mut pretype, by_its_parts) = match ts.get(t) {
            Tm::IType | Tm::CofType | Tm::PrfType(_) | Tm::SubTy(..) => (true, false),
            node => (false, matches!(node, Tm::Pi(..) | Tm::Let(..))),
        };
        for (part, binds) in ts.children_under(t) {
            let part = self.facts(s, part);
            pretype |= by_its_parts && part.pretype;
            weight = weight.saturating_add(part.weight);
            free |= outside(part.free, binds);
        }
        let facts = Facts {
            weight,
            free,
            pretype,
        };
        self.facts.insert(t, facts);
        facts
    }

    /// `t` beneath a `let` for each part that names none of its binders, and then [`Self::below`].
    fn here<S: Steps>(&mut self, s: &mut S, t: TmId) -> TmId {
        s.probe();
        let ts = self.ts;
        let marked = termmap::map_nodes_of_a_graph(ts, s, t, false, &mut |_, under, node| {
            let Tm::Var(i) = ts.get(node) else {
                return None;
            };
            (i.0 >= under).then(|| ts.add(Tm::Var(Ix(MARK + (i.0 - under)))))
        });
        let mut nodes = Vec::new();
        ts.for_each_reachable(&[marked], |node, _| nodes.push(node));
        self.room = self.room.saturating_sub(nodes.len());
        nodes.sort_unstable();
        // At how many places the text has each tree: where a variable may stand for it, and elsewhere. From the root down: a node is younger than its parts, so the
        // oldest node of a tree is younger than the oldest of its parts' trees.
        let mut places = Map::<TreeDigest, [u64; 2]>::default();
        nodes.retain(|node| places.insert(self.trees.term(*node), [0, 0]).is_none());
        places.insert(self.trees.term(marked), [0, 1]);
        let mut values = Vec::new();
        for node in nodes.into_iter().rev() {
            let ([named, others], its) = (places[&self.trees.term(node)], self.facts(s, node));
            let binds =
                named > 1 && its.free == 0 && its.weight >= LEAST && self.may_be_bound(s, node);
            values.extend(binds.then_some(node));
            let written = others.saturating_add(if binds { 1 } else { named });
            for (part, by_name) in within(ts, node) {
                let its = places.entry(self.trees.term(part)).or_default();
                let its = &mut its[usize::from(!by_name)];
                *its = its.saturating_add(written);
            }
        }
        if values.is_empty() {
            return self.below(s, t);
        }
        values.reverse();
        let bound: Map<_, u32> = (values.iter().map(|it| self.trees.term(*it)).zip(0..)).collect();
        let first = self.made + 1;
        self.made += values.len() as u32;
        let mut built = (0..)
            .zip(values.into_iter().chain([marked]))
            .map(|(lets, t)| {
                let mut on = Building {
                    ts,
                    bound: &mut |node| bound.get(&self.trees.term(node)).copied(),
                    lets,
                    answered: Default::default(),
                };
                let built = on.built(s, (t, 0), true);
                (lets, self.below(s, built))
            });
        let mut built = Vec::from_iter(&mut built);
        let (blank, body) = (ts.add(Tm::Meta(LEFT_OUT)), built.pop().expect("the body").1);
        built.into_iter().rev().fold(body, |body, (k, value)| {
            let name = ts.name(&format!("t{}", first + k));
            ts.add(Tm::Let(name, blank, value, body))
        })
    }

    /// `t` with [`Self::here`] done under each binder that is the innermost one which a shared node names.
    fn below<S: Steps>(&mut self, s: &mut S, t: TmId) -> TmId {
        let (ts, mut nodes, mut met) = (self.ts, Vec::new(), Map::<TmId, u32>::default());
        ts.for_each_reachable(&[t], |node, _| {
            nodes.push(node);
            ts.each_child(node, &mut |part| *met.entry(part).or_default() += 1);
        });
        nodes.sort_unstable();
        let mut wanted = Wanted::default();
        for node in nodes {
            let its = self.facts(s, node);
            let is_shared = met.get(&node) > Some(&1) && its.weight >= LEAST_UNDER_A_BINDER;
            let own = (is_shared && its.free != 0).then(|| 1 << its.free.trailing_zeros());
            let parts = ts.children_under(node).into_iter();
            let parts = parts.filter_map(|(it, binds)| Some(outside(*wanted.get(&it)?, binds)));
            if let Some(binders) = parts.chain(own).reduce(|a, b| a | b) {
                wanted.insert(node, binders);
            }
        }
        self.under_its_binders(s, (t, 0), &wanted, &mut Answered::default())
    }

    /// [`Self::below`] of `t`, which stands right under a run of so many λs. The `let`s go under the last of a run.
    fn under_its_binders<S: Steps>(
        &mut self,
        s: &mut S,
        (t, run): (TmId, u32),
        wanted: &Wanted,
        answered: &mut Answered,
    ) -> TmId {
        s.probe();
        let ts = self.ts;
        if !wanted.contains_key(&t) || within(ts, t).is_empty() {
            return t;
        }
        if let Some(answer) = answered.get(&(t, run)) {
            return *answer;
        }
        let answer = termmap::map_nodes(ts, s, t, 0, false, &mut |s, binds, part| {
            let (binds, run) = match (ts.get(t), ts.get(part)) {
                (Tm::Lam(..), Tm::Lam(..)) => (0, run + 1),
                (Tm::Lam(..), _) => (run + 1, 0),
                _ => (binds, 0),
            };
            let anew = (wanted.get(&part)).is_some_and(|it| it.trailing_zeros() < binds);
            (part != t).then(|| match anew && self.room > 0 {
                true => self.here(s, part),
                false => self.under_its_binders(s, (part, run), wanted, answered),
            })
        });
        answered.insert((t, run), answer);
        answer
    }
}

/// Of each node that is or holds a shared node with a free variable: the innermost binder that each of those names, as in [`Facts::free`].
type Wanted = Map<TmId, u64>;

/// `free`, of a term under `binds` binders, outside those.
fn outside(free: u64, binds: u32) -> u64 {
    free.checked_shr(binds).unwrap_or(0) | free & 1 << 63
}

/// A marked term is built anew beneath the first `lets` `let`s.
struct Building<'a> {
    ts: &'a Terms,
    /// which `let` binds a node, the outermost first
    bound: &'a mut dyn FnMut(TmId) -> Option<u32>,
    lets: u32,
    /// by [`Self::built`]'s `replaces`
    answered: [Answered; 2],
}

impl Building<'_> {
    /// `t`, under so many binders of the term. `replaces`: variables stand for the parts of `t` that are bound.
    fn built<S: Steps>(&mut self, s: &mut S, (t, under): (TmId, u32), replaces: bool) -> TmId {
        s.probe();
        let (ts, lets) = (self.ts, self.lets);
        if let Some(built) = self.answered[usize::from(replaces)].get(&(t, under)) {
            return *built;
        }
        let parts = if replaces { within(ts, t) } else { Vec::new() };
        let function = parts.iter().find(|it| !it.1).map(|it| it.0);
        let built = termmap::map_nodes(ts, s, t, under, false, &mut |s, under, node| {
            let var = |i| ts.add(Tm::Var(Ix(i + under)));
            if node == t {
                return match ts.get(t) {
                    Tm::Var(i) if i.0 >= MARK => Some(var(i.0 - MARK + lets)),
                    _ => None,
                };
            }
            let by_name = !parts.is_empty() && function != Some(node);
            Some(match by_name.then(|| (self.bound)(node)).flatten() {
                Some(k) => var(lets - 1 - k),
                None => self.built(s, (node, under), !parts.is_empty()),
            })
        });
        self.answered[usize::from(replaces)].insert((t, under), built);
        built
    }
}
