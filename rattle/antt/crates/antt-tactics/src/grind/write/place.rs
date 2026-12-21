// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! From a loose term to a term of the call's context. The kernel reads a term as a tree, so a part that is repeated is bound by a
//! `let`, right under the innermost binder whose variable it names.

use super::{AS, HERE, PATH, Slot, Typed, UNDER, Writer};
use crate::grind::proof::Pf;
use crate::grind::told::Count;
use crate::grind::{Stop, Try};
use antt_values::{Binder, Map, Node, Set, Tm};
use std::rc::Rc;

/// The most nodes that a proof by `grind` may have.
const LARGEST: u64 = 2_000_000;
/// What a `let` costs beside its type, in nodes.
const A_LET: u64 = 6;
/// From so many nodes on, a composite path is not written under a dimension.
const LONG: u64 = 24;
const HEAVY: u64 = super::HEAVY as u64;

/// The slots that a part names, ascending, by the part and the binders of a text over it. An inner binder has the greater slot.
#[derive(Default)]
pub struct Free(Map<(Tm, u32), Rc<[u32]>>);

/// The parts that are bound, each with its type; and for each body under which proofs are bound, its type and their number.
#[derive(Default)]
struct Bound {
    parts: Map<Tm, Tm>,
    bodies: Map<Tm, (Tm, usize)>,
}

/// The parts of a term, each by the place at which it was met.
#[derive(Default)]
struct Graph {
    /// each with the places among the edges where its types begin, its own parts begin, and they end
    met: Vec<((Tm, u32), Option<[usize; 3]>)>,
    places: Map<(Tm, u32), usize>,
    edges: Vec<usize>,
    /// each after those that it names
    order: Vec<usize>,
}

impl Graph {
    fn place(&mut self, it: (Tm, u32)) -> usize {
        *self.places.entry(it).or_insert_with(|| {
            self.met.push((it, None));
            self.met.len() - 1
        })
    }

    /// The parts of a part, with the types (0) or without (1).
    fn edges(&self, at: usize, from: usize) -> &[usize] {
        self.met[at]
            .1
            .map_or(&[], |it| &self.edges[it[from]..it[2]])
    }
}

#[derive(Default)]
struct Placing {
    bound: Bound,
    /// by the body under which they are bound: the parts, each after those that it names
    lets: Map<Tm, Vec<Tm>>,
    /// the level of each slot, and of each part that is bound
    slots: Map<u32, u32>,
    parts: Map<Tm, u32>,
    /// the slots that have been bound
    once: Set<u32>,
    done: Map<(Tm, u32, u32), Tm>,
}

impl Writer<'_, '_, '_, '_> {
    /// The slot that it is, under `k` binders of a text.
    fn as_slot(&self, t: Tm, k: u32) -> Option<u32> {
        self.slot(self.s.tc.m.terms.var(t)?.checked_sub(k)?)
    }

    fn as_under(&self, t: Tm) -> Option<(u32, Tm)> {
        match self.node(t) {
            Node::Prim(UNDER, &[x, body]) => Some((self.as_slot(x, 0)?, body)),
            _ => None,
        }
    }

    /// No slot stands in it.
    fn is_plain(&self, t: Tm, k: u32) -> bool {
        self.s.tc.m.terms.loose(t) <= self.base + k
    }

    /// Its parts, each with the binders of a text over it. What a slot stands for is its part.
    fn parts(&self, t: Tm, k: u32) -> Vec<(Tm, u32)> {
        if let Some(Slot::For(it)) = self.as_slot(t, k).map(|x| self.slots[x as usize].0) {
            return vec![(it, 0)];
        } else if let Node::Prim(AS, &[_, it, _]) | Node::Prim(HERE, &[it, ..]) = self.node(t) {
            return vec![(it, 0)];
        } else if self.s.tc.m.terms.loose(t) == 0 {
            // (the kernel judges a closed part once)
            return Vec::new();
        }
        let over = |(c, n)| (c, if self.as_under(c).is_some() { 0 } else { k + n });
        self.s.tc.m.terms.kids(t).map(over).collect()
    }

    fn free_in(&mut self, first: (Tm, u32)) -> Rc<[u32]> {
        let mut todo = vec![(first, false)];
        while let Some(((t, k), ready)) = todo.pop() {
            if self.is_plain(t, k) || self.free.0.contains_key(&(t, k)) {
                continue;
            }
            let parts = self.parts(t, k);
            if !ready {
                todo.push(((t, k), true));
                todo.extend(parts.into_iter().map(|it| (it, false)));
                continue;
            }
            let own = (self.as_slot(t, k))
                .filter(|&x| x > 0 && matches!(self.slots[x as usize].0, Slot::Bound));
            let sets = Vec::from_iter(
                (parts.iter().filter_map(|it| self.free.0.get(it))).filter(|it| !it.is_empty()),
            );
            let bound = self.as_under(t).map(|it| it.0);
            let set = match (&sets[..], own, bound) {
                ([one], None, None) => Rc::clone(one),
                _ => {
                    let mut all =
                        Vec::from_iter(sets.iter().flat_map(|it| it.iter().copied()).chain(own));
                    all.retain(|&x| Some(x) != bound);
                    all.sort_unstable();
                    all.dedup();
                    all.into()
                }
            };
            self.s.toil(1 + set.len() as u64 / 4);
            self.free.0.insert((t, k), set);
        }
        self.free.0.get(&first).cloned().unwrap_or_default()
    }

    pub(super) fn names(&mut self, t: Tm, slot: Tm) -> bool {
        let x = self.as_slot(slot, 0).expect("a slot");
        self.free_in((t, 0)).binary_search(&x).is_ok()
    }

    /// Its parts, and the types that are written with it.
    fn with_types(&self, t: Tm, k: u32, bound: &Bound) -> Vec<(Tm, u32)> {
        let own = bound.parts.get(&t).filter(|_| k == 0).map(|&ty| (ty, 0));
        let (goal, n) = bound.bodies.get(&t).copied().unwrap_or((t, 0));
        (own.into_iter()
            .chain(vec![(goal, 0); n])
            .chain(self.parts(t, k)))
        .collect()
    }

    fn in_order(&mut self, first: Tm, bound: &Bound) -> Graph {
        let mut g = Graph::default();
        let mut todo = vec![(g.place((first, 0)), false)];
        while let Some((at, ready)) = todo.pop() {
            let ((t, k), from) = (g.met[at].0, g.edges.len());
            if ready {
                g.order.push(at);
            } else if g.met[at].1.is_none() && (k == 0 || !self.is_plain(t, k)) {
                let all = self.with_types(t, k, bound);
                let types = bound.bodies.get(&t).map_or(0, |it| it.1);
                let types = types + usize::from(k == 0 && bound.parts.contains_key(&t));
                for it in all {
                    let it = g.place(it);
                    g.edges.push(it);
                }
                g.met[at].1 = Some([from, from + types, g.edges.len()]);
                todo.push((at, true));
                todo.extend(g.edges[from..].iter().rev().map(|&it| (it, false)));
            }
        }
        self.s.toil((2 * g.order.len() + g.edges.len()) as u64);
        g
    }

    /// A proof of which nothing but its type is of use, so that the kernel need not look into it again.
    fn is_a_proof(&self, t: Tm) -> bool {
        !self.in_values.contains(&t)
            && matches!(self.typed.get(&t), Some(&Typed::Proof(p)) if !matches!(
                self.is(p), Pf::Term(_) | Pf::Val(..) | Pf::Tm(_) | Pf::App(..) | Pf::Proj(..) | Pf::At(..)
            ))
    }

    /// Adds the proofs, or else the other parts, that are worth binding. Gives the size of the term once they are bound.
    fn bind_repeated(&mut self, whole: Tm, bound: &mut Bound, proofs: bool) -> u64 {
        let g = self.in_order(whole, bound);
        let (terms, mut size) = (self.s.tc.m.terms, 0u64);
        let mut weights = Vec::from_iter(g.met.iter().map(|it| u64::from(terms.weight(it.0.0))));
        let (mut times, mut users) = (vec![0u64; g.met.len()], vec![0u32; g.met.len()]);
        g.edges.iter().for_each(|&it| users[it] += 1);
        for &at in &g.order {
            // (what is bound, or will be, counts as a variable)
            let typed = |t| self.typed.contains_key(&t) || self.bare(t) != t;
            let each = |&it: &usize| match (weights[it], g.met[it].0) {
                (_, (t, 0)) if bound.parts.contains_key(&t) => 1,
                (HEAVY.., (t, 0)) if users[it] > 1 && typed(t) => 1,
                (own, _) => own,
            };
            if terms.loose(g.met[at].0.0) > 0 {
                weights[at] = (g.edges(at, 1).iter().map(each)).fold(1, u64::saturating_add);
            }
        }
        let weight =
            |ty| (g.places.get(&(ty, 0))).map_or(terms.weight(ty).into(), |&it| weights[it]);
        times[0] = 1;
        for &at in g.order.iter().rev() {
            let ((t, k), mut n, own) = (g.met[at].0, times[at], weights[at]);
            // (a call that computes is computed once under its name)
            let computes = matches!(self.typed.get(&t).copied(), Some(Typed::Term(it)) if self.s.shown(it) != self.s.node(it).val && self.s.is_a_number(it));
            let saved =
                (n.saturating_sub(1)).saturating_mul(if computes { own + A_LET } else { own - 1 });
            // (a composite under a dimension would be computed at both ends)
            let long =
                own >= LONG && self.applied.contains(&t) && matches!(self.node(t), Node::Coe(_));
            if k == 0 && bound.parts.contains_key(&t) {
                n = 1;
            } else if k == 0 && (saved > A_LET || long) && self.is_a_proof(t) == proofs {
                let ty = match self.node(t) {
                    Node::Prim(AS, &[ty, ..]) => Some(ty),
                    _ => (self.typed.get(&t).copied()).and_then(|it| self.type_of(it).ok()),
                };
                // (another row may have told the type, in terms that are not in scope wherever the part is)
                if let Some(ty) = ty.filter(|&ty| long || saved > A_LET + weight(ty))
                    && self.is_in_scope_with(ty, t)
                {
                    bound.parts.insert(t, ty);
                    n = 1;
                }
            }
            size = size.saturating_add(n);
            for &it in g.edges(at, 0) {
                times[it] = times[it].saturating_add(n);
            }
        }
        size
    }

    /// Whatever the type names is bound wherever the part stands.
    fn is_in_scope_with(&mut self, ty: Tm, t: Tm) -> bool {
        let (own, its, proofs) = (self.free_in((t, 0)), self.free_in((ty, 0)), &self.s.proofs);
        self.s.owes((own.len() * its.len()) as u64 / 64);
        let places = |x: u32| {
            proofs
                .vars
                .get(x as usize - 1)
                .map(|it| proofs.places(it.needs))
        };
        let with = |z| (own.iter().filter_map(|&x| places(x))).any(|mut it| it.any(|it| it == z));
        let place = |z| places(z)?.max();
        (its.iter()).all(|&z| own.binary_search(&z).is_ok() || place(z).is_some_and(with))
    }

    /// The body of the run of binders that begins with this one, if it is marked; else that of this one.
    fn body_under(&self, first: Tm) -> Tm {
        let mut t = first;
        while let Some((_, body)) = self.as_under(t) {
            t = match self.node(body) {
                Node::Lam(_, inner) => inner,
                Node::Prim(HERE, _) => return body,
                _ => break,
            };
        }
        first
    }

    /// The parts that are bound under each body.
    fn homes(&mut self, whole: Tm, bound: &Bound) -> Map<Tm, Vec<Tm>> {
        if bound.parts.is_empty() {
            return Map::default();
        }
        let (mut lets, mut seen, mut bodies) =
            (Map::<_, Vec<_>>::default(), Set::default(), Map::default());
        let mut todo = vec![((whole, 0), false)];
        // (a slot may be bound again under its binder: what it was is put back)
        let mut outer = Vec::new();
        while let Some(((t, k), ready)) = todo.pop() {
            if let (true, Some((x, _))) = (ready, self.as_under(t)) {
                bodies.extend(outer.pop().flatten().map(|it| (x, it)));
                continue;
            }
            let ty = bound.parts.get(&t).filter(|_| k == 0).copied();
            let free = self.free_in((t, k));
            let inmost = free.iter().filter_map(|x| bodies.get(x)).max();
            let home = inmost.map_or(whole, |it: &(usize, Tm)| it.1);
            if ready {
                lets.entry(home).or_default().push(t);
            } else if (k == 0 || !self.is_plain(t, k)) && seen.insert((t, k, home)) {
                if let Some((x, _)) = self.as_under(t) {
                    outer.push(bodies.insert(x, (seen.len(), self.body_under(t))));
                    todo.push(((t, k), true));
                }
                todo.extend(ty.map(|_| ((t, k), true)));
                todo.extend((self.with_types(t, k, bound).into_iter().rev()).map(|it| (it, false)));
            }
            self.s.toil(1 + free.len() as u64 / 8);
        }
        lets
    }

    pub(super) fn placed(&mut self, whole: Tm) -> Try<Tm> {
        let mut bound = Bound::default();
        self.bind_repeated(whole, &mut bound, true);
        let homes = self.homes(whole, &bound);
        let marked = |(&body, all)| Some((*self.goals.get(&body)?, body, all));
        let mut homes = Vec::from_iter(homes.sorted().into_iter().filter_map(marked));
        homes.sort_by_key(|it| it.0.0);
        for ((_, of), body, all) in homes {
            if let Ok(goal) = self.type_of(of) {
                if let Some(it) = self.as_a_type(of) {
                    self.typed.entry(goal).or_insert(it);
                }
                bound.bodies.insert(body, (goal, all.len()));
            }
        }
        let had = Set::from_iter(bound.parts.sorted().into_iter().map(|it| *it.0));
        let mut size = self.bind_repeated(whole, &mut bound, false);
        // (the types that have come in may repeat what stands elsewhere)
        let terms = self.s.tc.m.terms;
        if (bound.parts).any(|t, &ty| !had.contains(t) && terms.weight(ty) >= super::HEAVY) {
            size = self.bind_repeated(whole, &mut bound, false);
        }
        if size > LARGEST && !self.s.ground {
            return Err(Stop::Count(Count::Size));
        }
        let lets = self.homes(whole, &bound);
        let mut at = Placing {
            bound,
            lets,
            ..Default::default()
        };
        self.put(&mut at, whole, 0, self.base)
    }

    /// Binds the parts that belong here. Where the type of the body is known, a proof is the argument of a λ, which hides its term.
    fn under_its_lets(&mut self, at: &mut Placing, home: Tm, body: Tm, depth: u32) -> Try<Tm> {
        self.s.probe();
        let (all, mut written) = (at.lets.get(&home).cloned().unwrap_or_default(), Vec::new());
        let outer = Vec::from_iter(all.iter().filter_map(|&t| Some((t, at.parts.remove(&t)?))));
        for (&t, depth) in all.iter().zip(depth..) {
            let ty = self.put(at, at.bound.parts[&t], 0, depth)?;
            let it = self.put(at, t, 0, depth)?;
            let goal = (at.bound.bodies.get(&home).filter(|_| self.is_a_proof(t))).map(|it| it.0);
            at.parts.insert(t, depth);
            written.push((
                ty,
                it,
                goal.map(|it| self.put(at, it, 0, depth + 1)).transpose()?,
            ));
        }
        let body = self.put(at, body, 0, depth + all.len() as u32)?;
        all.iter().for_each(|it| _ = at.parts.remove(it));
        at.parts.extend(outer);
        Ok((written.iter().rev()).fold(body, |body, &(ty, it, goal)| {
            let Some(goal) = goal else {
                return self.mk(Node::Let(ty, it, body));
            };
            let ty = self.mk(Node::Pi(ty, goal));
            let f = self.mk(Node::Lam(Binder::Term, body));
            let f = self.mk(Node::The(ty, f));
            self.app(f, &[it])
        }))
    }

    /// The part, which stands under `k` binders of a text, in a context of `depth` variables that counts these.
    fn put(&mut self, at: &mut Placing, t: Tm, k: u32, depth: u32) -> Try<Tm> {
        self.s.probe();
        let bound = |t| at.parts.get(&t).filter(|_| k == 0).copied();
        let level = match (self.as_slot(t, k), self.node(t)) {
            (Some(x), _) => match self.slots[x as usize].0 {
                Slot::For(it) => return self.put(at, it, 0, depth),
                Slot::Bound => Some(*at.slots.get(&x).ok_or_else(super::untold)?),
            },
            (_, Node::The(_, it)) => bound(t).or(bound(it)),
            _ => bound(t),
        };
        let terms = self.s.tc.m.terms;
        if let Some(level) = level {
            let x = (depth.checked_sub(level + 1)).ok_or_else(super::untold)?;
            return Ok(self.s.tc.m.out().var(x));
        } else if terms.loose(t) <= k {
            return Ok(t);
        } else if let Some(&known) = at.done.get(&(t, k, depth)) {
            return Ok(known);
        } else if self.is_plain(t, k)
            && (k > 0 || at.lets.is_empty() || terms.hole(t) || terms.weight(t) < 4)
        {
            let it = self.s.tc.m.shifted(t, depth - k - self.base, k);
            at.done.insert((t, k, depth), it);
            return Ok(it);
        }
        self.s.tc.m.meter.enters();
        let done = self.put_parts(at, t, k, depth);
        self.s.tc.m.meter.leaves();
        (at.done).insert((t, k, depth), *done.as_ref().map_err(|_| super::untold())?);
        done
    }

    /// Takes out the bound parts that name the slot, with their levels.
    fn hide(&mut self, at: &mut Placing, x: u32) -> Vec<(Tm, u32)> {
        let mut all = Vec::from_iter(at.parts.sorted().into_iter().map(|it| (*it.0, *it.1)));
        self.s.toil(all.len() as u64);
        all.retain(|it| self.free_in((it.0, 0)).binary_search(&x).is_ok());
        all.iter().for_each(|it| _ = at.parts.remove(&it.0));
        all
    }

    fn put_parts(&mut self, at: &mut Placing, t: Tm, k: u32, depth: u32) -> Try<Tm> {
        if let Node::Prim(PATH, &[of, from, to, _]) = self.node(t) {
            let [of, from, to] = [of, from, to].map(|it| self.put(at, it, 0, depth + 1));
            let faces = [[self.often[2], from?], [self.often[3], to?]];
            return Ok(self.mk(Node::Ext(1, of?, &faces)));
        }
        match self.node(t) {
            Node::Prim(AS, &[_, it, _]) => return self.put(at, it, 0, depth),
            Node::Prim(HERE, &[body, ..]) => return self.under_its_lets(at, t, body, depth),
            _ => {}
        }
        let (mut kids, mut name) = (Vec::new(), None);
        for (c, n) in self.s.tc.m.terms.kids(t) {
            kids.push(match self.as_under(c) {
                None => self.put(at, c, k + n, depth + n)?,
                Some((x, body)) => {
                    // (what was put under another binder of the same slot does not hold here)
                    let outer = at.slots.insert(x, depth).filter(|_| x > 0);
                    let again = x > 0 && !at.once.insert(x);
                    let done = again.then(|| std::mem::take(&mut at.done));
                    let hidden = outer.map_or(Vec::new(), |_| self.hide(at, x));
                    name = Some(self.slots[x as usize].1);
                    let it = self.under_its_lets(at, c, body, depth + n)?;
                    match outer {
                        Some(level) => at.slots.insert(x, level),
                        None => at.slots.remove(&x),
                    };
                    at.parts.extend(hidden);
                    at.done = done.unwrap_or(std::mem::take(&mut at.done));
                    it
                }
            });
        }
        self.s.toil(1);
        let (node, mut out) = (self.s.tc.m.terms.node(t), self.s.tc.m.out());
        Ok(match (node, name) {
            (Node::Lam(binder, _), Some(x)) => out.lam(x, binder, kids[0]),
            _ => out.remake(t, &kids),
        })
    }
}
