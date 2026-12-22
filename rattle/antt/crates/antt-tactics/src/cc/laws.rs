// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The laws of constructors: each is injective in the fields whose types name no earlier one, and two are apart.
//! Equal record values have equal fields. A use of a law is an equation, whose proof is read when the goal's proof takes it.

use super::graph::{Id, Met, Place, Shape};
use super::proof::Proof;
use super::shares::Bound;
use super::{By, Cc, Equation};
use antt_values::{ConId, Map, Node, Set, Tm, Val, View};

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum Law {
    /// the field of this number
    Injective(u32),
    Apart,
    EqualFields(u32),
}

/// Why nothing was concluded, or not of a field.
#[derive(Clone, Copy, PartialEq)]
pub enum Not {
    PathConstructor,
    Dependent(u32),
    IllTyped,
    OpenEntry,
}

#[derive(Clone, Default)]
pub struct Laws {
    pub on: bool,
    pub of_records: bool,
    /// the uses that were found
    uses: Map<([Id; 2], Law), u32>,
    /// pairs from which nothing follows, since the proof that they are equal is refused
    pub refused: Set<[Id; 2]>,
    pub not_concluded: Vec<([Id; 2], Not)>,
    /// the literals whose outermost constructor has been written out
    pub peeled: Set<Id>,
    /// the first two different literals that were joined
    pub literals: Option<[Id; 2]>,
    pub broken_off: bool,
    /// the steps that went into proofs of their own, and whether these have met the bound
    proving: u64,
    given_up: bool,
    /// of a term that a use has for a side, how many uses lie one under another there
    depth: Map<Id, u64>,
}

impl Cc<'_, '_, '_> {
    /// Uses the laws in the classes where such terms have met, until one has given something. Whether one has.
    pub fn uses_laws(&mut self) -> bool {
        let unions = |cc: &Self| (cc.s.classes.waiting(), cc.s.classes.unions);
        let before = unions(self);
        let on = self.s.laws.on && !self.s.laws.given_up;
        while on && unions(self) == before && !self.s.classes.met.is_empty() {
            if self.shares.left(Bound::StepsOfLaws) == 0 {
                self.breaks_off();
                return false;
            }
            let class = self.s.classes.met.pop_front().expect("a class");
            self.on_share(Bound::StepsOfLaws, |cc| cc.relates(class));
        }
        unions(self) != before
    }

    fn breaks_off(&mut self) {
        if !std::mem::replace(&mut self.s.laws.broken_off, true) {
            self.shares.met(Bound::StepsOfLaws);
        }
    }

    /// The proof is refused. If a use of a law in it has no proof of its own, the classes are made anew without it, and its steps come back;
    /// if the steps for such proofs are spent, without any law. Then: whether the sides are still joined.
    pub fn gives_up_a_law(&mut self, proof: &Proof) -> Option<bool> {
        let premise = |it: &(u32, _)| match self.s.equations[it.0 as usize].by {
            By::Law { from, .. } => from,
            _ => unreachable!("a law's"),
        };
        let all = Vec::from_iter(proof.laws.iter().map(premise));
        let (before, began) = ((!all.is_empty()).then(|| self.s.clone())?, self.tc.steps());
        let left = Bound::StepsOfLaws
            .most()
            .saturating_sub(before.laws.proving);
        let refused = |cc: &mut Self| all.into_iter().find(|&it| !cc.are_shown_equal(it));
        match crate::tc::within(self, |cc| cc.tc, left, refused) {
            Some(None) => {
                self.s.laws.proving += self.tc.steps() - began;
                return None;
            }
            Some(Some(from)) => {
                self.s.laws.refused.insert(from);
                self.not_concluded(from, Not::IllTyped);
            }
            None => {
                self.s = before;
                self.s.laws.given_up = true;
                self.breaks_off();
            }
        }
        self.shares.gets_back(Bound::StepsOfLaws);
        let joined = self.closes_anew();
        self.s.laws.proving += self.tc.steps() - began;
        Some(joined)
    }

    /// Has the laws look at every class again.
    pub fn laws_look_again(&mut self) {
        let s = &mut self.s;
        for n in s.graph.ids() {
            if s.classes.root(n) == n && s.classes.built(n).len() > 1 {
                s.classes.apart(n).1 = 0;
                s.classes.met.push_back(n);
            }
        }
    }

    /// Holds each term that is new to the class against those that stand apart in it: one of each type, but where a proof was refused.
    fn relates(&mut self, class: Id) {
        let (mut kept, held) = std::mem::take(self.s.classes.apart(class));
        let mut new = kept.split_off(held);
        new.sort();
        for y in new {
            if !self.s.laws.of_records && matches!(self.s.graph[y].shape, Shape::Rec(_)) {
                kept.push(y);
                continue;
            }
            self.tc.spend(1 + kept.len() as u64);
            let serves = (0..kept.len()).filter(|&k| self.held_against(kept[k], y));
            match serves.min() {
                // (the one that was met first stands for both)
                Some(k) if !self.s.graph.is_literal(y) => kept[k] = kept[k].min(y),
                Some(_) => {}
                None if !self.s.laws.refused.is_empty() && self.held_against_another(y) => {}
                None => kept.push(y),
            }
        }
        let held = kept.len();
        *self.s.classes.apart(class) = (kept, held);
    }

    fn held_against_another(&mut self, y: Id) -> bool {
        let all = self.s.classes.built(y).len();
        self.tc.spend(all as u64);
        (0..all).any(|k| {
            let x = self.s.classes.built(y)[k];
            x < y && self.held_against(x, y)
        })
    }

    /// Whether the laws have said all that they say of the second by saying it of the first.
    fn held_against(&mut self, x: Id, y: Id) -> bool {
        let (graph, pair) = (&self.s.graph, [x.min(y), x.max(y)]);
        let serves = match pair.map(|it| graph[it].shape) {
            _ if self.s.laws.refused.contains(&pair) => false,
            [Shape::Con(c), Shape::Con(d)] => self.constructors(pair, [c, d]),
            [Shape::Rec(a), Shape::Rec(b)] => a == b && self.records(pair),
            [Shape::Rec(_), _] | [_, Shape::Rec(_)] => false,
            _ => {
                let literals = pair.map(|it| graph.is_literal(it));
                if literals == [true; 2] {
                    self.s.laws.literals.get_or_insert(pair);
                }
                // (the constructor's application speaks for the literal from here on)
                (pair.into_iter().zip(literals))
                    .for_each(|(it, is)| _ = is.then(|| self.peels(it)));
                self.s.graph.is_literal(y)
            }
        };
        serves && !self.s.laws.refused.contains(&pair)
    }

    /// Joins a literal to its outermost constructor's application.
    pub fn peels(&mut self, n: Id) {
        if !self.s.laws.peeled.insert(n) {
            return;
        }
        let (v, ty) = (self.val(n), self.ty(n));
        let (c, fields) = self.tc.m.peel(v);
        let fields = Vec::from_iter(
            fields
                .to_vec()
                .into_iter()
                .map(|it| self.tc.m.quote(self.cx, it)),
        );
        let t = self.tc.mk(Node::Con(c, &fields));
        let peeled = self.take(t, Place::At(ty), Met::Normal);
        let depth = self.s.laws.depth.get(&n).copied();
        self.s.laws.depth.extend(depth.map(|it| (peeled, it)));
        self.computes(n, peeled);
    }

    fn not_concluded(&mut self, pair: [Id; 2], why: Not) {
        self.s.laws.not_concluded.push((pair, why));
    }

    fn constructors(&mut self, pair: [Id; 2], [c, d]: [ConId; 2]) -> bool {
        let ((of, data, con, info), other) = (self.tc.m.con_of(c), self.tc.m.con_of(d));
        let one = |cc: &mut Self| cc.s.graph[pair[0]].tells || cc.at_one_type(pair[0], pair[1]);
        if (of, con.sort) != (other.0, other.2.sort) || !one(self) {
            return false;
        }
        if data.cons.iter().any(|it| it.dims > 0) {
            self.not_concluded(pair, Not::PathConstructor);
        } else if c != d {
            self.gives(pair, Law::Apart, self.goal.sides);
        } else {
            for (k, &dependent) in (0..).zip(&info.dependent) {
                self.field(pair, k, Law::Injective(k), dependent);
            }
        }
        true
    }

    fn records(&mut self, pair: [Id; 2]) -> bool {
        if !self.at_one_type(pair[0], pair[1]) {
            return false;
        }
        let ty = self.ty(pair[0]);
        let ty = self.tc.m.force(ty);
        let Some((_, fields, _)) = self.tc.m.record_fields(ty) else {
            return false;
        };
        let declared = crate::fields::declared_record(self.tc.m, ty);
        for (k, &field) in (0..).zip(fields) {
            if !declared.is_some_and(|r| self.tc.field_hidden(r, k)) {
                let dependent = self.tc.m.terms.mentions(field, 0, k);
                self.field(pair, k, Law::EqualFields(k), dependent);
            }
        }
        true
    }

    fn field(&mut self, pair: [Id; 2], k: u32, law: Law, dependent: bool) {
        let sides = pair.map(|it| self.s.graph.parts(it)[k as usize]);
        if self.s.classes.same(sides[0], sides[1]) {
            return;
        }
        if dependent {
            return self.not_concluded(pair, Not::Dependent(k));
        }
        self.gives(pair, law, sides);
    }

    fn gives(&mut self, from: [Id; 2], law: Law, sides: [Id; 2]) {
        if !self.s.laws.uses.contains_key(&(from, law)) && !self.may_conclude(from) {
            return;
        }
        // (its proof holds those of the uses under it, and the price keeps that from nesting without end)
        let under = from.iter().filter_map(|it| self.s.laws.depth.get(it)).max();
        let depth = 1 + under.copied().unwrap_or(0);
        self.tc.spend(2 * depth);
        self.s.laws.depth.extend(sides.map(|it| (it, depth)));
        let next = self.s.equations.len() as u32;
        let e = *self.s.laws.uses.entry((from, law)).or_insert(next);
        if e == next {
            let (by, term) = (By::Law { law, from }, Tm(0));
            self.s.equations.push(Equation { sides, term, by });
        }
        self.s
            .classes
            .join(sides[0], sides[1], super::classes::Why::By(e));
    }

    /// What the law makes of `body`, which goes from one of `from` to the other along the innermost of `depth` dimensions; `ty` is their type, outside these.
    pub fn concluded(&mut self, law: Law, from: [Id; 2], (body, ty): (Tm, Tm), depth: u32) -> Tm {
        let (shape, its) = (self.s.graph[from[0]].shape, self.ty(from[0]));
        if let (Law::EqualFields(k), Shape::Rec(labels)) = (law, shape) {
            let label = self.tc.m.terms.labels(labels)[k as usize];
            let t = self.tc.mk(Node::Proj(body, label));
            return self.tc.m.reduced(t);
        }
        let Shape::Con(own) = shape else {
            unreachable!("a constructor")
        };
        // A function by cases into one type: at this constructor the field or the goal's left side, elsewhere the first's field or the right side.
        let (into, elsewhere) = match law {
            Law::Injective(k) => (
                self.type_of_part(from[0], k as usize),
                self.s.graph.parts(from[0])[k as usize],
            ),
            _ => (self.goal.ty, self.goal.sides[1]),
        };
        let level = self.tc.m.sort_of(self.cx.depth, into).level();
        let (into, its) = (self.written(into, Val::NONE), self.tc.m.force(its));
        let ty = match self.tc.m.node(self.tc.m.terms.head_of(ty)) {
            Node::Data(..) => ty,
            _ => self.written(its, Val::NONE),
        };
        let m = &mut *self.tc.m;
        let (View::Data(d, sort, ..), Ok(level)) = (m.view(its), level) else {
            return body;
        };
        let (data, (former, args)) = (m.data(d), m.terms.applied(ty));
        let levels = m
            .terms
            .levels(m.terms.levels_at(former).expect("a data type"));
        let levels = m.levels(&[levels, &[level]].concat());
        let args = Vec::from_iter(args.iter().map(|&it| m.shift(it, depth)));
        let (params, indices) = args.split_at(data.params.len());
        let mut shared = params.to_vec();
        for it in &data.sorts {
            let binds = it.indices.len() as u32 + 1;
            let motive = m.shift(into, depth + binds);
            shared.push(m.out().lams(binds, motive));
        }
        // (if the field is of the type itself, each other constructor goes to itself, so that a chain of uses has one function)
        let itself = |k: u32| {
            let field = &data.info().cons[(own.0 - data.first_con.0) as usize].recs[k as usize];
            indices.is_empty()
                && field
                    .as_ref()
                    .is_some_and(|it| (it.sort, it.doms) == (sort, 0))
        };
        for ((c, info), con) in (data.first_con.0..).zip(&data.info().cons).zip(&data.cons) {
            let upto = |k: usize| (k + info.recs[..k].iter().flatten().count()) as u32;
            let binds = upto(info.fields.len());
            let value = match law {
                Law::Injective(k) if c == own.0 => m.out().var(binds - 1 - upto(k as usize)),
                Law::Injective(k) if con.sort == sort && itself(k) => {
                    let fields = (0..info.fields.len()).map(|k| m.out().var(binds - 1 - upto(k)));
                    let fields = Vec::from_iter(fields);
                    m.out().mk(Node::Con(ConId(c), &fields))
                }
                _ if c == own.0 => m.shift(self.s.graph[self.goal.sides[0]].term, depth + binds),
                _ => m.shift(self.s.graph[elsewhere].term, depth + binds),
            };
            shared.push(m.out().lams(binds, value));
        }
        let by_cases = Node::Elim(d, sort, levels, shared.len() as u32, indices.len() as u32);
        let by_cases = m.reference(by_cases);
        self.tc
            .app(by_cases, &[&shared[..], indices, &[body]].concat())
    }
}
