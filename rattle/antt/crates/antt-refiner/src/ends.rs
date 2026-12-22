// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which premises of the instances in scope can lead back to themselves (s4 §4.11a, K5).

use crate::keys::OWN;
use crate::look::PLAIN;
use crate::{Cx, El};
use antt_tree::looks::blindly;
use antt_tree::rows::{Implicit, Kernel};
use antt_tree::syntax::{Tm as Text, TmId};
use antt_tree::{Item, Place};
use antt_values::conv::{Conv, Reads};
use antt_values::hash::{Map, Set};
use antt_values::kept::{fact, of_item};
use antt_values::view::catch;
use antt_values::{BitSet, DefId, Held, Lenv, Limit, Node, Stopped, Val, View};
use std::cell::{Cell, OnceCell};
use std::collections::VecDeque;
use std::mem::take;
use std::ops::Range;
use std::rc::Rc;

/// A premise's type, the instance's end, its variable, and the level above all of them.
type Values = ([Val; 3], u32);

pub struct Premise {
    of: At,
    /// The instance is read alike by all groups. With the number of its premises.
    item: Option<(Item, DefId, usize)>,
    /// a question was not answered aside, and no other is put
    here: Cell<bool>,
    text: OnceCell<Values>,
    /// each goal that the instance fits says what it is
    said: OnceCell<bool>,
    shape: OnceCell<u32>,
    /// it is not said, and speaks of just what the instance's end does
    level: OnceCell<bool>,
    /// the heads of the instance's end, as far as they have been looked at
    seen: OnceCell<Option<u32>>,
}

/// The questions about the premises of an instance: two of all, and one of each.
const SAID: usize = 0;
const LEVEL: usize = 1;
const SHAPES: usize = 2;

/// In place of a set that takes more than a word.
const WIDE: u64 = u64::MAX;

type Asked<'a> = (Cx, &'a Premise, Place);

/// An instance, and the number of a premise.
type At = (TmId, u32);

#[derive(Default)]
pub struct State {
    /// by the names in scope, and the name
    premises: Map<(u32, TmId), Rc<[Premise]>>,
    /// Premises with the same keys are of one shape, which is the place of the first one's.
    shape_of: Map<Vec<u64>, u32>,
    /// by the names in scope, whether only level steps count, and a shape: the first of the shapes that lead to one another, and the
    /// names that may fill them
    rings: Map<(u32, bool, u32), (u32, Rc<Set<TmId>>)>,
    /// by the names in scope and a head: those that may meet it, by the heads of their first parts (0: none decides; 1: whichever)
    by_head: Map<(u32, [u64; 2]), Vec<TmId>>,
    /// by the names in scope, a shape and a name: [`El::names_on_the_way`]
    ways: Map<(u32, u32, TmId), Vec<TmId>>,
    /// [`El::others_of`]
    others: Map<u64, BitSet>,
    /// the heads of which the finding under way has asked that
    asked: Option<Vec<u64>>,
    pub reach: antt_values::Reach,
    /// what binds dimensions, with what stands under them
    pub lines: Map<Val, Val>,
}

impl El<'_, '_> {
    /// The variable is an argument of a record or data type, with nothing but type formers above it.
    fn is_said_in(&mut self, form: Val, x: Val, seen: &mut Set<Val>) -> bool {
        self.m.deeper();
        let parts = match self.m.view(form) {
            View::Data(.., args) | View::Record(.., args) => args.to_vec(),
            View::Pi(..) | View::RecTy(..) => self.under_former([OWN - 1, 0], form),
            _ => return form == x,
        };
        parts.contains(&x)
            || parts.into_iter().any(|it| {
                seen.insert(it) && self.m.reach(it, &mut self.ends.reach) > self.m.aux(x) && {
                    let it = self.key_at(it, false).1;
                    self.is_said_in(it, x, seen)
                }
            })
    }

    /// The places in `⦃ ⦄` of the record, data type or definition that this head names.
    pub fn others_of(&mut self, head: u64) -> &BitSet {
        self.ends.asked.iter_mut().for_each(|it| it.push(head));
        if !self.ends.others.contains_key(&head) {
            let row = self.item_of(head).and_then(|of| self.sees.row_of(of));
            let places = row.map_or(&[][..], |g| &self.sees.row(g).telescope[..]);
            let other = |&k: &usize| matches!(&places[k], Some(it) if it.instance);
            (self.ends.others).insert(head, (0..places.len()).filter(other).collect());
        }
        &self.ends.others[&head]
    }

    /// What `find` makes of the premises of an instance that is read alike by all groups. It is question number `which`.
    fn of_premises(
        &mut self,
        (cx, it, at): Asked,
        which: usize,
        find: impl Fn(&mut Self, &[Values]) -> Vec<u64> + Copy,
    ) -> Option<Range<usize>> {
        let (g, d, all) = it.item.filter(|_| !it.here.get())?;
        let mut aside = |lasts: bool| {
            let find = |el: &mut Self, held| el.found_aside((g, d, held), find);
            let question = fact(g.0, which, if lasts { SHAPES + all } else { 0 })?;
            let [from, to] = of_item(self, |el| el.m, (question, d, cx.k.held()), find)?;
            let to = to as usize - 1;
            let looked = to - 2 * self.m.of_items.keys[to] as usize;
            let same = (looked..to).step_by(2).all(|k| {
                let [head, places] = [k, k + 1].map(|k| self.m.of_items.keys[k]);
                self.others_of(head).as_word().unwrap_or(WIDE) == places
            });
            Some(same.then_some(from as usize..looked))
        };
        // (another group may have seen other rows)
        let found = aside(true).and_then(|it| it.or_else(|| aside(false)?));
        let found = found.filter(|it| !it.is_empty());
        if found.is_none() {
            (self.premises_of(cx, it.of.0, at).iter()).for_each(|it| it.here.set(true));
        }
        found
    }

    /// Whether it is said, or level. Of an instance that is read alike this is found for all premises at once.
    fn is_so(&mut self, it: Asked, which: usize) -> bool {
        let known = [&it.1.said, &it.1.level][which];
        if let Some(&known) = known.get() {
            return known;
        }
        let each = |el: &mut Self, all: &[Values]| {
            let each = |&it| match el.is_said_by(it) {
                true => 1 << SAID,
                false => u64::from(which == LEVEL && el.is_level_by(it)) << LEVEL,
            };
            all.iter().map(each).collect()
        };
        if let Some(words) = self.of_premises(it, which, each) {
            let all = self.premises_of(it.0, it.1.of.0, it.2);
            for (other, &word) in all.iter().zip(&self.m.of_items.keys[words]) {
                _ = other.said.set(word == 1 << SAID);
                _ = (which == LEVEL).then(|| other.level.set(word == 1 << LEVEL));
            }
        }
        if known.get().is_none() {
            let values = self.values_of(it);
            let said = *it.1.said.get_or_init(|| self.is_said_by(values));
            _ = known.set(which == LEVEL && !said && self.is_level_by(values));
        }
        known.get() == Some(&true)
    }

    fn values_of(&mut self, (cx, it, at): Asked) -> Values {
        if it.text.get().is_none() {
            let read = self.premises_read(cx, it.of.0, at);
            let all = self.premises_of(cx, it.of.0, at);
            all.iter().zip(read).for_each(|it| _ = it.0.text.set(it.1));
        }
        *it.text.get().expect("a premise as it is written")
    }

    /// Nothing, if it is too dear or a row is too wide. With the heads whose rows it has looked at, each with what they show, and their number.
    fn found_aside(
        &mut self,
        (g, d, held): (Item, DefId, Held),
        find: impl Fn(&mut Self, &[Values]) -> Vec<u64>,
    ) -> [u64; 2] {
        let (reach, row) = (take(&mut self.ends.reach), self.looks.row(g));
        self.ends.asked = Some(Vec::new());
        let found = catch(
            self,
            |el| el.m,
            |el| {
                let levels = vec![el.m.level_nat(0); row.level_names.len()];
                let (ty, levels) = (el.m.type_text(d), el.m.levels(&levels));
                let ty = el.m.closed(Lenv::new(levels, held), ty);
                let places = (row.telescope.iter()).map(|it| matches!(it, Some(it) if it.instance));
                let all = el.premises_in(ty, places.collect());
                blindly(el, |el| &mut el.looks, |el| find(el, &all))
            },
        );
        self.ends.reach = reach;
        let mut asked = self.ends.asked.take().unwrap_or_default();
        let mut words = found.unwrap_or_else(|stopped| match stopped {
            Stopped::Limit(Limit::Steps) => Vec::new(),
            _ => stopped.go_on(),
        });
        asked.sort_unstable();
        asked.dedup();
        let shown = |head| [head, self.ends.others[&head].as_word().unwrap_or(WIDE)];
        if asked.iter().any(|&it| shown(it)[1] == WIDE) {
            words.clear();
        }
        words.extend(asked.iter().flat_map(|&it| shown(it)));
        words.push(asked.len() as u64);
        let from = self.m.of_items.keys.len();
        self.m.of_items.keys.extend(words);
        [from, self.m.of_items.keys.len()].map(|n| n as u64)
    }

    fn is_said_by(&mut self, ([ty, end, x], own): Values) -> bool {
        self.is_said_in(end, x, &mut Set::default())
            && Conv::new(self.m).is_read(own, ty) != Reads::AtMostOne
    }

    fn is_level_by(&mut self, ([ty, end, _], own): Values) -> bool {
        // (the ends of their paths may be bound in a goal, or not)
        [OWN, own].into_iter().any(|bound| {
            let [end, its] = [end, ty].map(|it| self.statement(it, [bound, own]));
            self.speak_alike(own, [&end, &its])
        })
    }

    pub fn the_end_says(&mut self, it: Asked) -> bool {
        self.is_so(it, SAID)
    }

    /// If a use of the name passes nothing here, and its type as it is written binds all that it has in `⦃ ⦄`.
    fn read_alike(&mut self, name: TmId) -> Option<(Item, DefId, usize)> {
        let Text::Global(g, passes) = self.tree[name] else {
            return None;
        };
        let row = self.looks.row(g);
        let shared = row.shared_with(&self.looks.around().blocks);
        let (Kernel::Def(d) | Kernel::Sealed(d), (0, 0), true, Some(_)) = (
            row.kernel,
            shared.unwrap_or_default(),
            passes.steps.is_empty() && !PLAIN,
            self.looks.prim(),
        ) else {
            return None;
        };
        let premise = |it: &&Option<_>| matches!(it, Some(Implicit { instance: true, .. }));
        let (d, last) = (
            self.m.def_id(d),
            row.telescope.iter().rposition(|it| premise(&it)),
        );
        let mut ty = self.m.type_text(d);
        for _ in 0..last.map_or(0, |k| k + 1) {
            ty = match self.m.node(ty) {
                Node::Pi(dom, cod) if self.is_a_term(dom) => cod,
                _ => return None,
            };
        }
        Some((g, d, row.telescope.iter().filter(premise).count()))
    }

    /// The premises of a marked name, in order; none, if it cannot be read here.
    pub fn premises_of(&mut self, cx: Cx, name: TmId, at: Place) -> Rc<[Premise]> {
        let key = (self.names_for(name), name);
        if let Some(known) = self.ends.premises.get(&key) {
            return known.clone();
        }
        let item = self.read_alike(name);
        let all = match item {
            Some((.., all)) => vec![OnceCell::new(); all],
            None => Vec::from_iter(self.premises_read(cx, name, at).into_iter().map(Into::into)),
        };
        let found = Rc::from_iter(all.into_iter().zip(0..).map(|(text, k)| Premise {
            of: (name, k),
            item,
            here: Cell::new(false),
            text,
            said: OnceCell::new(),
            shape: OnceCell::new(),
            level: OnceCell::new(),
            seen: OnceCell::new(),
        }));
        self.ends.premises.insert(key, found.clone());
        found
    }

    fn premises_read(&mut self, cx: Cx, name: TmId, at: Place) -> Vec<Values> {
        let trial = self.begin_trial();
        let found = (self.type_of_a_candidate(cx, name, at)).map(|(ty, skeleton)| {
            let places = self
                .places(skeleton)
                .map(|it| it.is_some_and(|it| it.instance));
            self.premises_in(ty, places.collect())
        });
        self.drop_trial(trial)
            .does_not_count(crate::wait::Because::ItsNoAlone);
        found.unwrap_or_default()
    }

    /// `places`: which are in `⦃ ⦄`.
    fn premises_in(&mut self, mut ty: Val, places: Vec<bool>) -> Vec<Values> {
        let (mut own, mut all) = (OWN, Vec::new());
        loop {
            ty = self.m.force(ty);
            match self.m.view(ty) {
                View::Pi(dom, _) if self.is_a_term(dom) => {
                    let dom = self.m.pi_dom(ty);
                    let x = self.m.variable(own, dom).1;
                    if places.get((own - OWN) as usize) == Some(&true) {
                        all.push((x, dom));
                    }
                    (own, ty) = (own + 1, self.m.pi_cod(ty, x));
                }
                View::Sub(base, ..) => ty = base,
                _ => break,
            }
        }
        Vec::from_iter(all.into_iter().map(|(x, dom)| ([dom, ty, x], own)))
    }

    pub fn shape_of_premise(&mut self, it: Asked) -> u32 {
        *it.1.shape.get_or_init(|| {
            let k = it.1.of.1 as usize;
            let all = match self.of_premises(it, SHAPES + k, |el, all| el.all_keys(all[k].0[0])) {
                Some(words) => self.m.of_items.keys[words].to_vec(),
                None => {
                    let ty = self.values_of(it).0[0];
                    self.all_keys(ty)
                }
            };
            let known = self.ends.shape_of.get(&all).copied();
            known.unwrap_or_else(|| {
                let keys = self.lay_these(&all);
                *self.ends.shape_of.entry(all).or_insert(keys)
            })
        })
    }

    pub fn may_be_level(&mut self, cx: Cx, premise: At, at: Place) -> bool {
        let all = self.premises_of(cx, premise.0, at);
        (all.get(premise.1 as usize)).is_some_and(|it| self.is_so((cx, it, at), LEVEL))
    }

    /// The names that may fill a premise of this shape.
    fn may_fill(&mut self, cx: Cx, keys: u32, at: Place) -> Vec<TmId> {
        let (names, [head, first]) = (self.names_here(), self.heads(keys));
        if !self.ends.by_head.contains_key(&(names, [head, 1])) {
            // (nothing is kept of a reading that stops)
            let all = self.names_in_sight(cx, head, at).into_iter();
            let all = Vec::from_iter(all.map(|it| (it.1.map_or([0; 2], |k| self.heads(k)), it.0)));
            self.ends.by_head.insert((names, [head, 1]), Vec::new());
            for ([its, below], it) in all
                .into_iter()
                .filter(|it| [0, head].contains(&it.0[0]) || head == 0)
            {
                for key in [[head, 1], [head, if its == head { below } else { 0 }]] {
                    self.ends.by_head.entry((names, key)).or_default().push(it);
                }
            }
        }
        let near = match (head, first) {
            (0, _) | (_, 0) => vec![[head, 1]],
            _ => vec![[head, first], [head, 0]],
        };
        let of = |key| self.ends.by_head.get(&(names, key)).into_iter().flatten();
        let mut near = Vec::from_iter(near.into_iter().flat_map(of).copied());
        near.retain(|&name| self.is_filled_by(cx, keys, name, at));
        near
    }

    /// A premise of this shape leads to those of the name.
    pub fn is_filled_by(&mut self, cx: Cx, shape: u32, name: TmId, at: Place) -> bool {
        self.premises_of(cx, name, at).first().is_some_and(|it| {
            let keys = (it.item).and_then(|it| self.keys_of_item(it.0, cx.k.held()));
            if let Some(keys) = keys.filter(|&it| !self.shows_nothing(it)) {
                return !self.rows_apart(shape, keys);
            }
            let end = *it.seen.get_or_init(|| {
                let end = self.values_of((cx, it, at)).0[1];
                self.see_the_end(end)
            });
            !end.is_some_and(|end| self.apart(shape, end))
        })
    }

    /// Those with a premise in this ring of level steps.
    pub fn names_in_the_ring(&mut self, cx: Cx, ring: u32, at: Place) -> Vec<TmId> {
        let mut all = Vec::from_iter(self.names_in_sight(cx, 0, at).into_iter().map(|it| it.0));
        let names = self.ends.rings[&(self.names_here(), true, ring)].1.clone();
        all.retain(|&name| {
            names.contains(&name)
                && (0..self.premises_of(cx, name, at).len() as u32)
                    .any(|k| self.ring_of(cx, (name, k), true, at) == Some(ring))
        });
        all
    }

    /// Those on a shortest way from the premise to a premise that `to` may fill.
    pub fn names_on_the_way(&mut self, cx: Cx, from: At, to: TmId, at: Place) -> Vec<TmId> {
        let all = self.premises_of(cx, from.0, at);
        let first = self.shape_of_premise((cx, &all[from.1 as usize], at));
        let key = (self.names_here(), first, to);
        if let Some(known) = self.ends.ways.get(&key) {
            return known.clone();
        }
        let (mut met, mut work) = (Set::from_iter([first]), VecDeque::from([(first, vec![])]));
        while let Some((shape, way)) = work.pop_front() {
            let names = self.may_fill(cx, shape, at);
            self.m.meter.walk(names.len() as u64);
            if names.contains(&to) {
                return self.ends.ways.entry(key).or_insert(way).clone();
            }
            for name in names {
                for it in self.premises_of(cx, name, at).iter() {
                    let it = (cx, it, at);
                    let next = (!self.the_end_says(it)).then(|| self.shape_of_premise(it));
                    let next = next.filter(|&it| met.insert(it));
                    work.extend(next.map(|it| (it, [&way[..], &[name]].concat())));
                }
            }
        }
        Vec::new()
    }

    /// The number of its ring, if it leads back to itself. `level`: by level steps alone.
    pub fn ring_of(&mut self, cx: Cx, premise: At, level: bool, at: Place) -> Option<u32> {
        let shape = |el: &mut Self, it: &Premise| {
            let it = (cx, it, at);
            let step = match level {
                true => el.is_so(it, LEVEL),
                false => !el.is_so(it, SAID),
            };
            step.then(|| el.shape_of_premise(it))
        };
        let all = self.premises_of(cx, premise.0, at);
        let first = shape(self, all.get(premise.1 as usize)?)?;
        let key = |el: &Self, shape| (el.names_here(), level, shape);
        // Tarjan's walk: for each shape that is met, when, and the earliest that it leads back to
        let (mut met, mut open) = (Map::<u32, [u32; 2]>::default(), Vec::new());
        let (mut path, mut next) = (Vec::<(u32, Vec<u32>)>::new(), Some(first));
        while let Some(it) = next.take().or(path.last().map(|it| it.0)) {
            self.m.meter.walk(1);
            if self.ends.rings.contains_key(&key(self, it)) {
                continue;
            } else if !met.contains_key(&it) {
                met.insert(it, [met.len() as u32; 2]);
                let (names, mut after) = (self.may_fill(cx, it, at), Vec::new());
                for &name in &names {
                    let all = self.premises_of(cx, name, at);
                    after.extend(all.iter().filter_map(|it| shape(self, it)));
                }
                after.sort_unstable();
                after.dedup();
                open.push((it, names));
                path.push((it, after));
            } else if let Some(to) = path.last_mut().and_then(|it| it.1.pop()) {
                match met.get(&to).copied() {
                    _ if self.ends.rings.contains_key(&key(self, to)) => {}
                    Some([when, _]) => {
                        (met.get_mut(&it).into_iter()).for_each(|it| it[1] = it[1].min(when))
                    }
                    None => next = Some(to),
                }
            } else {
                let [when, back] = met[&it];
                path.pop();
                let above = path.last().and_then(|it| met.get_mut(&it.0));
                above.into_iter().for_each(|it| it[1] = it[1].min(back));
                if when == back {
                    let from = open.iter().rposition(|o| o.0 == it).expect("open");
                    let ring = open.split_off(from);
                    let names = Rc::new(Set::from_iter(ring.iter().flat_map(|it| it.1.clone())));
                    for (shape, _) in ring {
                        (self.ends.rings).insert(key(self, shape), (it, names.clone()));
                    }
                }
            }
        }
        let (ring, names) = &self.ends.rings[&key(self, first)];
        names.contains(&premise.0).then_some(*ring)
    }
}
