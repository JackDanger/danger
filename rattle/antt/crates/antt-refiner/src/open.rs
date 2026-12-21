// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What terms and values name: variables, for the support of a stand-in; blanks, for what is left open beside a hole.

use crate::unify::{Pair, Problem};
use crate::wait::{Mark, On, Role};
use crate::{El, Named};
use antt_tree::finding::BlankOrigin;
use antt_tree::syntax::Origin;
use antt_values::{BlankId, Entry, FIRST_BLANK, Level, Map, Node, Ren, Set, Tm, Val, View, Way};

impl El<'_, '_> {
    /// Marks the levels that a term of this depth names. An open blank names what it may read.
    pub fn name_levels(&mut self, t: Tm, depth: u32, named: &mut [bool]) {
        let (mut work, mut seen) = (vec![(t, 0)], Set::default());
        while let Some((t, under)) = work.pop() {
            if self.m.terms.loose(t) <= under || !seen.insert((t, under)) {
                continue;
            }
            self.m.meter.walk(1);
            match self.m.node(t) {
                Node::Var(x) => named[(depth + under - 1 - x) as usize] = true,
                Node::Blank(id) if self.m.solution(id).is_some() => {
                    let (place, its) = (self.m.place(t), self.m.support(id, true));
                    (its.iter().filter(|&&k| k < place.shared.min(depth)))
                        .for_each(|&k| named[k as usize] = true);
                    let read = |x: &(u32, Tm)| its.binary_search(&x.0).is_ok();
                    work.extend(place.terms().filter(read).map(|x| (x.1, under)));
                }
                Node::Blank(id) => {
                    let place = self.m.place(t);
                    let own = self.m.row(id).cx;
                    let read = |k: &u32| {
                        self.m.row(id).dead().binary_search(k).is_err()
                            && (*k >= own.depth || self.m.entry_at(own, *k) != Entry::Dead)
                    };
                    (0..place.shared.min(depth))
                        .filter(read)
                        .for_each(|k| named[k as usize] = true);
                    work.extend(place.terms().filter(|x| read(&x.0)).map(|x| (x.1, under)));
                }
                _ => work.extend(self.m.terms.kids(t).map(|(c, more)| (c, under + more))),
            }
        }
    }

    /// A term that waits in this type for a hole hangs on no variable that it does not name.
    pub fn narrow_what_waits(&mut self, ty: Val) {
        let mut open = Vec::new();
        if self.sketch {
            self.open_in_value(ty, &mut open);
        }
        for on in open {
            if let On::Blank(b) = on
                && self.role(b) == Role::StandIn
            {
                self.narrow(b);
            }
        }
    }

    /// From now on the stand-in ranges over what its term, its type and their types name, and the cube. `false`: that is all it did.
    pub fn narrow(&mut self, g: BlankId) -> bool {
        let Some(t) = self
            .behind(g)
            .filter(|_| !self.m.is_frozen(g) && self.first_narrowing(g))
        else {
            return false;
        };
        let (k, ty) = (self.m.row(g).cx, self.m.row(g).ty);
        let mut named = vec![false; k.depth as usize];
        // (a type needs no let: it can be written with the let's value)
        let mut bare = k;
        bare.lets = Val::NONE;
        let t = self.m.zonk(k, t);
        let (t, mut inner) = (self.m.without_lets(k, t), Vec::new());
        self.m.open_blanks_of(t, &mut inner);
        self.m.deeper();
        inner.into_iter().for_each(|it| _ = self.narrow(it));
        for t in [t, self.m.quote(bare, ty)] {
            self.name_levels(t, k.depth, &mut named);
        }
        let mut dead = Vec::new();
        for l in self.m.bound_from(k, 0).into_iter().rev() {
            match self.m.entry_at(k, l) {
                Entry::Var if named[l as usize] => {
                    let ty = self.m.quote(bare, self.m.type_at(k, l));
                    self.name_levels(ty, k.depth, &mut named);
                }
                Entry::Var => dead.push(l),
                _ => {}
            }
        }
        dead.reverse();
        if !dead.is_empty() {
            self.m.prune(g, &dead);
            self.m.is_short_of(g, &dead);
        }
        !dead.is_empty()
    }

    pub fn open_of_level(&mut self, l: Level, found: &mut Vec<On>) {
        let l = self.m.solved_level(l);
        let open = self.m.terms.level_pairs(l).filter(|x| x.0 >= FIRST_BLANK);
        found.extend(open.map(|x| On::Level(x.0)));
    }

    /// All the open blanks and levels in a term.
    pub fn all_open(&mut self, t: Tm, found: &mut Vec<On>) {
        let mut all = Vec::new();
        self.m.every_open_in_term(t, &mut Set::default(), &mut all);
        found.extend(
            all.into_iter()
                .map(|it| it.map_or_else(On::Level, On::Blank)),
        );
    }

    /// All the open blanks and levels in a value.
    pub fn open_in_value(&mut self, v: Val, found: &mut Vec<On>) {
        let mut all = Vec::new();
        self.m.every_open(v, &mut Set::default(), &mut all);
        found.extend(
            all.into_iter()
                .map(|it| it.map_or_else(On::Level, On::Blank)),
        );
    }

    /// The term names the blank, or will when the terms that wait in it are let through.
    pub fn leads_to(&mut self, t: Tm, b: BlankId) -> bool {
        let (mut work, mut seen, mut met) = (vec![t], Set::default(), Set::default());
        while let Some(t) = work.pop() {
            let mut named = Vec::new();
            self.m.every_open_in_term(t, &mut seen, &mut named);
            let new = named.into_iter().flatten().filter(|&g| met.insert(g));
            work.extend(new.filter_map(|g| self.behind(g)));
        }
        met.contains(&b)
    }

    pub fn is_left_to_a_hole(&mut self, on: On) -> bool {
        let (cause, theirs) = (self.cause_of(on), |el: &mut Self| {
            el.belonging_to_holes(Mark::default())
        });
        self.hangs_on_a_hole(on) || theirs(self).iter().any(|it| it.0 == cause)
    }

    /// The side of a comparison with all but its calls computed.
    fn computed_side(&mut self, v: Val, depth: u32) -> Option<Tm> {
        let mut whole = Ren::own(self.empty_cx().k);
        (whole.prefix, whole.src, whole.dst) = (depth, depth, depth);
        (whole.way, whole.stamp) = (Way::Normal, self.m.stamp());
        self.m.read(&whole, v).ok()
    }

    /// What text in the place of a hole may decide, each with that hole (s5 §5.7).
    pub fn belonging_to_holes(&mut self, since: Mark) -> Vec<(On, BlankId)> {
        let blanks = (since.blanks..self.mark().blanks).map(BlankId);
        let holes = blanks.filter(|&b| self.is_open(b) && self.role(b) == Role::Hole);
        let holes = Vec::from_iter(holes);
        let (mut found, mut seen, mut held, mut read) =
            <(Vec<_>, Set<_>, Set<_>, Set<_>)>::default();
        // what stands in a goal is that hole's, whichever other reaches it first
        let (mut in_goals, mut owner) = (Set::default(), Map::default());
        for &h in &holes {
            let mut new = Vec::new();
            self.m.every_open(self.m.row(h).ty, &mut in_goals, &mut new);
            for on in new
                .into_iter()
                .map(|it| it.map_or_else(On::Level, On::Blank))
            {
                owner.entry(on).or_insert(h);
            }
        }
        // a blank that stands for another, or at a place, has that type too
        let mut also: Map<_, Vec<_>> = Map::default();
        let solved = (since.blanks..self.mark().blanks).map(BlankId);
        let solved = solved.filter_map(|b| Some([self.m.solution(b)?, self.m.row(b).ty]));
        for [v, ty] in Vec::from_iter(solved.chain(self.told.found_at.iter().copied())) {
            let v = self.m.peek(v);
            if let (true, View::Blank(b, _)) = (v.stale(), self.m.view(v)) {
                also.entry(b).or_default().push(ty);
            }
        }
        // an omitted argument waits for the first hole that its type names
        let mut typed: Map<_, Vec<_>> = Map::default();
        for b in (since.blanks..self.mark().blanks).map(BlankId) {
            let omitted = matches!(self.origin(b).what, BlankOrigin::Implicit { .. });
            if omitted && self.is_open(b) && self.role(b) == Role::Free {
                let mut named = Vec::new();
                (self.m).every_open(self.m.row(b).ty, &mut Set::default(), &mut named);
                let mut named = named.into_iter().flatten();
                if let Some(h) = named.find(|&it| self.role(it) == Role::Hole) {
                    typed.entry(h).or_default().push(Ok(b));
                }
            }
        }
        let (mut entered, mut compared, mut computed) = <(Set<_>, Set<_>, Set<_>)>::default();
        for h in holes {
            let (k, mut values, mut new) = (self.m.row(h).cx, vec![self.m.row(h).ty], vec![Ok(h)]);
            new.extend(typed.remove(&h).into_iter().flatten());
            // (what an earlier hole has seen of the context is not looked at again)
            let cx = self.origin(h).cx;
            let mut l = k.depth;
            let first = |el: &Self, n| (el.m.types_of_the_first(k, n), el.m.cut(k.env.list, n));
            while l > 0 && !entered.contains(&first(self, l)) {
                l -= 1;
            }
            let rows = std::iter::successors(Some(cx.last_row()), |&r| Some(self.names.row(r).0));
            let (rows, mut met) = (
                rows.take_while(|&r| self.names.depth_at(r) > l),
                Set::default(),
            );
            let named = rows.filter_map(|r| match self.names.row(r) {
                (_, Some(x), Named::Level(l), name) => {
                    (self.tree[x].origin == Origin::Generated || met.insert(name)).then_some(l)
                }
                _ => None,
            });
            let (named, mut all_seen) = (Set::from_iter(named), true);
            for l in l..k.depth {
                match self.m.entry_at(k, l) {
                    Entry::Var => values.push(self.m.type_at(k, l)),
                    Entry::Let if named.contains(&l) => {
                        values.extend([self.m.type_at(k, l), self.m.value_at(k, l)])
                    }
                    Entry::Let => all_seen = false,
                    _ => {}
                }
                if all_seen {
                    entered.insert(first(self, l + 1));
                }
            }
            loop {
                (values.drain(..)).for_each(|v| self.m.every_open(v, &mut read, &mut new));
                let Some(it) = new.pop() else {
                    break;
                };
                let on = it.map_or_else(On::Level, On::Blank);
                if it.is_ok_and(|b| self.role(b) == Role::StandIn) || !seen.insert(on) {
                    continue;
                }
                found.push((on, owner.get(&on).copied().unwrap_or(h)));
                let Ok(b) = it else {
                    let stood = self.waiting_for(on).into_iter().filter_map(|it| it.1);
                    let looked_up = |&g: &_| self.is_open(g) && self.role(g) == Role::Instance;
                    new.extend(stood.filter(looked_up).map(Ok));
                    continue;
                };
                values.push(self.m.row(b).ty);
                values.extend(also.remove(&b).into_iter().flatten());
                // down the terms that wait for it: one counts where a value is compared with it
                let mut waited_for = vec![b];
                while let Some(x) = waited_for.pop() {
                    for (problem, stood) in self.waiting_for(On::Blank(x)) {
                        match problem {
                            Some(Problem::Pair(p)) => {
                                // (of a term that waits on a side, the type counts)
                                let mut sides = Vec::new();
                                for v in [p.a, p.b] {
                                    self.m.every_open(v, &mut compared, &mut sides);
                                }
                                let terms = (sides.into_iter().flatten())
                                    .filter(|&g| self.role(g) == Role::StandIn);
                                values.extend(terms.map(|g| self.m.row(g).ty));
                                let whole = crate::unify::as_it_was_asked(self, p);
                                // (two formers or constructors are their parts)
                                let sides = |p: Pair| [(p.a, p.depth), (p.b, p.depth)];
                                let unfolded = sides(whole).into_iter().filter(|it| it.0.waits());
                                let all = unfolded.chain(sides(p));
                                for (v, depth) in all.filter(|&it| computed.insert(it)) {
                                    match self.computed_side(v, depth) {
                                        Some(t) => {
                                            (self.m).every_open_in_term(t, &mut read, &mut new)
                                        }
                                        None => values.push(v),
                                    }
                                }
                                values.push(self.m.row(x).ty);
                                values.extend(self.built_behind(x).map(|it| it.val));
                            }
                            Some(Problem::Sort(of)) => values.push(self.m.row(of).ty),
                            None => {}
                        }
                        let stood = stood.filter(|&g| self.is_open(g) && held.insert(g));
                        new.extend(stood.filter(|&g| self.role(g) == Role::Instance).map(Ok));
                        waited_for.extend(stood);
                    }
                }
            }
        }
        found
    }
}
