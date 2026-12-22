// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A hypothesis at its arguments, as the call whose value it is: matches 11.8 read backward.

use super::calls::Step;
use super::clauses::bits;
use super::{Judge, K, V};
use crate::{Cx, El};
use antt_matches::sem::{Ask, Hint, Sem};
use antt_matches::state::{ColumnThen, NodeKind, NodeRecord, Nodes, Part, Present};
use antt_values::hash::{Map, Set};
use antt_values::{Binder, Kind, Machine, Name, Node, Tag, Tm, Val};

/// The hypothesis at arguments and the call, both under so many λs.
pub type Pair = ([Tm; 2], u32);

/// The function that is called, as the node keeps it.
struct Callee<'a> {
    level: u32,
    sort: u32,
    telescope: &'a [Present<K>],
    columns: &'a [ColumnThen<K>],
    equations: usize,
    component: Option<usize>,
}

impl Judge<'_, '_, '_> {
    /// Of each of these hypotheses, at `most` parts of an argument; the longest application comes first. `of`: the levels at which the
    /// function and its block stand in `cx`.
    pub fn as_calls(
        &mut self,
        cx: Cx,
        nodes: &Nodes<K>,
        of: (u32, &[u32]),
        hypotheses: &[u32],
        (most, short): (usize, bool),
    ) -> Vec<Pair> {
        let mut pairs = Vec::new();
        for node in &nodes.list {
            let (NodeKind::Ind(it) | NodeKind::Rec(it)) = &node.kind else {
                continue;
            };
            let callees = match &it.block {
                None => vec![Callee {
                    level: of.0,
                    sort: it.sort.1,
                    telescope: &node.telescope,
                    columns: &node.columns,
                    equations: it.indices.len(),
                    component: None,
                }],
                Some(block) => Vec::from_iter(block.iter().zip(of.1).map(|(it, &level)| Callee {
                    level,
                    sort: it.sort.1,
                    telescope: &it.telescope,
                    columns: &it.columns,
                    equations: it.indices.len(),
                    component: it.component,
                })),
            };
            let outer = std::mem::replace(&mut self.cx, cx);
            for (hypothesis, part) in self
                .smaller(nodes, node, hypotheses, most)
                .unwrap_or_default()
            {
                for callee in &callees {
                    let found =
                        self.scope(|j| j.its_calls(nodes, node, callee, hypothesis, (part, short)));
                    pairs.extend(found.unwrap_or_default());
                }
            }
            self.cx = outer;
        }
        pairs
    }

    /// The recursive parts of the node's argument, each with its type and after the hypothesis at it. A memo holds, for the r-th recursive
    /// field, its hypothesis at `2r` and the memo beneath it at `2r + 1`.
    fn smaller(
        &mut self,
        nodes: &Nodes<K>,
        node: &NodeRecord<K>,
        wanted: &[u32],
        most: usize,
    ) -> Ask<Vec<(Tm, [Val; 2])>> {
        let (mut all, mut todo) = (Vec::new(), Vec::new());
        let now = |j: &mut Self, part| {
            let row = node
                .telescope
                .iter()
                .find(|row| row.part == part)
                .expect("the node's own");
            let (value, ty) = row.held.read(j, &nodes.label.trail)?;
            Ok([value.val, ty.expect("a type").val])
        };
        for row in &node.telescope {
            let (of, list) = match row.part {
                Part::Hypothesis(k) => (Part::Field(k), &mut all),
                Part::Below => (Part::InHand, &mut todo),
                _ => continue,
            };
            let h = now(self, row.part)?[0];
            if h.tag() == Tag::Var && wanted.contains(&self.el.m.aux(h)) {
                list.push((
                    self.el.mk(Node::Var(self.cx.index(self.el.m.aux(h)))),
                    now(self, of)?,
                ));
            }
        }
        while let Some((memo, [whole, ty])) = todo.pop() {
            let (whole, ty) = (self.head(whole)?, self.head(ty)?);
            let Some((c, fields)) = self.el.m.as_con(whole).filter(|_| whole.tag() == Tag::Con)
            else {
                continue;
            };
            let (fields, recs) = (
                self.fields_at(c, ty, &fields.to_vec()),
                &self.el.m.con_of(c).3.recs,
            );
            for (r, k) in (0..recs.len()).filter(|&k| recs[k].is_some()).enumerate() {
                let (part, here) = (
                    [fields[k].value.val, fields[k].ty.val],
                    self.el.component(memo, 2 * r),
                );
                all.extend((all.len() < most).then_some((here, part)));
                if all.len() < most && recs[k].as_ref().is_some_and(|it| it.doms == 0) {
                    todo.push((self.el.component(memo, 2 * r + 1), part));
                }
            }
        }
        Ok(all)
    }

    /// With a variable for each argument that a call may choose; if `short`, then with the last of them left off, one by one.
    fn its_calls(
        &mut self,
        nodes: &Nodes<K>,
        node: &NodeRecord<K>,
        callee: &Callee,
        hypothesis: Tm,
        ([mut part, ty], short): ([Val; 2], bool),
    ) -> Ask<Vec<Pair>> {
        // What stands on the hypothesis: values, a cube's by its first dimension; none: a component.
        let (from, mut on, mut names) =
            (self.cx.depth(), Vec::<(Option<Val>, _)>::new(), Vec::new());
        let mut sort = self.head(ty)?;
        while self.kind(sort) == Some(Kind::Pi) {
            let dom = self.el.m.pi_dom(sort);
            let x = self.binder(dom, Hint::Nothing).1.val;
            (part, sort) = (self.el.m.app(part, x), self.el.m.pi_cod(sort, x));
            sort = self.head(sort)?;
            on.push((Some(x), None));
            names.push(self.el.m.name("x"));
        }
        if self.el.m.part(sort, 1) != Val::nat(callee.sort.into()) {
            return Ok(Vec::new());
        }
        on.extend(callee.component.map(|_| (None, None)));
        let (mut theta, mut beyond) = (self.numbered(Vec::new()), Vec::new());
        // (the hypothesis takes a dimension of a goal that is no type as a path does, and the call as a function does)
        let brought = |row: &Present<K>| row.part == Part::BroughtIn;
        let lines = (callee.telescope.iter()).any(|row| brought(row) && row.cube.is_some());
        for row in callee.telescope {
            let past = lines && brought(row);
            let taken = past || matches!(row.part, Part::Reach | Part::After);
            let value: V = match row.part {
                Part::InHand => {
                    for _ in 0..callee.equations {
                        on.push((Some(self.refl_at(part.into(), part.into()).val), None));
                    }
                    part.into()
                }
                _ if past || taken && row.place.is_some() => {
                    names.push(self.bound(row.was).name);
                    let ty = row
                        .was_ty
                        .map_or(Val::INTERVAL, |ty| self.moved(ty.val, &theta));
                    self.binder(ty, Hint::Nothing).1
                }
                Part::Reach | Part::After | Part::Before | Part::Stays => {
                    let ours = node.telescope.iter().find(|it| it.was == row.was);
                    ours.unwrap_or(row).held.read(self, &nodes.label.trail)?.0
                }
                _ => continue,
            };
            on.extend(taken.then_some((Some(value.val), row.cube)));
            beyond.extend(past.then_some(value.val));
            theta = theta.and(row.was, value);
        }
        let (cx, mut more) = (self.cx, self.cx.depth() - from);
        let columns = Vec::from_iter(
            callee
                .columns
                .iter()
                .map(|it| self.moved(it.value.val, &theta))
                .chain(beyond),
        );
        let (f, ty) = (
            self.el.mk(Node::Var(cx.index(callee.level))),
            self.el.m.type_at(cx.k, callee.level),
        );
        let (el, mut served) = (&mut *self.el, Vec::new());
        let mut call = el.applied(cx, f, ty, &columns).0;
        let mut whole = el.m.shift(hypothesis, more);
        for step in on.chunk_by(|a, b| a.1.is_some() && a.1 == b.1) {
            served.push(whole);
            let values = Vec::from_iter(step.iter().filter_map(|it| Some(el.quote(cx, it.0?))));
            whole = match step[0] {
                (None, _) => el.component(whole, callee.component.expect("one")),
                (_, None) => el.m.out().app(whole, &values),
                _ => el.mk(Node::ExtApp(whole, &values)),
            };
        }
        let (mut pairs, all) = (vec![([whole, call], more)], more);
        while let (Node::App(_, [.., last]), Some(shorter)) = (el.m.node(whole), served.pop())
            && more > 0
            && short
            && el.m.terms.var(*last) == Some(all - more)
        {
            more -= 1;
            call = match el.m.node(call) {
                Node::App(f, [args @ .., last])
                    if !args.is_empty() && el.m.terms.var(*last) == Some(0) =>
                {
                    let rest = el.mk(Node::App(f, args));
                    el.outside_of(rest, [from + more + 1, from + more])
                }
                _ => None,
            }
            .unwrap_or_else(|| el.m.out().lam(names[more as usize], Binder::Term, call));
            whole = shorter;
            pairs.extend(
                el.outside_of(whole, [cx.depth(), from + more])
                    .map(|it| ([it, call], more)),
            );
        }
        for (both, more) in &mut pairs {
            *both = both.map(|t| el.m.out().lams(*more, t));
        }
        Ok(pairs)
    }
}

impl El<'_, '_> {
    /// How many components of this hypothesis the pairs take after so many steps.
    fn components_wanted(&self, head: Option<u32>, after: usize, pairs: &[Pair]) -> usize {
        let wants = |&([served, _], more): &Pair| {
            let (its, steps) =
                self.spine((0..more).fold(served, |t, _| self.m.terms.children(t)[0]));
            match steps.get(after) {
                Some(&Step::Field(f)) if self.m.terms.var(its) == Some(head? + more) => Some(f),
                _ => None,
            }
        };
        Set::from_iter(pairs.iter().filter_map(wants)).len()
    }

    fn component(&mut self, of: Tm, nth: usize) -> Tm {
        let label: Name = self.m.out().position(nth);
        self.mk(Node::Proj(of, label))
    }

    /// The term of the first depth at the second, if it names no variable between.
    fn outside_of(&mut self, t: Tm, [from, to]: [u32; 2]) -> Option<Tm> {
        let names = self.m.terms.mentions(t, 0, from - to);
        (self.m.moved_by(t, [from, to, to], &|_, _| None)).filter(|_| !names)
    }

    /// The term, which stands under `under` more variables than the pairs, with calls for these hypotheses (levels, at that depth). One
    /// that fits no pair stays.
    pub fn with_calls(
        &mut self,
        t: Tm,
        under: u32,
        pairs: &[Pair],
        these: (&[u32], u32),
        done: &mut Map<(Tm, u32), Tm>,
    ) -> Tm {
        if self.m.terms.mask(t) & bits(these.0, these.1 + under) == 0 {
            return t;
        }
        if let Some(&known) = done.get(&(t, under)) {
            return known;
        }
        self.m.deeper();
        let (head, steps) = self.spine(t);
        let head = self.m.terms.var(head).and_then(|x| x.checked_sub(under));
        let head = head.filter(|x| these.0.contains(&(these.1 - 1 - x)));
        let fits = pairs.iter().find_map(|&([served, call], more)| {
            let (head, beneath) = (head?, |t| (0..more).fold(t, |t, _| self.m.terms.children(t)[0]));
            let (its, wanted) = self.spine(beneath(served));
            // (the last variables may be left out)
            let short = wanted.len().saturating_sub(steps.len());
            let last = |(step, x): (&Step, u32)| matches!(*step, Step::Arg(a) if self.m.terms.var(a) == Some(x));
            (self.m.terms.var(its) == Some(head + more) && wanted.iter().rev().zip(0..).take(short).all(last))
                .then_some(())?;
            let mut args = vec![t; more as usize];
            for both in wanted.iter().zip(&steps) {
                let (these, given) = match both {
                    (Step::Arg(a), Step::Arg(b)) => {
                        (std::slice::from_ref(a), std::slice::from_ref(b))
                    }
                    (Step::Dims(a), Step::Dims(b)) => (*a, *b),
                    (Step::Field(a), Step::Field(b)) if a == b => continue,
                    _ => return None,
                };
                for (x, &to) in these.iter().zip(given) {
                    match self.m.terms.var(*x) {
                        Some(x) if x < more => args[x as usize] = to,
                        Some(x) => (self.m.terms.var(to) == Some(x - more + under)).then_some(())?,
                        None => (*x == to).then_some(())?,
                    }
                }
            }
            Some((beneath(call), args, wanted.len() - short, short as u32))
        });
        let new = match fits {
            Some((call, args, taken, short)) => {
                let (depth, all) = (these.1, args.len() as u32);
                let put = |_: &mut Machine, l: u32| Some(args[(depth + all - 1 - l) as usize]);
                let call = self.m.out().lams(short, call);
                let call = self
                    .m
                    .moved_by(call, [depth + all - short, depth + under, depth], &put);
                let call = call.expect("a variable of the term was given no value");
                let whole = self.stepped(call, &steps[taken..]);
                self.with_calls(whole, under, pairs, these, done)
            }
            // (what a block's functions give together is the tuple of their calls)
            None if let parts @ 1.. = self.components_wanted(head, steps.len(), pairs) => {
                let parts = Vec::from_iter((0..parts).map(|k| self.component(t, k)));
                let labels = self.positions(parts.len());
                let whole = self.mk(Node::Rec(labels, &parts));
                self.with_calls(whole, under, pairs, these, done)
            }
            None if self.m.terms.var(t).is_some() => t,
            None => {
                let kids = self
                    .m
                    .terms
                    .kids(t)
                    .map(|(kid, k)| self.with_calls(kid, under + k, pairs, these, done));
                let kids = Vec::from_iter(kids);
                self.m.out().remake(t, &kids)
            }
        };
        done.insert((t, under), new);
        new
    }
}
