// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! One round of ↔ steps: from the outside in, through function types, products and congruences.

use super::carry::{self, By, Part, Step, Tail};
use super::congruence;
use crate::no::{self, Res};
use crate::rules::{Gives, Round, Rules};
use crate::simp::apply::{Instance, Place};
use crate::simp::once;
use crate::simp::rounds::{Fired, Refused};
use crate::tc::Tc;
use crate::walk::Way;
use antt_values::{Cx, Labels, Map, Name, Node, Scope, Set, Sort, Tm, Val, View};

/// What a round of ↔ steps gives.
pub struct Mapped {
    /// A checked function with its type ascribed: from what is left to what stood, or, `forward`, the other way.
    pub map: Tm,
    pub left: Val,
    pub fired: Vec<Fired>,
    /// what `Fired::around` points into
    pub ways: Vec<(Way, usize)>,
}

/// One round over the type `ty`. `None`: nothing was rewritten.
pub fn round(
    tc: &mut Tc,
    rules: &mut Rules,
    (cx, ty): (Cx, Val),
    forward: bool,
) -> Res<Option<Result<Mapped, Refused>>> {
    let mut walk = Walk {
        rules,
        steps: Vec::new(),
        quiet: Set::default(),
        seen: Map::default(),
        ways: Vec::new(),
        inside: usize::MAX,
        first: true,
    };
    let whole = walk.place(tc, cx, ty, Way::ROOT)?;
    let Some(k) = whole.filter(|_| !walk.rules.gave_up) else {
        return Ok(None);
    };
    let (map, step) = (carry::function(tc, &walk.steps, k, forward), &walk.steps[k]);
    let (left, typed) = (step.left, step.typed);
    let (fired, ways) = (carry::fired(walk.steps, k), walk.ways);
    let stood = tc.m.quote(cx, ty);
    let [from, to] = match forward {
        true => [stood, left],
        false => [left, stood],
    };
    let to = tc.m.shift(to, 1);
    let arrow = tc.m.out().pi(Name(0), from, to);
    if !typed {
        // (what stood is typed already)
        let refused = match tc.sort(cx, left) {
            Ok(_) => {
                let arrow = tc.m.eval_in(cx.env, arrow);
                let refused = tc.check(cx, map, arrow).is_err();
                refused.then_some(no::Part::Kernel(cx, map, arrow))
            }
            Err(_) => Some(no::Part::Kernel(cx, arrow, Val::NONE)),
        };
        if let Some(kernel) = refused {
            return Ok(Some(Err(Refused {
                by: once(fired.iter().map(|it| it.equation)),
                a_function: true,
                kernel,
            })));
        }
    }
    let (map, left) = (tc.mk(Node::The(arrow, map)), tc.m.eval_in(cx.env, left));
    Ok(Some(Ok(Mapped {
        map,
        left,
        fired,
        ways,
    })))
}

/// The function of a round applied to a term, written as a `let`, so that the kernel forms no function type and checks the term against
/// a stated type. `infers`: the result has to tell its type.
pub fn applied(tc: &mut Tc, map: Tm, term: Tm, infers: bool) -> Tm {
    let Node::The(arrow, f) = tc.m.node(map) else {
        unreachable!("the function of a round")
    };
    let Node::Pi(from, to) = tc.m.node(arrow) else {
        unreachable!("its type")
    };
    let mut body = match tc.m.node(f) {
        Node::Lam(_, body) => body,
        _ => {
            let (f, x) = (tc.m.shift(f, 1), tc.m.out().var(0));
            tc.app(f, &[x])
        }
    };
    if infers {
        body = tc.mk(Node::The(to, body));
    }
    let x = tc.m.name("x");
    tc.m.out().let_in(x, from, term, body)
}

pub struct Walk<'r> {
    pub rules: &'r mut Rules,
    pub steps: Vec<Step>,
    /// types in which nothing is rewritten, wherever they stand
    quiet: Set<Val>,
    /// what became of a type in a context
    seen: Map<(Val, Val), Part>,
    /// the way to each place that was entered, with the number of the place around it; and the number of the one in hand
    ways: Vec<(Way, usize)>,
    inside: usize,
    /// nothing has been rewritten yet
    first: bool,
}

impl Walk<'_> {
    /// What becomes of the type `ty` of `cx`.
    pub fn place(&mut self, tc: &mut Tc, cx: Cx, ty: Val, way: Way) -> Res<Part> {
        tc.m.deeper();
        if tc.steps() > self.rules.breaks_off_at() {
            self.rules.gives_up();
        }
        let folded = tc.fold(ty);
        if self.rules.gave_up || self.quiet.contains(&folded) {
            return Ok(None);
        }
        if let Some(&known) = self.seen.get(&(folded, cx.env.list)) {
            // (so that what lies around it does not count as quiet)
            self.rules.kept.asked += 1;
            return Ok(known);
        }
        let asked = (self.rules.kept.asked, tc.look_ups());
        let around = std::mem::replace(&mut self.inside, self.ways.len());
        self.ways.push((way, around));
        let came = self.anew(tc, cx, ty, way)?;
        self.inside = around;
        if came.is_none() && asked == (self.rules.kept.asked, tc.look_ups()) {
            self.quiet.insert(folded);
        } else {
            self.seen.insert((folded, cx.env.list), came);
        }
        Ok(came)
    }

    fn anew(&mut self, tc: &mut Tc, cx: Cx, ty: Val, way: Way) -> Res<Part> {
        let at = at(cx, ty);
        let may_fit = self.may_fit(tc, ty);
        if let Some(step) = self.by_a_lemma(tc, &may_fit, &at, way)? {
            return Ok(Some(step));
        }
        let head = tc.m.force(ty);
        match tc.m.view(head) {
            View::Pi(..) => self.arrow(tc, cx, ty, way),
            View::RecTy(labels, fields) => {
                let all = (tc.m.scope_of(head), fields);
                let flat = fields.len() > 2 && labels == tc.m.out().positions(fields.len());
                if flat && let Some(step) = self.tail(tc, (cx, ty), all, way)? {
                    return Ok(Some(step));
                }
                self.fields(tc, (cx, ty), labels, all, way)
            }
            _ => congruence::through(self, tc, &may_fit, &at, way),
        }
    }

    fn may_fit(&mut self, tc: &mut Tc, ty: Val) -> Vec<usize> {
        let heads = tc.heads(None, ty);
        (self.rules.has.equations).may_fit(tc, Round::Iff, (&heads, false), None)
    }

    /// By the first of these equations that applies and is no congruence.
    fn by_a_lemma(&mut self, tc: &mut Tc, all: &[usize], at: &Place, way: Way) -> Res<Part> {
        let equations = self.rules.has.equations.clone();
        for &n in all {
            if congruence::of(tc, &equations[n]).is_some() {
                continue;
            }
            let Some(by) = self.rules.tried_at(tc, n, at, self.first)? else {
                continue;
            };
            let left = match equations[n].gives {
                Gives::Proof => unit(tc, at),
                _ => Some(tc.m.quote(at.cx, by.to)),
            };
            if let Some(left) = left {
                return Ok(Some(self.made(n, at, way, (by, left), Vec::new())));
            }
        }
        Ok(None)
    }

    /// The step by an instance. `beneath`: the steps that a congruence takes in.
    pub fn made(
        &mut self,
        equation: usize,
        at: &Place,
        way: Way,
        (by, left): (Instance, Tm),
        beneath: Vec<usize>,
    ) -> usize {
        let (it, proof) = (&self.rules.has.equations[equation], by.proof);
        self.first = false;
        let (own, around) = self.ways[self.inside];
        let fired = Fired {
            equation,
            at: *at,
            way,
            around: if own == way { around } else { self.inside },
            by,
            put: Tm::default(),
            end: Tm::default(),
        };
        let by = By::Lemma {
            proof,
            pair: it.gives != Gives::Proof,
            turned: it.back,
            fired: fired.into(),
            beneath,
        };
        self.step((at.cx, at.v), left, by)
    }

    fn step(&mut self, (cx, stood): (Cx, Val), left: Tm, by: By) -> usize {
        let typed = |beneath: &[usize]| beneath.iter().all(|&k| self.steps[k].typed);
        let typed = matches!(&by, By::Lemma { pair: true, beneath, .. } if typed(beneath));
        self.steps.push(Step {
            cx,
            stood,
            left,
            by,
            typed,
        });
        self.steps.len() - 1
    }

    /// What is left of a part, or the part as it stands.
    fn left(&self, tc: &mut Tc, (part, cx, stood): (Part, Cx, Val)) -> Tm {
        part.map_or_else(|| tc.m.quote(cx, stood), |k| self.steps[k].left)
    }

    fn arrow(&mut self, tc: &mut Tc, cx: Cx, ty: Val, way: Way) -> Res<Part> {
        let Some((dom, pi)) = tc.term_pi(ty) else {
            return Ok(None);
        };
        let (inner, x) = tc.m.assume_so(cx, dom, true);
        let cod = tc.m.pi_cod(pi, x);
        let to = self.place(tc, inner, cod, way.further(1))?;
        let named = |tc: &Tc, t| tc.m.terms.mentions(t, 0, 1);
        // (a blank's text takes all the variables around it, though its solution may name none)
        let is_named = to.is_some_and(|k| named(tc, self.steps[k].left))
            || tc.mentions_its_variable(pi)
                && (!tc.m.terms.rooted(tc.m.text_in(pi)) || {
                    let written = tc.m.quote(inner, cod);
                    named(tc, written)
                });
        let from = match is_named {
            true => None,
            false => self.place(tc, cx, dom, way.further(0))?,
        };
        if from.is_none() && to.is_none() {
            return Ok(None);
        }
        let [a, b] = [(from, cx, dom), (to, inner, cod)].map(|it| self.left(tc, it));
        let name = tc.m.terms.binder(tc.m.text_in(pi));
        let left = tc.m.out().pi(name, a, b);
        Ok(Some(self.step((cx, ty), left, By::Arrow(name, from, to))))
    }

    /// A product's last fields as a pair, the longest run first, under the fields before them.
    fn tail(
        &mut self,
        tc: &mut Tc,
        (cx, ty): (Cx, Val),
        (mut scope, fields): (Scope, &[Tm]),
        way: Way,
    ) -> Res<Part> {
        let (mut inner, mut before, mut may_fit) = (cx, Vec::new(), None);
        for k in 0..fields.len() - 1 {
            let rest = match fields[k + 1..] {
                [last] => last,
                ref rest => record(tc, rest),
            };
            let pair = record(tc, &[fields[k], rest]);
            let pair = tc.m.eval_in(scope, pair);
            let all = may_fit.get_or_insert_with(|| self.may_fit(tc, pair));
            if all.is_empty() {
                break;
            }
            let way = if k == 0 { way } else { way.further(k as u32) };
            if let Some(tail) = self.by_a_lemma(tc, all, &at(inner, pair), way)? {
                let rest = (tail, self.steps[tail].left);
                let (left, by) = in_place_of_a_tail(tc, &before, fields.len(), rest);
                return Ok(Some(self.step((cx, ty), left, by)));
            }
            let its = tc.m.later_in(scope, fields[k]);
            before.push((inner, its));
            let x;
            (inner, x) = tc.m.assume_so(inner, its, true);
            scope = tc.m.push_on(scope, x);
        }
        Ok(None)
    }

    /// Each field that no later one names, as it stands or as it is left, from the last. If some field is named, all are bound, and serve
    /// as hypotheses.
    fn fields(
        &mut self,
        tc: &mut Tc,
        (cx, ty): (Cx, Val),
        labels: Labels,
        (mut scope, fields): (Scope, &[Tm]),
        way: Way,
    ) -> Res<Part> {
        let (named, mut inner) = (tc.m.named_later(fields), cx);
        let (binds, mut places) = (named.contains(&true), Vec::with_capacity(fields.len()));
        for &field in fields {
            let (its, mut x) = (tc.m.later_in(scope, field), Val::DEAD);
            places.push((inner, its));
            if binds {
                (inner, x) = tc.m.assume_so(inner, its, true);
            }
            scope = tc.m.push_on(scope, x);
        }
        let mut parts: Vec<Part> = vec![None; fields.len()];
        for k in (0..fields.len()).rev().filter(|&k| !named[k]) {
            let names = |(part, x): (&Part, u32)| {
                part.is_some_and(|it| tc.m.terms.mentions(self.steps[it].left, x, x + 1))
            };
            if !(binds && parts[k + 1..].iter().zip(0..).any(names)) {
                parts[k] = self.place(tc, places[k].0, places[k].1, way.further(k as u32))?;
            }
        }
        if parts.iter().all(Option::is_none) {
            return Ok(None);
        }
        let under_those_before = |((part, (at, stood)), depth): ((_, (Cx, _)), u32)| {
            let it = self.left(tc, (part, at, stood));
            tc.m.shift(it, depth - at.depth)
        };
        let all = parts.iter().copied().zip(places).zip(cx.depth..);
        let all = Vec::from_iter(all.map(under_those_before));
        let left = tc.mk(Node::RecTy(labels, &all));
        let by = By::Fields(labels, parts, binds);
        Ok(Some(self.step((cx, ty), left, by)))
    }
}

fn at(cx: Cx, v: Val) -> Place {
    Place {
        cx,
        v,
        ty: Val::NONE,
        part: None,
        inside: false,
    }
}

fn record(tc: &mut Tc, fields: &[Tm]) -> Tm {
    let labels = tc.m.out().positions(fields.len());
    tc.mk(Node::RecTy(labels, fields))
}

/// What is left of a product of `of` fields: `rest` behind the fields `before`. What three fields or more have become is spread out,
/// if it is written as a product.
fn in_place_of_a_tail(
    tc: &mut Tc,
    before: &[(Cx, Val)],
    of: usize,
    (step, rest): (usize, Tm),
) -> (Tm, By) {
    let from = before.len();
    let mut all = Vec::from_iter(before.iter().map(|it| tc.m.quote(it.0, it.1)));
    match tc.m.node(rest) {
        Node::RecTy(labels, fields @ [_, _, ..])
            if from > 0 && of - from > 2 && labels == tc.m.out().positions(fields.len()) =>
        {
            all.extend(fields)
        }
        _ => all.push(rest),
    }
    let left = if from == 0 { rest } else { record(tc, &all) };
    let tail = Tail {
        from,
        of,
        into: all.len() - from,
        step,
    };
    (left, By::Tail(tail))
}

/// `Unit` at the level of the place.
fn unit(tc: &mut Tc, at: &Place) -> Option<Tm> {
    let Sort::Kan(level) = tc.m.sort_of(at.cx.depth, at.v) else {
        return None;
    };
    let unit = tc.m.record_id(tc.looks.prim()?.unit);
    let levels = tc.m.levels(&[level]);
    Some(tc.m.reference(Node::Record(unit, levels)))
}
