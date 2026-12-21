// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What stands at a goal: the hypotheses, the terms at hand, and the rules that may fit.

use super::fit::Rule;
use super::proof::{By, Making, Proof};
use crate::added::*;
use crate::lemma::{Arg, Lemma, open_of};
use crate::matcher::{Binds, Costly, Frame, Heads, Last, Var, lasts_may_fit};
use crate::no::Res;
use crate::rules::{Fact, Rules};
use crate::tc::Tc;
use crate::written::How;
use antt_values::{Binder, Cx, Entry, Tag, Tm, Val, View};
use std::cell::OnceCell;
use std::ops::Range;
use std::rc::Rc;

/// The steps of one look at a fact that was made forward.
pub(super) const ONE_LOOK: u64 = 50_000;

#[derive(Clone, Copy)]
pub struct Hypothesis {
    pub var: Val,
    pub level: u32,
    pub ty: Val,
}

impl Hypothesis {
    pub(super) fn proof(&self) -> Proof {
        let (val, by) = (self.var, By::Variable(self.level));
        Proof { val, by }
    }
}

/// A search under way.
pub struct Seeker<'e, 'a, 'h> {
    pub tc: &'e mut Tc<'a, 'h>,
    pub rules: &'e mut Rules,
    /// where the present goal stands
    pub cx: Cx,
    /// in the order in which they were bound
    pub hypotheses: Vec<Hypothesis>,
    /// for the next fit alone: arguments that count where they have the type, and whose types tell levels
    pub proposed: Option<Vec<Option<Val>>>,
    /// the goal that was asked about last: how many arguments it takes, and what is left then
    beneath: (Val, usize, Val),
    pub(super) table: super::table::Table,
}

/// The type of a rule, with its arguments opened.
pub struct Laid {
    pub args: Vec<Arg>,
    pub open: Vec<Var>,
    pub end: Val,
    premise: OnceCell<Rc<[bool]>>,
    heads: OnceCell<Option<Heads>>,
}

/// The far end of a type: how many path types lie on the way through its arguments and families, and the former that is left.
/// `None`: an instance may have any. Declared types are numbered as `Tc::constant` numbers them.
#[derive(Clone, Copy, PartialEq)]
pub struct Ending(pub u32, pub Option<[u32; 3]>);

impl Ending {
    pub const RECORD: [u32; 3] = [4, 0, 0];
    pub const UNIVERSE: [u32; 3] = [5, 0, 0];
    const CONSTANT: u32 = 6;
    const VARIABLE: u32 = 7;
    const SHAPE: u32 = 8;

    /// False only if no instances of the two types end alike.
    pub fn may_agree(self, other: Ending) -> bool {
        let (fewer, more) = if self.0 <= other.0 {
            (self, other)
        } else {
            (other, self)
        };
        fewer.1.is_none() || fewer.0 == more.0 && more.1.is_none_or(|it| Some(it) == fewer.1)
    }
}

pub trait Formers {
    /// Variables below `depth` are fixed, so they count as formers.
    fn end_of(&mut self, ty: Val, depth: u32) -> Ending;
    /// False only if the formers show that the types do not convert: a look that spares the comparison.
    fn one_former(&mut self, a: Val, b: Val) -> bool;
}

/// What tells a type in head form from those with which it cannot convert. `None`: it may come to anything.
fn former(tc: &mut Tc, ty: Val, depth: u32) -> Option<[u32; 3]> {
    match tc.m.view(ty) {
        View::Data(d, sort, ..) => Some([0, d.0, sort]),
        View::Record(r, ..) => Some([2, r.0, 0]),
        View::RecTy(..) => Some(Ending::RECORD),
        View::Type(_) => Some(Ending::UNIVERSE),
        View::Pi(..) | View::Ext(..) => Some([Ending::SHAPE, tc.shape(ty).into(), 0]),
        _ if !ty.neutral() => None,
        _ => {
            let head = tc.head_of(ty);
            match tc.m.view(head) {
                View::Var(l) if l < depth => Some([Ending::VARIABLE, l, 0]),
                View::Rigid(d, ..) => Some([Ending::CONSTANT, d.0, 0]),
                _ => None,
            }
        }
    }
}

impl Formers for Tc<'_, '_> {
    fn end_of(&mut self, mut ty: Val, depth: u32) -> Ending {
        let mut paths = 0;
        loop {
            ty = self.open_some(ty, &[], usize::MAX).1;
            let pi = self.m.force(ty);
            if pi.tag() == Tag::Pi && self.m.pi_dom(pi) == Val::INTERVAL {
                let i = Val::dim(self.m.fresh(pi.flags()));
                ty = self.m.pi_cod(pi, i);
                continue;
            }
            let Some((.., family)) = self.ends(ty) else {
                break;
            };
            (ty, paths) = (family, paths + 1);
        }
        let ty = self.m.force(ty);
        // (what waits for a term or a dimension may come to anything at another instance)
        let waits = |it: &Frame| matches!(it, Frame::Elim(_) | Frame::ExtApp(_));
        let spine = ty.neutral().then(|| self.spine(ty)).flatten();
        if spine.is_some_and(|it| it.frames.iter().any(waits)) {
            return Ending(paths, None);
        }
        let shape = |it: &[u32; 3]| it[0] != Ending::SHAPE;
        Ending(paths, former(self, ty, depth).filter(shape))
    }

    fn one_former(&mut self, a: Val, b: Val) -> bool {
        let [a, b] = [a, b].map(|it| {
            let it = self.m.force(it);
            former(self, it, crate::tc::RIGID)
        });
        a.is_none() || b.is_none() || a == b
    }
}

/// The level of the variable that the lemma is, if the list names a hypothesis bare.
pub(super) fn bare(tc: &Tc, it: &Fact) -> Option<u32> {
    let Lemma::Term(t) = it.of.lemma else {
        return None;
    };
    let x = (tc.m.terms.var(t)).filter(|_| it.of.settled.iter().all(Option::is_none))?;
    Some(tc.cx.depth - 1 - x)
}

impl<'e, 'a, 'h> Seeker<'e, 'a, 'h> {
    /// The hypotheses are the call's, and then the variables by which `cx` extends its context.
    pub fn new(tc: &'e mut Tc<'a, 'h>, rules: &'e mut Rules, cx: Cx) -> Self {
        tc.needs_the_hypotheses();
        let since = (tc.cx.depth..cx.depth)
            .filter(|&l| matches!(tc.m.entry_at(cx, l), Entry::Var | Entry::Let));
        let levels = Vec::from_iter(tc.reach.iter().copied().chain(since));
        let typed = |level| {
            let (var, ty) = (tc.m.value_at(cx, level), tc.m.type_at(cx, level));
            (ty != Val::NONE && var != Val::DEAD).then_some(Hypothesis { var, level, ty })
        };
        Seeker {
            hypotheses: levels.into_iter().filter_map(typed).collect(),
            tc,
            rules,
            cx,
            proposed: None,
            beneath: (Val::NONE, 0, Val::NONE),
            table: Default::default(),
        }
    }

    pub fn converts(&mut self, a: Val, b: Val) -> bool {
        self.tc.m.conv_ty(self.cx.depth as usize, a, b)
    }

    /// For a match: nothing noted yet, and the search's settings.
    pub fn binds(&self) -> Binds {
        let mut it = Binds::default();
        it.by_normal_forms = self.rules.search.by_normal_forms;
        it.give_up_at = Some(self.rules.breaks_off_at());
        it
    }

    /// The type as a term, with calls folded and parts shared.
    pub fn written(&mut self, ty: Val) -> Tm {
        (self.rules.kept.written).of(self.tc, self.cx, (ty, Val::NONE), How::Folded)
    }

    /// Whether the search may go on. Past its share of steps it has broken off.
    pub(super) fn goes_on(&mut self) -> bool {
        if self.tc.steps() > self.rules.give_up_at {
            (self.rules.gave_up, self.rules.spent) = (true, true);
        }
        !self.rules.spent
    }

    /// How many of the givens are listed terms.
    pub(super) fn listed(&self) -> usize {
        (self.rules.search.listed).min(self.rules.has.givens.len())
    }

    /// [`Formers::one_former`] of an instance of the pattern. A native operation computes at numerals, and so do the cases that wait for it.
    pub(super) fn may_become(&mut self, pattern: Val, ty: Val) -> bool {
        let it = self.tc.m.force(pattern);
        let head = self.tc.m.is_eliminated(it).then(|| self.tc.head_of(it));
        head.is_some_and(|it| matches!(self.tc.m.view(it), View::Rigid(..)))
            || self.tc.one_former(pattern, ty)
    }

    /// Calls of one definition may convert with neither computed.
    fn called_alike(&mut self, a: Val, b: Val) -> bool {
        let [a, b] = [a, b].map(|it| self.tc.fold(it));
        let a = self.tc.called(a);
        a.is_some() && a == self.tc.called(b)
    }

    fn is_of_type(&mut self, ty: Val, goal: Val) -> bool {
        (!self.rules.search.may.strict || self.goes_on())
            && (self.called_alike(goal, ty) || self.tc.one_former(goal, ty))
            && self.converts(goal, ty)
    }

    /// A look at a given. One at a made fact is bounded: past that the fact is left out for good.
    pub(super) fn looks_at<T>(
        &mut self,
        k: usize,
        look: impl FnOnce(&mut Self) -> Option<T>,
    ) -> Option<T> {
        let beside = |at: usize| Some((at, self.rules.search.beside[at].made_by?));
        let Some((at, lemma)) = k.checked_sub(self.listed()).and_then(beside) else {
            return look(self);
        };
        if self.rules.search.beside[at].left_out.get() {
            return None;
        }
        let seen = self.one_look(lemma, look);
        self.rules.search.beside[at].left_out.set(seen.is_none());
        seen?
    }

    /// A look at what the lemma of this entry yields, if it takes no more than [`ONE_LOOK`].
    pub(super) fn one_look<T>(
        &mut self,
        lemma: usize,
        look: impl FnOnce(&mut Self) -> T,
    ) -> Option<T> {
        let (cx, met) = (self.cx, self.tc.met_a_bound);
        let seen = crate::tc::within(self, |seeker| seeker.tc, ONE_LOOK, look);
        (self.cx, self.tc.met_a_bound) = (cx, met);
        let first = &mut self.rules.search.left_out;
        *first = first.or(seen.is_none().then_some(lemma));
        seen
    }

    /// The first of these givens that has the type.
    pub(super) fn given(&mut self, among: Range<usize>, goal: Val) -> Option<(usize, Proof)> {
        let listed = self.listed();
        for k in among {
            if k >= listed && !self.goes_on() {
                return None;
            }
            let (val, ty) = (self.rules.has.givens[k].val, self.rules.has.givens[k].ty);
            let by = self.rules.search.origin(By::Given(k));
            let fits = |seeker: &mut Self| seeker.is_of_type(ty, goal).then_some(Proof { val, by });
            if let Some(it) = self.looks_at(k, fits) {
                return Some((k, it));
            }
        }
        None
    }

    /// A listed term of the type.
    pub(super) fn listed_term(&mut self, goal: Val) -> Option<Proof> {
        Some(self.given(0..self.listed(), goal)?.1)
    }

    pub(super) fn constant_path(&mut self, goal: Val) -> Option<Proof> {
        let path = self.tc.refl(self.cx, goal)?;
        Some(Proof::plain(self.tc.m.eval_in(self.cx.env, path)))
    }

    /// A listed term, the constant path or a hypothesis.
    pub fn closes(&mut self, goal: Val) -> Option<Proof> {
        let found = (self.listed_term(goal)).or_else(|| self.constant_path(goal));
        if found.is_some() {
            return found;
        }
        for k in (0..self.hypotheses.len()).rev() {
            let it = self.hypotheses[k];
            if self.is_of_type(it.ty, goal) {
                return Some(it.proof());
            }
        }
        None
    }

    /// Goes on in the context `inner`, whose last variable becomes a hypothesis.
    pub(super) fn goes_under(&mut self, inner: Cx) {
        let level = inner.depth - 1;
        let (var, ty) = (
            self.tc.m.value_at(inner, level),
            self.tc.m.type_at(inner, level),
        );
        self.hypotheses.push(Hypothesis { var, level, ty });
        self.cx = inner;
    }

    /// Back to `outer`, with the proof of `cod` as a function.
    pub(super) fn comes_out(
        &mut self,
        outer: Cx,
        (pi, cod): (Val, Val),
        inside: Option<Proof>,
    ) -> Option<Proof> {
        let inner = std::mem::replace(&mut self.cx, outer);
        self.hypotheses.pop();
        let (inside, m) = (inside?, &mut *self.tc.m);
        let (body, name) = (
            m.quote_at(inner, inside.val, cod),
            m.terms.binder(m.text_in(pi)),
        );
        let function = m.out().lam(name, Binder::Term, body);
        let val = m.eval_in(outer.env, function);
        Some(self.keep(val, Making::Under(inner, name, inside, cod)))
    }

    /// Only `search` and the side conditions ask what a proof has used.
    pub(super) fn keep(&mut self, val: Val, making: Making) -> Proof {
        let it = &mut self.rules.search;
        if it.searches && !it.own {
            return Proof::plain(val);
        }
        self.tc.m.holds_beside(size_of::<Making>());
        it.keep(val, making)
    }

    /// `inner` at what the function type comes to under its binder; its proof as a function.
    pub fn enters(
        &mut self,
        pi: Val,
        inner: impl FnOnce(&mut Self, Val) -> Res<Option<Val>>,
    ) -> Res<Option<Val>> {
        let (outer, dom) = (self.cx, self.tc.m.pi_dom(pi));
        let (under, x) = self.tc.m.assume(outer, dom);
        let cod = self.tc.m.pi_cod(pi, x);
        self.goes_under(under);
        let inside = inner(self, cod)?.map(Proof::plain);
        Ok(self.comes_out(outer, (pi, cod), inside).map(|it| it.val))
    }

    /// How many arguments the goal takes, and what it ends in.
    pub(super) fn beneath(&mut self, goal: Val) -> (usize, Val) {
        if self.beneath.0 != goal {
            let (args, end) = self.tc.open_some(goal, &[], usize::MAX);
            self.beneath = (goal, args.len(), end);
        }
        (self.beneath.1, self.beneath.2)
    }

    pub(super) fn laid_out(&mut self, ty: Val) -> Rc<Laid> {
        let lasts = !self.rules.under_a_face;
        if let Some(it) = self.rules.search.laid_out.get(&ty).filter(|_| lasts) {
            return it.clone();
        }
        let (args, end) = self.tc.open_some(ty, &[], usize::MAX);
        let it = Rc::new(Laid {
            open: open_of(&args),
            args,
            end,
            premise: OnceCell::new(),
            heads: OnceCell::new(),
        });
        (self.rules.search.laid_out).extend(lasts.then(|| (ty, it.clone())));
        it
    }

    /// Of each argument of the fact, whether it is a premise. Under a face that goes by its type outside.
    pub(super) fn premises_of(&mut self, it: &Fact) -> Rc<[bool]> {
        let outside = it.of.premise(self.tc);
        let all = it.of.args.len().max(outside.len());
        (0..all).map(|k| outside.get(k) == Some(&true)).collect()
    }

    /// Whether a rule that ends so may fit a goal that ends so. `whole`: the goal takes no argument, so the two are matched.
    fn may_fit(&mut self, rule: Option<&Heads>, goal: &Heads, whole: bool, brackets: bool) -> bool {
        let Some(rule) = rule else { return true };
        let stuck = matches!(rule.last, Last::NoPattern | Last::Eliminated);
        rule.defs.iter().any(|d| goal.defs.contains(d))
            || lasts_may_fit(rule.last, goal.last)
            || stuck && (!whole || self.rules.search.by_normal_forms)
            || rule.may_fit_late(self.tc, goal) && self.rules.reads_late()
            || rule.last == Last::UnderAProjection
                && (!whole || brackets && self.tc.is_still_paid(Costly::AtInstances))
    }

    /// Hypotheses and lemmas by rank, but for those that are seen not to fit. A side condition passes none over by heads.
    pub fn rules_for(&mut self, goal: Val) -> Vec<Rule> {
        let (takes, end) = self.beneath(goal);
        let (mut heads, mut rules) = (None, Vec::new());
        let mut may_fit = |seeker: &mut Self, rule: Option<&Heads>, brackets| {
            let sifts = seeker.rules.search.searches;
            let goal =
                heads.get_or_insert_with(|| sifts.then(|| seeker.tc.heads_within(None, end))?);
            (goal.as_ref()).is_none_or(|it| seeker.may_fit(rule, it, takes == 0, brackets))
        };
        for k in (0..self.hypotheses.len()).rev() {
            let Hypothesis { level, ty, .. } = self.hypotheses[k];
            if self.tc.m.force(ty).tag() != Tag::Pi {
                continue;
            }
            let laid = self.laid_out(ty);
            if laid.args.len() <= takes {
                continue;
            }
            let sifts = self.rules.search.searches;
            let read = || sifts.then(|| self.tc.heads_within(Some(&laid.open), laid.end))?;
            let its = laid.heads.get_or_init(read);
            if may_fit(self, its.as_ref(), false) {
                let read = || self.tc.premises(self.cx, ty, &[]).into();
                let premise = laid.premise.get_or_init(read).clone();
                rules.push(Rule::Hypothesis(level, ty, premise));
            }
        }
        let (facts, mut listed) = (self.rules.has.facts.clone(), Vec::new());
        (self.tc).spend((facts.len() + self.hypotheses.len()) as u64 / 8);
        for (n, it) in facts.iter().enumerate() {
            let once = !self.rules.search.keeps_the_listed
                && bare(self.tc, it).is_some_and(|l| self.hypotheses.iter().any(|h| h.level == l));
            if once || it.of.args.len() < takes {
                continue;
            }
            if !self.rules.search.searches && !self.may_become(it.proves, end) {
                continue;
            }
            let its = self.rules.search.searches.then(|| it.heads(self.tc));
            if may_fit(self, its.flatten(), it.of.in_brackets.contains(&true)) {
                let premises = self.premises_of(it).iter().filter(|it| **it).count();
                listed.push((premises, n));
            }
        }
        listed.sort();
        rules.extend(listed.into_iter().map(|it| Rule::Fact(it.1)));
        rules
    }
}
