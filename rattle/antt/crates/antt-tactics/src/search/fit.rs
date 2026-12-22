// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A rule at a goal: the goal tells arguments and levels, each is held to its type, and what is left are premises and unknowns.

use super::proof::{By, Head, Making, Proof};
use super::seeker::{Seeker, bare};
use crate::added::*;
use crate::lemma::{Arg, Lemma, argument_of, those_in_brackets};
use crate::matcher::{Binds, Frame, Key, LooksUp, Spine, Var, Vars, in_joins};
use crate::rules::{Copied, Fact};
use crate::tc::{RIGID, Tc};
use antt_values::{Cx, Level, Tm, Val, View};
use std::ops::Range;
use std::rc::Rc;

mod forward;
mod unknowns;
pub(super) use unknowns::{A_WAY, Settled};

/// A function that `hlevel` writes for one goal, its type, and for each argument whether it is a premise.
pub type Shaped = (Tm, Val, Rc<[bool]>);
/// A head that proves a goal at all the arguments of the telescope, and for each whether it is a premise.
pub(super) type Built = (Head, Val, Rc<[bool]>);

#[derive(Clone)]
pub enum Rule {
    /// a variable of function type: level, type, and for each argument whether it is a premise
    Hypothesis(u32, Val, Rc<[bool]>),
    /// a listed lemma, by its number among the facts
    Fact(usize),
    /// of `hlevel`; none, if the goal has no such shape
    Shape(Option<Shaped>),
    /// the constructor of a record type
    Record,
    /// of the constructor at both ends of a path
    Congruence,
    Rewriting,
}

/// A rule with what is known of its arguments.
#[derive(Clone)]
pub struct Instance {
    /// its place among the facts
    fact: Option<usize>,
    /// at the levels `shown`, with a parameter for each other
    head: Head,
    whole: Val,
    shown: Vec<(u32, Level)>,
    /// the levels that are unknowns
    open: Vec<u32>,
    /// of each argument, the level of the rigid variable that stands for it while it is open
    stands: Rc<[u32]>,
    premise: Rc<[bool]>,
    brackets: Rc<[bool]>,
    pub(super) filled: Vec<Option<Proof>>,
    /// what the goal tells and cannot be held to its type while an unknown is open
    waits: Vec<Option<Val>>,
    /// values that count for open arguments, where they have the type
    offered: Rc<[Option<Val>]>,
    /// the type of each argument, over what is filled and what stands for the rest
    pub(super) types: Vec<Val>,
    end: Val,
    /// the goal, until the end has been seen to convert with it
    owed: Option<Val>,
    /// a later type names an open premise, though nothing depends on it
    pub(super) named: bool,
    /// the premises before this place settle no unknown
    from: usize,
    /// those in `⦃ ⦄` before this place have been looked up
    looked_up: usize,
    /// the argument that [`Instance::fill`] fills
    pub(super) next: usize,
    /// the givens that serve with it
    pub(super) uses: Vec<usize>,
}

impl Instance {
    /// The proof of the premise that was handed out last.
    pub fn fill(&mut self, proof: Proof) {
        self.filled[self.next] = Some(proof);
    }

    /// Its end has been seen to convert with the goal.
    pub(super) fn ends_in_the_goal(&self) -> bool {
        self.owed.is_none()
    }

    /// Takes over what a copy has looked up for the premise that it has just handed out.
    pub(super) fn learns(&mut self, copy: &Instance) {
        for k in self.looked_up..copy.looked_up {
            if self.in_brackets(k) {
                self.filled[k] = copy.filled[k];
            }
        }
        self.looked_up = copy.looked_up;
    }

    /// The function that it applies, if no level of that is open.
    pub(super) fn function(&self) -> Option<Tm> {
        match self.head {
            Head::Function(it, _) if self.open.is_empty() => Some(it),
            _ => None,
        }
    }

    fn in_brackets(&self, k: usize) -> bool {
        self.brackets.get(k) == Some(&true)
    }

    fn is_unknown(&self, k: usize) -> bool {
        self.filled[k].is_none() && !self.premise[k]
    }

    pub(super) fn has_unknowns(&self) -> bool {
        !self.open.is_empty() || (0..self.filled.len()).any(|k| self.is_unknown(k))
    }
}

pub trait Records {
    /// Whether proofs of the fields, each found by itself, make a value of this record type.
    fn goes_by_fields(&mut self, cx: Cx, head: Val) -> bool;
}

impl Records for Tc<'_, '_> {
    fn goes_by_fields(&mut self, cx: Cx, head: Val) -> bool {
        super::shapes::goes_by_fields(self, cx, head)
    }
}

/// A rule's telescope at pattern levels, as far as it is applied.
struct Pattern<'r> {
    of: Option<&'r Copied>,
    args: &'r [Arg],
    open: &'r [Var],
    levels: &'r [u32],
}

impl Pattern<'_> {
    fn lacks(&self, b: &Binds, premise: &[bool]) -> bool {
        let settled = self.of.map_or(&[][..], |it| &it.settled_levels);
        let untold = |(arg, premise): (&Arg, &bool)| {
            !premise && arg.open().is_some_and(|it| b.of(it.key).is_none())
        };
        let known = |p: &u32| (b.levels.iter().chain(settled)).any(|it| it.0 == *p);
        self.args.iter().zip(premise).any(untold) || !self.levels.iter().all(known)
    }
}

fn level_of(arg: &Arg) -> u32 {
    match arg.open().map(|it| it.key) {
        Some(Key::Rigid(l)) => l,
        _ => 0,
    }
}

impl Seeker<'_, '_, '_> {
    /// The rule at the goal, if it fits.
    pub fn fits(&mut self, rule: &Rule, goal: Val) -> Option<Instance> {
        let proposed = self.proposed.take();
        match rule {
            Rule::Fact(n) => {
                let facts = self.rules.has.facts.clone();
                let (it, takes) = (&facts[*n], self.beneath(goal).0);
                let applied = it.of.args.len().checked_sub(takes)?;
                let pattern = Pattern {
                    of: Some(&it.of),
                    args: &it.of.args[..applied],
                    open: &it.of.open,
                    levels: &it.of.levels,
                };
                let premise = self.premises_of(it);
                let start = self.unfilled(Some(*n), it.of.whole, pattern.args, premise);
                let proposed = proposed.as_deref().unwrap_or_default();
                let fitted = self.matched(start, &pattern, (it.proves, goal, takes), proposed)?;
                it.fitted.set(true);
                self.rules.search.met.listed_twice |= bare(self.tc, it).is_some();
                Some(fitted)
            }
            Rule::Hypothesis(level, ty, premise) => {
                let (laid, takes) = (self.laid_out(*ty), self.beneath(goal).0);
                let pattern = Pattern {
                    of: None,
                    args: &laid.args[..laid.args.len().checked_sub(takes)?],
                    open: &laid.open,
                    levels: &[],
                };
                let mut start = self.unfilled(None, *ty, pattern.args, premise.clone());
                let listed = &self.rules.has.givens[..self.listed()];
                let given = listed.iter().position(|it| it.variable == Some(*level));
                start.head = Head::Function(self.tc.var(self.cx, *level), given);
                let fitted = self.matched(start, &pattern, (laid.end, goal, takes), &[])?;
                // (for `search` a term serves by standing in the proof)
                let all = (self.rules.has.facts.iter()).filter(|_| !self.rules.search.searches);
                (all.filter(|it| bare(self.tc, it) == Some(*level)))
                    .for_each(|it| it.fitted.set(true));
                Some(fitted)
            }
            Rule::Shape(made) => {
                let (term, ty, premise) = made.clone()?;
                let applied = premise.len().checked_sub(self.beneath(goal).0)?;
                let head = Head::Function(term, None);
                self.built((head, ty, premise[..applied].into()), Some(goal))
            }
            Rule::Record => {
                let head = self.tc.m.force(goal);
                let made = super::shapes::constructor(self.tc, self.cx, head)?;
                self.built(made, None)
            }
            Rule::Congruence => {
                let made = self.congruence(goal)?;
                self.built(made, None)
            }
            Rule::Rewriting => None,
        }
    }

    fn unfilled(
        &self,
        fact: Option<usize>,
        ty: Val,
        args: &[Arg],
        premise: Rc<[bool]>,
    ) -> Instance {
        let of = fact.map(|n| &self.rules.has.facts[n].of);
        Instance {
            fact,
            head: Head::Body(Tm(0)),
            whole: ty,
            shown: Vec::new(),
            open: Vec::new(),
            stands: args.iter().map(level_of).collect(),
            premise,
            brackets: of.map_or(Rc::default(), |it| it.in_brackets.clone()),
            filled: vec![None; args.len()],
            waits: vec![None; args.len()],
            offered: of.map_or(Rc::default(), |it| it.proposed[..].into()),
            types: Vec::new(),
            end: Val::NONE,
            owed: None,
            named: false,
            from: 0,
            looked_up: 0,
            next: 0,
            uses: of.map_or(Vec::new(), |it| it.settled_by.clone()),
        }
    }

    pub(super) fn built(
        &mut self,
        (head, ty, premise): Built,
        owed: Option<Val>,
    ) -> Option<Instance> {
        let first = self.tc.next_rigid();
        premise.iter().for_each(|_| _ = self.tc.rigid(Val::NONE));
        let mut it = self.unfilled(None, ty, &[], premise.clone());
        it.stands = (first..).take(premise.len()).collect();
        (it.head, it.filled) = (head, vec![None; premise.len()]);
        (it.waits, it.owed) = (vec![None; premise.len()], owed);
        self.lay(&mut it, &[], &[])?;
        self.may_keep(it)
    }

    /// Adds what the terms noted from `from` on tell through their types, while something is untold. False at a misfit.
    fn through_types(
        &mut self,
        vars: Vars,
        b: &mut Binds,
        Range {
            start: mut from,
            end,
        }: Range<usize>,
        lacks: impl Fn(&Binds) -> bool,
    ) -> bool {
        let (was, mut fits) = ((b.unread, b.numeral), true);
        b.in_a_type = true;
        while fits && from < b.terms.len().min(end) && lacks(b) {
            let (key, v) = b.terms[from];
            from += 1;
            let wanted = vars.terms.iter().find(|it| it.key == key).map(|it| it.ty);
            if let Some(both) = wanted.zip(self.tc.type_in(self.cx, v)) {
                fits = self.tc.instance(self.cx, vars, both, b);
            }
        }
        (b.in_a_type, b.numeral) = (false, was.1);
        b.unread |= was.0;
        fits
    }

    /// The rule, if `end` matches the goal; at a goal that `takes` arguments, what is left of the rule's type has to.
    fn matched(
        &mut self,
        mut it: Instance,
        pattern: &Pattern,
        (end, goal, takes): (Val, Val, usize),
        proposed: &[Option<Val>],
    ) -> Option<Instance> {
        let (cx, mut both) = (self.cx, (end, goal));
        if takes == 0 {
            // An end that is a variable of the rule's own would fit any goal, and so would one that is applied.
            let its = self.tc.m.force(end);
            let spine = self.tc.spine(its);
            let own = |it: &Spine| matches!(self.tc.m.view(it.head), View::Var(l) if l >= RIGID);
            let applied =
                |it: &Frame| matches!(it, Frame::App(_)) && !self.rules.search.by_normal_forms;
            if spine
                .filter(own)
                .is_some_and(|it| it.frames.iter().all(applied))
            {
                return None;
            }
        } else {
            both.0 = it.whole;
            for &arg in pattern.args {
                let (dom, pi) = self.tc.term_pi(both.0)?;
                let v = match arg {
                    Arg::Settled(v) => v,
                    _ => self.tc.m.var(level_of(&arg) as usize, dom),
                };
                both.0 = self.tc.m.pi_cod(pi, v);
            }
        }
        let state = &self.rules.search;
        let (own, mut b) = (state.own, self.binds());
        if state.by_normal_forms && takes > 1 {
            both = crate::hlevel::of_one_level(self.tc, cx, both.0, goal).unwrap_or(both);
        }
        let mut vars = Vars::new(pattern.open, pattern.levels, state.peels);
        vars.may_guess = own;
        let looked_up = state.looks_up.then_some(&it.brackets[..]);
        let looks = LooksUp {
            in_brackets: &those_in_brackets(pattern.args, looked_up.unwrap_or_default()),
            fired: Some(&self.rules.at_what_fired),
            late: self.rules.late.as_deref(),
            round: None,
        };
        looks
            .instance(self.tc, cx, vars, both, &mut b)
            .then_some(())?;
        let premise = it.premise.clone();
        let lacks = |b: &Binds| pattern.lacks(b, &premise);
        // (an argument on which nothing depends may be told so too)
        self.through_types(vars, &mut b, 0..usize::MAX, |_| true)
            .then_some(())?;
        let place = |key| argument_of(pattern.args, key);
        let settled = |arg: &Arg| match *arg {
            Arg::Settled(v) => Some(v),
            Arg::Open(_) => None,
        };
        let mut told = Vec::from_iter(pattern.args.iter().map(settled));
        let shown = b.terms.len();
        for (arg, &v) in pattern.args.iter().zip(proposed) {
            let untold = arg.open().filter(|it| b.of(it.key).is_none());
            b.terms.extend(untold.map(|it| it.key).zip(v));
        }
        let offered = shown..b.terms.len();
        if !offered.is_empty() {
            it.offered = proposed.into();
        }
        self.through_types(vars, &mut b, shown..usize::MAX, lacks)
            .then_some(())?;
        let (firm, mut read) = (b.terms.len(), Vec::new());
        let under = b.unread && lacks(&b);
        if under && self.rules.rounds.second {
            // (a part that does not fit there may compute away, so conversion decides)
            let (terms, levels, _) = self.tc.beneath(cx, vars, both, &b);
            let written = &mut self.rules.kept.written;
            let here = |&(_, v): &(Key, Val)| {
                !written.may_name(self.tc, v, cx.depth) || self.tc.reading(cx, v).is_some()
            };
            b.terms.extend(terms.into_iter().filter(here));
            b.levels.extend(levels);
            self.through_types(vars, &mut b, firm..usize::MAX, lacks)
                .then_some(())?;
            read = vec![None; told.len()];
        } else if under {
            self.rules.rounds.left_open = true;
            self.rules.rounds.may_differ(self.rules.rounds.trying);
        }
        for (n, &(key, v)) in b.terms.iter().enumerate() {
            if let Some(k) = place(key).filter(|_| !offered.contains(&n)) {
                let among = if n < firm { &mut told } else { &mut read };
                among[k] = Some(v);
            }
        }
        if let Some(of) = pattern.of {
            it.shown = if own && self.rules.rounds.second {
                let known = [&b.levels[..], &of.settled_levels].concat();
                in_joins(self.tc, &b.joins, &of.levels, known, true)
            } else {
                b.levels_at_last(self.tc, cx, of.whole, &of.levels, &of.settled_levels)
            };
            let shown = |p: &u32| it.shown.iter().any(|it| it.0 == *p);
            it.open = Vec::from_iter(of.levels.iter().copied().filter(|p| !shown(p)));
            if !it.open.is_empty() {
                // (a level that stays open has to be shown by the type of an untold argument)
                let mut showing = self.binds();
                showing.in_a_type = true;
                let untold = |var: &&Var| place(var.key).is_some() && b.of(var.key).is_none();
                for var in pattern.open.iter().filter(untold) {
                    self.tc.instance(cx, vars, (var.ty, var.ty), &mut showing);
                }
                showing.levels = showing.levels_at_last(self.tc, cx, of.whole, &it.open, &[]);
                showing.has_each_of(&it.open).then_some(())?;
            }
            self.at_its_levels(&mut it)?;
        }
        it.owed = Some(goal);
        self.lay(&mut it, &told, &read)?;
        if b.numeral && it.has_unknowns() && self.tc.names_a_rigid(it.end) {
            self.rules.search.met_a_numeral.set(true);
            // (what the end computes away is an unknown like any other)
            self.converts(it.end, goal).then_some(())?;
        }
        self.may_keep(it)
    }

    /// The head and its type at the levels that are shown.
    fn at_its_levels(&mut self, it: &mut Instance) -> Option<()> {
        let facts = self.rules.has.facts.clone();
        let of = &facts[it.fact?].of;
        let level = |&p: &u32| {
            let shown = it.shown.iter().find(|it| it.0 == p);
            shown.map_or_else(|| self.tc.m.level_param(p), |it| it.1)
        };
        let own = Vec::from_iter(of.levels.iter().map(level));
        let (term, ty) = self.lemma_at(&facts[it.fact?], &own)?;
        let is_it = |it: &crate::rules::Given| it.entry == Some(of.entry);
        let given = matches!(of.lemma, Lemma::Term(_)) && own.is_empty();
        let given = given.then(|| {
            self.rules.has.givens[..self.listed()]
                .iter()
                .position(is_it)
        });
        (it.head, it.whole) = (Head::Function(term, given.flatten()), ty);
        Some(())
    }

    /// `Tc::lemma_at`, paid for once.
    fn lemma_at(&mut self, it: &Fact, own: &[Level]) -> Option<(Tm, Val)> {
        let (cx, of) = (self.cx, &it.of);
        if own.is_empty() || self.rules.under_a_face {
            return self.tc.lemma_at(cx, of, own);
        }
        let key = (of.whole, self.tc.m.levels(own), cx.depth);
        let mut alike = self.rules.search.at_levels.get(&key).into_iter().flatten();
        if let Some(known) = alike.find(|it| it.0 == of.lemma) {
            return known.1;
        }
        let made = self.tc.lemma_at(cx, of, own).or_else(|| {
            // (the value of a constructor does not name its levels, so they may be too large to write)
            matches!(of.lemma, Lemma::Con(_)).then_some(())?;
            let levels = Vec::from_iter(of.levels.iter().copied().zip(own.iter().copied()));
            let ty = self.tc.written_in(cx, of.whole, &[], &[], &levels)?;
            Some((self.tc.lemma_term(&of.lemma, cx.depth, own), ty))
        });
        let alike = self.rules.search.at_levels.entry(key).or_default();
        alike.push((of.lemma.clone(), made));
        made
    }

    /// A rule with an unknown is passed over where none is allowed. Its end has to convert with the goal, whatever the unknowns are.
    fn may_keep(&mut self, mut it: Instance) -> Option<Instance> {
        let open = it.has_unknowns();
        if open && !self.rules.search.may.unknowns {
            self.rules.search.met.passed_over = true;
            return None;
        }
        if let Some(goal) = it.owed
            && it.waits.iter().all(Option::is_none)
        {
            self.converts(it.end, goal).then_some(())?;
            it.owed = None;
        }
        Some(it)
    }

    /// Whether the value has the type of argument `k`. If that names an open argument, it is read with a variable for each.
    fn holds(&mut self, it: &Instance, (k, behind): (usize, bool), v: Val) -> Option<bool> {
        let (mut cx, mut ty) = (self.cx, it.whole);
        if !behind && self.rules.under_a_face {
            return Some(self.tc.held(cx, v, it.types[k]));
        } else if !behind {
            // (what is noted has to hold wherever the call comes to later)
            let notes = cx.depth == self.tc.cx.depth && !it.filled[..k].iter().any(Option::is_none);
            let known = &mut self.rules.search.known;
            return Some(self.tc.held_in_turn(cx, (v, it.types[k]), known, notes));
        }
        for filled in &it.filled[..k] {
            let (dom, pi) = self.tc.term_pi(ty)?;
            let v = filled.map(|it| it.val).unwrap_or_else(|| {
                let x;
                (cx, x) = self.tc.m.assume(cx, dom);
                x
            });
            ty = self.tc.m.pi_cod(pi, v);
        }
        let dom = self.tc.term_pi(ty)?.0;
        Some(self.tc.held(cx, v, dom))
    }

    /// Goes along the telescope: holds what is `told` to its type, takes what was `read` under binders where it may, and notes the types.
    fn lay(&mut self, it: &mut Instance, told: &[Option<Val>], read: &[Option<Val>]) -> Option<()> {
        let (cx, mut ty) = (self.cx, it.whole);
        // whether an argument so far is open: any, an unknown, a premise outside brackets
        let (mut open, mut unknown, mut plain) = (false, !it.open.is_empty(), false);
        let mut looked_up = false;
        it.types.clear();
        it.named = false;
        for k in 0..it.filled.len() {
            let (dom, pi) = self.tc.term_pi(ty)?;
            it.types.push(dom);
            let noted = |among: &[Option<Val>]| among.get(k).copied().flatten();
            let closed = |tc: &mut Tc| !unknown && !(open && tc.names_a_rigid(dom));
            if it.filled[k].is_some() {
            } else if let Some(v) = noted(told).or(it.waits[k]) {
                let behind = open && self.tc.names_a_rigid(dom);
                let held = self.holds(it, (k, behind), v)?;
                (held || unknown && (behind || !it.open.is_empty())).then_some(())?;
                it.filled[k] = held.then_some(Proof::plain(v));
                it.waits[k] = (!held).then_some(v);
            } else if let Some(v) = noted(&it.offered)
                && let behind = (open && self.tc.names_a_rigid(dom))
                && self.holds(it, (k, behind), v)?
            {
                it.filled[k] = Some(Proof::plain(v));
            } else if !read.is_empty() {
                let listed = it.premise[k] && closed(self.tc);
                it.filled[k] = listed.then(|| self.listed_term(dom)).flatten();
                if let Some(v) = noted(read).filter(|_| it.filled[k].is_none()) {
                    let m = &self.tc.matcher;
                    let found = || !plain && m.instances.asked() && !open;
                    let may = !(open || looked_up) || !unknown && (found() || m.guesses.asked());
                    let guessed = m.guesses.on;
                    let taken = may
                        && (!open || self.tc.reading(cx, dom).is_some())
                        && self.tc.is_of(cx, v, dom)
                        && !(guessed && self.is_a_statement(v, dom));
                    it.filled[k] = taken.then_some(Proof::plain(v));
                }
            }
            if it.filled[k].is_none() && it.waits[k].is_none() && it.in_brackets(k) {
                let premise = it.premise[k];
                // (a premise is looked up in its turn, unless it stands in the way of what was read)
                let in_the_way = !read.is_empty() && self.tc.matcher.instances.on;
                let may = if premise {
                    in_the_way
                } else {
                    !self.rules.search.may.unknowns
                };
                looked_up |= premise && may;
                let second = self.rules.rounds.second && self.rules.search.own;
                let behind = |tc: &Tc| open && !premise && !(second && tc.matcher.guesses.asked());
                if may && closed(self.tc) && !behind(self.tc) {
                    self.rules.search.met.passed_over |= !premise;
                    it.filled[k] = self.instance_of(dom);
                }
            }
            let v = match it.filled[k] {
                Some(it) => it.val,
                // (nothing stands for an argument that the list has settled)
                None if it.stands[k] < RIGID => return None,
                None => {
                    (open, unknown) = (true, unknown || !it.premise[k]);
                    plain |= !it.in_brackets(k);
                    it.named |= it.premise[k] && self.tc.mentions_its_variable(pi);
                    self.tc.m.var(it.stands[k] as usize, dom)
                }
            };
            ty = self.tc.m.pi_cod(pi, v);
        }
        it.end = ty;
        Some(())
    }

    /// Whether the value is a type, or a family of types, that is a statement.
    fn is_a_statement(&mut self, v: Val, ty: Val) -> bool {
        let (under, end) = self.tc.under_its_arguments(self.cx, ty, &[]);
        let end = self.tc.m.force(end);
        let args =
            Vec::from_iter((self.cx.depth..under.depth).map(|l| self.tc.m.value_at(under, l)));
        matches!(self.tc.m.view(end), View::Type(_)) && {
            let it = self.tc.m.apps(v, args);
            self.tc.is_a_statement(under, it)
        }
    }

    /// For an argument in `⦃ ⦄`: a listed term, or what the look-up finds.
    fn instance_of(&mut self, ty: Val) -> Option<Proof> {
        self.listed_term(ty).or_else(|| {
            self.rules.search.looks_up.then_some(())?;
            self.tc.look_up(self.cx, ty).map(Proof::plain)
        })
    }

    /// The type of the first open argument of a rule with no unknown, unless the look-up fills it.
    pub fn premise(&mut self, it: &mut Instance) -> Option<Val> {
        loop {
            it.next = it.filled.iter().position(Option::is_none)?;
            if it.named && it.next > 0 {
                self.lay(it, &[], &[])?;
            }
            let ty = it.types[it.next];
            if !it.in_brackets(it.next) || it.next < it.looked_up {
                return Some(ty);
            }
            (it.filled[it.next], it.looked_up) = (self.instance_of(ty), it.next + 1);
        }
    }

    /// The proof; none if an argument is open, or the end has not been seen to convert with the goal.
    pub fn made(&mut self, mut it: Instance) -> Option<Proof> {
        it.owed.is_none().then_some(())?;
        if it.named {
            self.lay(&mut it, &[], &[])?;
        }
        let filled: Vec<Proof> = it.filled.into_iter().collect::<Option<_>>()?;
        let (cx, m) = (self.cx, &mut *self.tc.m);
        let args = Vec::from_iter(filled.iter().map(|it| it.val));
        let val = match it.head {
            Head::Body(body) => m.eval_with(cx.env, &args, body),
            Head::Function(f, _) => {
                let f = m.eval_in(cx.env, f);
                m.apps(f, args)
            }
        };
        if let (Head::Function(_, Some(k)), []) = (it.head, &filled[..]) {
            return Some(Proof {
                val,
                by: By::Given(k),
            });
        }
        let args = filled.into_iter().zip(it.types).collect();
        Some(self.keep(val, Making::Applied((it.head, cx.depth), args, it.uses)))
    }
}
