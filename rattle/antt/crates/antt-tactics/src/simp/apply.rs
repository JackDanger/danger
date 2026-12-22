// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! One instance of an equation at a place, with its side conditions (s4 §4.13).

use super::add_new;
use super::rounds::Short;
use crate::added::*;
use crate::lemma::Arg;
use crate::matcher::{Binds, Key, LooksUp};
use crate::no::Res;
use crate::rules::{Copied, Equation, FITS, Given, Gives, HEIGHT, Marks, Rules, bare_lambda};
use crate::search;
use crate::tc::Tc;
use crate::written::How;
use antt_values::{Cx, Level, Node, Tm, Val};

pub trait Applies {
    /// The lemma at the levels `own` and before any argument, as a term of `cx` with its type.
    fn lemma_at(&mut self, cx: Cx, of: &Copied, own: &[Level]) -> Option<(Tm, Val)>;
    /// The constant path, if it has the type `ty`.
    fn refl(&mut self, cx: Cx, ty: Val) -> Option<Tm>;
}

impl Applies for Tc<'_, '_> {
    fn lemma_at(&mut self, cx: Cx, of: &Copied, own: &[Level]) -> Option<(Tm, Val)> {
        let head = self.lemma_term(&of.lemma, cx.depth, own);
        let ty = match own {
            [] => of.whole,
            _ => self.type_of_lemma(cx, head)?,
        };
        Some((head, ty))
    }

    fn refl(&mut self, cx: Cx, ty: Val) -> Option<Tm> {
        let (from, to, at) = self.ends(ty)?;
        let (path, depth) = (self.m.force(ty), cx.depth as usize);
        let one = self.m.run_of(&[Val::ONE]);
        let at_one = self.m.family(path, one);
        (self.m.conv_ty(depth, at, at_one) && self.m.conv(depth, at, from, to)).then_some(())?;
        let end = self.m.quote_at(cx, from, at);
        let end = self.m.shift(end, 1);
        let constant = self.path(end);
        self.check(cx, constant, ty).is_ok().then_some(constant)
    }
}

/// Where an equation is tried.
#[derive(Clone, Copy)]
pub struct Place {
    pub cx: Cx,
    pub v: Val,
    /// `NONE`: it stands as a type, for ↔ steps
    pub ty: Val,
    /// these two as in `walk::Here`
    pub part: Option<bool>,
    pub inside: bool,
}

impl Place {
    /// A term for the place, with the place's type ascribed if it does not tell its own.
    pub(super) fn inferring(&self, tc: &mut Tc, t: Tm) -> Tm {
        if tc.m.infers(t) {
            return t;
        }
        let ty = tc.m.quote(self.cx, self.ty);
        tc.mk(Node::The(ty, t))
    }
}

/// An equation at arguments that make its side the place, where that is a step.
pub struct Instance {
    /// the lemma at its levels and arguments, a term of the place's context whose type is inferred
    pub proof: Tm,
    /// what the place becomes, as the lemma writes it; `NONE` of `Gives::Proof`
    pub to: Val,
    /// it fits by η at a record
    pub by_eta: bool,
    /// the givens that it uses
    pub used: Vec<usize>,
    /// the equations and givens that served in rounds for its side conditions; these and `used` are marked when the round stands
    pub served: [Vec<usize>; 2],
}

/// Why an equation that looks fitting was not applied.
#[derive(Clone)]
pub enum Why {
    NotOfItsType,
    NotSupplied {
        /// the argument's type
        of_type: (Cx, Val),
        at_a_numeral: bool,
        /// nothing later depends on it
        a_premise: bool,
        /// if the equation was read under binders: whether it differed there at each place that lacked the argument
        differs: Option<bool>,
    },
    CongruenceNotShown,
    CongruenceDoesNotTake,
    IllTypedAsSettled,
    LevelNotShown,
    AsWritten,
    NotSmaller,
}

impl Why {
    /// Of an argument that does not have its type.
    pub fn ill_typed(of: &Copied) -> Why {
        match of.is_plain() {
            true => Why::NotOfItsType,
            false => Why::IllTypedAsSettled,
        }
    }
}

/// How many proofs by the same list may lie one inside another.
const NESTED: u32 = 2;

/// What the reading under binders has found, and whether some pair of binders did not fit.
struct Beneath {
    terms: Vec<(Key, Val)>,
    misfit: bool,
}

/// An instance while its arguments are filled.
struct Filling<'e> {
    n: usize,
    it: &'e Equation,
    at: &'e Place,
    noted: Binds,
    beneath: Option<Beneath>,
    /// the marks before its first side condition
    marks: Option<Marks>,
}

/// `Err`: the reason, if there is one to tell.
type Came<T> = Res<Result<T, Option<Why>>>;

impl Rules {
    /// The match of equation `n` at the place, by the means of the round in progress. One that is late waits for the reading under binders.
    pub fn fit(&mut self, tc: &mut Tc, n: usize, at: &Place) -> Option<Binds> {
        let it = &self.has.equations[n];
        let looks = LooksUp {
            in_brackets: &it.in_brackets,
            fired: at.part.is_none().then_some(&*self.at_what_fired),
            late: self.late.as_deref(),
            round: Some(at.inside),
        };
        let (vars, side, place) = (it.of.vars(false), (it.from, it.ty), (at.v, at.ty.some()));
        let (looked, mut applied) = (tc.look_ups(), (self.rounds.on.applied, false));
        let noted = match self.rewrites {
            true => looks.candidate(tc, at.cx, vars, side, place),
            false => looks.late_candidate(tc, at.cx, vars, side, place, &mut applied),
        };
        self.rounds.wanted.applied |= applied.1 && at.part.is_none();
        // (a look-up may come out otherwise under other variables)
        self.kept.stirred += u64::from(noted.is_some() || applied.1 || tc.look_ups() > looked);
        let noted = noted?;
        if noted.shown_by_eta && self.by_eta.held_back {
            self.by_eta.wanted = true;
            return None;
        }
        if at.part.is_some() && !self.rounds.on.parts {
            self.rounds.wanted.parts = true;
            return None;
        }
        self.rounds.met_eta |= noted.shown_by_eta;
        (!noted.late || self.reads_beneath(n)).then_some(noted)
    }

    /// Whether the reading under binders is on. If not, it is wanted for this equation.
    fn reads_beneath(&mut self, n: usize) -> bool {
        if !self.rounds.second {
            self.rounds.left_open = true;
            self.rounds.may_differ(Some(n));
        }
        self.rounds.second
    }

    /// From a match: the other arguments are supplied, all are held to their types, and the step is confirmed.
    /// Marks and `tried` are left as they were. After a no, `told` has the reason.
    pub(super) fn completed(
        &mut self,
        tc: &mut Tc,
        n: usize,
        at: &Place,
        noted: Binds,
    ) -> Res<Option<Instance>> {
        let (equations, tried) = (self.has.equations.clone(), self.tried.len());
        let mut filling = Filling {
            n,
            it: &equations[n],
            at,
            noted,
            beneath: None,
            marks: None,
        };
        let outer = self.rounds.trying.replace(n);
        let came = self.confirmed(tc, &mut filling);
        self.rounds.trying = outer;
        let (came, mut served) = (came?, <[Vec<usize>; 2]>::default());
        if let Some(had) = filling.marks {
            let has = self.marks();
            let new = |had: &[bool], has: &[bool]| {
                Vec::from_iter((0..had.len().min(has.len())).filter(|&k| has[k] && !had[k]))
            };
            served = [new(&had.0, &has.0), new(&had.1, &has.1)];
            self.put_marks(had);
        }
        let why = match came {
            Ok(mut it) => {
                it.used.extend(self.tried.drain(tried..));
                return Ok(Some(Instance { served, ..it }));
            }
            Err(why) => why,
        };
        self.tried.truncate(tried);
        self.kept.no_steps += u64::from(matches!(why, Some(Why::AsWritten | Why::NotSmaller)));
        self.tells(n, why, filling.beneath.map(|it| it.misfit));
        Ok(None)
    }

    /// `misfit`: of the reading under binders, if it was made. An equation that differs there does not look fitting.
    fn tells(&mut self, n: usize, why: Option<Why>, misfit: Option<bool>) {
        if self.rounds.depth > 0 {
            return;
        }
        let told = &mut self.told;
        let numeral = matches!(why, Some(Why::NotSupplied { at_a_numeral, .. }) if at_a_numeral);
        add_new(&mut told.at_a_numeral, numeral.then_some(n));
        let supplied = !matches!(why, Some(Why::NotSupplied { .. }));
        if let Some(why) = why.filter(|_| misfit != Some(true)) {
            told.not_applied(n, why);
        }
        let Some(misfit) = misfit.filter(|it| *it || !supplied) else {
            return;
        };
        for (_, why) in told.not_applied.iter_mut().filter(|it| it.0 == n) {
            if let Why::NotSupplied { differs, .. } = why {
                *differs = Some(misfit && differs.unwrap_or(true));
            }
        }
    }

    fn confirmed(&mut self, tc: &mut Tc, filling: &mut Filling) -> Came<Instance> {
        let (head, args, states) = match self.filled(tc, filling)? {
            Ok(it) => it,
            Err(why) => return Ok(Err(why)),
        };
        let (it, &Place { cx, v, ty, .. }) = (filling.it, filling.at);
        let depth = cx.depth as usize;
        let sides = match it.gives {
            Gives::Path => (tc.ends(states))
                .filter(|its| tc.m.conv_ty(depth, its.2, ty))
                .map(|its| (its.0, its.1)),
            Gives::Iff => tc.converse(cx, states),
            Gives::Proof => Some((states, Val::NONE)),
        };
        let turned = |(a, b)| if it.back { (b, a) } else { (a, b) };
        let Some((from, to)) = sides.map(turned).filter(|sides| match it.gives {
            Gives::Path => tc.m.conv(depth, ty, v, sides.0),
            _ => tc.m.conv_ty(depth, v, sides.0),
        }) else {
            return Ok(Err(None));
        };
        if it.gives != Gives::Proof {
            if self.stays_as_written(tc, filling.at, to) {
                return Ok(Err(Some(Why::AsWritten)));
            }
            if permutes(tc, it) && !self.is_smaller(tc, filling.at, [to, from]) {
                return Ok(Err(Some(Why::NotSmaller)));
            }
        }
        // (quoted, so that the goal's own `let`s stay)
        let written = |(x, ty)| {
            let x = bare_lambda(tc, x);
            tc.m.quote_at(cx, x, ty)
        };
        let args = Vec::from_iter(args.into_iter().map(written));
        Ok(Ok(Instance {
            proof: tc.app(head, &args),
            to,
            by_eta: filling.noted.shown_by_eta,
            used: it.of.settled_by.clone(),
            served: Default::default(),
        }))
    }

    /// The lemma at its levels, its arguments with their types, and what it then states. Each argument is typed at those before it.
    fn filled(&mut self, tc: &mut Tc, filling: &mut Filling) -> Came<(Tm, Vec<(Val, Val)>, Val)> {
        let (of, cx) = (&filling.it.of, filling.at.cx);
        let own = match self.levels(tc, filling) {
            Ok(own) => own,
            Err(why) => return Ok(Err(why)),
        };
        let ill_typed = Why::ill_typed(of);
        let Some((head, mut ty)) = tc.lemma_at(cx, of, &own) else {
            return Ok(Err(None));
        };
        let mut args = Vec::with_capacity(of.args.len());
        for (j, arg) in of.args.iter().enumerate() {
            let Some((dom, pi)) = tc.term_pi(ty) else {
                return Ok(Err(None));
            };
            let x = match *arg {
                // (it was held to its type when the list was read, but for the levels)
                Arg::Settled(x) if own.is_empty() || tc.held(cx, x, dom) => x,
                Arg::Settled(_) => return Ok(Err(Some(ill_typed))),
                Arg::Open(var) => match (filling.noted.of(var.key), of.proposed[j]) {
                    (Some(x), _) | (None, Some(x)) if tc.held(cx, x, dom) => x,
                    (Some(_), _) => return Ok(Err(Some(ill_typed))),
                    (None, proposed) => {
                        match self.supplied(tc, filling, (var.key, dom, pi), &args)? {
                            Ok(x) => x,
                            Err(Some(_)) if proposed.is_some() => return Ok(Err(Some(ill_typed))),
                            Err(why) => return Ok(Err(why)),
                        }
                    }
                },
            };
            ty = tc.m.pi_cod(pi, x);
            args.push((x, dom));
        }
        Ok(Ok((head, args, ty)))
    }

    /// The lemma's own levels, in order.
    fn levels(&mut self, tc: &mut Tc, filling: &mut Filling) -> Result<Vec<Level>, Option<Why>> {
        let (of, cx) = (&filling.it.of, filling.at.cx);
        if of.levels.is_empty() {
            return Ok(Vec::new());
        }
        let shown =
            |p: &u32| (filling.noted.levels.iter().chain(&of.settled_levels)).any(|it| it.0 == *p);
        if !of.levels.iter().all(shown) {
            if !filling.noted.unread {
                self.tells(filling.n, Some(Why::LevelNotShown), None);
            } else if self.reads_beneath(filling.n) {
                self.read_beneath(tc, filling);
            } else {
                return Err(None);
            }
        }
        (of.levels_by(tc, cx, &filling.noted)).ok_or(Some(Why::LevelNotShown))
    }

    /// Reads under binders, once. The levels that are found there count at once.
    fn read_beneath(&mut self, tc: &mut Tc, filling: &mut Filling) {
        if filling.beneath.is_none() {
            let (it, at, noted) = (filling.it, filling.at, &mut filling.noted);
            noted.give_up_at = Some(self.breaks_off_at());
            let both = (it.from, at.v);
            let (terms, levels, misfit) = tc.beneath(at.cx, it.of.vars(false), both, noted);
            noted.levels.extend(levels);
            filling.beneath = Some(Beneath { terms, misfit });
        }
    }

    /// What the place shows under binders for an argument of type `ty`. `so_far`: the arguments before it.
    fn shown_beneath(
        &mut self,
        tc: &mut Tc,
        filling: &mut Filling,
        (key, ty): (Key, Val),
        so_far: &[(Val, Val)],
    ) -> Option<Val> {
        self.read_beneath(tc, filling);
        let (it, cx) = (filling.it, filling.at.cx);
        let shown = |tc: &mut Tc, notes: &[(Key, Val)]| {
            let x = notes.iter().find(|it| it.0 == key)?.1;
            tc.is_of(cx, x, ty).then_some(x)
        };
        let read = filling.beneath.as_mut()?;
        if let found @ Some(_) = shown(tc, &read.terms) {
            return found;
        }
        (read.misfit && tc.matcher.other_roads.asked()).then_some(())?;
        // by another road: what has been found may let the side compute to what the place shows
        let mut noted = filling.noted.clone();
        for (arg, x) in it.of.args.iter().zip(so_far) {
            let new = arg.open().filter(|var| noted.of(var.key).is_none());
            noted.terms.extend(new.map(|var| (var.key, x.0)));
        }
        let side = tc.written_in(cx, it.from, &it.of.open, &noted.terms, &noted.levels)?;
        noted.noted_in = true;
        let (terms, _, misfit) = tc.beneath(cx, it.of.vars(false), (side, filling.at.v), &noted);
        (!misfit).then_some(())?;
        *read = Beneath { terms, misfit };
        shown(tc, &read.terms)
    }

    /// A value of type `ty` for the next argument, which `pi` binds and the match has not shown: a given, a look-up, the constant path, a
    /// proof, and last what shows under binders.
    fn supplied(
        &mut self,
        tc: &mut Tc,
        filling: &mut Filling,
        (key, ty, pi): (Key, Val, Val),
        so_far: &[(Val, Val)],
    ) -> Came<Val> {
        let (of, at, j) = (&filling.it.of, filling.at, so_far.len());
        let in_brackets = of.in_brackets.get(j) == Some(&true);
        let (premise, unread) = (of.premise(tc).get(j) == Some(&true), filling.noted.unread);
        let may_show = unread && tc.mentions_its_variable(pi);
        let searched = premise && self.rewrites;
        let fits = |it: &Given| tc.m.conv_ty(at.cx.depth as usize, ty, it.ty);
        let given = (!searched || in_brackets)
            .then(|| self.has.givens.iter().position(fits))
            .flatten();
        if let Some(k) = given.filter(|_| !searched) {
            self.tried.push(k);
            return Ok(Ok(self.has.givens[k].val));
        }
        let looks_up = in_brackets && given.is_none();
        if looks_up && at.inside {
            return Ok(Err(None));
        }
        // (what the place may show under a binder comes before an instance that may be another)
        let looks_up_last = looks_up && may_show;
        let looked_up = (looks_up && !looks_up_last)
            .then(|| tc.look_up(at.cx, ty))
            .flatten();
        let constant = |tc: &mut Tc| {
            let path = (!searched).then(|| tc.refl(at.cx, ty)).flatten()?;
            Some(tc.m.later_in(at.cx.env, path))
        };
        if let Some(found) = looked_up.or_else(|| constant(tc)) {
            return Ok(Ok(found));
        }
        filling.marks.get_or_insert_with(|| self.marks());
        if let Some(proof) = self.proved(tc, at.cx, ty, premise)? {
            return Ok(Ok(proof));
        }
        if may_show || unread && self.rounds.second {
            if self.reads_beneath(filling.n) {
                let shown = self.shown_beneath(tc, filling, (key, ty), so_far);
                let last = || looks_up_last.then(|| tc.look_up(at.cx, ty)).flatten();
                if let Some(found) = shown.or_else(last) {
                    return Ok(Ok(found));
                }
            } else if looks_up_last {
                self.told.put_off |= self.rounds.depth == 0;
                return Ok(Err(None));
            }
        }
        Ok(Err(Some(Why::NotSupplied {
            of_type: (at.cx, ty),
            at_a_numeral: filling.noted.numeral && filling.it.gives == Gives::Path,
            a_premise: premise,
            differs: None,
        })))
    }

    /// A proof that is sought: of a premise by the search, of another path by the same list.
    fn proved(&mut self, tc: &mut Tc, cx: Cx, ty: Val, premise: bool) -> Res<Option<Val>> {
        if self.rewrites {
            self.kept.asked += u64::from(premise);
            return match premise {
                true => search::premise_of_a_rewriting(tc, cx, self, ty),
                false => Ok(None),
            };
        }
        if !premise && tc.ends(ty).is_none() {
            return Ok(None);
        }
        let outermost = self.rounds.depth == 0;
        if outermost {
            let fits = u32::try_from(tc.more(FITS.into())).unwrap_or(u32::MAX);
            (self.left, self.spent) = ((HEIGHT, fits), false);
        }
        self.kept.asked += u64::from(premise);
        if let Some(it) = premise
            .then(|| search::its_one_element(tc, cx, ty))
            .flatten()
        {
            return Ok(Some(it));
        }
        let (height, cut) = (self.left.0, self.cut.len());
        let came = if premise {
            tc.tells_what_is_open(tc.at);
            search::condition(tc, cx, self, ty, height)?
        } else {
            let spent = |rules: &Rules| (rules.spent && outermost).then_some(true);
            self.by_simp(tc, cx, ty)?.ok_or_else(|| spent(self))
        };
        self.left.0 = height;
        match came {
            Ok(_) => self.cut.truncate(cut),
            Err(Some(count)) => {
                self.cut.push((count, self.rounds.trying));
                tc.matcher.cut_short.set(true);
            }
            Err(None) => {}
        }
        // (the count is this condition's, and does not stop the rounds that asked)
        self.spent &= !outermost;
        Ok(came.ok())
    }

    /// A proof of the path type `ty` by rounds that rewrite something and leave what the constant path closes. After a no the marks are
    /// as before.
    pub fn by_simp(&mut self, tc: &mut Tc, cx: Cx, ty: Val) -> Res<Option<Val>> {
        if self.has.equations.is_empty() || tc.is_open(cx, ty) {
            return Ok(None);
        }
        if self.rounds.depth >= NESTED {
            tc.matcher.cut_short.set(true);
            return Ok(None);
        }
        let marks = self.marks();
        let proof = match self.rounds_of_their_own(tc, cx, ty)? {
            Ok((turns, left)) if !turns.is_empty() && !self.spent => {
                (tc.refl(cx, left)).map(|closed| tc.carried_back(cx, &turns, None, (closed, 0)))
            }
            Err(Short::Endless(how)) => {
                add_new(&mut self.told.endless, [(self.rounds.trying, how)]);
                None
            }
            _ => None,
        };
        if proof.is_none() {
            self.put_marks(marks);
        }
        Ok(proof.map(|it| tc.m.later_in(cx.env, it)))
    }

    /// Whether the place is written as what it would become. A function part is taken short of η.
    fn stays_as_written(&mut self, tc: &mut Tc, at: &Place, to: Val) -> bool {
        let written = &mut self.kept.written;
        let [was, will] = [at.v, to].map(|v| {
            let short = at.part.and_then(|_| tc.eta_short(v));
            written.of(tc, at.cx, (short.unwrap_or(v), at.ty), How::Letter)
        });
        written.alike(tc, was, will)
    }

    /// Whether the first is smaller than the second, in the order on written forms.
    fn is_smaller(&mut self, tc: &mut Tc, at: &Place, both: [Val; 2]) -> bool {
        let how = match self.rounds.on.computed {
            true => How::Computed,
            false => How::Ordered,
        };
        self.rounds.wanted.computed |= !(self.rewrites || self.rounds.on.computed);
        let steps = self.breaks_off_at().saturating_sub(tc.steps());
        let written = &mut self.kept.written;
        let mut compared = |tc: &mut Tc| {
            let [a, b] = both.map(|v| written.of(tc, at.cx, (v, at.ty), how));
            written.order(tc, at.cx.depth, a, b).is_lt()
        };
        match self.give_up_at {
            u64::MAX => compared(tc),
            _ => tc.within(steps, compared) == Some(true),
        }
    }
}

/// Whether its other side is its side with a bare argument for each argument.
pub fn permutes(tc: &mut Tc, it: &Equation) -> bool {
    *it.known.permutes.get_or_init(|| {
        let (mut vars, mut noted) = (it.of.vars(false), Binds::default());
        vars.sides = true;
        let bare = |tc: &mut Tc, x| {
            let x = tc.fold(x);
            (tc.key_of(x)).is_some_and(|key| it.of.open.iter().any(|var| var.key == key))
        };
        !it.of.open.is_empty()
            && tc.instance(tc.cx, vars, (it.from, it.to), &mut noted)
            && !noted.numeral
            && noted.terms.iter().all(|it| bare(tc, it.1))
    })
}
