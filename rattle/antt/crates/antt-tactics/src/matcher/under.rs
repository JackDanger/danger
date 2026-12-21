// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The second reading, under binders. A variable that is applied to distinct bound variables has one solution
//! (Dale Miller's patterns, 1991).

use super::bundles::{Look, Misses};
use super::fit::{At, Fit, agree};
use super::{Binds, Costly, Frame, Key, Noted, Spine, Var, Vars};
use crate::tc::Tc;
use antt_values::{Binder, Cx, FIELDS, Node, Ren, Tag, Tm, Val, View};

/// What a second reading keeps.
pub(super) struct Under {
    /// the context of the match, in which all notes lie
    base: Cx,
    /// so many notes are the first reading's
    firm: usize,
    /// how many pairs of binders are around
    inside: u32,
    /// the variables that get no note from this reading
    pub spoiled: Vec<Key>,
    pub misfit: bool,
    /// the reading only tests: a variable that has no note fits nothing
    pub tests: bool,
    /// the positions of the values whose parts are being read, the outermost first
    positions: Vec<At>,
}

impl Under {
    fn new(base: Cx, firm: &Binds) -> Under {
        Under {
            base,
            firm: firm.terms.len(),
            inside: 0,
            spoiled: Vec::new(),
            misfit: false,
            tests: false,
            positions: Vec::new(),
        }
    }
}

/// What `read` adds to the notes of a first reading, and its answer outside the binders.
pub(super) fn beneath(
    tc: &mut Tc,
    cx: Cx,
    vars: Vars,
    firm: &Binds,
    read: impl FnOnce(&mut Fit, &mut Tc) -> bool,
) -> (Noted, bool) {
    let mut b = firm.clone();
    let mut fit = Fit::new(vars, &mut b, false, None);
    fit.under = Some(Under::new(cx, firm));
    let yes = read(&mut fit, tc);
    let mut under = fit.under.take().expect("a second reading");
    Fit::new(vars, &mut b, false, None).hold_to_their_types(tc, &mut under);
    let mut terms = b.terms.split_off(firm.terms.len());
    terms.retain(|it| !under.spoiled.contains(&it.0));
    let levels = b.levels.split_off(firm.levels.len());
    ((terms, levels, under.misfit), yes)
}

impl Fit<'_> {
    /// Each new note's type is held against its variable's by a first reading, which may settle more. A note of an impossible type is dropped.
    fn hold_to_their_types(mut self, tc: &mut Tc, under: &mut Under) {
        let (cx, mut k) = (under.base, under.firm);
        while let Some(&note @ (key, _)) = self.b.terms.get(k) {
            k += 1;
            let live = !under.spoiled.contains(&key);
            let Some(both) = live.then(|| self.types_of(tc, cx, note)).flatten() else {
                continue;
            };
            let mark = self.mark();
            self.b.missed = Misses::default();
            if self.fit(tc, cx, both, At::Unknown) {
                continue;
            }
            self.back_to(mark);
            let bundles =
                self.b.missed.asks_for_bundles() && tc.is_still_paid(Costly::UnderBinders);
            if !(bundles && self.whole(tc, cx, both, Look::default())) {
                self.back_to(mark);
                under.spoiled.push(key);
            }
        }
    }

    /// The first reading has noted it, so it fits anything.
    fn is_firm(&self, key: Key) -> bool {
        (self.under.as_ref()).is_some_and(|it| self.b.terms[..it.firm].iter().any(|it| it.0 == key))
    }

    /// `read` reads the parts of values at this position, which it may name by the number that it is handed.
    pub fn within(&mut self, at: At, read: impl FnOnce(&mut Self, Option<usize>) -> bool) -> bool {
        let told = !matches!(at, At::Unknown);
        let Some(under) = self.under.as_mut().filter(|_| told) else {
            return read(self, None);
        };
        let number = under.positions.len();
        under.positions.push(at);
        let yes = read(self, Some(number));
        (self.under.as_mut().expect("a second reading").positions).truncate(number);
        yes
    }

    /// The types of the two positions.
    fn types_at(&mut self, tc: &mut Tc, at: At) -> Option<(Val, Val)> {
        tc.m.meter.probe();
        let of_a_constant = |tc: &mut Tc, v, k| {
            let (ty, args) = tc.m.function(v);
            tc.m.along(ty, args.to(k), true).some()
        };
        let framed = |tc: &mut Tc, mut v, mut after: usize| loop {
            let own = match tc.m.view(v) {
                View::App(_, all) | View::Call(.., all) | View::Rigid(.., all) => all.len(),
                _ => 1,
            };
            match after.checked_sub(own) {
                Some(left) => (v, after) = (tc.m.below(v), left),
                None => return of_a_constant(tc, v, own - 1 - after),
            }
        };
        match at {
            At::Unknown => None,
            At::Part(whole, (p, t), k) => {
                let (ours, its) = self.types_at(tc, self.under.as_ref()?.positions[whole])?;
                Some((type_of_part(tc, p, ours, k)?, type_of_part(tc, t, its, k)?))
            }
            At::Body(p, t) => Some((tc.m.pi_cod(p.0, p.1), tc.m.pi_cod(t.0, t.1))),
            At::End(p, t, r) => {
                let r = tc.m.raw([r]);
                Some((tc.m.family(p, r), tc.m.family(t, r)))
            }
            At::Frame(p, t, after) => Some((framed(tc, p, after)?, framed(tc, t, after)?)),
            At::Argument(p, t, k) => Some((of_a_constant(tc, p, k)?, of_a_constant(tc, t, k)?)),
        }
    }

    /// A pair of binders gives all its notes or none. If an outermost pair does not fit, that is reported, and the other parts are still read.
    pub fn enter(&mut self, tc: &mut Tc, cx: Cx, both: (Val, Val), at: At) -> bool {
        let mark = self.mark();
        let outermost = self.under.as_mut().is_some_and(|it| {
            it.inside += 1;
            it.inside == 1
        });
        let yes = self.inside(tc, cx, both, at);
        if !yes {
            self.back_to(mark);
        }
        if let Some(it) = &mut self.under {
            it.inside -= 1;
            it.misfit |= outermost && !yes;
        }
        yes || outermost
    }

    fn inside(&mut self, tc: &mut Tc, cx: Cx, (p, t): (Val, Val), at: At) -> bool {
        match (tc.m.view(p), tc.m.view(t)) {
            (View::Pi(..), _) => {
                let doms = (tc.m.pi_dom(p), tc.m.pi_dom(t));
                if !self.fit(tc, cx, doms, At::Unknown) {
                    return false;
                }
                let (inner, x, y) = self.bind(tc, cx, doms, false);
                let cods = (tc.m.pi_cod(p, x), tc.m.pi_cod(t, y));
                self.fit(tc, inner, cods, At::Unknown)
            }
            (View::RecTy(labels, ours), View::RecTy(its_labels, its)) => {
                let (mut cx, mut xs, mut ys) = (cx, Vec::new(), Vec::new());
                labels == its_labels
                    && ours.iter().zip(its).all(|(&a, &b)| {
                        let a = tc.m.eval_with(tc.m.scope_of(p), &xs, a);
                        let b = tc.m.eval_with(tc.m.scope_of(t), &ys, b);
                        let yes = self.fit(tc, cx, (a, b), At::Unknown);
                        if yes {
                            let (inner, x, y) = self.bind(tc, cx, (a, b), false);
                            cx = inner;
                            xs.push(x);
                            ys.push(y);
                        }
                        yes
                    })
            }
            (View::Lam(ours, _), its) if matches!(its, View::Lam(..)) || t.stuck() => {
                // (a stuck function is read as its expansion)
                let its = match its {
                    View::Lam(its, _) => its,
                    _ => Binder::Term,
                };
                let sort = match (ours, its) {
                    (Binder::Term, Binder::Term) => Val::NONE,
                    (Binder::Dim, Binder::Dim) => Val::INTERVAL,
                    (Binder::Cof, Binder::Cof) => Val::COF_SORT,
                    _ => return true,
                };
                let pis = (sort == Val::NONE).then(|| self.function_types(tc, cx, at));
                let (inner, x, y, at) = match pis.flatten() {
                    Some((ours, its, convert)) => {
                        let doms = (tc.m.pi_dom(ours), tc.m.pi_dom(its));
                        let (inner, x, y) = self.bind(tc, cx, doms, convert);
                        (inner, x, y, At::Body((ours, x), (its, y)))
                    }
                    None => {
                        self.kept.untyped += u64::from(sort == Val::NONE && !self.vars.sides);
                        let (inner, x) = tc.m.assume(cx, sort);
                        (inner, x, x, At::Unknown)
                    }
                };
                let bodies = (tc.m.app(p, x), tc.m.app(t, y));
                self.fit(tc, inner, bodies, at)
            }
            _ => true,
        }
    }

    /// The function types of two λs, if their positions tell them and their domains agree; and whether these convert as they stand.
    fn function_types(&mut self, tc: &mut Tc, cx: Cx, at: At) -> Option<(Val, Val, bool)> {
        let (ours, its) = self.types_at(tc, at)?;
        let [ours, its] = [ours, its].map(|it| tc.m.force(it));
        (ours.tag() == Tag::Pi && its.tag() == Tag::Pi).then_some(())?;
        let doms = (tc.m.pi_dom(ours), tc.m.pi_dom(its));
        let convert = tc.m.conv_ty(cx.depth as usize, doms.0, doms.1);
        let guesses = self.vars.may_guess && tc.matcher.guesses.on;
        (convert || guesses && self.types_fit(tc, cx, doms)).then_some((ours, its, convert))
    }

    /// One more variable. The context has it at the place's domain. The pattern has it at its own where the two may differ in what
    /// the variable computes to, as the ends of a path do.
    fn bind(
        &mut self,
        tc: &mut Tc,
        cx: Cx,
        (ours, its): (Val, Val),
        convert: bool,
    ) -> (Cx, Val, Val) {
        let its = tc.m.open(its);
        let is_a_term = !matches!(
            tc.m.view(its),
            View::Interval | View::CofSort | View::ProofSort(_)
        );
        if self.vars.sides && is_a_term {
            let (inner, x) = tc.m.assume(cx, Val::NONE);
            return (inner, x, x);
        }
        let (inner, y) = tc.m.assume(cx, its);
        let form = tc.m.force(its);
        let shared = !is_a_term
            || form.tag() == Tag::Data
            || form.as_universe().is_some()
            || form.stuck()
            || convert
            || self.convert_at_the_notes(tc, cx, (ours, its));
        match shared {
            true => (inner, y, y),
            false => (inner, tc.m.var(cx.depth as usize, ours), y),
        }
    }

    /// Two types, the first with the notes put in.
    fn convert_at_the_notes(&mut self, tc: &mut Tc, cx: Cx, (ours, its): (Val, Val)) -> bool {
        ours == its
            || (self.at_the_notes(tc, cx, ours))
                .is_some_and(|ours| tc.m.conv_ty(cx.depth as usize, ours, its))
    }

    /// The type with the notes put in, if nothing is open in it then and it is well formed. It is checked as a term, before it is evaluated.
    fn at_the_notes(&mut self, tc: &mut Tc, cx: Cx, ty: Val) -> Option<Val> {
        let live = (self.vars.terms.iter()).filter(|it| !self.is_spoiled(it.key));
        let (vars, notes): (Vec<_>, Vec<_>) = live
            .filter_map(|it| Some((*it, self.b.of(it.key)?)))
            .unzip();
        let mut writing = tc.writing(cx, &vars, &self.b.levels);
        for (k, var) in vars.iter().enumerate() {
            writing.put(k, var, notes[k]);
        }
        let t = tc.written_over(&writing, ty)?;
        let terms: Option<Vec<_>> = notes.iter().map(|&it| tc.reading(cx, it)).collect();
        let t = tc.m.put_for(t, cx.depth, &terms?);
        tc.sort(cx, t).ok()?;
        Some(tc.m.eval_in(cx.env, t)).filter(|&it| !tc.is_open(cx, it))
    }

    /// Two types, read for what they settle; after a no the notes are as before.
    fn types_fit(&mut self, tc: &mut Tc, cx: Cx, both: (Val, Val)) -> bool {
        let mark = self.mark();
        // (binders in there have to fit)
        self.under.as_mut().expect("a second reading").inside += 1;
        let yes = self.fit(tc, cx, both, At::Unknown);
        self.under.as_mut().expect("a second reading").inside -= 1;
        if !yes {
            self.back_to(mark);
        }
        yes
    }

    /// The context outside all binders that a second reading has entered.
    pub fn outside(&self, cx: Cx) -> Cx {
        self.under.as_ref().map_or(cx, |it| it.base)
    }

    /// `read` goes by the firm notes alone, and what it notes is then held against the others.
    pub fn apart(&mut self, tc: &mut Tc, read: impl FnOnce(&mut Self, &mut Tc) -> bool) -> bool {
        let Some(&Under { base, firm, .. }) = self.under.as_ref() else {
            return read(self, tc);
        };
        let others = self.b.terms.split_off(firm);
        let yes = read(self, tc);
        let new = self.b.terms.splice(firm.., others).collect::<Vec<_>>();
        for (key, v) in new {
            match self.b.of(key) {
                Some(old) if differ(tc, base, old, v) => self.spoil(key),
                Some(_) => {}
                None => self.b.terms.push((key, v)),
            }
        }
        yes
    }

    /// A pair of binders has been entered.
    pub fn is_inside(&self) -> bool {
        self.under.as_ref().is_some_and(|it| it.inside > 0)
    }

    fn base(&self) -> Cx {
        self.under.as_ref().expect("a second reading").base
    }

    pub fn tests(&self) -> bool {
        self.under.as_ref().is_some_and(|it| it.tests)
    }

    fn spoil(&mut self, key: Key) {
        (self.under.as_mut().expect("a second reading").spoiled).push(key);
    }

    fn is_spoiled(&self, key: Key) -> bool {
        (self.under.as_ref()).is_some_and(|it| it.spoiled.contains(&key))
    }

    /// A variable with no frame takes a place that names none of the variables which this reading has bound.
    pub fn alone_under(&mut self, tc: &mut Tc, cx: Cx, var: Var, t: Val) -> bool {
        if self.is_firm(var.key) || self.is_spoiled(var.key) {
            return true;
        }
        let Some(t) = (!self.tests())
            .then(|| self.closed_over(tc, cx, &[], t))
            .flatten()
        else {
            return false;
        };
        if let Some(old) = self.b.of(var.key) {
            if differ(tc, cx, old, t) {
                self.spoil(var.key);
            }
            return true;
        }
        self.b.terms.push((var.key, t));
        true
    }

    /// The value as a term of the match's context under these bound variables; none, if it names another.
    fn read_over(&mut self, tc: &mut Tc, cx: Cx, over: &[Val], v: Val) -> Option<Tm> {
        let (base, mut ren) = (self.base(), Ren::own(cx));
        for (&x, to) in over.iter().zip(base.depth..) {
            tc.m.send(&mut ren, x, to);
        }
        (ren.prefix, ren.dst) = (base.depth, base.depth + over.len() as u32);
        (ren.lets, ren.stamp) = (base.lets, tc.m.stamp());
        tc.m.read(&ren, v).ok()
    }

    /// The place as a function of these bound variables, in the context of the match.
    fn closed_over(&mut self, tc: &mut Tc, cx: Cx, over: &[Val], t: Val) -> Option<Val> {
        let base = self.base();
        if cx.depth == base.depth {
            return Some(t);
        }
        let (mut f, name) = (self.read_over(tc, cx, over, t)?, tc.m.name("x"));
        for _ in over {
            f = tc.m.out().lam(name, Binder::Term, f);
        }
        Some(tc.m.eval_in(base.env, f))
    }

    /// The type of such a function, whose body has the type `ty`.
    fn type_over(&mut self, tc: &mut Tc, cx: Cx, over: &[Val], ty: Val) -> Option<Val> {
        let mut pi = self.read_over(tc, cx, over, ty)?;
        for k in (0..over.len()).rev() {
            let dom = tc.m.type_of(over[k]);
            let dom = self.read_over(tc, cx, &over[..k], dom)?;
            pi = tc.mk(Node::Pi(dom, pi));
        }
        Some(tc.m.eval_in(self.base().env, pi))
    }

    /// The leading arguments that are distinct variables of this reading's binders, as the place has them.
    fn bound_arguments(&mut self, tc: &mut Tc, cx: Cx, frames: &[Frame]) -> Vec<Val> {
        let (base, mut all) = (self.base(), Vec::new());
        for frame in frames {
            let &Frame::App(x) = frame else { break };
            let x = tc.m.force(x);
            let View::Var(l) = tc.m.view(x) else { break };
            if !(base.depth..cx.depth).contains(&l) {
                break;
            }
            let x = tc.m.value_at(cx, l);
            if all.contains(&x) {
                break;
            }
            all.push(x);
        }
        all
    }

    /// A variable whose first frame is an application.
    pub fn applied_under(&mut self, tc: &mut Tc, cx: Cx, var: Var, s: &Spine, t: Val) -> bool {
        let own = var.own as usize;
        let over = self.bound_arguments(tc, cx, &s.frames[own..]);
        let from = own + over.len();
        if from == s.frames.len() {
            return self.a_function(tc, cx, (var, s), &over, t);
        }
        if self.b.in_a_type {
            return true;
        }
        if self.b.by_normal_forms {
            return self.takes_the_front(tc, cx, var, s, t);
        }
        let guesses = self.vars.may_guess && tc.fold(t).neutral() && tc.matcher.guesses.asked();
        let front = guesses.then(|| self.front(tc, t, s.frames.len() - from, true));
        let Some((its, front)) = front.flatten() else {
            return false;
        };
        if !self.frames(tc, cx, (s, from), (&its, front)) {
            return false;
        }
        let front = tc.cut(&its, front);
        if !over.is_empty() {
            return self.a_function(tc, cx, (var, s), &over, front);
        }
        // (a guess of another type is no fit)
        let ty = tc.type_in(cx, front);
        self.alone_under(tc, cx, var, front)
            && ty.is_none_or(|ty| self.types_fit(tc, cx, (var.ty, ty)))
    }

    /// Whether `f` is a function of these bound variables into `ty`, and comes to `t` at them.
    fn comes_to(
        &mut self,
        tc: &mut Tc,
        cx: Cx,
        (f, over): (Val, &[Val]),
        (t, ty): (Val, Val),
    ) -> bool {
        let pi = self.type_over(tc, cx, over, ty);
        pi.is_some_and(|pi| tc.is_of(self.base(), f, pi)) && {
            let at = tc.m.apps(f, over.iter().copied());
            tc.m.conv(cx.depth as usize, ty, at, t)
        }
    }

    /// The variable's first arguments are these bound variables.
    fn a_function(
        &mut self,
        tc: &mut Tc,
        cx: Cx,
        (var, s): (Var, &Spine),
        over: &[Val],
        t: Val,
    ) -> bool {
        if self.is_firm(var.key) || self.is_spoiled(var.key) {
            return true;
        }
        if self.tests() {
            return false;
        }
        let ty = tc.type_in(cx, t);
        if let Some(old) = self.b.of(var.key) {
            let typed = over.iter().all(|&x| tc.m.type_of(x) != Val::NONE);
            if typed && ty.is_some_and(|ty| !self.comes_to(tc, cx, (old, over), (t, ty))) {
                self.spoil(var.key);
            }
            return true;
        }
        let ours = s.arguments().skip(var.own as usize).take(over.len());
        let ours = tc.m.run_of(&Vec::from_iter(ours));
        // (where bundles were put into the pattern, a rigid variable has its type at them)
        let whole = if s.head.tag() == Tag::Var {
            tc.m.type_of(s.head)
        } else {
            var.ty
        };
        let fits = match (tc.m.along(whole, ours, false).some(), ty) {
            (Some(ours), Some(its)) => {
                self.types_fit(tc, cx, (ours, its))
                    || (self.at_the_notes(tc, cx, ours)).is_some_and(|ours| {
                        !self.b.noted_in && tc.m.conv_ty(cx.depth as usize, ours, its)
                    })
            }
            (ours, _) => ours.is_some() || !self.b.noted_in,
        };
        let f = fits.then(|| self.closed_over(tc, cx, over, t)).flatten();
        self.b.terms.extend(f.map(|f| (var.key, f)));
        f.is_some()
    }
}

/// Two values for one variable are known not to be one, at the type that either tells.
fn differ(tc: &mut Tc, cx: Cx, old: Val, new: Val) -> bool {
    agree(tc, cx, old, new).or_else(|| agree(tc, cx, new, old)) == Some(false)
}

/// The type of part `k` of a constructor or record of type `ty`.
fn type_of_part(tc: &mut Tc, v: Val, ty: Val, k: usize) -> Option<Val> {
    let (ty, all) = (tc.m.force(ty), tc.m.parts(v));
    let which = match (tc.m.view(v), tc.m.view(ty)) {
        (View::Con(c, _), _) if tc.builds(c, ty) => tc.m.con_ref(c).at,
        (View::Rec(labels, _), View::RecTy(..) | View::Record(..)) if labels == tc.m.labels(ty) => {
            FIELDS
        }
        _ => return None,
    };
    Some(tc.m.entry_type(ty, which, k, |_, j| all.get(j)))
}
