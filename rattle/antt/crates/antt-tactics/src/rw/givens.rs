// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The terms of the list as arguments of an equation.

use super::list::Given;
use super::open::{Open, is_own, marked, settle};
use super::settle::Settling;
use crate::added::*;
use crate::list::Opened;
use crate::matcher::{Binds, Vars};
use crate::motive::Pattern;
use crate::no::{Class, Part};
use crate::{No, Res, Tc};
use antt_tree::call::For;
use antt_tree::finding::Kind;
use antt_values::{BlankId, Val, View};

/// What a type that fits shows of the arguments that are open.
#[derive(Clone, Default)]
struct Fit {
    /// each note has been held to its type
    noted: Binds,
    /// it rests on a reading under binders
    beneath: bool,
}

/// Whether a term of type `its` may stand where `wanted` is, a type over the pattern's unknowns. `read` has the notes so far and the
/// switches, and tells afterward whether a late reading may fit. Nothing is solved. While a type is open conversion cannot tell, and the
/// match decides.
fn fit(tc: &mut Tc, over: &Pattern, (wanted, its): (Val, Val), read: &mut Binds) -> Option<Fit> {
    let (cx, depth, firm) = (tc.cx, tc.cx.depth as usize, read.clone());
    let wanted = tc.noted_in(cx, wanted, over, &firm.terms, &firm.levels);
    let [a, b] = [wanted, its].map(|ty| tc.m.force(ty));
    if tc.shape(a) != tc.shape(b) && !(tc.undetermined(a) || tc.undetermined(b)) {
        return None;
    }
    let (vars, is_open) = (
        Vars::new(&over.terms, &over.levels, true),
        tc.is_open(cx, its),
    );
    let closed = !(is_open || tc.is_open(cx, wanted));
    if closed || !tc.instance(cx, vars, (wanted, its), read) {
        let converts = tc.one_former(wanted, its) && tc.m.conv_ty(depth, wanted, its);
        let (noted, beneath) = (firm, false);
        return converts.then_some(Fit { noted, beneath });
    }
    let mut noted = read.clone();
    (noted.in_a_type, noted.noted_in) = (true, true);
    let beneath = noted.unread && tc.read_on(cx, vars, (wanted, its), &mut noted) == Some(true);
    (noted.in_a_type, noted.unread) = (false, false);
    tc.noted_well(cx, over, &mut noted, false).then_some(())?;
    let wanted = tc.noted_in(cx, wanted, over, &noted.terms, &noted.levels);
    (is_open || tc.is_open(cx, wanted) || tc.m.conv_ty(depth, wanted, its))
        .then_some(Fit { noted, beneath })
}

/// Givens for some of the arguments at record types.
#[derive(Clone, Default)]
struct Choice {
    /// each argument with the number of its given
    taken: Vec<(Open, usize)>,
    fit: Fit,
}

/// The choices so far: the first, and once there are two the best, with its rank.
type Best = Option<(Choice, Option<u8>)>;

impl Settling<'_> {
    /// The givens that may fill an argument of this equation.
    fn givens(&self) -> impl Iterator<Item = usize> + use<> {
        let own = self.call.list.equations[self.k].given;
        (0..self.call.list.givens.len()).filter(move |&g| Some(g) != own)
    }

    /// One pass over the open arguments, or over `among` alone: each takes the first given that fits. Whether one has.
    /// The pass over all is skipped if nothing has been solved since the last one.
    pub fn fills(&mut self, tc: &mut Tc, among: Option<&[Open]>) -> Res<bool> {
        let again = among.is_none() && self.in_vain.replace(tc.m.moves()) == Some(tc.m.moves());
        Ok(!again && self.fills_each(tc, among, false)?)
    }

    /// One more pass, with the late reading on for the givens that it may fit.
    pub fn fills_late(&mut self, tc: &mut Tc) -> Res<bool> {
        Ok(!self.may_fit_late.is_empty() && self.fills_each(tc, None, true)?)
    }

    fn fills_each(&mut self, tc: &mut Tc, among: Option<&[Open]>, late: bool) -> Res<bool> {
        let all = among.map_or_else(|| self.unfilled(tc), Vec::from);
        if all.is_empty() || self.givens().next().is_none() {
            return Ok(false);
        }
        let (over, mut any) = (tc.pattern_of(&all, self.entry.term), false);
        for arg in all {
            any |= tc.m.solution(arg.blank).is_none() && self.fills_one(tc, &over, arg, late)?;
        }
        Ok(any)
    }

    fn fills_one(&mut self, tc: &mut Tc, over: &Pattern, arg: Open, late: bool) -> Res<bool> {
        if tc.takes_no_given(arg.var.ty) {
            return Ok(false);
        }
        for g in self.givens() {
            let mut read = Binds::default();
            (read.opens_wheres.0, read.late) = (true, late && self.may_fit_late.contains(&g));
            let both = (arg.var.ty, self.call.list.givens[g].entry.ty);
            if let Some(fit) = fit(tc, over, both, &mut read) {
                self.takes_givens(tc, &fit.noted, &[(arg, g)], true)?;
                self.compares(tc)?;
                return Ok(true);
            }
            self.may_fit_late.extend(read.may_fit_late.then_some(g));
        }
        Ok(false)
    }

    /// `spares`: as in [`goes_in`].
    fn takes_givens(
        &mut self,
        tc: &mut Tc,
        noted: &Binds,
        taken: &[(Open, usize)],
        spares: bool,
    ) -> Res {
        let mut others = self.open(tc);
        others.retain(|it| taken.iter().all(|t| t.0.blank != it.blank));
        let done = self.commits(tc, &others, noted)?.is_ok();
        for &(arg, g) in taken {
            self.call.list.givens[g].filled = true;
            let (it, wanted) = (&self.call.list.givens[g], arg.var.ty);
            let typed = done && types_meet(tc, wanted, &it.entry);
            if typed {
                settle(tc, &it.entry, false)?;
            }
            if !(typed && it.goes_in(tc, arg, spares)) {
                if let Some(no) = self.waits_for_more(tc, Some(g), &[it.entry.ty, wanted]) {
                    return Err(no);
                }
                let (kind, code) = (Kind::RewriteUndetermined, "rw-given-does-not-fit");
                return Err((No::new(kind, Class::EntryUnusable, code, self.at))
                    .with("given", Part::Tm(tc.cx, it.entry.term))
                    .with("wanted", Part::Val(tc.cx, wanted)));
            }
        }
        Ok(())
    }

    /// Fills the arguments at declared record types. `may_leave`: one that a given fits may stay open all the same.
    pub fn records(&mut self, tc: &mut Tc, may_leave: bool) -> Res {
        let all = self.unfilled(tc);
        if all.is_empty() || self.givens().next().is_none() {
            return Ok(());
        }
        let (over, mut best) = (self.pattern(tc), None);
        self.chooses(tc, (&over, may_leave), &all, Choice::default(), &mut best);
        match best {
            Some((it, _)) if !it.taken.is_empty() => {
                self.takes_givens(tc, &it.fit.noted, &it.taken, false)
            }
            _ => Ok(()),
        }
    }

    /// Goes through the choices for `rest` in the list's order. Whether one has been met that none can better.
    fn chooses(
        &mut self,
        tc: &mut Tc,
        how: (&Pattern, bool),
        rest: &[Open],
        so_far: Choice,
        best: &mut Best,
    ) -> bool {
        tc.m.meter.probe();
        let (cx, over, noted) = (tc.cx, how.0, &so_far.fit.noted);
        let mut rest = rest.iter();
        let next = rest.find(|it| {
            noted.of(it.var.key).is_none() && {
                let ty = tc.noted_in(cx, it.var.ty, over, &noted.terms, &noted.levels);
                let ty = tc.m.force(ty);
                matches!(tc.m.view(ty), View::Record(..))
            }
        });
        let Some(&arg) = next else {
            return self.ranks(tc, over, so_far, best);
        };
        let mut plainly = false;
        for g in self.givens() {
            let given = &self.call.list.givens[g];
            let (both, val) = ((arg.var.ty, given.entry.ty), given.val);
            let Some(mut fit) = fit(tc, over, both, &mut noted.clone()) else {
                continue;
            };
            // (before the place is known a match is not enough: the value is held to a closed type)
            let wanted = tc.noted_in(cx, both.0, over, &fit.noted.terms, &fit.noted.levels);
            if tc.is_open(cx, wanted) || !tc.held(cx, val, wanted) {
                continue;
            }
            plainly |= !fit.beneath;
            fit.beneath |= so_far.fit.beneath;
            fit.noted.terms.push((arg.var.key, val));
            let taken = [&so_far.taken[..], &[(arg, g)]].concat();
            if self.chooses(tc, how, rest.as_slice(), Choice { taken, fit }, best) {
                return true;
            }
        }
        (how.1 || !plainly) && self.chooses(tc, how, rest.as_slice(), so_far, best)
    }

    /// Keeps the better of `it` and the best so far; whether none can better it. A single choice is not ranked, so it costs no search.
    fn ranks(&mut self, tc: &mut Tc, over: &Pattern, it: Choice, best: &mut Best) -> bool {
        let mut rank = |it: &Choice| match self.applies(tc, over, &it.fit.noted) {
            Some(plainly) => u8::from(!plainly),
            None => 2 + u8::from(it.fit.beneath),
        };
        let Some((held, known)) = best else {
            *best = Some((it, None));
            return false;
        };
        let old = *known.get_or_insert_with(|| rank(held));
        let new = if old == 0 { 0 } else { rank(&it) };
        if new < old {
            (*held, *known) = (it, Some(new));
        }
        new == 0
    }
}

/// Unifies the types. What unification is not forced to, such as a level at its bound, is read off the type that is wanted.
fn types_meet(tc: &mut Tc, wanted: Val, it: &Opened) -> bool {
    tc.unify(None, wanted, it.ty) || {
        let (cx, own, mut told) = (tc.cx, tc.left_open(it.term, it, &[it.ty]), Binds::default());
        let over = tc.pattern_of(&own, it.term);
        let vars = Vars::new(&over.terms, &over.levels, true);
        tc.instance(cx, vars, (it.ty, wanted), &mut told)
            && tc.noted_well(cx, &over, &mut told, false)
            && tc.commit(&own, &told).is_ok()
            && tc.unify(None, wanted, it.ty)
    }
}

impl Given {
    /// Unification takes no recursive call that waits, so such a term is put in as it stands.
    fn goes_in(&self, tc: &mut Tc, arg: Open, spares: bool) -> bool {
        let recurs = !marked(tc, &self.entry, For::Recursion).is_empty();
        let val = tc.fold(self.val);
        let val = tc.eta_short(val).unwrap_or(val);
        recurs && puts(tc, arg, val) || goes_in(tc, arg, val, spares)
    }
}

/// Solves the argument by the value. `spares`: if unification fails and the value shows a hole from outside, that is no refusal; the value is
/// put in with no comparison where [`puts`] allows it, else the argument stays open.
pub fn goes_in(tc: &mut Tc, arg: Open, val: Val, spares: bool) -> bool {
    tc.unify(Some(arg.var.ty), arg.val, val) || {
        let open = tc.open_blanks(val);
        let outside = |b: &BlankId| tc.open.get(b.0 as usize);
        let a_hole = (open.iter().filter_map(outside)).any(|it| it.stands.is_a_hole());
        let spared = spares && a_hole;
        if spared {
            puts(tc, arg, val);
        }
        spared
    }
}

/// Solves an open blank of the task that is no guard, with no comparison, unless the value shows that blank. Whether it has.
fn puts(tc: &mut Tc, arg: Open, val: Val) -> bool {
    let own = is_own(tc, arg.blank) && arg.stands != For::Guard;
    let puts =
        own && tc.m.solution(arg.blank).is_none() && !tc.open_blanks(val).contains(&arg.blank);
    if puts {
        tc.m.solve(arg.blank, val, None);
    }
    puts
}
