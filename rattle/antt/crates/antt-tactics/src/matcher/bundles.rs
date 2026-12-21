// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Variables under frames that are settled elsewhere: by another part of the place, by a type, or by a look-up.

use super::fit::{At, Fit, Mark};
use super::types::Writing;
use super::{Binds, Costly, Frame, Key, Var};
use crate::tc::Tc;
use antt_values::{Cx, Set, Tag, Val, View};
use std::cell::OnceCell;
use std::mem::replace;

/// How many choices of notes one pair may try for its bundles. The notes as they stand are the first, and types in sight tell the others:
/// each variable that waits multiplies their number. Running out is not reported.
const CHOICES: u32 = 64;
/// So many values in sight cost one unit, so that a bound ends the walk.
const TO_A_UNIT: usize = 1024;

/// What may be looked up.
#[derive(Clone, Copy, Default)]
pub(super) struct Look<'r> {
    pub in_brackets: &'r [Key],
    /// in a round of `simp`
    pub in_a_round: bool,
    /// The term for whose sake it is looked up, also while types are matched; with its type, if that was given.
    pub place: (Val, Option<Val>),
}

/// Where a match has failed at a variable with frames.
#[derive(Clone, Copy, Default)]
pub(super) struct Misses {
    /// At a projected one. This is forgotten where the miss lies inside a call that did not fit, or inside a record value.
    pub projected: bool,
    /// at one whose note is a record value, or at an applied one whose note may be put in
    pub lasting: bool,
}

impl Misses {
    pub fn asks_for_bundles(self) -> bool {
        self.projected || self.lasting
    }

    pub fn or(self, other: Misses) -> Misses {
        Misses {
            projected: self.projected || other.projected,
            lasting: self.lasting || other.lasting,
        }
    }
}

/// The search for one pair.
struct Search<'r> {
    cx: Cx,
    place: Val,
    look: Look<'r>,
    /// how many choices may still be tried
    left: u32,
    /// once it has been asked: the place gets no look-up
    barred: Option<bool>,
}

/// The variables under frames that were taken for anything, with their places; and the types in sight there, once they are asked for.
type Wild = (Vec<(Key, Val)>, OnceCell<Vec<Val>>);

/// A pattern that has missed at a variable with frames, how far the notes went before it was read, and what the reading has left.
type Missed<'b> = (Val, Mark, &'b Binds);

impl Fit<'_> {
    /// A whole match.
    pub fn whole(&mut self, tc: &mut Tc, cx: Cx, (p, place): (Val, Val), look: Look) -> bool {
        let mut search = Search {
            cx,
            place,
            look,
            left: CHOICES - 1,
            barred: None,
        };
        let came_to = self.with_bundles(tc, &mut search, p);
        let put_in = came_to.filter(|&it| it != p).map(|it| (p, it));
        self.b.put_in.extend(put_in);
        came_to.is_some()
    }

    /// η loses no fit: if the reading fails after η has shown something, the answer is that without η.
    fn fit_or_without_eta(&mut self, tc: &mut Tc, cx: Cx, both: (Val, Val)) -> bool {
        let (mark, shown) = (self.mark(), std::mem::take(&mut self.b.shown_by_eta));
        let mut yes = self.fit(tc, cx, both, At::Unknown);
        if !yes && std::mem::take(&mut self.b.shown_by_eta) {
            self.back_to(mark);
            (self.eta, self.b.missed) = (false, Misses::default());
            yes = self.fit(tc, cx, both, At::Unknown);
            self.eta = true;
        }
        self.b.shown_by_eta |= shown;
        yes
    }

    /// The pattern that fits: as it is, which comes first, or with bundles put in. Of the search for these, only the notes of the
    /// reading that fits are kept, with the reports that tell what they are worth.
    fn with_bundles(&mut self, tc: &mut Tc, s: &mut Search, p: Val) -> Option<Val> {
        tc.m.meter.probe();
        let mark = self.mark();
        self.b.missed = Misses::default();
        if self.fit_or_without_eta(tc, s.cx, (p, s.place)) {
            return Some(p);
        }
        (self.b.missed.asks_for_bundles() && !self.vars.sides).then_some(())?;
        let left = self.b.clone();
        let came_to = self.settle(tc, s, (p, mark, &left));
        if came_to.is_none() {
            self.back_to(mark);
        }
        let (found, b) = (replace(self.b, left), &mut *self.b);
        if came_to.is_some() {
            (b.terms, b.levels) = (found.terms, found.levels);
            (b.unread, b.numeral, b.shown_by_eta) =
                (found.unread, found.numeral, found.shown_by_eta);
        }
        came_to
    }

    /// After a field of a record value. Lemmas on records that are made of a bundle's fields would be read against every such record,
    /// so a miss in there waits for another road. That is asked for only if no miss outside tells as much.
    pub fn missed_in_a_record(&mut self, tc: &mut Tc, before: Misses) {
        let (missed, roads) = (&mut self.b.missed, &tc.matcher.other_roads);
        let is_told = before.projected || self.missed_around;
        let counts = || self.b.by_normal_forms || if is_told { roads.on } else { roads.asked() };
        missed.projected = missed.projected && counts();
        *missed = missed.or(before);
    }

    /// A projected variable has not fitted.
    pub fn misses(&mut self, tc: &mut Tc, key: Key) {
        self.b.missed.projected = true;
        self.b.missed.lasting |= self.b.of(key).is_some_and(|it| is_a_record(tc, it));
    }

    /// The pattern, with bundles put in, that fits. First it has to fit with each variable under frames taken for anything, and the
    /// notes' types have to fit their variables'.
    fn settle(&mut self, tc: &mut Tc, s: &mut Search, missed: Missed) -> Option<Val> {
        self.back_to(missed.1);
        self.wild = Some(Vec::new());
        let both = (missed.0, s.place);
        let fits =
            self.anew(|fit| fit.fit(tc, s.cx, both, At::Unknown) && fit.types_of_notes(tc, s.cx));
        let wild = self.wild.take().filter(|_| fits)?;
        self.put_in(tc, s, missed, &(wild, OnceCell::new()))
    }

    /// Each note's type is held against its variable's.
    fn types_of_notes(&mut self, tc: &mut Tc, cx: Cx) -> bool {
        let lenient = replace(&mut self.b.in_a_type, true);
        let (mut k, mut yes) = (0, true);
        while let Some(&note) = self.b.terms.get(k).filter(|_| yes) {
            let both = self.types_of(tc, cx, note);
            yes = both.is_none_or(|both| self.fit(tc, cx, both, At::Unknown));
            k += 1;
        }
        self.b.in_a_type = lenient;
        yes
    }

    /// If the notes or look-ups settle a bundle, the pattern is read again over the variables that are left, with the notes that were
    /// put in behind the earlier ones. Else what is in sight may tell more.
    fn put_in(
        &mut self,
        tc: &mut Tc,
        s: &mut Search,
        missed @ (p, mark, had): Missed,
        wild: &Wild,
    ) -> Option<Val> {
        tc.m.meter.probe();
        let (all, in_brackets) = (self.vars.terms, s.look.in_brackets);
        let framed = Vec::from_iter(all.iter().map(|it| wild.0.iter().any(|w| w.0 == it.key)));
        let open = |fit: &Self, it: &Var| fit.b.of(it.key).is_none();
        let sought = |fit: &Self, it: &Var| open(fit, it) && in_brackets.contains(&it.key);
        let last = (all.iter().zip(&framed)).rposition(|(it, &framed)| framed && sought(self, it));
        let shown = |(it, &framed): (&Var, &bool)| framed && self.settles(tc, self.b.of(it.key));
        (last.is_some() || all.iter().zip(&framed).any(shown)).then_some(())?;
        let levels = self.b.levels.clone();
        let mut writing = tc.writing(s.cx, all, &levels);
        let Some((typed, left)) = self.along(tc, s, &framed, &mut writing) else {
            let (before, after) = all.split_at(last?);
            let plain = |it: &&Var| open(self, it) && !in_brackets.contains(&it.key);
            let awaited = Vec::from_iter(before.iter().filter(plain).map(|it| it.key));
            let later = Vec::from_iter(after.iter().filter(plain).copied());
            return self.told_in_sight(tc, s, missed, (&awaited, &later), wild);
        };
        let new = tc.write_in(&writing, p)?;
        self.back_to(mark);
        for note in typed {
            if self.b.of(note.0).is_none() {
                self.b.terms.push(note);
            }
        }
        self.b.levels.clone_from(&levels);
        (self.b.unread, self.b.shown_by_eta) = (had.unread, had.shown_by_eta);
        self.over(&left, |fit| fit.with_bundles(tc, s, new))
    }

    /// Whether the pattern may fit once this stands for a variable under frames.
    fn settles(&self, tc: &mut Tc, value: Option<Val>) -> bool {
        value.is_some_and(|it| self.b.applied.0 || is_a_record(tc, it))
    }

    /// Goes along the telescope, and writes each variable's type with the values so far. Up to the last variable under frames that may be
    /// settled, a note is put in if it has its type, and so is what a look-up finds. One whose type names an open variable, or that
    /// fails while a level is open, is left out. Gives the values, and the variables that have none at their types; nothing, if a
    /// note has another type or no bundle is settled.
    fn along(
        &mut self,
        tc: &mut Tc,
        s: &mut Search,
        framed: &[bool],
        writing: &mut Writing,
    ) -> Option<(Vec<(Key, Val)>, Vec<Var>)> {
        let (all, in_brackets) = (self.vars.terms, s.look.in_brackets);
        let may_serve = |it: &Var| self.b.of(it.key).is_some() || in_brackets.contains(&it.key);
        let reach = (all.iter().zip(framed)).rposition(|(it, &framed)| framed && may_serve(it))?;
        let levels_are_known = self.b.has_each_of(self.vars.levels);
        let (mut typed, mut left, mut open) = (Vec::new(), Vec::<Var>::new(), Vec::new());
        let mut serves = false;
        for (k, var) in all.iter().enumerate() {
            let (text, last) = (tc.written_over(writing, var.ty)?, all.len() as u32 - 1);
            let ty = writing.value(tc, text);
            let mut blanks = Vec::new();
            tc.m.open_blanks_of(text, &mut blanks);
            let waits = (open.iter()).any(|&j| tc.m.terms.mentions(text, last - j, last - j + 1))
                || (left.iter()).any(|it| blanks.iter().any(|&b| it.key == Key::Blank(b)));
            let note = self.b.of(var.key).filter(|_| k <= reach);
            let sought = note.is_none() && framed[k] && in_brackets.contains(&var.key);
            let value = match note {
                _ if waits => None,
                Some(it) if tc.is_of(s.cx, it, ty) => note,
                Some(_) if levels_are_known => return None,
                None if sought && levels_are_known => self.look_up(tc, s, ty),
                _ => None,
            };
            serves = serves || framed[k] && (sought && value.is_some() || self.settles(tc, value));
            match (value, var.key) {
                (Some(it), key) => {
                    writing.put(k, var, it);
                    typed.push((key, it));
                    continue;
                }
                (None, Key::Rigid(l)) => writing.put(k, var, tc.m.var(l as usize, ty)),
                (None, Key::Blank(_)) => {}
            }
            open.push(k as u32);
            left.push(Var { ty, ..*var });
        }
        serves.then_some((typed, left))
    }

    /// What a look-up finds, if it is a record value or other roads are open. One that is barred counts as made.
    fn look_up(&mut self, tc: &mut Tc, s: &mut Search, ty: Val) -> Option<Val> {
        if *(s.barred).get_or_insert_with(|| gets_no_look_up(tc, s.cx, s.look)) {
            tc.look_ups += 1;
            return None;
        }
        let found = tc.look_up(s.cx, ty)?;
        (is_a_record(tc, found) || tc.matcher.other_roads.asked()).then_some(found)
    }

    /// A look-up may wait for an earlier variable, which the type of a later one may tell, held against the types in sight.
    /// The first that tells something is taken. Neither kind stands in `⦃ ⦄`.
    fn told_in_sight(
        &mut self,
        tc: &mut Tc,
        s: &mut Search,
        missed: Missed,
        (awaited, later): (&[Key], &[Var]),
        wild: &Wild,
    ) -> Option<Val> {
        (!awaited.is_empty() && tc.is_still_paid(Costly::AtInstances)).then_some(())?;
        let had = (self.b.terms.clone(), self.b.levels.clone());
        let lenient = replace(&mut self.b.in_a_type, true);
        let mut told = Vec::new();
        for teller in later {
            for &its in wild.1.get_or_init(|| in_sight(tc, s.cx, &wild.0)) {
                self.wild = Some(Vec::new());
                let tells = self.anew(|fit| {
                    fit.fit(tc, s.cx, (teller.ty, its), At::Unknown)
                        && awaited.iter().any(|&it| fit.b.of(it).is_some())
                        && fit.types_of_notes(tc, s.cx)
                });
                let b = &mut *self.b;
                let notes = (
                    replace(&mut b.terms, had.0.clone()),
                    replace(&mut b.levels, had.1.clone()),
                );
                told.extend(tells.then_some(notes));
            }
            if !told.is_empty() {
                break;
            }
        }
        (self.b.in_a_type, self.wild) = (lenient, None);
        for notes in told {
            s.left = s.left.checked_sub(1)?;
            (self.b.terms, self.b.levels) = notes;
            let came_to = self.put_in(tc, s, missed, wild);
            if came_to.is_some() {
                return came_to;
            }
        }
        None
    }
}

fn is_a_record(tc: &mut Tc, v: Val) -> bool {
    tc.m.force(v).tag() == Tag::Rec
}

/// The types of the calls, stuck values and literals at these places and inside them, the outer first, each once.
fn in_sight(tc: &mut Tc, cx: Cx, places: &[(Key, Val)]) -> Vec<Val> {
    let mut work = std::collections::VecDeque::from_iter(places.iter().map(|it| it.1));
    let (mut seen, mut types) = (Set::default(), Vec::<Val>::new());
    while let Some(v) = work.pop_front() {
        let v = tc.fold(v);
        if !seen.insert(v) {
            continue;
        }
        tc.m.meter.tick(u64::from(seen.len() % TO_A_UNIT == 0));
        if (v.neutral() || antt_values::Machine::is_literal(v))
            && let Some(ty) = tc.type_in(cx, v)
            && !(types.iter()).any(|&it| tc.m.conv_ty(cx.depth as usize, it, ty))
        {
            types.push(ty);
        }
        match (tc.spine(v), tc.m.view(v)) {
            (Some(s), _) => work.extend(s.arguments()),
            (_, View::Con(_, parts)) => work.extend(parts.iter()),
            _ => work.extend(tc.constant(v).iter().flat_map(|it| it.1.iter())),
        }
    }
    types
}

/// η makes all elements of the place's type equal; or, in a round of `simp`, the place is a call that has not come to its explicit arguments.
fn gets_no_look_up(tc: &mut Tc, cx: Cx, look: Look) -> bool {
    let (t, ty) = (tc.m.open(look.place.0), look.place.1);
    look.in_a_round && lacks_an_instance(tc, t)
        || (ty.or_else(|| tc.own_type(t))).is_some_and(|ty| tc.has_one_element(cx, ty))
}

/// A call that has been given implicit arguments only, and still lacks one in `⦃ ⦄`.
fn lacks_an_instance(tc: &mut Tc, t: Val) -> bool {
    let Some(s) = tc.spine(t) else {
        return false;
    };
    let (View::Call(d, ..) | View::Rigid(d, ..)) = tc.m.view(s.head) else {
        return false;
    };
    let Some(row) = tc.row_of_def(d) else {
        return false;
    };
    let (given, marks) = (s.frames.len(), &row.telescope);
    s.frames.iter().all(|it| matches!(it, Frame::App(_)))
        && marks.iter().take(given).all(Option::is_some)
        && (marks.iter().skip(given).flatten()).any(|it| it.instance)
}
