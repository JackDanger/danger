// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The part of the goal at which an equation's side is read.

use super::Call;
use super::family::{Look, sought};
use super::head::levels_written_again;
use super::open::{Open, is_own};
use super::settle::{OF_ANOTHER_TYPE, Settling};
use super::told::{FOR_WORDS, is_tried};
use crate::added::*;
use crate::matcher::{Binds, Key};
use crate::motive::{Found, Pattern, Search, Target};
use crate::no::{Class, Part};
use crate::walk::IN_THE_CASES;
use crate::{No, Res, Tc};
use antt_tree::call::For;
use antt_tree::finding::Kind;
use antt_values::{BlankId, FIRST_BLANK, Set, Val};

/// The instances that are read right, if any is; of these the plain fits, if any is.
fn the_best(found: &Found) -> impl Iterator<Item = &Binds> {
    let rank = |it: &Binds| (it.misread, it.late);
    let best = found.instances.iter().map(rank).min();
    (found.instances.iter()).filter(move |it| Some(rank(it)) == best)
}

/// The pattern for a search that ends at the place which is taken.
fn for_one_place(over: &Pattern, shown: &[BlankId]) -> Pattern {
    let mut it = over.clone();
    let keys = over.terms.iter().map(|it| it.key);
    let keys = keys.filter(|it| matches!(it, Key::Blank(b) if shown.contains(b)));
    it.first_alone = Some(keys.collect());
    it
}

/// The side is one of the pattern's variables and no more.
fn is_bare(tc: &mut Tc, over: &Pattern, side: Val) -> bool {
    let side = tc.fold(side);
    let Some(spine) = tc.spine(side) else {
        return false;
    };
    let key = tc.key_of(spine.head);
    let its = |it: &crate::matcher::Var| Some(it.key) == key;
    (over.terms.iter().find(|it| its(it))).is_some_and(|it| spine.frames.len() as u32 == it.own)
}

impl Call {
    /// If a last try has served and no last term follows, no entry without a hole may leave a level open: nothing would tell it.
    /// The refusal stands at an equation: for a given, at the first.
    pub fn levels_have_closed(&self, tc: &mut Tc) -> Res {
        if !self.by_a_last_try {
            return Ok(());
        }
        let equations = (self.list.equations.iter().enumerate()).map(|(k, it)| (k, &it.entry));
        for (k, it) in equations.chain(self.list.givens.iter().map(|it| (0, &it.entry))) {
            if it.blanks.iter().all(|it| it.1 != For::Hole)
                && let Some(&p) = tc.pattern_of(&[], it.term).levels.first()
            {
                let level = tc.m.level_param(p);
                let shown = (tc.cx, tc.m.universe_at(level), "Type");
                return Err(self.path_is_open(tc, k, shown, Err(p)));
            }
        }
        Ok(())
    }
}

impl Settling<'_> {
    fn search(&self, tc: &mut Tc, over: &Pattern, (a, ty): (Val, Val), late: bool) -> Res<Found> {
        let target = Target {
            late,
            ..sought(a, ty)
        };
        let search = Search {
            root: tc.cx,
            start: tc.cx,
            goal: self.call.whole,
            target,
            pattern: Some(over),
            opened: &self.call.list.opened,
        };
        let before = std::mem::replace(&mut tc.doing, self.call.doing(self.k));
        let found = search.run(tc);
        tc.doing = before;
        found
    }

    /// Under these notes, which have been held: `Some(true)`, a plain fit with nothing waiting; `Some(false)`, each plain fit waits; else none.
    /// A side that the notes close counts as `Some(true)` if it occurs at all.
    pub fn applies(&self, tc: &mut Tc, over: &Pattern, noted: &Binds) -> Option<bool> {
        let side = [self.path.from, self.path.at];
        let [a, ty] = side.map(|v| tc.noted_in(tc.cx, v, over, &noted.terms, &noted.levels));
        if !tc.is_open(tc.cx, a) {
            let look = Look::new(tc, self.call.whole, (a, ty), &self.call.list.opened);
            return look.search(tc).run(tc).ok()?.body.map(|_| true);
        }
        let mut rest = over.clone();
        rest.terms.retain(|it| noted.of(it.key).is_none());
        (rest.levels).retain(|&p| noted.levels.iter().all(|it| it.0 != p));
        for var in &mut rest.terms {
            var.ty = tc.noted_in(tc.cx, var.ty, over, &noted.terms, &noted.levels);
        }
        if is_bare(tc, &rest, a) {
            return None;
        }
        let found = self.search(tc, &rest, (a, ty), true).ok()?;
        let plain = found.instances.iter().filter(|it| !it.late);
        plain.map(|it| it.waiting.is_empty()).max()
    }

    /// Reads what the side leaves open off the goal. `compared`: the list has gone first, and a place is
    /// sought only if the side shows nothing but arguments.
    pub fn place(&mut self, tc: &mut Tc, compared: bool) -> Res {
        if self.args.is_empty() {
            return self.by_levels(tc);
        }
        loop {
            let (open, side) = (self.open(tc), (self.path.from, self.path.at));
            let shown = tc.open_blanks(side.0);
            let an_argument = |b: &BlankId| open.iter().any(|it| it.blank == *b);
            if shown.is_empty() || compared && !shown.iter().all(an_argument) {
                return Ok(());
            }
            let mut over = for_one_place(&self.pattern(tc), &shown);
            over.under_binders = true;
            if is_bare(tc, &over, side.0) {
                if self.goes_on(tc, true)? {
                    continue;
                }
                if let Some((open, shown)) = tc.hangs_on(side.0) {
                    return Err(self.call.path_is_open(
                        tc,
                        self.k,
                        (tc.cx, shown, "Endpoint"),
                        open,
                    ));
                }
                let (kind, code) = (
                    Kind::RewriteUndetermined,
                    "rw-side-to-find-is-a-bare-variable",
                );
                return Err(self.call.no(kind, Class::EntryUnusable, code, self.at));
            }
            let told = match self.args.iter().any(|it| it.stands == For::Guard) {
                true => levels_written_again(tc, self.call.list.equations[self.k].entry.term),
                false => Vec::new(),
            };
            over.levels.retain(|p| !told.contains(p));
            let found = self.search(tc, &over, side, true)?;
            let road = std::mem::take(&mut tc.matcher.other_roads.on);
            let rank = |it: &(usize, &Binds)| {
                let untyped =
                    |&key: &Key| it.1.of(key).and_then(|v| tc.type_in(tc.cx, v)).is_none();
                let (it, waits) = (it.1, !it.1.waiting.is_empty());
                (
                    waits,
                    waits && (it.doubtful || it.waiting.iter().any(untyped)),
                )
            };
            let Some((nth, best)) = the_best(&found).enumerate().min_by_key(rank) else {
                if self.waits_on_its_text(tc, &open, &shown) && self.goes_on(tc, true)? {
                    continue;
                }
                return Err(self.no_place(tc, &over, &found));
            };
            if !best.waiting.is_empty() && self.fills_beside(tc, &found)? {
                self.records(tc, true)?;
                continue;
            }
            self.call.by_a_last_try |= road;
            self.tells(tc, &over, (nth, best), road);
            return self.takes_place(tc, &open, best);
        }
    }

    /// The side shows a blank of the task that is no open argument, or an argument whose type names a check.
    fn waits_on_its_text(&self, tc: &mut Tc, open: &[Open], shown: &[BlankId]) -> bool {
        let checks = self.that_wait(tc, For::Check);
        shown
            .iter()
            .any(|&b| match open.iter().find(|it| it.blank == b) {
                Some(it) => (tc.open_blanks(it.var.ty).iter()).any(|b| checks.contains(b)),
                None => is_own(tc, b),
            })
    }

    /// Fills by givens the arguments that no instance shows and whose types name only such arguments.
    fn fills_beside(&mut self, tc: &mut Tc, found: &Found) -> Res<bool> {
        let (began, mut free) = (tc.m.moves(), self.unfilled(tc));
        free.retain(|arg| the_best(found).all(|it| it.of(arg.var.key).is_none()));
        let mut named = Vec::from_iter(free.into_iter().map(|it| (it, tc.open_blanks(it.var.ty))));
        loop {
            let (had, all) = (
                named.len(),
                Set::from_iter(named.iter().map(|it| it.0.blank)),
            );
            named.retain(|it| it.1.iter().all(|b| all.contains(b)));
            if named.len() == had {
                break;
            }
        }
        let mut free = Vec::from_iter(named.into_iter().map(|it| it.0));
        loop {
            let moves = tc.m.moves();
            if !self.fills(tc, Some(&free))? || tc.m.moves() == moves {
                return Ok(tc.m.moves() != began);
            }
            free.retain(|it| tc.m.solution(it.blank).is_none());
        }
    }

    fn takes_place(&mut self, tc: &mut Tc, open: &[Open], best: &Binds) -> Res {
        self.path.was_found(tc, best);
        if tc.m.open_blanks()[1] > 0 {
            self.taken = Some((tc.m.quote(tc.cx, self.path.from), best.clone()));
        }
        for &key in &best.waiting {
            self.waiting.extend(self.arg_of(key).zip(best.of(key)));
        }
        match self.commits(tc, open, best)? {
            Ok(()) => Ok(()),
            Err((b, there)) => Err(self.does_not_fit(tc, b, there)),
        }
    }

    /// A last try for a side in which nothing is open but levels: it shows all that the equation leaves open, and the place tells each.
    fn by_levels(&mut self, tc: &mut Tc) -> Res {
        let mut own = Vec::new();
        for &l in &self.entry.levels {
            let l = tc.m.solved_level(l);
            let open = tc.m.terms.level_pairs(l).filter(|it| it.0 >= FIRST_BLANK);
            own.extend(open.map(|it| Err(it.0)));
        }
        if own.is_empty() {
            return Ok(());
        }
        let (side, mut shown) = ((self.path.from, self.path.at), Vec::new());
        let written = tc.without_lets(tc.cx, side.0);
        (tc.m).every_open_in_term(written, &mut Default::default(), &mut shown);
        let same =
            shown.iter().all(|it| own.contains(it)) && own.iter().all(|it| shown.contains(it));
        if !(same && tc.may_try_again()) {
            return Ok(());
        }
        let mut over = self.pattern(tc);
        (over.first_alone, over.under_binders) = (Some(Vec::new()), true);
        let found = tc.a_look(IN_THE_CASES, |tc| self.search(tc, &over, side, true));
        tc.matcher.other_roads.on = false;
        let Some(found) = found.transpose()? else {
            return Ok(());
        };
        let Some(it) = the_best(&found).next() else {
            return Err(self.no_place(tc, &over, &found));
        };
        if !it.has_each_of(&over.levels) {
            return Ok(());
        }
        self.call.by_a_last_try = true;
        self.tells(tc, &over, (0, it), false);
        self.takes_place(tc, &[], it)
    }

    /// What is told of the choice, where someone will read it.
    fn tells(&mut self, tc: &mut Tc, over: &Pattern, (nth, best): (usize, &Binds), road: bool) {
        let (cx, at, whole) = (tc.cx, self.at, self.call.in_words());
        let advises = tc.advises();
        let read = tc.read_by_others() || tc.stands.unfoldable;
        let data = |tc: &mut Tc| antt_refiner::may_hold_data(tc.m, cx, self.call.whole);
        if !(advises || tc.has_a_hole() || read && (self.call.at_h || data(tc))) {
            return;
        }
        let (side, depth) = ((self.path.from, self.path.at), cx.depth as usize);
        if best.idle && advises {
            let fields = vec![
                ("taken", Part::Val(cx, side.0)),
                ("its_type", Part::Val(cx, side.1)),
            ];
            (self.notes).push((at, "rw-took-a-side-that-computes-away", fields));
        }
        let mut all = over.clone();
        all.first_alone = None;
        let others = tc.for_a_note(FOR_WORDS, |tc| {
            tc.matcher.other_roads.on = road;
            let found = self.search(tc, &all, side, true).unwrap_or_default();
            tc.matcher.other_roads.on = false;
            // (only values that tell their types can be compared before anything is solved)
            let differs = |it: &&Binds| {
                best.terms.iter().any(|&(key, a)| {
                    let b = it.of(key).filter(|&b| a != b);
                    let both = b.and_then(|b| Some((b, tc.type_in(cx, a)?, tc.type_in(cx, b)?)));
                    both.is_some_and(|(b, ty, its)| {
                        !(tc.m.conv_ty(depth, ty, its) && tc.m.conv(depth, ty, a, b))
                    })
                })
            };
            the_best(&found).filter(differs).count()
        });
        if let Some(others @ 1..) = others {
            self.path.chosen = true;
            let fields = vec![
                ("whole", Part::Word(whole)),
                ("taken", Part::Val(cx, side.0)),
                ("others", Part::Number(others as i128)),
                ("passed_a_place", Part::Flag(nth > 0)),
            ];
            self.notes.push((at, "rw-took-the-first-instance", fields));
        }
    }

    fn no_place(&mut self, tc: &mut Tc, over: &Pattern, found: &Found) -> Box<No> {
        let (kind, class) = (Kind::RewriteNoOccurrence, Class::NothingFound);
        if let Some(no) = self.shows_a_recursion(tc, &[self.path.from]) {
            return no;
        }
        if let Some((Key::Blank(b), there)) = found.passed_over {
            return self.looks_like(tc, OF_ANOTHER_TYPE, b, there);
        }
        if let Some(no) = self.waits_for_more(tc, None, &[self.path.from, self.path.at]) {
            return no;
        }
        let (cx, path) = (tc.cx, self.path);
        let no = (self
            .call
            .no(kind, class, "rw-no-part-is-an-instance", self.at))
        .with("whole", Part::Val(cx, self.call.whole))
        .with("side", Part::Val(cx, path.from));
        tc.has_refused(&no);
        let told = !(is_tried(tc) || is_bare(tc, over, path.to)) && tc.is_the_last_run();
        let turned = told && tc.for_words(|tc| self.the_other_side_fits(tc, over));
        let turned = turned.then(|| self.call.turned(self.k));
        let unsought = tc.open_blanks(path.from).into_iter().any(|b| {
            is_own(tc, b)
                && self.arg_of(Key::Blank(b)).is_none()
                && !self.call.list.is_a_hole(tc, b)
        });
        let unsought = unsought.then(|| Part::Form("rw-a-blank-is-not-sought", Vec::new()));
        no.with("the_other_side_fits", turned.unwrap_or(Part::Absent))
            .with("@vain", Part::Val(cx, self.call.whole))
            .with("@more", found.says_if_cut())
            .with("@more", unsought.unwrap_or(Part::Absent))
            .with("@more", super::one_more(cx, self.call.whole, path.from))
    }

    /// Whether the other side has a plain fit that settles all that this side shows.
    fn the_other_side_fits(&self, tc: &mut Tc, over: &Pattern) -> bool {
        let side = (self.path.to, self.path.at);
        let mut other = for_one_place(over, &tc.open_blanks(side.0));
        other.under_binders = false;
        let found = tc.a_later_step(IN_THE_CASES, |tc| self.search(tc, &other, side, false));
        tc.matcher.other_roads.on = false;
        let shown = tc.open_blanks(self.path.from);
        let tells = |it: &Binds| {
            it.waiting.is_empty() && shown.iter().all(|&b| it.of(Key::Blank(b)).is_some())
        };
        found.is_some_and(|it| it.is_ok_and(|it| it.instances.iter().any(tells)))
    }
}
