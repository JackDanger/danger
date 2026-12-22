// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What an equation leaves open, and the sources that settle it, the strongest first: givens at record types, the place, other givens,
//! units and instances, checks that waited, side conditions, givens by a late fit.

use super::Call;
use super::givens::goes_in;
use super::head::{implicit_name, shows_what_was_compared};
use super::open::{Open, as_a_blank, blank_at_the_head, is_own, marked, settle};
use super::path::Path;
use super::told::{STANDS, entry, is_tried};
use crate::added::*;
use crate::list::Opened;
use crate::matcher::{Binds, Key};
use crate::motive::Pattern;
use crate::no::{Class, Fields, Part};
use crate::written::{How, Written};
use crate::{No, Res, Tc};
use antt_tree::Place;
use antt_tree::call::For;
use antt_tree::finding::Kind;
use antt_values::{BlankId, Name, Set, Tm, Val};

/// The state of one equation until nothing in it is open.
pub struct Settling<'c> {
    pub call: &'c mut Call,
    pub k: usize,
    pub at: Place,
    /// the entry, applied to a blank for each argument that its text leaves off
    pub entry: Opened,
    /// those blanks, with their binders' names
    pub off: Vec<(BlankId, Name)>,
    pub path: Path,
    /// all that was open at first and that a place may show, in the order by which refusals count
    pub args: Vec<Open>,
    /// the values that the place shows for arguments whose types are open
    pub waiting: Vec<(Open, Val)>,
    /// the side as it was sought, and what the place has shown
    pub taken: Option<(Tm, Binds)>,
    /// `Machine::moves` when all givens were last tried: while it has not moved, trying them again finds nothing
    pub in_vain: Option<u32>,
    /// the givens that a late reading may fit
    pub may_fit_late: Vec<usize>,
    /// the notes on the place, which are told once it has served
    pub notes: Vec<(Place, &'static str, Fields)>,
    /// the side conditions that were sought in vain, each with the bound that cut the search short, if one did
    vain: Vec<(BlankId, Option<bool>)>,
}

pub const OF_ANOTHER_TYPE: (Kind, Class, &str) = (
    Kind::RewriteNoOccurrence,
    Class::NothingFound,
    "rw-part-is-not-of-the-arguments-type",
);

/// Equation `k` with all its arguments found.
pub fn settled(tc: &mut Tc, call: &mut Call, k: usize) -> Res<Path> {
    let (mut entry, at) = (
        call.list.equations[k].entry.clone(),
        call.list.equations[k].at,
    );
    let mut off = Vec::new();
    while let Some((dom, pi)) = tc.term_pi(entry.ty) {
        call.is_determined(tc)?;
        let (b, t, v) = tc.blank(dom, at);
        let stands = match entry.in_brackets.get(off.len()) {
            Some(true) => For::Instance,
            _ => For::Argument,
        };
        entry.blanks.push((b, stands));
        off.push((b, tc.m.terms.binder(tc.m.text_in(pi))));
        (entry.term, entry.ty) = (tc.app(entry.term, &[t]), tc.m.pi_cod(pi, v));
    }
    let mut path = Path::of(tc, call, k, (entry.term, entry.ty))?;
    if !tc.m.terms.hole(entry.term) {
        path.is_determined(tc, call, k)?;
        return Ok(path);
    }
    let mut it = Settling {
        call,
        k,
        at,
        entry,
        off,
        path,
        args: Vec::new(),
        waiting: Vec::new(),
        taken: None,
        in_vain: None,
        may_fit_late: Vec::new(),
        notes: Vec::new(),
        vain: Vec::new(),
    };
    it.run(tc)?;
    Ok(it.path)
}

impl Settling<'_> {
    fn run(&mut self, tc: &mut Tc) -> Res {
        let (path, head) = (self.path, blank_at_the_head(tc, self.entry.term));
        let [shown, in_its_type] = [path.from, path.at].map(|v| tc.open_blanks(v));
        self.args = tc.left_open(self.entry.term, &self.entry, &[path.from, path.at]);
        self.args.retain(|it| match it.stands {
            For::Check | For::Recursion => false,
            For::Guard => head != Some(it.blank),
            stands => !stands.is_a_hole() || shown.contains(&it.blank),
        });
        let checks = self.that_wait(tc, For::Check);
        let checked = |b: &BlankId| shown.contains(b) || in_its_type.contains(b);
        if self.args.is_empty() || checks.iter().any(checked) {
            self.goes_on(tc, true)?;
        }
        self.records(tc, false)?;
        let compared = shows_what_was_compared(tc, &self.entry, self.off.len(), path.right);
        if compared {
            self.takes_from_the_list(tc)?;
        }
        self.place(tc, compared)?;
        if !self.that_wait(tc, For::Recursion).is_empty() {
            self.goes_on(tc, false)?;
        }
        while self.fills(tc, None)? | self.decides(tc)? {}
        if let Some(&(arg, there)) = self.waiting.first() {
            let code = "rw-part-cannot-be-checked-yet";
            let no = (Kind::RewriteUndetermined, Class::NotDeterminedYet, code);
            return Err(self.looks_like(tc, no, arg.blank, there));
        }
        tc.notes.append(&mut self.notes);
        self.takes_from_the_list(tc)?;
        self.levels(tc)?;
        if !checks.is_empty() && self.checks(tc, false)? {
            self.takes_from_the_list(tc)?;
        }
        self.side_conditions(tc)?;
        if self.fills_late(tc)? {
            self.side_conditions(tc)?;
        }
        self.all_are_settled(tc)?;
        self.levels(tc)?;
        self.path.is_determined(tc, self.call, self.k)
    }

    fn takes_from_the_list(&mut self, tc: &mut Tc) -> Res {
        while self.fills(tc, None)? || self.units_and_instances(tc) {}
        Ok(())
    }

    /// The arguments that are still open.
    pub fn open(&self, tc: &Tc) -> Vec<Open> {
        let open = |it: &&Open| tc.m.solution(it.blank).is_none();
        self.args.iter().filter(open).copied().collect()
    }

    pub fn pattern(&self, tc: &mut Tc) -> Pattern {
        tc.pattern_of(&self.args, self.entry.term)
    }

    /// Has the core go on with what waits in the entry's text. Whether that has solved something.
    pub fn goes_on(&mut self, tc: &mut Tc, last: bool) -> Res<bool> {
        let moves = tc.m.moves();
        settle(tc, &self.call.list.equations[self.k].entry, last)?;
        Ok(tc.m.moves() != moves)
    }

    /// The blanks of the entry that stand so and are open.
    pub fn that_wait(&self, tc: &Tc, so: For) -> Vec<BlankId> {
        marked(tc, &self.entry, so)
    }

    /// Has the core make the comparisons that an argument waits for, after something has been solved. Whether that has solved more.
    pub fn compares(&mut self, tc: &mut Tc) -> Res<bool> {
        let waits = self.open(tc).iter().any(|it| it.stands == For::Guard);
        Ok(waits && self.goes_on(tc, false)?)
    }

    /// Solves what is noted, but for the notes that wait. `Err`: the first argument that does not take its note.
    /// After each value the core makes the comparisons that wait, so that these win over later notes; not while a noted instance is unsolved,
    /// since the core would look up another.
    pub fn commits(
        &mut self,
        tc: &mut Tc,
        open: &[Open],
        noted: &Binds,
    ) -> Res<Result<(), (BlankId, Val)>> {
        if self.args.iter().all(|it| it.stands != For::Guard) {
            return Ok(tc.commit(open, noted));
        }
        for &it in open {
            let moves = tc.m.moves();
            if let no @ Err(_) = tc.commit(&[it], noted) {
                return Ok(no);
            }
            let to_come = |it: &Open| it.is_an_instance() && noted.of(it.var.key).is_some();
            if tc.m.moves() != moves && !self.open(tc).iter().any(to_come) {
                self.compares(tc)?;
            }
        }
        Ok(Ok(()))
    }

    /// Each value that waits has its own type compared with its argument's, if it tells one, and is taken once that type is known.
    /// Whether something has been solved.
    fn decides(&mut self, tc: &mut Tc) -> Res<bool> {
        let (cx, moves, mut compared) = (tc.cx, tc.m.moves(), false);
        let instances = self.waiting.iter().any(|it| it.0.is_an_instance());
        for (arg, there) in self.waiting.clone() {
            let ty = arg.var.ty;
            let fits = tc
                .type_in(cx, there)
                .is_none_or(|its| tc.unify(None, ty, its));
            let open = tc.is_open(cx, ty);
            if open && (fits || arg.stands == For::Inner) {
                continue;
            }
            if !(fits && tc.held(cx, there, ty)) {
                return Err(self.looks_like(tc, OF_ANOTHER_TYPE, arg.blank, there));
            }
            if !tc.unify(Some(ty), arg.val, there) {
                // (a comparison in the entry may have chosen otherwise, and no `first_of` goes past that)
                let mut no = self.does_not_fit(tc, arg.blank, there);
                no.says_little = no.says_little.or(compared.then_some(STANDS));
                return Err(no);
            }
            self.waiting.retain(|it| it.0.blank != arg.blank);
            compared |= !instances && self.compares(tc)?;
        }
        Ok(tc.m.moves() != moves)
    }

    /// The levels that are still open are told by the types of the values that the place has shown, and then by the place itself.
    fn levels(&mut self, tc: &mut Tc) -> Res {
        let Some((side, taken)) = &self.taken else {
            return Ok(());
        };
        if tc.pattern_of(&[], self.entry.term).levels.is_empty() {
            return Ok(());
        }
        for arg in &self.args {
            if let Some(there) = taken.of(arg.var.key)
                && let Some(its) = tc.type_in(tc.cx, there)
                && !tc.unify(None, arg.var.ty, its)
            {
                return Err(self.does_not_fit(tc, arg.blank, there));
            }
        }
        tc.commit_levels(*side, &taken.levels);
        Ok(())
    }

    /// The checks that have waited for the match. A refusal of one may come of the choice among places.
    fn checks(&mut self, tc: &mut Tc, last: bool) -> Res<bool> {
        let checks = !self.that_wait(tc, For::Check).is_empty();
        let done = self.goes_on(tc, last);
        if done.is_err() && checks && self.path.chosen {
            let taken = ("taken", Part::Val(tc.cx, self.path.from));
            self.call.advises(tc, "rw-after-a-choice", vec![taken]);
        }
        done
    }

    /// The open arguments that are for the list and the context to fill: not one for which a value waits, or whose type names such a one.
    pub fn unfilled(&self, tc: &mut Tc) -> Vec<Open> {
        let waits = |b: &BlankId| self.waiting.iter().any(|it| it.0.blank == *b);
        let mut all = self.open(tc);
        if !self.waiting.is_empty() {
            all.retain(|it| !(waits(&it.blank) || tc.open_blanks(it.var.ty).iter().any(waits)));
        }
        all
    }

    fn units_and_instances(&mut self, tc: &mut Tc) -> bool {
        let (all, moves) = (self.unfilled(tc), tc.m.moves());
        if all.is_empty() {
            return false;
        }
        tc.give_units();
        for it in all {
            if it.is_an_instance()
                && tc.m.solution(it.blank).is_none()
                && let Some(found) = tc.look_up(tc.cx, it.var.ty)
            {
                _ = tc.unify(Some(it.var.ty), it.val, found);
            }
        }
        tc.m.moves() != moves
    }

    /// Seeks each argument that is left off, if its type is closed and nothing depends on it. Then a check that still waits is made or refused.
    fn side_conditions(&mut self, tc: &mut Tc) -> Res {
        let (cx, mut all) = (tc.cx, self.unfilled(tc));
        all.retain(|it| self.off.iter().any(|off| off.0 == it.blank));
        all.retain(|it| !(tc.is_open(cx, it.var.ty) || tc.takes_no_given(it.var.ty)));
        let named = self.named(tc, &all);
        all.retain(|it| !named.contains(&it.blank));
        self.vain.clear();
        for it in all {
            match (self.call.list.lent).side_condition(tc, it.var.ty, self.at)? {
                Ok(proof) if goes_in(tc, it, proof, true) => {}
                Ok(_) => self.vain.push((it.blank, None)),
                Err(bound) => {
                    (tc.matcher.cut_short).update(|was| was || bound.is_some());
                    self.vain.push((it.blank, bound));
                }
            }
        }
        self.checks(tc, true).map(drop)
    }

    /// Holds each of `these` that an end, their type or an argument's type mentions once redexes are gone; it may hold other blanks too.
    fn named(&self, tc: &mut Tc, these: &[Open]) -> Set<BlankId> {
        let these = Set::from_iter(these.iter().map(|it| it.blank));
        let (path, mut written, mut all) = (self.path, Written::default(), Vec::new());
        let types = (self.args.iter().map(|it| it.var.ty)).chain([path.at]);
        let ends = [path.from, path.to].map(|v| (v, path.at));
        for it in types.map(|ty| (ty, Val::NONE)).chain(ends) {
            if !these.is_empty() && tc.open_blanks(it.0).iter().any(|b| these.contains(b)) {
                let normal = written.of(tc, tc.cx, it, How::Folded);
                tc.m.open_blanks_of(normal, &mut all);
            }
        }
        Set::from_iter(all)
    }

    // Refusals.

    fn argument(&self, tc: &mut Tc, b: BlankId) -> Part {
        let nth = self.args.iter().position(|it| it.blank == b).unwrap_or(0);
        let (head, args) = tc.m.terms.applied(self.entry.term);
        let its = |it: &(usize, &Tm)| as_a_blank(tc, tc.m.terms.head_of(*it.1)) == Some(b);
        let omitted = (args.iter().enumerate().rev().filter(its))
            .find_map(|it| implicit_name(tc, head, it.0));
        let omitted = omitted.map(|it| tc.m.name(it));
        let named = self
            .off
            .iter()
            .find(|it| it.0 == b)
            .map(|it| it.1)
            .or(omitted);
        let named = named.filter(|&it| !matches!(&*tc.m.text_of(it), "" | "_"));
        Part::Row(vec![
            ("nth", Part::Number(nth as i128 + 1)),
            ("among", Part::Number(self.args.len() as i128)),
            ("named", named.map_or(Part::Absent, Part::Name)),
        ])
    }

    /// The refusal that waits, if one of these values hangs on an unknown from outside. It replaces one that may not hold once that is known.
    /// `of`: the given that is at fault, if it is not the equation.
    pub fn waits_for_more(&self, tc: &mut Tc, of: Option<usize>, all: &[Val]) -> Option<Box<No>> {
        let (open, shown) = all.iter().find_map(|&it| tc.hangs_on(it))?;
        let text = of.map_or(self.entry.text, |g| self.call.list.givens[g].entry.text);
        let at = tc.tree.at(text);
        let (kind, code) = (
            Kind::RewriteUndetermined,
            "tactic-waits-for-what-it-goes-by",
        );
        let entry = vec![entry(text)];
        let refusal = Part::Open(Part::Val(tc.cx, shown).into(), "the type of this entry");
        let no = (No::new(kind, Class::NotDeterminedYet, code, at))
            .with("tactic", Part::Word(self.call.tactic))
            .with("goes_by", Part::Form("ListedTerm", entry))
            .with("open_in", Part::Word("Type"))
            .with("refusal", refusal);
        Some(no.about(open))
    }

    fn as_read(&self) -> Val {
        self.call.list.equations[self.k].entry.ty
    }

    pub fn looks_like(
        &self,
        tc: &mut Tc,
        (kind, class, code): (Kind, Class, &'static str),
        b: BlankId,
        there: Val,
    ) -> Box<No> {
        (self.waits_for_more(tc, None, &[self.as_read()])).unwrap_or_else(|| {
            let mut it = self.call.who();
            it.extend([
                ("whole", Part::Val(tc.cx, self.call.whole)),
                ("side", Part::Val(tc.cx, self.path.from)),
                ("stands_there", Part::Val(tc.cx, there)),
                ("argument", self.argument(tc, b)),
            ]);
            No::new(kind, class, code, self.at).with("looks_like", Part::Row(it))
        })
    }

    pub fn does_not_fit(&self, tc: &mut Tc, b: BlankId, there: Val) -> Box<No> {
        // (the core learns the values so far, so that it can show them in the hole's type)
        let a_hole = |it: &Open| it.blank == b && it.stands.is_a_hole();
        if self.args.iter().any(a_hole)
            && !is_tried(tc)
            && tc.is_the_last_run()
            && let Err(no) = tc.settle(&self.call.list.equations[self.k].entry, false)
        {
            return no;
        }
        (self.waits_for_more(tc, None, &[self.as_read(), there])).unwrap_or_else(|| {
            let (kind, code) = (Kind::RewriteNoOccurrence, "rw-first-instance-does-not-fit");
            (self.call.no(kind, Class::NothingFound, code, self.at))
                .with("stands_there", Part::Val(tc.cx, there))
                .with("argument", self.argument(tc, b))
        })
    }

    /// The refusal for a recursive call of the entry that waits, if one of these values shows it.
    pub fn shows_a_recursion(&self, tc: &mut Tc, all: &[Val]) -> Option<Box<No>> {
        let calls = self.that_wait(tc, For::Recursion);
        let shown = all.iter().filter(|_| !calls.is_empty());
        let b = (shown.flat_map(|&it| tc.open_blanks(it))).find(|b| calls.contains(b))?;
        let shown = (tc.cx, tc.m.row(b).own_value(), "Type");
        Some(self.call.path_is_open(tc, self.k, shown, Ok(b)))
    }

    /// Refuses the first argument that is open, or else the first that holds a part which a comparison has split off and left open.
    /// One that a text beside a hole names is left to the author.
    fn all_are_settled(&self, tc: &mut Tc) -> Res {
        let cx = tc.cx;
        let beside = self.that_wait(tc, For::BesideAHole).into_iter();
        let spared = Vec::from_iter(beside.flat_map(|b| tc.open_blanks(tc.m.row(b).ty)));
        let owed = |it: &Open| !spared.contains(&it.blank);
        let unsolved = self.open(tc).into_iter().find(owed);
        let in_part = |it: &&Open| {
            let parts = tc.open_blanks(it.val);
            let written = |b: &BlankId| tc.numbers.iter().any(|it| it.0 == *b);
            (parts.iter()).any(|b| is_own(tc, *b) && !written(b))
        };
        let Some(arg) = unsolved.or_else(|| self.args.iter().find(in_part).copied()) else {
            return Ok(());
        };
        let types = self.args.iter().map(|it| it.var.ty);
        let all = Vec::from_iter([self.path.from].into_iter().chain(types));
        if let Some(no) = self.shows_a_recursion(tc, &all) {
            return Err(no);
        }
        if arg.stands == For::Inner {
            let shown = tc.open_blanks(self.path.from).contains(&arg.blank);
            let part = (cx, arg.val, if shown { "Endpoint" } else { "Type" });
            return Err(self.call.path_is_open(tc, self.k, part, Ok(arg.blank)));
        }
        let ty = arg.var.ty;
        let givens = self
            .call
            .list
            .givens
            .iter()
            .map(|it| it.entry.ty)
            .enumerate();
        let mut all = [(None, ty)]
            .into_iter()
            .chain(givens.map(|it| (Some(it.0), it.1)));
        if let Some(no) = all.find_map(|(of, ty)| self.waits_for_more(tc, of, &[ty])) {
            return Err(no);
        }
        let vain = self.vain.iter().find(|it| it.0 == arg.blank);
        let sought = vain.map_or(Part::Word("No"), |it| {
            let bound = it.1.map(|count| crate::simp::bounds(tc, count));
            let bound = bound.unwrap_or(Part::Absent);
            Part::Form("InVain", vec![("cut_short_by", bound)])
        });
        let listed = Part::Flag(!tc.takes_no_given(ty));
        let mut what = self.call.who();
        what.extend([
            ("argument", self.argument(tc, arg.blank)),
            ("of_type", Part::says(cx, ty)),
            ("sought", sought),
            ("a_listed_term_could_fill_it", listed),
        ]);
        let (kind, code) = (Kind::RewriteUndetermined, "rw-argument-is-not-settled");
        let mut no = No::new(kind, Class::EntryUnusable, code, self.at);
        no.says_little = unsolved.is_none().then_some(STANDS);
        Err(no.with("what", Part::Row(what)))
    }

    pub fn arg_of(&self, key: Key) -> Option<Open> {
        self.args.iter().find(|it| it.var.key == key).copied()
    }
}
