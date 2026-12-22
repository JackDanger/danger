// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Entries that leave something open. A term in sight that a side fits gives an instance, which is an equation like any other.
//! Nothing is solved until the goal's sides are joined.

use super::graph::{Id, Shape};
use super::laws::Not;
use super::means::{Came, MANNERS};
use super::proof::{Manner, Proof};
use super::shares::SMALL;
use super::told::{not_determined, quoted};
use super::{By, Cc, equation};
use crate::added::*;
use crate::list::{Entry, Is, Opened};
use crate::matcher::{Binds, Frame, Heads, HeldBack, Key, Last, LooksUp, Vars, lasts_may_fit};
use crate::motive::Pattern;
use crate::no::{Class, Part};
use crate::rw::open::{Open, settle};
use crate::{No, Res, Tc};
use antt_tree::call::For;
use antt_tree::finding::Kind;
use antt_values::{Binder, BlankId, FIRST_BLANK, Node, Set, Tm, Val};
use std::rc::Rc;

/// How many instances of one entry are taken.
pub const AT_MOST: usize = 16;
/// The steps for reading under binders and for looking instance arguments up.
const FOR_THE_WIDE_LOOK: u64 = 500_000;

/// An entry that waits.
pub struct Waits {
    entry: usize,
    /// all that its term leaves open, and those of them that a term may show
    open: Vec<Open>,
    pattern: Pattern,
    /// those that its type names: an instance has to show them all
    wanted: (Vec<Key>, Vec<u32>),
    /// no check or comparison waits in it, and it names no level that is open outside
    may_be_copied: bool,
    sides: Vec<Side>,
    /// its type, and that of its sides
    stated: Val,
    ty: Val,
}

/// A side that is a pattern.
struct Side {
    val: Val,
    heads: Option<Heads>,
    /// It is a call of a local definition, whose code may have copies: it comes last.
    local: bool,
}

#[derive(Clone)]
struct Instance {
    equation: u32,
    notes: Binds,
    /// the entry's type there
    stated: Val,
}

#[derive(Clone, Default)]
pub struct Instances {
    /// of each entry that waits, and whether more fitted than were taken
    found: Vec<(Vec<Instance>, bool)>,
    /// how many terms have been looked at, and those at which a short look was broken off
    sought: usize,
    put_off: Vec<Id>,
}

/// The entry, with the checks run that need not wait.
pub fn opened(tc: &mut Tc, it: &Entry) -> Res<Opened> {
    let entry = match &it.is {
        Is::Name(heads) => (heads.first()).and_then(|head| tc.named_opened(it.text, head)),
        Is::Where(_, Some(read)) | Is::Where(read, None) | Is::Term(read) => Some(tc.opened(read)),
    };
    let unusable = || No::new(Kind::DependsOnUnadmitted, Class::EntryUnusable, "", it.at);
    let mut entry = entry.ok_or_else(unusable)?;
    tc.give_units();
    // (no term shows what a text that has not been checked stands for)
    let shown = tc.open_blanks(entry.ty);
    let unchecked = |it: &(BlankId, For)| it.1 == For::Check && shown.contains(&it.0);
    settle(tc, &entry, entry.blanks.iter().any(unchecked))?;
    entry.ty = tc.determined(tc.cx, entry.ty).unwrap_or(entry.ty);
    Ok(entry)
}

impl Cc<'_, '_, '_> {
    fn not_determined(
        &mut self,
        entry: usize,
        what: &'static str,
        open: Result<BlankId, u32>,
    ) -> Box<No> {
        let it = &self.entries[entry];
        let at = self.tc.tree.at(it.text);
        not_determined(at, what, Part::Tm(self.tc.cx, it.term)).about(open)
    }

    /// Whether the entry, an equation with these ends, leaves something open. It is noted if so.
    pub fn waits(&mut self, entry: usize, (ends, ty): ([Val; 2], Val)) -> Res<bool> {
        if self.tc.m.open_blanks() == [0; 2] {
            return Ok(false);
        }
        let (it, tc) = (self.entries[entry].clone(), &mut *self.tc);
        let open = tc.left_open(it.term, &it, &[ends[0], ends[1], ty]);
        let sought = Vec::from_iter(
            open.iter()
                .copied()
                .filter(|it| it.stands != For::Recursion),
        );
        let mut pattern = tc.pattern_of(&sought, it.term);
        for p in it
            .levels
            .iter()
            .filter_map(|&l| Some(tc.m.terms.atom(l)?.0))
        {
            if tc.m.level_is_open(p) && !pattern.levels.contains(&p) {
                pattern.levels.push(p);
            }
        }
        if open.is_empty() && pattern.levels.is_empty() {
            let mut written = Vec::new();
            tc.m.every_open_in_term(it.term, &mut Set::default(), &mut written);
            if let Some(own) = (it.blanks.iter()).find(|it| written.contains(&Ok(it.0))) {
                return Err(self.not_determined(entry, "AnEntry", Ok(own.0)));
            }
            let Some(outside) = tc.first_open(tc.cx, it.ty) else {
                return Ok(false);
            };
            let (at, shown) = (tc.tree.at(it.text), Part::Val(tc.cx, it.ty));
            return Err(not_determined(at, "AnEntry", shown).about(outside));
        }
        let mut named = Vec::new();
        tc.m.every_open(it.ty, &mut Set::default(), &mut named);
        let keys = sought.iter().filter(|it| named.contains(&Ok(it.blank)));
        let levels = pattern.levels.iter().filter(|&&p| named.contains(&Err(p)));
        let wanted = (
            keys.map(|it| it.var.key).collect(),
            levels.copied().collect(),
        );
        let mut sides = Vec::new();
        for val in ends {
            let folded = tc.fold_calls(val);
            let bare = tc.spine(folded).is_some_and(|it| {
                let applied = |it: &Frame| matches!(it, Frame::App(_) | Frame::ExtApp(_));
                let key = tc.key_of(it.head);
                pattern.terms.iter().any(|it| Some(it.key) == key) && it.frames.iter().all(applied)
            });
            if !bare {
                let local = tc.called(folded).is_some_and(|d| tc.locals.contains(&d));
                let heads = tc.heads_within(Some(&pattern.terms), val);
                sides.push(Side { val, heads, local });
            }
        }
        let argument = |it: &Open| !matches!(it.stands, For::Check | For::Guard);
        let own = |&p: &u32| !(FIRST_BLANK..FIRST_BLANK + tc.outside.1).contains(&p);
        let may_be_copied = open.iter().all(argument) && pattern.levels.iter().all(own);
        let stated = it.ty;
        self.waiting.push(Rc::new(Waits {
            entry,
            open,
            pattern,
            wanted,
            may_be_copied,
            sides,
            stated,
            ty,
        }));
        self.s.instances.found.push(Default::default());
        Ok(true)
    }

    pub fn an_entry_waits(&self) -> bool {
        !self.waiting.is_empty()
    }

    pub fn has_waited(&self, entry: usize) -> bool {
        self.waiting.iter().any(|it| it.entry == entry)
    }

    pub fn an_entry_has_no_instance(&self) -> bool {
        self.s.instances.found.iter().any(|it| it.0.is_empty())
    }

    /// Those that still wait, each with its number.
    fn unsolved(&self) -> Vec<(usize, Rc<Waits>)> {
        let all = self.waiting.iter().cloned().enumerate();
        all.filter(|it| it.1.first_open(self.tc).is_some())
            .collect()
    }

    pub fn instances(&self) -> usize {
        self.s.instances.found.iter().map(|it| it.0.len()).sum()
    }

    /// The terms in sight from this one on, with the types of those that do not tell them.
    fn places(&mut self, from: usize) -> Vec<Id> {
        let mut n = from;
        while n < self.s.graph.len() {
            if !self.s.graph[Id(n as u32)].tells {
                self.type_of(Id(n as u32));
            }
            n += 1;
        }
        self.s.graph.ids().skip(from).collect()
    }

    /// Seeks instances among the terms that are new. Whether the sides are joined.
    pub fn seeks_instances(&mut self) -> bool {
        if !self.an_entry_waits() {
            return false;
        }
        let short = self.shares.small || self.s.instances.sought == 0;
        let mut places = self.places(self.s.instances.sought);
        self.s.instances.sought = self.s.graph.len();
        if !short {
            places.append(&mut self.s.instances.put_off);
            places.sort_unstable();
            places.dedup();
        }
        for (w, it) in self.unsolved() {
            for &n in &places {
                for side in it.sides.iter().filter(|it| !it.local) {
                    if self.s.instances.found[w].1 || !self.may_fit(side, n) {
                        continue;
                    }
                    let (cx, place) = (self.cx, self.place(n));
                    let vars = Vars::new(&it.pattern.terms, &it.pattern.levels, true);
                    let look = |tc: &mut Tc| {
                        let notes = tc.candidate(cx, vars, (side.val, it.ty), place)?;
                        it.borne_out(tc, cx, (side, place), notes)
                    };
                    match self.tc.a_look(if short { SMALL } else { u64::MAX }, look) {
                        Some(found) => _ = found.map(|found| self.has_an_instance(w, found)),
                        None => self.s.instances.put_off.push(n),
                    }
                }
            }
        }
        self.close()
    }

    fn place(&mut self, n: Id) -> (Val, Option<Val>) {
        let ty = self.ty(n);
        (self.val(n), (ty != Val::DEAD).then_some(ty))
    }

    /// A term that may still compute is held against a side that has a call of the same definition; what it comes to is in sight once it has been computed.
    fn may_fit(&mut self, side: &Side, n: Id) -> bool {
        let Some(heads) = &side.heads else {
            return true;
        };
        let fits_all = matches!(heads.last, Last::Any | Last::NoPattern);
        if let Shape::Con(c) = self.s.graph[n].shape {
            return !fits_all && lasts_may_fit(heads.last, Last::Con(c));
        }
        let v = self.val(n);
        if let Some(d) = self.tc.called(v) {
            return heads.defs.contains(&d) || heads.last == Last::UnderAProjection;
        }
        let place = self.tc.heads(None, v);
        let shared = place.defs.iter().any(|d| heads.defs.contains(d));
        heads.as_many_arguments(&place)
            && (shared || !fits_all && lasts_may_fit(heads.last, place.last))
    }

    /// Takes it for an equation, if it is new.
    fn has_an_instance(&mut self, w: usize, (notes, stated): (Binds, Val)) {
        let (it, cx) = (self.waiting[w].clone(), self.cx);
        let Some((ends, ty)) = equation(self.tc, cx, stated) else {
            return;
        };
        let written = ends.map(|it| self.written(it, ty));
        let (s, term) = (&mut self.s, self.entries[it.entry].term);
        let known = |it: &Instance| {
            s.equations[it.equation as usize]
                .sides
                .map(|n| s.graph[n].term)
                == written
        };
        if s.instances.found[w].0.iter().any(known) {
            return;
        }
        if s.instances.found[w].0.len() == AT_MOST {
            s.instances.found[w].1 = true;
            return;
        }
        let (copy, equation) = (self.copy(&it, &notes), self.s.equations.len() as u32);
        let by = By::Instance {
            entry: it.entry,
            copied: copy.is_some(),
        };
        let term = copy.unwrap_or_else(|| self.tc.m.shift(term, cx.depth - self.tc.cx.depth));
        // (it serves only where what was there before does not)
        self.s.classes.close(&self.s.graph);
        self.takes(term, (ends, ty), by);
        let new = Instance {
            equation,
            notes,
            stated,
        };
        self.s.instances.found[w].0.push(new);
    }

    /// The entry's term with the notes put in, if that leaves nothing open.
    fn copy(&mut self, it: &Waits, notes: &Binds) -> Option<Tm> {
        let (cx, outer, tc) = (self.cx, self.tc.cx, &mut *self.tc);
        (it.may_be_copied && notes.has_each_of(&it.pattern.levels)).then_some(())?;
        let mut found = Vec::new();
        for it in &it.open {
            found.push((it.blank, it.var.own, tc.reading(cx, notes.of(it.var.key)?)?));
        }
        let term = tc.m.zonk(outer, self.entries[it.entry].term);
        let term = tc.m.shift(term, cx.depth - outer.depth);
        let term = tc.m.rewrite(term, &mut |m, t, under| {
            let Node::Blank(b) = m.node(t) else {
                return (!m.terms.hole(t)).then_some(t);
            };
            let &(_, own, note) = found.iter().find(|it| it.0 == b)?;
            let note = m.shift(note, under + own);
            Some(m.out().lams(own, note))
        });
        let term = tc.with_levels(term, &notes.levels);
        let whole = tc.m.later_in(cx.env, term);
        (!tc.is_open(cx, whole)).then_some(term)
    }

    /// The last look: the matcher's late fits, calls of local definitions, reading under binders, look-ups. Whether it has found one.
    pub fn seeks_instances_widely(&mut self) -> bool {
        let (before, places, cx) = (self.instances(), self.places(0), self.cx);
        let until = self.tc.steps() + FOR_THE_WIDE_LOOK;
        for (w, it) in self.unsolved() {
            let had_none = self.s.instances.found[w].0.is_empty();
            // (what fits as it stands comes before what a look-up finds)
            for looks_up in [false, true] {
                if looks_up && !(had_none && self.s.instances.found[w].0.is_empty()) {
                    break;
                }
                for &n in &places {
                    for side in &it.sides {
                        let left = until.saturating_sub(self.tc.steps());
                        let paid = left > 0;
                        let unpaid = |cc: &mut Self| looks_up || !cc.may_fit(side, n);
                        if self.s.instances.found[w].1 || !paid && unpaid(self) {
                            continue;
                        }
                        let place = self.place(n);
                        let look =
                            |tc: &mut Tc| it.fits_late(tc, cx, (side, place), (paid, looks_up));
                        let found = self.tc.a_later_step(left.max(SMALL), look);
                        (found.into_iter().flatten())
                            .for_each(|found| self.has_an_instance(w, found));
                    }
                }
            }
        }
        before < self.instances()
    }

    /// The instances that the proof takes and that are no copies, by entry.
    fn not_copied(&self, proof: &Proof) -> Vec<(usize, Vec<u32>)> {
        let taken = proof.takes();
        let own = |it: &Rc<Waits>| {
            let of = |e: &u32| matches!(self.s.equations[*e as usize].by, By::Instance { entry, copied: false } if entry == it.entry);
            let mut all = Vec::from_iter(taken.iter().copied().filter(of));
            all.sort_unstable();
            (it.entry, all)
        };
        self.waiting
            .iter()
            .map(own)
            .filter(|it| !it.1.is_empty())
            .collect()
    }

    /// In a call that has no second try, a law serves only once it has its proof.
    pub fn may_conclude(&mut self, from: [Id; 2]) -> bool {
        if !self.an_entry_waits() {
            return true;
        }
        let ty = self.ty(from[0]);
        let ty = self.written(ty, Val::NONE);
        let proof = self.read_off(from, ty, Manner::FIRST);
        let why = match self.not_copied(&proof).is_empty() {
            true if self.are_shown_equal(from) => return true,
            true => Not::IllTyped,
            false => Not::OpenEntry,
        };
        self.s.laws.refused.insert(from);
        self.s.laws.not_concluded.push((from, why));
        false
    }

    /// The sides are joined, and each entry has an instance.
    pub fn proof_with_instances(&mut self) -> Came {
        let ty = self.written(self.goal.ty, Val::NONE);
        let first = self.read_off(self.goal.sides, ty, Manner::FIRST);
        let not_copied = self.not_copied(&first);
        if let Some((entry, all)) = not_copied.iter().find(|it| it.1.len() > 1) {
            return Came::No(self.wants_several(*entry, all));
        }
        // (an entry that has no copy is a proof only once it is solved)
        let ahead = |entry| not_copied.iter().any(|it| it.0 == entry);
        if let Err(no) = self.solves(&first, ahead) {
            return Came::No(no);
        }
        match self.some_proof(&MANNERS, &mut Set::default()) {
            Ok(it) => (self.solves(&it, |entry| !ahead(entry)))
                .map_or_else(Came::No, |()| Came::Proof(it)),
            Err(_) if not_copied.is_empty() => Came::IllTyped(first, "NotSinceAnEntryWaits"),
            Err(_) => Came::No(self.ill_typed(&first, "NotSinceAnEntryWaits")),
        }
    }

    fn wants_several(&mut self, entry: usize, all: &[u32]) -> Box<No> {
        if let Some(no) = self.a_recursive_call_waits(entry, true) {
            return no;
        }
        let (text, code) = (
            self.entries[entry].text,
            "cc-proof-wants-several-instances-of-an-entry",
        );
        let instances = all.iter().map(|&e| self.taken(e));
        let instances = instances
            .map(|(form, fields)| Part::Form(form, fields))
            .collect();
        No::new(
            Kind::RewriteUndetermined,
            Class::EntryUnusable,
            code,
            self.tc.tree.at(text),
        )
        .with("entry", quoted(text))
        .with("instances", Part::List(instances))
    }

    /// Gives the unknowns of these entries their values, from the earliest instance that the proof takes, or else that was found.
    fn solves(&mut self, proof: &Proof, these: impl Fn(usize) -> bool) -> Res {
        let taken = proof.takes();
        for (w, it) in self.unsolved().into_iter().filter(|it| these(it.1.entry)) {
            let all = &self.s.instances.found[w].0;
            let found = all.iter().find(|it| taken.contains(&it.equation));
            let found = found.unwrap_or(&all[0]).clone();
            let equation = self.s.equations[found.equation as usize].clone();
            let outer = self.tc.cx;
            let inner =
                (found.notes.terms.iter()).find(|it| self.tc.reading(outer, it.1).is_none());
            match (inner, equation.by) {
                (None, _) => self.solved(&it, &found.notes)?,
                (Some(_), By::Instance { copied: true, .. }) => {
                    self.goes_in_its_place(it.entry, equation.term, found.stated)
                }
                (Some(&(key, shown)), _) => {
                    let unseen = |it: &&Open| {
                        it.stands == For::Argument && found.notes.of(it.var.key).is_none()
                    };
                    let unseen = it.open.iter().find(unseen).filter(|_| it.may_be_copied);
                    return Err(match unseen {
                        Some(open) => self.not_determined(it.entry, "AnEntry", Ok(open.blank)),
                        None => self.does_not_fit(&it, key, shown),
                    });
                }
            }
        }
        Ok(())
    }

    fn solved(&mut self, it: &Waits, notes: &Binds) -> Res {
        let entry = self.entries[it.entry].clone();
        let checked = |it: &Open| matches!(it.stands, For::Check | For::Guard);
        let (checks, others): (Vec<Open>, Vec<Open>) = it.open.iter().partition(|it| checked(it));
        self.tc.commit_joined(&others, notes);
        if let Err((b, shown)) = self.tc.commit(&others, notes) {
            if let Some((open, by)) = self.tc.hangs_on(entry.ty) {
                let at = self.tc.tree.at(entry.text);
                return Err(not_determined(at, "AnEntry", Part::Val(self.tc.cx, by)).about(open));
            }
            if entry.blanks.iter().any(|it| it.0 == b && it.1.is_a_hole()) {
                if !self.tc.stands.tried && self.tc.is_the_last_run() {
                    settle(self.tc, &entry, false)?;
                }
                return Err(self.not_determined(it.entry, "AnEntry", Ok(b)));
            }
            return Err(self.does_not_fit(it, Key::Blank(b), shown));
        }
        self.tc.commit_levels(entry.term, &notes.levels);
        let stated = self.tc.m.quote(self.tc.cx, entry.ty);
        self.tc.commit_levels(stated, &notes.levels);
        self.tc.give_units();
        settle(self.tc, &entry, true)?;
        for check in checks {
            let shown = notes.of(check.var.key);
            if let Some(shown) =
                shown.filter(|&it| !self.tc.unify(Some(check.var.ty), check.val, it))
            {
                return Err(self.does_not_fit(it, check.var.key, shown));
            }
        }
        let whole = self.tc.m.later_in(self.tc.cx.env, entry.term);
        match self.tc.first_open(self.tc.cx, whole) {
            Some(open) => Err(self.not_determined(it.entry, "AnEntry", open)),
            None => Ok(()),
        }
    }

    /// A copy of the entry under the goal's binders goes to the kernel.
    fn goes_in_its_place(&mut self, entry: usize, copy: Tm, stated: Val) {
        let (cx, outer, tc) = (self.cx, self.tc.cx, &mut *self.tc);
        let (mut term, mut ty) = (copy, tc.m.quote(cx, stated));
        for l in (outer.depth..cx.depth).rev() {
            let (name, dom) = (tc.name_at(l), tc.m.type_at(cx, l));
            let dom = tc.m.quote(tc.m.outer(cx, l), dom);
            term = tc.m.out().lam(name, Binder::Term, term);
            ty = tc.m.out().pi(name, dom, ty);
        }
        let it = &mut self.entries[entry];
        (it.term, it.ty) = (term, tc.m.eval_in(outer.env, ty));
    }

    fn does_not_fit(&mut self, it: &Waits, key: Key, shown: Val) -> Box<No> {
        let (text, code) = (
            self.entries[it.entry].text,
            "cc-what-a-term-shows-does-not-fit",
        );
        let nth = it.open.iter().position(|it| it.var.key == key).unwrap_or(0);
        let argument = vec![
            ("nth", Part::Number(nth as i128 + 1)),
            ("among", Part::Number(it.open.len() as i128)),
            ("named", Part::Absent),
        ];
        No::new(
            Kind::RewriteUndetermined,
            Class::EntryUnusable,
            code,
            self.tc.tree.at(text),
        )
        .with("entry", quoted(text))
        .with("argument", Part::Row(argument))
        .with("shown", Part::Val(self.cx, shown))
    }

    /// The refusal that blames it: `anywhere` in the entry, or only if the entry's type shows it.
    fn a_recursive_call_waits(&mut self, entry: usize, anywhere: bool) -> Option<Box<No>> {
        let shown = self.tc.open_blanks(self.entries[entry].ty);
        let waits = |it: &&(BlankId, For)| {
            it.1 == For::Recursion
                && self.tc.m.solution(it.0).is_none()
                && (anywhere || shown.contains(&it.0))
        };
        let call = self.entries[entry].blanks.iter().find(waits)?.0;
        let mut no = self.not_determined(entry, "AnEntry", Ok(call));
        no.says_little = Some(antt_tree::call::No::STANDS);
        Some(no)
    }

    /// What is told before the sides are told apart.
    pub fn an_entry_is_at_fault(&mut self) -> Option<Box<No>> {
        let barred = self
            .s
            .laws
            .not_concluded
            .iter()
            .any(|it| it.1 == Not::OpenEntry);
        let apart = !self.s.classes.same(self.goal.sides[0], self.goal.sides[1]);
        (self.waiting.clone().iter().enumerate()).find_map(|(w, it)| {
            let none = self.s.instances.found[w].0.is_empty();
            let blamed = (apart || none).then(|| self.a_recursive_call_waits(it.entry, barred));
            blamed.flatten().or_else(|| {
                let open = it.first_open(self.tc).filter(|_| none)?;
                Some(self.not_determined(it.entry, "AnEntryWithNoInstance", open))
            })
        })
    }

    /// The entries of which more instances fitted than were taken.
    pub fn more_fitted(&self) -> Part {
        let all = self.waiting.iter().zip(&self.s.instances.found);
        let more = all
            .filter(|it| it.1.1)
            .map(|it| quoted(self.entries[it.0.entry].text));
        Part::List(more.collect())
    }
}

type Place = (Val, Option<Val>);

impl Waits {
    fn first_open(&self, tc: &Tc) -> Option<Result<BlankId, u32>> {
        let blank = (self.open.iter()).find(|it| tc.m.solution(it.blank).is_none());
        let level = || self.pattern.levels.iter().find(|&&p| tc.m.level_is_open(p));
        blank
            .map(|it| Ok(it.blank))
            .or_else(|| Some(Err(*level()?)))
    }

    /// The notes and the entry's type at them, if all is found that the type names, and the side so filled converts with the place.
    fn borne_out(
        &self,
        tc: &mut Tc,
        cx: antt_values::Cx,
        (side, place): (&Side, Place),
        mut notes: Binds,
    ) -> Option<(Binds, Val)> {
        let terms = &self.pattern.terms;
        tc.noted_well(cx, &self.pattern, &mut notes, true)
            .then_some(())?;
        let (keys, levels) = &self.wanted;
        (keys.iter().all(|&it| notes.of(it).is_some()) && notes.has_each_of(levels))
            .then_some(())?;
        let mut filled = |v| tc.written_in(cx, v, terms, &notes.terms, &notes.levels);
        let [side, ty, stated] = [filled(side.val)?, filled(self.ty)?, filled(self.stated)?];
        let depth = cx.depth as usize;
        let fits = !tc.is_open(cx, stated)
            && place.1.is_some_and(|it| tc.m.conv_ty(depth, ty, it))
            && tc.m.conv(depth, ty, side, place.0);
        fits.then_some((notes, stated))
    }

    fn fits_late(
        &self,
        tc: &mut Tc,
        cx: antt_values::Cx,
        (side, place): (&Side, Place),
        (reads_on, looks_up): (bool, bool),
    ) -> Vec<(Binds, Val)> {
        let vars = Vars::new(&self.pattern.terms, &self.pattern.levels, true);
        let (mut all, mut fired, mut applied) = (Vec::new(), HeldBack::new(false), (false, false));
        loop {
            let how = LooksUp {
                in_brackets: if looks_up {
                    &self.pattern.in_brackets
                } else {
                    &[]
                },
                fired: Some(&fired),
                ..LooksUp::default()
            };
            let notes = how.late_candidate(tc, cx, vars, (side.val, self.ty), place, &mut applied);
            all.extend(notes.and_then(|mut notes| {
                if reads_on && notes.unread {
                    tc.read_a_place_on(cx, vars, (side.val, place.0), &mut notes)?;
                }
                self.borne_out(tc, cx, (side, place), notes)
            }));
            match (applied, fired.on, fired.wanted.get()) {
                ((false, true), ..) => applied.0 = true,
                (_, false, true) => fired.on = true,
                _ => return all,
            }
        }
    }
}
