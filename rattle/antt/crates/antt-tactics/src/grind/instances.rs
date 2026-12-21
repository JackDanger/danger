// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Where and when lemmas are taken, and how often.
//!
//! A key is tried on a term again only if the term is *fresh*: it came into sight, or a class under it grew, since the key's
//! last round.

use super::facts::From;
use super::keys::{Fit, Key, Lemma};
use super::matching::{Lets, Symbol, Top, WAYS, Way};
use super::proof::{Of, Pf};
use super::read::quoted;
use super::says::{Says, St};
use super::search::Goal;
use super::terms::{Brought, Code, Head, N};
use super::told::Count;
use super::trail::kept;
use super::trail::{Flag, Lists, Number, Once, Row, Stack, Table, undone};
use super::{Search, Try};
use crate::omega::kit::K;
use antt_values::{Map, Name, Set, Val};
use std::rc::Rc;

/// The most instances on the way to one case: at first, with the late keys, and at terms that were there before the first instance.
const INSTANCES: [u64; 3] = [300, 400, 1_500];
/// The last of these counts is for a case with fewer terms in sight than this.
const FEW_TERMS: u64 = 12_000;
/// The most instances of the laws of large records far from the goal.
const FAR: u64 = 60;
/// A lemma may have so many instances, however many functions are still to come into use.
const SHARE: u32 = 6;
/// So few do not crowd one another out.
const FEW_LEMMAS: u32 = 4;
/// A chain of so many instances waits once half of the first count is used.
const LONG: u8 = 3;
/// The most fits of one key in a round.
const FITS: usize = 200;
/// Fits that took more steps to find are not left for a later round.
const A_CHEAP_ROUND: u64 = 20_000;

/// In the place of a call that has not been fitted yet.
const NO_TERM: N = N(u32::MAX);

/// A lemma, and the roots of the terms at which it was taken, with marks behind them (`met`, `take`).
type Taken = (u32, Rc<[Option<N>]>);

/// The most arguments to which two equal functions are applied.
const POINTS: usize = 8;

undone! {
    pub struct Instances {
        /// the terms in sight by their tops, and how far the lists of equal.rs have been gone through
        by_top: Lists<Top, N>,
        seen: Number,
        joined: Number,
        round: Number,
        /// for each term, the round in which it was last fresh, and that in which it was last new (`key_is_flat`)
        fresh: Row<u32>,
        /// the same for any term with this top
        latest: Table<(Top, bool), u32>,
        moved: Number,
        /// for each term, the part of the goal to which it came near, plus one
        near: Row<u32>,
        neared: Number,
        /// how far the terms in sight have been joined with their writings
        written: Number,
        wide: Number,
        spelled: Once<(N, u64)>,
        /// how many definitions the keys call
        called: Number,
        paired: Once<(N, N)>,
        /// pairs of numbers whose equation was put to the arithmetic, each with the count of facts
        pub asked: Once<(N, N, usize)>,
        /// by lemma, key and the part of the goal to which the terms were near: its last round
        last: Table<(u32, u32, Option<St>), u32>,
        /// each as it was first noted, and under which root
        taken: Stack<Taken>,
        taken_at: Lists<N, u32>,
        /// the same by the present roots
        known: Once<Taken>,
        count: Number,
        /// how many terms had been read before the first instance
        before: Number,
        /// up to which stage keys are in use, less 1
        pub stage: Number,
        /// the keys of stage 6 are in use ahead of their stage
        pub others: Flag,
        /// the third count is in use
        more: Number,
        used_up: Flag,
        regrouped: Number,
        /// how many instances each lemma has; while functions are still to come into use, it leaves some for them
        of_each: Row<u32>,
        put_off: Flag,
        /// instances at the end of long chains were left for later
        long_wait: Flag,
        /// the laws of large records are taken far from the goal too
        far: Flag,
    }
}

/// What lasts for the search.
#[derive(Default)]
pub struct Kept {
    /// `called_in_keys` for the lemmas that were in use, told by their count and the last of them
    called: ((usize, Option<u32>), Rc<Set<u32>>),
    /// Lemmas that were run forward, or taken by a key which asks for a value or repeats a number: in the late stages under way, and
    /// in one that closed its case. The other cases take the latter by such keys at once.
    pub by_a_value: Vec<u32>,
    pub served: Set<u32>,
    /// for each part of the goal, its terms
    near: Map<St, Rc<[N]>>,
    /// how many instances the laws of large records have had far from the goal
    far: u64,
    /// the round in hand may take instances at the goal's own terms alone
    at_the_goal: bool,
    /// the sides of the goal, if the round in hand is near it
    sides: Vec<N>,
    peels: Map<N, bool>,
    flat: Map<(N, usize), bool>,
    /// the tops that stand in keys, below their calls
    inner: Set<Top>,
    /// how tall the tallest key is
    tallest: u32,
    /// the lemmas of which an instance was taken
    taken: Set<u32>,
    /// those that a dead end has taken by a key that was cut short, which the cases to come have from their start
    short: Set<u32>,
}

/// A key that goes by a known value fits only once the value is known, and does not wait for its stage.
/// `others`: the other calls of a lemma's end are keys ahead of their stage.
fn has_its_turn(key: &Key, (stage, others): (u8, bool)) -> bool {
    key.stage <= stage || key.stage == 3 && !key.is.is_empty() || key.stage == 6 && others
}

/// The key is made of a listed lemma's premises, from which the lemma is run forward.
fn runs_forward(lemma: &Lemma, key: &Key) -> bool {
    let plain = !key.by_values && key.known_equal.is_none() && key.settled.is_empty();
    lemma.listed && key.stage == 5 && plain
}

impl Search<'_, '_, '_> {
    /// A round near the goal, then at all terms in sight; then lemmas are read at instances, and one more function at hand comes into
    /// use. Whether that brought anything.
    pub fn take_lemmas(&mut self, goal: Goal) -> Try<bool> {
        self.probe();
        Ok(self.witnesses.by_name.0 && self.all_implications()?
            || self.a_round(goal, true)?
            || self.a_round(goal, false)?
            || self.has_to_follow()
            || self.at_instances()?
            || self.one_more_function()?
            || std::mem::take(&mut self.instances.put_off.0) && self.take_lemmas(goal)?)
    }

    /// The keys of stage 2.
    pub fn late_keys(&mut self, goal: Goal) -> Try<bool> {
        self.keys_up_to(2, goal)
    }

    /// From here on the keys up to this stage are in use. Whether that brought anything.
    pub fn keys_up_to(&mut self, stage: u8, goal: Goal) -> Try<bool> {
        if self.instances.stage.0 + 1 >= u64::from(stage) {
            return Ok(false);
        }
        self.instances.stage.0 = u64::from(stage) - 1;
        // (from stage 3 on keys fit more terms, from stage 6 on a power fits a numeral, and long chains wait no longer)
        if stage == 3 || stage == 6 || std::mem::take(&mut self.instances.long_wait.0) {
            self.mark_all_fresh();
        }
        Ok(stage == 3 && self.has_last_keys() || self.take_lemmas(goal)? || self.has_to_follow())
    }

    /// From here on the other calls of a lemma's end are keys too. Whether that brought anything.
    pub fn other_calls(&mut self, goal: Goal) -> Try<bool> {
        self.instances.others.0 = true;
        if !(self.lemmas.all.iter().flat_map(|it| &it.keys)).any(|it| it.stage == 6) {
            return Ok(false);
        }
        self.mark_all_fresh();
        Ok(self.take_lemmas(goal)? || self.has_to_follow())
    }

    /// The key's stage has come, or the lemma has served by such a key.
    pub fn may_bring_terms(&self, lemma: &Lemma, key: &Key) -> bool {
        u64::from(key.stage) <= self.instances.stage.0 + 1
            || self.of_instances.served.contains(&lemma.number)
    }

    /// Keys of stage 3 are in use, so a premise that was tried in vain is tried once more.
    pub fn has_last_keys(&self) -> bool {
        let mut keys = self.lemmas.all.iter().flat_map(|it| &it.keys);
        self.instances.stage.0 >= 2 && keys.any(|it| it.stage == 3)
    }

    /// From here on the laws of large records are taken far from the goal, and counted anew.
    pub fn far_laws_anew(&mut self) {
        (self.instances.far.0, self.of_instances.far) = (true, 0);
    }

    /// Takes the laws of large records far from the goal too.
    pub fn far_laws(&mut self, goal: Goal) -> Try<bool> {
        let some = self.lemmas.all.iter().any(|it| it.large);
        Ok(some
            && !std::mem::replace(&mut self.instances.far.0, true)
            && self.a_round(goal, false)?)
    }

    /// If the instances are used up: more of them, at the terms that were there before the first.
    pub fn more_instances(&mut self, goal: Goal) -> Try<bool> {
        let used_up = self.instances.used_up.0 && self.instances.more.0 == 0;
        if !used_up || self.tries > 0 || self.equal.seen.len() as u64 >= self.most(FEW_TERMS) {
            return Ok(false);
        }
        self.instances.more.0 = 1;
        self.mark_all_fresh();
        self.take_lemmas(goal)
    }

    /// Has each key tried on each term once more.
    pub fn mark_all_fresh(&mut self) {
        self.instances.round.0 += 1;
        for k in 0..self.instances.seen.at() {
            let n = self.equal.seen[k];
            self.is_fresh(n, self.instances.round.0 as u32, true);
        }
        self.toil(self.instances.seen.0 / 4);
    }

    /// Whether an instance of the lemma was taken, in any case or try.
    pub fn was_taken(&self, lemma: u32) -> bool {
        self.of_instances.taken.contains(&lemma)
    }

    /// The terms in sight that have this top, in the order in which they came.
    pub fn in_sight_at(&mut self, top: Top) -> &[N] {
        self.keep_up();
        self.instances.by_top.get(&top)
    }

    fn filed_at(&mut self, n: N) -> Top {
        match self.head(n) {
            Head::Num(_) => Top(Symbol::Numeral, 0),
            _ => self.top(n),
        }
    }

    /// Marks the term as fresh; with `new`, also for keys on which no equation bears.
    fn is_fresh(&mut self, n: N, round: u32, new: bool) {
        for flat in [false, true].into_iter().take(1 + usize::from(new)) {
            let at = 2 * n.0 + u32::from(flat);
            if self.instances.fresh.get(at) != round {
                self.instances.fresh.set(at, round);
                let top = (self.filed_at(n), flat);
                if self.instances.latest.get(&top) != Some(&round) {
                    self.instances.latest.insert(top, round);
                }
            }
        }
    }

    /// Under `Means::wide`, joins each term in sight with the calls that have computed to it, of definitions that keys call.
    /// Whether one was.
    fn join_writings(&mut self) -> bool {
        if !self.how.means.wide {
            return false;
        }
        let called = self.called_in_keys();
        let names = called.len() as u64;
        if std::mem::replace(&mut self.instances.called.0, names) != names {
            self.instances.written.0 = 0;
        }
        let new = self.instances.written.at()..self.equal.seen.len();
        self.instances.written.0 = new.end as u64;
        let mut todo = Vec::from_iter(self.equal.seen[new].iter().rev().copied());
        let (round, mut any) = (self.instances.round.0 as u32 + 1, false);
        while let Some(n) = todo.pop() {
            self.toil(1);
            if !self.instances.spelled.insert((n, names)) {
                continue;
            }
            for it in self.writings_by(n, Some(&called)) {
                if !(self.is_added(it) || self.node(it).holes) && self.is_in_scope(self.shown(it)) {
                    self.add(it);
                    let (top, same) = (self.top(it), self.converts(n, it));
                    self.join(same);
                    self.instances.by_top.push(top, it);
                    self.is_fresh(it, round, true);
                    todo.extend(self.spine(it).1);
                    any = true;
                }
            }
            if !self.is_seen(n) {
                todo.extend(self.kids(n));
            }
        }
        any
    }

    /// The definitions whose calls stand in the keys in use as they are written.
    fn called_in_keys(&mut self) -> Rc<Set<u32>> {
        let (lemmas, had) = (self.lemmas.all.len(), &self.of_instances.called);
        let last = self.lemmas.all.last().map(|it| it.number);
        if had.0 == (lemmas, last) {
            return had.1.clone();
        }
        let keys = self.lemmas.all.iter().flat_map(|it| &it.keys);
        let mut todo = Vec::from_iter(keys.flat_map(|it| it.calls.clone()));
        let (mut met, mut called) = (Set::default(), Set::default());
        while let Some(p) = todo.pop() {
            if !(self.node(p).holes && met.insert(p)) {
                continue;
            }
            todo.extend(self.kids(p));
            for it in self.writings(p) {
                let (f, args) = self.spine(it);
                if let Head::Const(d, _) = self.head(f) {
                    called.insert(d.0);
                }
                todo.extend(args);
            }
        }
        self.of_instances.called = ((lemmas, last), Rc::new(called));
        self.of_instances.called.1.clone()
    }

    /// Whether a call in a key has the function's head and more arguments.
    fn begins_a_key(&mut self, f: N) -> bool {
        let (Top(head, args), all) = (self.top(f), self.lemmas.all.so_far());
        let mut calls = all.iter().flat_map(|it| &it.keys).flat_map(|it| &it.calls);
        calls.any(|&it| matches!(self.top(it), Top(its, more) if its == head && more > args))
    }

    /// Under `Means::widest`, a λ and an equal function, which is a λ too or begins a key, give a function at hand that equates them at
    /// all their arguments. Whether a fact was added.
    pub fn pointwise(&mut self) -> Try<bool> {
        let (before, is) = (self.facts.all.len(), |s: &Self, n| {
            matches!(s.head(n), Head::Code(Code::Lam, _))
        });
        let mut met = Set::default();
        for k in 0..self.equal.joined.len() {
            let a = self.equal.joined[k].0;
            let Some(f) = self.form(a).filter(|&f| is(self, f) && met.insert(f)) else {
                continue;
            };
            for g in self.class(a) {
                let serves = f != g && (is(self, g) || self.begins_a_key(g));
                self.met.wants.widest |= serves;
                if !(serves && self.how.means.widest && self.instances.paired.insert((f, g))) {
                    continue;
                }
                let (mut ty, mut path) = (self.type_of(f), self.explain(f, g));
                let (cx, under, mut both) = (self.cx, self.a_place(), [f, g]);
                let (mut vars, mut doms) = (Vec::new(), Vec::new());
                while let Some((dom, pi)) = ty.some().and_then(|ty| self.tc.term_pi(ty))
                    && vars.len() < POINTS
                {
                    doms.push(quoted(self.tc.m, self.cx, dom, Val::NONE));
                    let (x, v) = self.bind(under, Name(0), dom);
                    let (cod, arg) = (self.tc.m.pi_cod(pi, v), self.read(v, dom));
                    let at = both.map(|it| self.tc.m.app(self.shown(it), v));
                    let applied = self.node_of(Head::App, &[both[0], arg], [at[0]; 2], cod);
                    both = at.map(|it| self.read(it, cod));
                    let step = Pf::Along(applied, [(0, path)].into(), both[1]);
                    let step = self.pf(step, Of::Path(applied, both[1]));
                    (ty, path) = (cod, self.as_path(step, both[0], both[1]));
                    vars.push(x);
                }
                let says = self.equation(both[0], both[1]);
                let end = quoted(self.tc.m, self.cx, self.ty(says), Val::NONE);
                self.cx = cx;
                let (Some(doms), Some(end)) = (
                    doms.into_iter().collect::<Option<Vec<_>>>(),
                    end.filter(|_| !vars.is_empty()),
                ) else {
                    continue;
                };
                let all = self.tc.m.out().pis(&doms, end);
                let all = self.tc.m.eval_in(cx.env, all);
                let (says, by) = (
                    self.stated(all),
                    self.lam(under, &vars, path, Of::Type(all)),
                );
                self.know(says, by, From::Case)?;
            }
        }
        self.toil(self.equal.joined.len() as u64);
        Ok(self.facts.all.len() > before)
    }

    /// Whether a key and a term in sight both came from calls of one definition.
    pub fn may_fit_wider(&mut self) -> bool {
        let names = |s: &mut Self, n| {
            let calls = s.terms.calls.get(&n).cloned().unwrap_or_default();
            let all = s.on_the_way(&calls).into_iter().map(|it| s.tc.m.aux(it));
            // (a sealed definition is the term's own head)
            let own = |&d: &u32| matches!(s.head(s.spine(n).0), Head::Const(it, _) if it.0 == d);
            Vec::from_iter(all.filter(|d| !own(d)))
        };
        let mut called = Map::default();
        for lemma in self.lemmas.all.so_far() {
            let calls = Vec::from_iter(lemma.keys.iter().flat_map(|it| it.calls.clone()));
            for p in self.over_holes(&calls) {
                if self.node(p).holes {
                    let top = self.top(p);
                    for it in names(self, p) {
                        called.entry(it).or_insert(top);
                    }
                }
            }
        }
        self.toil(self.equal.seen.len() as u64 / 4);
        let mut some = false;
        for n in (self.equal.seen.so_far().into_iter()).filter(|_| !called.is_empty()) {
            let (top, waits) = (
                self.top(n),
                self.node(n).of_the_text && self.node(n).val.stuck(),
            );
            for its in names(self, n).iter().filter_map(|it| called.get(it)) {
                some = true;
                self.met.a_call_fired |= waits && *its != top;
            }
        }
        some
    }

    /// Files the new terms in sight, and marks as fresh what stands over classes that grew.
    fn keep_up(&mut self) {
        let round = self.instances.round.0 as u32 + 1;
        let new = self.instances.seen.at()..self.equal.seen.len();
        self.instances.seen.0 = new.end as u64;
        self.toil(new.len() as u64 / 2);
        for k in new {
            let n = self.equal.seen[k];
            let top = self.filed_at(n);
            if !matches!(top, Top(Symbol::Head(Head::Var(..)) | Symbol::Itself(_), 0)) {
                self.instances.by_top.push(top, n);
                self.is_fresh(n, round, true);
            }
        }
        let new = self.instances.joined.at()..self.equal.joined_alike.len();
        self.instances.joined.0 = new.end as u64;
        for k in new {
            self.taken_anew(self.equal.joined_alike[k].0);
        }
        // What uses a term that has moved is fresh; so is what uses its class, if a key may go through the term.
        let new = self.instances.moved.at()..self.equal.moved.len();
        self.instances.moved.0 = new.end as u64;
        let (mut level, mut met) = (self.equal.moved[new].to_vec(), Set::default());
        let tallest = self.of_instances.tallest;
        for depth in (0..=tallest).filter(|_| tallest > 0) {
            let mut above = Vec::new();
            while let Some(n) = level.pop() {
                let top = self.filed_at(n);
                let inner = self.how.means.wide || self.of_instances.inner.contains(&top);
                let all = match inner && met.insert((self.root_alike(n), true)) {
                    true => self.class_alike(n),
                    false => vec![n],
                };
                for n in all {
                    let users = Vec::from_iter(self.users_of(n));
                    self.toil(1 + users.len() as u64 / 4);
                    for it in users {
                        // (an application is as tall as its function)
                        let applied = self.head(it) == Head::App && self.kid(it, 0) == n;
                        let goes_up = depth < tallest && (inner || depth == 0);
                        if (applied || goes_up) && met.insert((it, false)) {
                            self.is_fresh(it, round, false);
                            (if applied { &mut level } else { &mut above }).push(it);
                        }
                    }
                }
            }
            level = above;
        }
    }

    /// The terms that have become equal to one of the goal's count as new.
    fn come_near(&mut self, part: St, roots: &Set<N>) {
        let new = self.instances.neared.at()..self.equal.joined.len();
        self.instances.neared.0 = new.end as u64;
        let (round, mut met) = (self.instances.round.0 as u32, Set::default());
        for k in new {
            let root = self.root(self.equal.joined[k].1);
            if roots.contains(&root) && met.insert(root) {
                for n in self.class(root) {
                    self.owes(1);
                    if self.instances.near.get(n.0) != part.0 + 1 {
                        self.instances.near.set(n.0, part.0 + 1);
                        self.is_fresh(n, round, true);
                    }
                }
            }
        }
    }

    /// Notes the tops below the key's calls. Whether there are none and each variable stands once, so that no equation bears on the key.
    fn key_is_flat(&mut self, key: &Key) -> bool {
        let first = key.calls.first().copied().unwrap_or(NO_TERM);
        if let Some(&known) = self.of_instances.flat.get(&(first, key.calls.len())) {
            return known;
        }
        let (mut todo, mut met, mut flat) = (Vec::new(), Set::default(), true);
        for &call in &key.calls {
            let (f, args) = self.spine(call);
            todo.extend(self.kids(f).iter().copied().chain(args));
            self.of_instances.tallest = self.node(call).height.max(self.of_instances.tallest);
        }
        while let Some(p) = todo.pop() {
            let (new, hole) = (met.insert(p), matches!(self.head(p), Head::Hole(_)));
            flat &= new && hole || matches!(self.head(p), Head::Code(Code::Cases, _));
            if new && !hole {
                let top = self.filed_at(p);
                self.of_instances.inner.insert(top);
                if self.head(p) == Head::Suc {
                    self.of_instances.inner.insert(Top(Symbol::Numeral, 0));
                }
                todo.extend(self.kids(p));
            }
        }
        self.toil(met.len() as u64 / 4);
        (self.of_instances.flat).insert((first, key.calls.len()), flat);
        flat
    }

    /// Notes the instances at a root that has gone by their present roots.
    fn taken_anew(&mut self, gone: N) {
        let root = self.root_alike(gone);
        for k in self.instances.taken_at.get(&gone).to_vec() {
            let (lemma, terms) = self.instances.taken[k as usize].clone();
            let now = self.roots_alike(&terms);
            self.instances.known.insert((lemma, now));
            self.instances.taken_at.push(root, k);
            self.toil(terms.len() as u64);
        }
    }

    fn roots_alike(&self, terms: &[Option<N>]) -> Rc<[Option<N>]> {
        (terms.iter().map(|it| it.map(|n| self.root_alike(n)))).collect()
    }

    /// Whether it is new; from now on it is not.
    fn note_if_new(&mut self, lemma: u32, terms: &[Option<N>]) -> bool {
        let roots = self.roots_alike(terms);
        if !self.instances.known.insert((lemma, roots.clone())) {
            return false;
        }
        let k = self.instances.taken.len() as u32;
        for (j, &root) in roots.iter().enumerate() {
            if let Some(root) = root.filter(|_| !roots[..j].contains(&root)) {
                self.instances.taken_at.push(root, k);
            }
        }
        self.instances.taken.push((lemma, roots));
        true
    }

    fn tops_of(&mut self, part: St) -> Vec<N> {
        match self.says(part) {
            Says::Le(a, b) | Says::Eq(a, b) => vec![b, a],
            Says::Opaque | Says::Record | Says::Data => vec![self.type_term(part)],
            _ => Vec::new(),
        }
    }

    /// The terms of a part of the goal, if it is an order, an equation, or a type known as a whole.
    pub(super) fn terms_of_the_part(&mut self, part: St) -> Rc<[N]> {
        kept!(self.of_instances.near, part, {
            let tops = Vec::from_iter(self.tops_of(part).into_iter().rev());
            Rc::<[N]>::from(self.walk(&tops, Self::counts))
        })
    }

    /// Tries all keys in use on the terms that are fresh to them. What it finds does not feed the round itself.
    fn a_round(&mut self, goal: Goal, near: bool) -> Try<bool> {
        let near = near.then_some(goal.part);
        self.of_instances.at_the_goal = false;
        if self.lemmas.all.is_empty() {
            return Ok(false);
        }
        let wide = u64::from(self.how.means.wide) + u64::from(self.how.means.widest);
        if std::mem::replace(&mut self.instances.wide.0, wide) != wide {
            self.mark_all_fresh();
        }
        if self.join_writings() {
            return Ok(true);
        }
        let lemmas = self.lemmas.all.so_far();
        let roots = near.map(|part| self.terms_of_the_part(part));
        if roots.as_ref().is_some_and(|it| it.is_empty()) {
            return Ok(false);
        }
        self.keep_up();
        self.instances.round.0 += 1;
        let roots = roots.map(|all| {
            self.toil(all.len() as u64 / 4);
            Set::from_iter(all.iter().map(|&n| self.root(n)))
        });
        if let Some((part, roots)) = near.zip(roots.as_ref()) {
            self.come_near(part, roots);
        }
        let round = self.instances.round.0 as u32;
        let stage = self.instances.stage.0 as u8 + 1;
        // (functions that are still to come into use keep half of the count)
        let share = match self.functions_to_come() {
            n if n == 0 || !self.may_be_put_off() => u32::MAX,
            n if n + lemmas.len() as u32 <= FEW_LEMMAS && self.reads_at_length() => u32::MAX,
            n => (self.room(1) as u32 / 2 / (n + lemmas.len() as u32)).max(SHARE),
        };
        // (with the count used up, the terms of the goal itself still get their instances)
        let full = self.instances.used_up.0 && self.instances.count.0 >= self.room(stage);
        if full && !(near.is_some() && self.any_proof_serves()) {
            return Ok(false);
        }
        self.of_instances.at_the_goal = full;
        self.of_instances.sides = near.map_or(Vec::new(), |it| self.tops_of(it));
        let (mut found, began) = (Vec::new(), self.steps());
        self.toil(lemmas.len() as u64 / 4);
        for lemma in &lemmas {
            if lemma.large && near.is_none() && !self.instances.far.0 {
                continue;
            }
            if self.instances.of_each.get(lemma.number) >= share {
                self.instances.put_off.0 = true;
                continue;
            }
            let others = self.instances.others.0;
            let asks =
                |it: &Key| !it.is.is_empty() && it.is.iter().all(|is| it.calls.contains(&is.0));
            let served = self.of_instances.served.contains(&lemma.number);
            // (near the goal, or once it has served, a repeated number fits early where the arithmetic equates the two)
            let early = |it: &Key| {
                it.by_values
                    && (it.stage == 3 && (near.is_some() || served) || near.is_some() && asks(it))
            };
            let short = self.of_instances.short.contains(&lemma.number);
            let again = |it: &Key| {
                served && (!it.is.is_empty() || runs_forward(lemma, it)) || short && it.stage == 4
            };
            let due = |it: &Key| has_its_turn(it, (stage, others)) || again(it);
            for (key, k) in (lemma.keys.iter().zip(0..)).filter(|it| due(it.0) || early(it.0)) {
                if !self.is_in_use(key.with) {
                    continue;
                }
                let far = self.instances.last.get(&(lemma.number, k, None)).copied();
                let own = self.instances.last.get(&(lemma.number, k, near)).copied();
                // (these go by the values, or by numbers that the term does not name)
                let moves = key.by_values || key.known_equal.is_some() || self.peels_to_a_call(key);
                // (the last keys are tried on all terms at once)
                if key.stage == 6 && near.is_some() {
                    continue;
                }
                let since = far.max(own).filter(|_| !moves);
                let (fits, looked) = self.fresh_fits(lemma, key, since, roots.as_ref())?;
                if looked {
                    self.instances.last.insert((lemma.number, k, near), round);
                }
                // (an early key only joins the numbers, after which the lemma's first key fits; but one that meets a term of the goal
                // is taken, if the terms of which it asks values are among its calls)
                let told = asks(key);
                let a_side = |n: &N| roots.as_ref().is_some_and(|it| it.contains(&self.root(*n)));
                let due = |it: &Fit| due(key) || told && it.at.iter().any(a_side);
                found.extend(fits.into_iter().filter(due).map(|fit| (lemma, key, fit)));
            }
        }
        let room = self.room(1).saturating_sub(self.instances.count.0);
        let again = room > 0 && share == u32::MAX && self.steps() < began + A_CHEAP_ROUND;
        if again && found.len() as u64 > room && self.any_proof_serves() {
            // (too many fits: the nearest go alone, and of these the fits of the lemma that has the fewest; the others are sought again)
            let (away, mut fits) = (self.how_far_from(goal), Map::<_, u32>::default());
            let far = |it: &(&Rc<Lemma>, &Key, Fit)| {
                let all = it.2.at.iter().map(|n| away.get(n).unwrap_or(&u32::MAX));
                (all.max().copied(), it.0.number)
            };
            (found.iter()).for_each(|it| *fits.entry(far(it)).or_default() += 1);
            let rank = |it: &_| (far(it).0, fits[&far(it)]);
            let first = found.iter().map(rank).min();
            let rest = found.extract_if(.., |it| Some(rank(it)) != first);
            for n in Vec::from_iter(rest.flat_map(|it| it.2.at)) {
                self.is_fresh(n, round + 1, true);
            }
        }
        let mut any = false;
        for (lemma, key, fit) in found {
            self.has_steps()?;
            let had = self.instances.of_each.get(lemma.number);
            if had >= share {
                (fit.at.iter()).for_each(|&n| self.is_fresh(n, round + 1, true));
                self.instances.put_off.0 = true;
                continue;
            }
            let brought = || fit.at.iter().any(|&n| self.node(n).chain > 0);
            let far = lemma.large && (near.is_none() || self.instances.far.0 && brought());
            if far && self.of_instances.far >= FAR {
                self.cut(Count::Instances);
                continue;
            }
            match self.take(lemma, key, &fit, true)? {
                Some(new) => {
                    any |= new;
                    let asks = !key.is.is_empty() || key.stage == 3 && key.by_values;
                    let by_a_value = new && (asks || runs_forward(lemma, key));
                    (self.of_instances.by_a_value).extend(by_a_value.then_some(lemma.number));
                    (self.instances.of_each).set(lemma.number, had + u32::from(new));
                    self.of_instances.far += u64::from(far && new);
                }
                None if key.stage > 1 || stage == 1 => break,
                None => {}
            }
        }
        self.of_instances.at_the_goal = false;
        Ok(any || self.has_to_follow())
    }

    /// The fits with a term that is fresh since that round and a term that is near; and whether any term was looked at.
    fn fresh_fits(
        &mut self,
        lemma: &Lemma,
        key: &Key,
        since: Option<u32>,
        near: Option<&Set<N>>,
    ) -> Try<(Vec<Fit>, bool)> {
        if key.calls.is_empty() {
            let fit = since
                .is_none()
                .then(|| Fit::new(vec![None; lemma.args.len()], &[]));
            return Ok((Vec::from_iter(fit), since.is_none()));
        }
        let flat = self.key_is_flat(key) && !self.how.means.wide;
        // (most keys meet nothing new)
        if !self.how.means.wide && self.instances.stage.0 < 2 {
            let mut latest = None;
            for &call in &key.calls {
                let top = self.top(call);
                let Some(&it) = self.instances.latest.get(&(top, flat)) else {
                    return Ok((Vec::new(), false));
                };
                latest = latest.max(Some(it));
            }
            if latest <= since {
                return Ok((Vec::new(), false));
            }
        }
        let (none, mut forms) = (vec![None; lemma.args.len()], Vec::new());
        for &call in &key.calls {
            let all = self.forms_of_a_part(call).into_iter();
            let mut all = Vec::from_iter(all.map(|it| (it, self.top(it))));
            let power = self.instances.stage.0 >= 5 && self.operation(call) == Some(K::Pow);
            all.extend(power.then_some((call, Top(Symbol::Numeral, 0))));
            forms.push(all);
        }
        let latest = |it: &Vec<(N, Top)>| {
            let all = it
                .iter()
                .filter_map(|it| self.instances.latest.get(&(it.1, flat)));
            all.max().copied()
        };
        let latest = forms.iter().map(latest).collect::<Option<Vec<u32>>>();
        if latest.is_none_or(|it| it.into_iter().max() <= since) {
            return Ok((Vec::new(), false));
        }
        let in_sight = |it: &Vec<(N, Top)>| {
            let at =
                |&(form, top)| (self.instances.by_top.get(&top).iter()).map(move |&n| (form, n));
            Vec::from_iter(it.iter().flat_map(at))
        };
        let mut all = Vec::from_iter(forms.iter().map(in_sight));
        self.toil(all.iter().map(Vec::len).sum::<usize>() as u64 / 8);
        let at = |n: N| 2 * n.0 + u32::from(flat);
        let fresh = |s: &Self, n| since.is_none_or(|it| s.instances.fresh.get(at(n)) > it);
        let served = !key.is.is_empty() && self.of_instances.served.contains(&lemma.number);
        let stage = self.instances.stage.0 as u8 + 1;
        let due = served || has_its_turn(key, (stage, self.instances.others.0));
        // (terms with one head over parts that are alike fit in the same ways, unless they tell levels)
        for terms in (all.iter_mut()).filter(|_| key.calls.len() > 1 && lemma.levels.is_empty()) {
            let mut met = Set::default();
            terms.retain(|&(form, n)| {
                let parts = Vec::from_iter(self.kids(n).iter().map(|&it| self.root_alike(it)));
                met.insert((
                    form,
                    self.head(n),
                    parts,
                    fresh(self, n),
                    self.is_near(n, near),
                ))
            });
        }
        let lets = Lets {
            twice: key.by_values && due,
            closed: key.by_values && due,
            follows: !due,
            told: false,
        };
        // (where a call has a known value, the later calls only tell what it leaves open)
        let later = Lets {
            told: lets.twice && !key.is.is_empty() && key.stage == 3,
            ..lets
        };
        let (mut found, calls, mut alone) = (Vec::new(), all.len(), Map::default());
        let near_to = near;
        // (`first` is the first call that meets a fresh term)
        for first in 0..calls {
            let mut ways = vec![(none.clone(), vec![NO_TERM; calls])];
            let order = ([first].into_iter()).chain((0..calls).filter(|&k| k != first));
            for (k, last) in order.zip((0..calls).map(|it| it + 1 == calls)) {
                let mut had = Set::default();
                let (mut longer, shared) =
                    (Vec::new(), self.by_a_shared_variable(lemma, &ways, &all[k]));
                let shared = shared.filter(|_| !key.by_values);
                for (way, at) in ways {
                    let terms = match &shared {
                        Some((x, by)) => way[*x].and_then(|n| by.get(&self.root_alike(n))),
                        None => Some(&all[k]),
                    };
                    self.toil(terms.map_or(0, Vec::len) as u64 / 16);
                    for &(form, n) in terms.into_iter().flatten() {
                        let near =
                            || self.is_near(n, near) || at.iter().any(|&n| self.is_near(n, near));
                        if k <= first && fresh(self, n) != (k == first)
                            || last && !near()
                            || !self.may_be_met(lemma, form, n)
                        {
                            continue;
                        }
                        // (a later call is fitted by itself, once, unless a part of it needs what another call tells)
                        if k != first && !key.by_values && !alone.contains_key(&(form, n)) {
                            self.of_matching.short = false;
                            let its = self.fits(lemma, (form, n), none.clone(), (lets, WAYS))?;
                            alone.insert((form, n), (!self.of_matching.short).then_some(its));
                        }
                        let both = match alone.get(&(form, n)).filter(|_| k != first) {
                            Some(Some(its)) if !self.differ_in_code(&way, its) => its
                                .iter()
                                .filter_map(|it| self.told_by_both(&way, it))
                                .collect(),
                            _ if k == first => {
                                self.fits(lemma, (form, n), way.clone(), (lets, WAYS))?
                            }
                            _ => self.fits(lemma, (form, n), way.clone(), (later, WAYS))?,
                        };
                        for way in both {
                            let mut at = at.clone();
                            at[k] = n;
                            // (calls of one function at the same levels may fit in the same ways)
                            let roots = way.iter().map(|n| n.map(|n| self.root_alike(n)));
                            let heads = at
                                .iter()
                                .map(|&n| (n != NO_TERM).then(|| self.head(self.spine(n).0)));
                            let near = at.iter().any(|&n| self.is_near(n, near_to));
                            if (calls == 1
                                || had.insert((Vec::from_iter(roots), Vec::from_iter(heads), near)))
                                && !(last && self.has_been_met((lemma, key), &way, &at))
                            {
                                longer.push((way, at));
                            }
                        }
                        if last && found.len() + longer.len() >= FITS {
                            found.extend(longer.into_iter().map(|(terms, at)| Fit { terms, at }));
                            self.cut(Count::Ways);
                            return Ok((found, true));
                        }
                    }
                }
                ways = longer;
            }
            found.extend(ways.into_iter().map(|(terms, at)| Fit { terms, at }));
        }
        if calls > 1 {
            found.sort_by(|a, b| a.at.cmp(&b.at));
        }
        Ok((found, true))
    }

    /// Two writings of one function or type may stand for a variable.
    fn differ_in_code(&self, a: &Way, all: &[Way]) -> bool {
        let code = |n| matches!(self.head(n), Head::Code(..));
        let differ = |(a, b): (N, N)| (code(a) || code(b)) && !self.alike(a, b);
        (all.iter()).any(|b| a.iter().zip(b).filter_map(|(a, b)| a.zip(*b)).any(differ))
    }

    /// What both tell, if they agree.
    fn told_by_both(&self, a: &Way, b: &Way) -> Option<Way> {
        self.owes(1);
        let agree =
            |(a, b): (&Option<N>, &Option<N>)| a.zip(*b).is_none_or(|(a, b)| self.alike(a, b));
        (a.iter().zip(b).all(agree)).then(|| a.iter().zip(b).map(|(a, b)| a.or(*b)).collect())
    }

    /// If all ways tell a variable that is an argument of the next call: its place, and the terms by their arguments there.
    fn by_a_shared_variable(
        &mut self,
        lemma: &Lemma,
        ways: &[(Way, Vec<N>)],
        terms: &[(N, N)],
    ) -> Option<(usize, Map<N, Vec<(N, N)>>)> {
        let form = terms.first()?.0;
        (ways.len() > 1 && terms.iter().all(|it| it.0 == form)).then_some(())?;
        let args = |n| match self.spine(n) {
            (f, args) if args.is_empty() => self.kids(f).to_vec(),
            (_, args) => args,
        };
        let told = |(j, p)| {
            let x = (lemma.args.iter()).position(|it| it.hole == p)?;
            ways.iter().all(|it| it.0[x].is_some()).then_some((j, x))
        };
        let (j, x) = args(form).into_iter().enumerate().find_map(told)?;
        let mut by = Map::<N, Vec<_>>::default();
        for &it in terms {
            let root = self.root_alike(*args(it.1).get(j)?);
            by.entry(root).or_default().push(it);
        }
        Some((x, by))
    }

    /// Whether a call stands under `suc` in the key.
    fn peels_to_a_call(&mut self, key: &Key) -> bool {
        (key.calls.iter()).any(|&call| {
            kept!(self.of_instances.peels, call, {
                let all = self.over_holes(&[call]);
                let under = |n| !matches!(self.head(n), Head::Suc | Head::Hole(_));
                let peels = |&p: &N| self.head(p) == Head::Suc && under(self.kid(p, 0));
                all.iter().any(|p| self.node(*p).holes && peels(p))
            })
        })
    }

    /// A fit as it is noted: its terms, and marks for the key and for the heads, which may tell other levels though they are alike.
    fn met(&self, (lemma, key): (&Lemma, &Key), terms: &[Option<N>], at: &[N]) -> Vec<Option<N>> {
        let which = (lemma.keys.iter()).position(|it| std::ptr::eq(it, key));
        let which = N(u32::MAX - which.map_or(0, |k| k as u32 + 1));
        let heads = at.iter().filter(|_| !lemma.levels.is_empty());
        let heads = heads.map(|&n| N(1 << 31 | self.spine(n).0.0));
        let more = (at.iter().copied().chain(heads).chain([which])).map(Some);
        Vec::from_iter(terms.iter().copied().chain(more).chain([None]))
    }

    fn has_been_met(&self, by: (&Lemma, &Key), terms: &[Option<N>], at: &[N]) -> bool {
        let roots = self.roots_alike(&self.met(by, terms, at));
        self.instances.known.contains(&(by.0.number, roots))
    }

    /// How many instances the case may have by now, for a key of this stage.
    fn room(&self, stage: u8) -> u64 {
        let more = self.instances.more.0 > 0 || self.of_instances.at_the_goal;
        self.most(INSTANCES[if more { 2 } else { usize::from(stage > 1) }])
    }

    pub fn any_proof_serves(&mut self) -> bool {
        let read = self.tc.read_by_others() || self.tc.stands.unfoldable;
        !read && self.call.takes_any_term(self.tc)
    }

    /// In how many steps a term is reached from those of the goal: to an equal term, a call of it, an argument, or the other side
    /// of an order. A constant, a function, a type or the record of a field joins nothing.
    fn how_far_from(&mut self, goal: Goal) -> Map<N, u32> {
        let mut sides = Map::<N, Vec<N>>::default();
        for k in 0..self.facts.all.len() {
            if let Says::Le(a, b) = self.says(self.facts.all[k].says) {
                sides.entry(a).or_default().push(b);
                sides.entry(b).or_default().push(a);
            }
        }
        let (mut away, mut level) = (Map::default(), self.tops_of(goal.part));
        for far in 0.. {
            let mut next = Vec::new();
            while let Some(n) = level.pop() {
                let constant = |it| self.fields(it).is_empty();
                let (head, shared) = (self.head(n), self.form(n).is_some_and(constant));
                let code = matches!(head, Head::Code(..) | Head::Data(..) | Head::Record(..));
                if away.contains_key(&n) || code && far > 0 || self.form(n) == Some(n) && shared {
                    continue;
                }
                away.insert(n, far);
                level.extend(if shared { Vec::new() } else { self.class(n) });
                for it in self.users_of(n) {
                    match self.head(it) == Head::App && self.kid(it, 0) == n {
                        true if head == Head::App => level.push(it),
                        true => {}
                        false => next.push(it),
                    }
                }
                let below = if far == 0 { &mut level } else { &mut next };
                match head {
                    Head::App => below.extend(self.spine(n).1),
                    Head::Proj(_) => {}
                    _ => below.extend(self.kids(n)),
                }
                next.extend(sides.get(&n).into_iter().flatten());
            }
            if next.is_empty() {
                break;
            }
            level = next;
        }
        self.toil(away.len() as u64);
        away
    }

    fn is_near(&self, n: N, near: Option<&Set<N>>) -> bool {
        near.is_none_or(|it| n != NO_TERM && (self.node(n).chain > 0 || it.contains(&self.root(n))))
    }

    /// A law with no premise that equates two calls of one function and height is followed past the longest chain along a side of the
    /// goal, for as many instances as the text has calls of that function.
    fn regroups(&mut self, lemma: &Lemma, n: N) -> bool {
        let Says::Eq(a, b) = self.says(lemma.end) else {
            return false;
        };
        let top = self.top(a);
        let alike = top == self.top(b) && self.node(a).height == self.node(b).height;
        let calls = self.instances.by_top.get(&top).iter();
        alike
            && (self.of_instances.sides.iter()).any(|&it| self.same(it, n))
            && lemma.premises().next().is_none()
            && self.instances.regrouped.at()
                < calls.filter(|&&it| self.node(it).of_the_text).count()
    }

    /// A chain is at its end. With fewer instances than links, cases have made it long.
    fn out_of_reach(&mut self) {
        self.cut(Count::Reach);
        let few = self.instances.count.0 < u64::from(self.how.chain);
        self.met.wants.flat_cases |= few && self.tries == 0;
    }

    /// Not past the longest chain; under the third count only at terms from before the first instance; and a multiple by a numeral is
    /// a product for late keys only, if the text has it or it multiplies a quotient.
    fn may_be_met(&mut self, lemma: &Lemma, call: N, n: N) -> bool {
        if self.node(n).chain >= self.how.chain && !self.regroups(lemma, n) {
            self.out_of_reach();
            return false;
        }
        // (all that is known to be empty is one term, so a lemma could go round at a call that is empty as its argument is: it waits
        // for the keys of stage 3)
        let round = |s: &Self| s.spine(n).1.iter().any(|&it| s.same(it, n));
        let early = self.instances.stage.0 < 2;
        if early && self.node(n).chain > 1 && self.is_empty(n) && round(self) {
            return false;
        }
        let used = self.instances.count.0 >= self.most(INSTANCES[0]);
        let more = self.instances.more.0 > 0 || self.of_instances.at_the_goal;
        if used && more && u64::from(n.0) >= self.instances.before.0 {
            return false;
        }
        let multiple = || self.kids(n).iter().any(|&it| self.numeral(it).is_some());
        let divides = |&it: &N| self.operation(it) == Some(K::Div);
        let given = || self.node(n).of_the_text || self.kids(n).iter().any(divides);
        self.operation(call) != Some(K::Mul) || !multiple() || self.instances.stage.0 > 0 && given()
    }

    /// It is known to be a constant of a recursive type.
    pub fn is_empty(&mut self, n: N) -> bool {
        let empty = |it| matches!(self.head(it), Head::Con(_)) && self.fields(it).is_empty();
        self.form(n).is_some_and(empty) && self.is_recursive(n)
    }

    /// Takes the instances at the fit. Whether one was new; none if the count is used up.
    pub fn take(
        &mut self,
        lemma: &Rc<Lemma>,
        key: &Key,
        fit: &Fit,
        counted: bool,
    ) -> Try<Option<bool>> {
        let seen = self.equal.seen.len();
        if !self.is_due(key, lemma, fit) {
            return Ok(Some(self.equal.seen.len() > seen));
        }
        if self.has_been_met((lemma, key), &fit.terms, &fit.at) {
            return Ok(Some(false));
        }
        // (a fit with no call goes by the terms that are put for its variables)
        let put = fit.terms.iter().flatten().filter(|_| fit.at.is_empty());
        let all = fit.at.iter().chain(put);
        let mut behind = all.map(|&n| self.node(n).chain).max().unwrap_or(0);
        if behind >= self.how.chain && fit.at.len() == 1 && self.regroups(lemma, fit.at[0]) {
            behind = self.how.chain.saturating_sub(1);
            self.instances.regrouped.0 += 1;
        }
        if counted && behind >= self.how.chain {
            self.out_of_reach();
            return Ok(Some(false));
        }
        // (where instances crowd, long chains wait until no split is left)
        let crowded = self.instances.count.0 >= self.most(INSTANCES[0] / 2);
        if counted && crowded && behind >= LONG && self.instances.stage.0 == 0 {
            self.instances.long_wait.0 = true;
            return Ok(Some(false));
        }
        let brought = |&n: &N| self.node(n).chain > 0;
        if self.of_instances.at_the_goal && fit.terms.iter().flatten().any(brought) {
            return Ok(Some(false));
        }
        if counted && self.instances.count.0 >= self.room(key.stage) {
            self.instances.used_up.0 = true;
            self.cut(Count::Instances);
            return Ok(None);
        }
        let met = self.met((lemma, key), &fit.terms, &fit.at);
        self.note_if_new(lemma.number, &met);
        if self.instances.count.0 == 0 {
            self.instances.before.0 = self.terms.len() as u64;
        }
        let of = |s: &Self, what: fn(&super::terms::Node) -> u32| {
            (fit.at.iter().map(|&n| what(s.node(n))).max()).unwrap_or(0)
        };
        let brought = Brought {
            chain: behind.saturating_add(1),
            by_the_text: false,
            tall: of(self, |it| it.built),
        };
        let outer = std::mem::replace(&mut self.terms.brought, brought);
        let (mut any, from) = (false, self.terms.len() as u32);
        for it in self.instances_at(lemma, key, fit)? {
            let mut terms = it.values.clone();
            terms.push(Some(N(u32::MAX - it.head.0)));
            if self.note_if_new(it.lemma, &terms) {
                any = true;
                self.instances.count.0 += u64::from(counted && !it.for_levels);
                self.of_instances.taken.insert(it.lemma);
                let (f, mark) = ((it.head, it.ty), self.mark());
                let from = (From::Instance, Some(it.lemma));
                match self.unless_deep(|s| s.waits(f, &it.terms, from.0, from.1)) {
                    Some(done) => done?,
                    None => {
                        self.back(&mark);
                        self.cut(Count::Nesting);
                    }
                }
            }
        }
        self.terms.brought = outer;
        if any && key.stage == 4 && self.premises.trying.is_empty() && self.any_proof_serves() {
            self.of_instances.short.insert(lemma.number);
        }
        // (the whole call of a key that was cut short comes into sight)
        for n in (from..self.terms.len() as u32)
            .map(N)
            .filter(|_| key.stage == 4)
        {
            let applied = |&it: &N| (self.head(it) == Head::App).then(|| self.kid(it, 0));
            let whole = std::iter::successors(Some(n), applied).any(|it| fit.at.contains(&it));
            if whole && !self.node(n).holes {
                self.see(n);
            }
        }
        // (a wider fit may leave the instance's call apart from the term)
        let wide = any && (self.fits_late() || self.of_matching.loose);
        for &at in fit.at.iter().filter(|_| wide) {
            for n in (from..self.terms.len() as u32).map(N) {
                let closed = |s: &mut Self| !s.node(n).holes && s.is_in_scope(s.shown(n));
                if self.top(n) == self.top(at) && closed(self) {
                    self.add(n);
                    if !(self.same(n, at) || self.join_if_they_convert(n, at))
                        && self.how.means.wide
                    {
                        self.wants_equal(n, at)?;
                    }
                }
            }
        }
        Ok(Some(any))
    }
}
