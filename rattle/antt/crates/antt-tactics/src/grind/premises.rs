// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Implications and instances that wait for their premises; how a statement stands at the values; proofs that need no split.

use super::facts::{Fact, From};
use super::learn::Known;
use super::proof::{Of, P, Pf};
use super::says::{Says, St};
use super::search::FINAL;
use super::search::Goal;
use super::splits::Split;
use super::terms::{Brought, Head, N};
use super::told::Count;
use super::trail::{Flag, Now, Number, Once, Stack, Table, kept, undone};
use super::{Search, Stop, Try};
use antt_values::cube::FIELDS;
use antt_values::{ConId, Map, Name, Set, Tag, Val, View};
use std::rc::Rc;

/// How deep a statement is gone into, what stuck types compute to included.
const DEEP: u32 = 64;
/// Values with more fields than this are not told apart by splits on fields of which nothing else speaks.
const FEW_FIELDS: usize = 4;
/// From this depth on, a part of a statement is judged once.
const FAR: u32 = 6;
/// The steps of a premise that is proved as a goal, and of one that asks for a value or was put off; how many such tries nest.
const A_TRY: u64 = 500_000;
const A_SHORT_TRY: u64 = 30_000;
const TRIES: usize = 2;
/// How many parts of a type are weighed.
const PARTS: u32 = 200;

undone! {
    pub struct Premises {
        all: Stack<Rc<Waits>>,
        /// by their places in `all`
        concluded: Once<u32>,
        /// the first split for a premise that holds at the values, and for one that they leave open
        asked: Now<[Option<Split>; 2]>,
        proved: Table<St, P>,
        /// how many of the orders that were lacked have been looked at
        lacked: Number,
        /// premises tried as goals, each with the depth of the case, `last`, and the means that were on
        tried: Once<(St, u64, bool, u64)>,
        /// how many of `all` have been judged, and `what_premises_go_by` at that time
        judged: Number,
        judged_at: Number,
        /// the tries that were put off are due
        last: Flag,
        /// the premises in hand are those of a lemma that was asked for
        pub of_an_ask: Flag,
        out_of_sight: Flag,
        /// one idle split for a value is due
        pub idle: Flag,
        /// the premises that are being proved as goals, the outermost first
        pub trying: Stack<St>,
        /// how many of `Kept::unfolded` are under way
        unfolded: Number,
    }
}

/// A function at terms for its variables, which waits for its premises.
struct Waits {
    f: (P, Val),
    terms: Vec<Option<Val>>,
    premises: Vec<St>,
    end: St,
    /// a later type names the proof of a premise
    named: bool,
    from: From,
    lemma: Option<u32>,
    brought: Brought,
}

/// How a statement stands at the values.
#[derive(Clone, Copy, PartialEq)]
pub enum Truth {
    Holds,
    Fails,
    /// the values do not tell; this split would
    Open(Split),
}

/// A proof; else the split that would help, if any.
pub type Outright = Result<P, Option<Split>>;

/// What lasts for the search.
#[derive(Default)]
pub struct Kept {
    applied: Set<u32>,
    /// what was proved as a goal of its own
    proved: Map<St, P>,
    /// the stuck types that are being gone into by what they have computed to, the outermost first
    unfolded: Vec<N>,
    /// for the parts from depth `FAR` on, which may be met in many ways: how each stands, and those with no proof
    truths: Map<(St, bool, Val), Truth>,
    unproved: Map<(St, bool, Val), Option<Split>>,
    /// the steps that outermost tries have taken in vain: for instances that wait, and for lemmas that a goal or a pair has asked for
    lost: [u64; 2],
    /// an idle split was left out
    idle: bool,
    /// a try was put off
    pub put_off: bool,
    /// those whose last try was broken off
    cut: Set<St>,
    /// the orders for want of which alone a record was not built
    pub lacked: Vec<(N, N)>,
}

impl Search<'_, '_, '_> {
    /// The function `f`, with its type, at these terms; an argument with none is a premise. Its end becomes a fact once the premises
    /// are proved, or now if it has none. What it brings is marked as `terms.brought` says now. `lemma`: its number, for the refusal.
    pub fn waits(
        &mut self,
        f: (P, Val),
        terms: &[Option<Val>],
        from: From,
        lemma: Option<u32>,
    ) -> Try {
        let (mut premises, mut named, mut end) = (Vec::new(), false, f.1);
        for term in terms {
            let (dom, pi) = self.tc.term_pi(end).expect("an argument");
            let x = term.unwrap_or_else(|| {
                premises.push(self.stated(dom));
                let its = self.tc.mentions_its_variable(pi);
                named |= its;
                if its { self.tc.rigid(dom).1 } else { Val::STAR }
            });
            end = self.tc.m.pi_cod(pi, x);
        }
        // (`grind` chooses no type for a premise)
        if !self.ground && (premises.iter()).any(|&it| self.is_a_family(self.ty(it))) {
            return Ok(());
        }
        let (end, brought, terms) = (self.stated(end), self.terms.brought, terms.to_vec());
        let it = Rc::new(Waits {
            f,
            terms,
            premises,
            end,
            named,
            from,
            lemma,
            brought,
        });
        if it.premises.is_empty() {
            return self.concluded(&it, true).map(|_| ());
        }
        // (one that ends in its own premise says nothing, but the terms of its equations may fit keys)
        let idle = it.premises.contains(&end);
        if !idle || matches!(self.says(end), Says::Eq(..)) {
            it.premises.iter().for_each(|&p| self.see_statement(p));
        }
        if idle {
            return Ok(());
        }
        self.add_statement(end, 0, &mut Set::default());
        self.premises.all.push(it);
        Ok(())
    }

    /// A function at hand waits for its first arguments, as far as no type depends on them. `grind` leaves out one that ends in data.
    pub fn an_implication(&mut self, it: Fact) -> Try {
        let (mut end, mut premises) = (it.says, 0);
        while let Says::Implies(_, rest) = self.says(end) {
            (end, premises) = (rest, premises + 1);
        }
        if !(self.ground || self.is_a_statement(end)?) {
            return Ok(());
        }
        let ty = self.ty(it.says);
        self.waits((it.by, ty), &vec![None; premises], it.from, None)
    }

    pub fn note_applied(&mut self, lemma: u32) {
        self.of_premises.applied.insert(lemma);
    }

    /// Whether an instance of the lemma has been concluded in this search.
    pub fn was_applied(&self, lemma: u32) -> bool {
        self.of_premises.applied.contains(&lemma)
    }

    /// Adds to the graph the terms by which it stands or falls.
    fn add_statement(&mut self, it: St, deep: u32, met: &mut Set<St>) {
        self.probe();
        self.toil(1);
        let parts = match self.says(it) {
            _ if self.is_far_inside(deep) || !met.insert(it) => return,
            Says::Le(a, b) | Says::Eq(a, b) => return [a, b].into_iter().for_each(|n| self.add(n)),
            Says::Implies(..) | Says::Each | Says::Sum => self.inner(it),
            Says::Empty | Says::Cube => return,
            _ => {
                let ty = self.type_term(it);
                return self.add(ty);
            }
        };
        (parts.into_iter()).for_each(|p| self.add_statement(p, deep + 1, met));
    }

    /// `hopes`: what only a try could prove counts as holding.
    fn truth_of(&mut self, it: St, hopes: bool, deep: u32) -> Try<Truth> {
        if deep < FAR {
            if !self.of_premises.truths.is_empty() {
                self.of_premises.truths = Map::default();
            }
            return self.truth_anew(it, hopes, deep);
        }
        self.toil(1);
        let key = (it, hopes, self.cx.env.list);
        Ok(kept!(self.of_premises.truths, key, {
            self.truth_anew(it, hopes, deep)?
        }))
    }

    /// Whether a part of a statement stands too deep to be looked at. `grind_qf` has no such count.
    pub fn is_far_inside(&self, deep: u32) -> bool {
        deep > DEEP && !self.ground
    }

    fn truth_anew(&mut self, it: St, hopes: bool, deep: u32) -> Try<Truth> {
        use Truth::*;
        self.probe();
        self.toil(1);
        let of = |holds| if holds { Holds } else { Fails };
        Ok(match self.says(it) {
            _ if self.is_far_inside(deep) => Fails,
            Says::Le(a, b) => of(self.value(a) <= self.value(b)),
            Says::Eq(a, b) => self.equal_at_the_values((a, b), hopes, deep)?,
            Says::Empty => Fails,
            Says::Each => {
                let parts = self.parts(it);
                self.truth_of_all(&parts, hopes, deep)?
            }
            Says::Implies(a, b) => match self.truth_of(b, hopes, deep + 1)? {
                Holds => Holds,
                end => match (self.truth_of(a, !hopes, deep + 1)?, end) {
                    (Fails, _) => Holds,
                    _ if self.at_hand(it).is_some() => Holds,
                    (Holds, end) => end,
                    (open, _) => open,
                },
            },
            Says::ForAll | Says::Record if hopes && self.is_tried_now(it) => Holds,
            Says::Data if self.a_bare_constructor(it).is_some() => Holds,
            _ if hopes && self.premises.proved.get(&it).is_some() || self.at_hand(it).is_some() => {
                Holds
            }
            Says::Sum => {
                let mut best = Fails;
                let sides = self.sides(it);
                for side in sides.chunk_by(|a, b| a == b).flat_map(|same| &same[0]) {
                    match self.truth_of_all(side, hopes, deep)? {
                        Holds => return Ok(Holds),
                        its if best == Fails => best = its,
                        _ => {}
                    }
                }
                best
            }
            Says::Opaque if let Some((inside, _)) = self.holds_inside(it) => {
                let inside = self.stated(inside);
                match hopes && !self.is_of_numbers(inside, deep) {
                    true => Holds,
                    false => self.truth_of(inside, false, deep + 1)?,
                }
            }
            Says::Opaque => match self.computed(it) {
                Ok((ty, to)) => (self.unless_met(ty, |s| s.truth_of(to, hopes, deep + 1)))
                    .unwrap_or(Ok(Fails))?,
                Err(on) => on.map_or(Fails, Open),
            },
            _ => Fails,
        })
    }

    /// A record with a field that cannot be written comes from a fact as a rule, so it is tried last.
    fn is_tried_now(&mut self, it: St) -> bool {
        let waits = !self.premises.last.0 && self.is_shut(it);
        self.of_premises.put_off |= waits;
        !waits
    }

    /// Made of orders and equations of numbers alone, so that the values tell how it stands.
    fn is_of_numbers(&mut self, it: St, deep: u32) -> bool {
        self.probe();
        match self.says(it) {
            _ if deep > DEEP => false,
            Says::Le(..) => true,
            Says::Eq(a, _) => self.is_a_number(a),
            Says::Sum | Says::Each => {
                (self.inner(it).into_iter()).all(|it| self.is_of_numbers(it, deep + 1))
            }
            _ => (self.truncates(it).map(|it| self.stated(it.0)))
                .is_some_and(|it| self.is_of_numbers(it, deep + 1)),
        }
    }

    fn truth_of_all(&mut self, all: &[St], hopes: bool, deep: u32) -> Try<Truth> {
        let mut worst = Truth::Holds;
        for &it in all.chunk_by(|a, b| a == b).map(|same| &same[0]) {
            match self.truth_of(it, hopes, deep + 1)? {
                Truth::Fails => return Ok(Truth::Fails),
                its if worst == Truth::Holds => worst = its,
                _ => {}
            }
        }
        Ok(worst)
    }

    /// Numbers go by their values, values of one constructor by their fields, and functions by `hopes`.
    fn equal_at_the_values(&mut self, (a, b): (N, N), hopes: bool, deep: u32) -> Try<Truth> {
        self.probe();
        self.toil(1);
        if self.same(a, b) {
            return Ok(Truth::Holds);
        } else if self.is_a_number(a) {
            let equal = self.is_a_number(b) && self.value(a) == self.value(b);
            return Ok(if equal { Truth::Holds } else { Truth::Fails });
        } else if deep > DEEP || self.is_denied(a, b) {
            return Ok(Truth::Fails);
        } else if hopes && (self.type_head(a).tag() == Tag::Pi || self.may_be_a_proof(a)) {
            return Ok(Truth::Holds);
        }
        self.face_to_face(a, b)?;
        let Some(mut pairs) = self.like_fields(a, b) else {
            let open = self.side_to_split(a, b);
            return Ok(open.map_or(Truth::Fails, |n| Truth::Open(Split::Term(n))));
        };
        pairs.dedup();
        let (mut worst, wide, mut idle) = (Truth::Holds, pairs.len() > FEW_FIELDS, 0);
        for pair in pairs {
            match self.equal_at_the_values(pair, hopes, deep + 1)? {
                Truth::Fails => return Ok(Truth::Fails),
                Truth::Open(it) if wide && self.one_too_many(it, &mut idle) => {
                    return Ok(Truth::Fails);
                }
                its if worst == Truth::Holds => worst = its,
                _ => {}
            }
        }
        Ok(worst)
    }

    /// Counts the idle splits of one value, of which one is made among the last means.
    fn one_too_many(&mut self, it: Split, idle: &mut u32) -> bool {
        *idle += u32::from(self.is_idle(it));
        self.of_premises.idle |= *idle > 0;
        *idle > self.premises.idle.0.into()
    }

    /// An idle split waits for [`Search::an_idle_split`].
    pub fn waits_as_idle(&mut self, n: N) -> bool {
        !self.premises.idle.0 && self.one_too_many(Split::Term(n), &mut 0)
    }

    /// A late means: a value that differs in one idle field asks for the split.
    pub fn an_idle_split(&mut self) -> bool {
        let due = self.has_met_idle_fields() && self.way.kept_whole.get().is_none();
        due && !std::mem::replace(&mut self.premises.idle.0, true)
    }

    pub fn has_met_idle_fields(&self) -> bool {
        self.of_premises.idle
    }

    /// A split on a term with several constructors that no denial, match or call names: its cases tell nothing.
    fn is_idle(&mut self, it: Split) -> bool {
        let Split::Term(n) = it else { return false };
        let (ty, root) = (self.type_head(n), self.root(n));
        let plain = |s: &Self, it| matches!(s.head(it), Head::Var(..) | Head::Proj(_));
        let holds = |s: &Self, it| matches!(s.head(it), Head::Con(_) | Head::Rec(_));
        self.toil(self.denied().len() as u64);
        self.data_of(ty).is_some_and(|it| it.0.cons.len() > 1)
            && self.class(n).into_iter().all(|it| plain(self, it))
            && self.users(n).into_iter().all(|it| holds(self, it))
            && (self.denied().iter()).all(|it| self.root(it.0) != root && self.root(it.1) != root)
    }

    pub fn is_denied(&mut self, a: N, b: N) -> bool {
        let (a, b) = (self.root(a), self.root(b));
        let is = |it: &(N, N, P, Val)| {
            let (x, y) = (self.root(it.0), self.root(it.1));
            (x, y) == (a, b) || (x, y) == (b, a)
        };
        let (found, looked) = (self.denied().iter().any(is), self.denied().len());
        self.toil(looked as u64);
        found
    }

    /// For two terms that are known as values of one constructor or record type: their parts, side by side.
    pub fn like_fields(&self, a: N, b: N) -> Option<Vec<(N, N)>> {
        let (x, y) = (self.form(a)?, self.form(b)?);
        let like =
            self.head(x) == self.head(y) && matches!(self.head(x), Head::Con(_) | Head::Rec(_));
        like.then(|| self.side_by_side(x, y))
    }

    /// It is of data with no index, path or recursion, and may be split.
    pub fn is_flat(&mut self, n: N) -> bool {
        let ty = self.type_head(n);
        matches!(self.view(ty), View::Data(d, ..) if self.data_is_flat(d)) && self.may_be_split(n)
    }

    /// What a stuck type has computed to, as a term and as a statement, which is in sight if the type is; else a split on what it
    /// waits for.
    fn computed(&mut self, it: St) -> Result<(N, St), Option<Split>> {
        let ty = self.type_term(it);
        self.add(ty);
        match self.form(ty) {
            Some(to) if to != ty => {
                let (now, seen) = (self.stated(self.shown(to)), self.equal.seen.len());
                if self.is_seen(ty) {
                    self.see_statement(now);
                }
                if self.equal.seen.len() > seen {
                    self.follow().map_err(|_| None)?;
                }
                Ok((to, now))
            }
            Some(_) => Err(None),
            None => Err(self.waits_for(ty).map(Split::Term)),
        }
    }

    /// Work on what a stuck type has computed to, unless such work on the same type is under way.
    pub fn unless_met<T>(&mut self, form: N, work: impl FnOnce(&mut Self) -> T) -> Option<T> {
        let outer = self.premises.unfolded;
        self.of_premises.unfolded.truncate(outer.at());
        let around = &self.of_premises.unfolded;
        (!around.iter().any(|&it| self.same(it, form))).then_some(())?;
        self.of_premises.unfolded.push(form);
        self.premises.unfolded.0 += 1;
        let done = work(self);
        self.premises.unfolded = outer;
        Some(done)
    }

    /// The term on which a stuck term's match waits, if it may be split.
    pub fn waits_for(&mut self, mut n: N) -> Option<N> {
        while matches!(self.head(n), Head::App | Head::Proj(_)) {
            n = self.kid(n, 0);
        }
        let on = matches!(self.head(n), Head::Elim(_)).then(|| self.kid(n, 0))?;
        let unrolls = self.would_unroll(n);
        (self.form(on).is_none() && !unrolls && self.may_be_split(on)).then_some(on)
    }

    /// A proof with no split, for which parts that bind a variable may be tried as goals of their own.
    pub fn with_tries(&mut self, it: St) -> Try<Outright> {
        self.outright_or_tried(it, true, 0)
    }

    pub fn outright_or_tried(&mut self, it: St, tries: bool, deep: u32) -> Try<Outright> {
        self.probe();
        self.toil(1);
        if let Some(&known) = self.premises.proved.get(&it) {
            return Ok(Ok(known));
        } else if self.is_far_inside(deep) {
            return Ok(Err(None));
        }
        let (key, kept) = ((it, tries, self.cx.env.list), &mut self.of_premises);
        if deep < FAR && !(kept.unproved.is_empty() && kept.truths.is_empty()) {
            (kept.unproved, kept.truths) = Default::default();
        } else if let Some(&known) = kept.unproved.get(&key) {
            return Ok(Err(known));
        }
        let found = self.proof_anew(it, tries, deep)?;
        match found {
            Ok(p) => self.premises.proved.insert(it, p),
            Err(split) if deep >= FAR => _ = self.of_premises.unproved.insert(key, split),
            Err(_) => {}
        }
        Ok(found)
    }

    fn proof_anew(&mut self, it: St, tries: bool, deep: u32) -> Try<Outright> {
        self.probe();
        let (ty, head, says) = (self.ty(it), self.former(it), self.says(it));
        if let Says::Eq(a, b) = says {
            return self.equal_outright(a, b, deep);
        } else if says == Says::Data
            && let Some(p) = self.some_datum(it)
        {
            return Ok(Ok(p));
        } else if (says != Says::Sum || self.held_inside(it).further_in)
            && (says != Says::Each || self.predicate(it).is_some() || !self.is_a_statement(it)?)
            && let Some(p) = self.at_hand(it)
        {
            return Ok(Ok(p));
        } else if matches!(says, Says::ForAll | Says::Record | Says::Implies(..)) {
            self.wants_an_element(it);
        }
        Ok(match says {
            Says::Le(a, b) if self.value(a) > self.value(b) => Err(None),
            Says::Le(a, b) => self.follows_le(a, b)?.ok_or(Some(Split::Order(a, b))),
            Says::Each => {
                let (parts, labels) = (self.parts(it), self.tc.m.labels(head));
                let all = self.proofs_of(&parts, tries, deep)?;
                all.map(|all| self.pf(Pf::Rec(labels, all.into()), Of::Type(ty)))
            }
            // (`grind_qf` takes a side that needs no try first)
            Says::Sum
                if tries
                    && self.ground
                    && let Ok(p) = self.proof_anew(it, false, deep)? =>
            {
                Ok(p)
            }
            Says::Sum => {
                let View::Data(d, ..) = self.view(head) else {
                    unreachable!("a sum")
                };
                let (first, mut asked) = (self.tc.m.data(d).first_con.0, None);
                let (own, mut past) = (self.witnesses.for_the_goal.0, false);
                for (side, c) in self.sides(it).iter().zip(first..) {
                    let Some(side) = side else { continue };
                    let since = self.breaks();
                    match self.truth_of_all(side, tries, deep)? {
                        Truth::Fails => {}
                        Truth::Open(split) => asked = asked.or(Some(split)),
                        Truth::Holds => match self.proofs_of(side, tries, deep)? {
                            Ok(all) => {
                                self.call.chose_past_a_cut.update(|it| it || past);
                                return Ok(
                                    Ok(self.pf(Pf::Con(ConId(c), all.into()), Of::Type(ty))),
                                );
                            }
                            Err(split) => asked = asked.or(split),
                        },
                    }
                    self.met.passed_a_cut = false;
                    if own && !self.may_pass_over(side, since) {
                        let open = side.iter().find_map(|&it| self.unsettled(it, deep + 1));
                        return Ok(Err(asked.or(open)));
                    }
                    past |= self.met.passed_a_cut;
                }
                self.at_hand(it).ok_or(asked)
            }
            Says::Opaque if let Some((inside, c)) = self.holds_inside(it) => {
                let inside = self.stated(inside);
                let sum = self.says(inside) == Says::Sum;
                match self.outright_or_tried(inside, tries && sum, deep + 1)? {
                    Ok(p) => Ok(self.pf(Pf::Con(c, [p].into()), Of::Type(ty))),
                    Err(asked) if tries && !self.is_of_numbers(inside, deep) => {
                        self.as_a_goal(it)?.ok_or(asked)
                    }
                    asked => asked,
                }
            }
            Says::Opaque => match self.computed(it) {
                Ok((from, to)) => {
                    let its = self.unless_met(from, |s| s.outright_or_tried(to, tries, deep + 1));
                    its.unwrap_or(Ok(Err(None)))?.map(|p| {
                        let here = self.type_term(it);
                        let path = self.explain(from, here);
                        self.moved(path, p, ty)
                    })
                }
                Err(on) => Err(on),
            },
            Says::Implies(a, b) => self.an_implication_outright(it, (a, b), tries, deep)?,
            Says::ForAll | Says::Record if tries && self.is_tried_now(it) => {
                self.as_a_goal(it)?.ok_or(None)
            }
            _ => Err(None),
        })
    }

    fn proofs_of(
        &mut self,
        all: &[St],
        tries: bool,
        deep: u32,
    ) -> Try<Result<Vec<P>, Option<Split>>> {
        let mut proofs = Vec::new();
        for &it in all {
            match self.outright_or_tried(it, tries, deep + 1)? {
                Ok(p) => proofs.push(p),
                Err(split) => return Ok(Err(split)),
            }
        }
        Ok(Ok(proofs))
    }

    /// Proves numbers equal by the arithmetic, and values by their fields.
    pub fn equal_outright(&mut self, a: N, b: N, deep: u32) -> Try<Outright> {
        self.probe();
        self.toil(1);
        if self.same(a, b) {
            return Ok(Ok(self.explain(a, b)));
        } else if self.is_a_number(a) {
            if self.value(a) != self.value(b) {
                return Ok(Err(None));
            }
            let found = self.follows_eq(a, b)?;
            found.into_iter().for_each(|p| self.join(p));
            return Ok(found.ok_or(Some(Split::Equal(a, b))));
        } else if deep > DEEP {
            return Ok(Err(None));
        } else if self.how.means.proofs
            && let Some(p) = self.equal_proofs(a, b)
        {
            self.join(p);
            return Ok(Ok(p));
        }
        self.wants_equal(a, b)?;
        let Some(pairs) = self.like_fields(a, b) else {
            let open = self.side_to_split(a, b);
            return Ok(if self.same(a, b) {
                Ok(self.explain(a, b))
            } else {
                Err(open.map(Split::Term))
            });
        };
        let (x, mut asked, mut last) = (self.form(a).expect("a value"), None, None);
        let (mut in_vain, mut idle) = (false, 0);
        for (k, (u, v)) in pairs.into_iter().enumerate() {
            // (two fields have one type unless it moves with a field before)
            if last.replace((u, v)) != last && !self.same(u, v) && self.have_one_type(x, k, u, v) {
                let its = self.equal_outright(u, v, deep + 1)?.err().flatten();
                in_vain |= its.is_some_and(|it| self.one_too_many(it, &mut idle));
                asked = asked.or(its);
            }
        }
        self.follow()?;
        Ok(if self.same(a, b) {
            Ok(self.explain(a, b))
        } else {
            Err(asked.filter(|_| !in_vain))
        })
    }

    /// Whether part `k` of `of`, and the like part of a term with the same head, have one type.
    pub fn have_one_type(&mut self, of: N, k: usize, u: N, v: N) -> bool {
        if (0..k).all(|j| !self.is_leaned_on(of, j)) {
            return true;
        }
        let (s, t) = (self.type_of(u), self.type_of(v));
        self.one_type(s, t)
    }

    /// Proves it by its end, with its premise as a fact, or as a goal of its own.
    fn an_implication_outright(
        &mut self,
        it: St,
        (a, b): (St, St),
        tries: bool,
        deep: u32,
    ) -> Try<Outright> {
        let (ty, dom) = (self.ty(it), self.ty(a));
        let end = self.truth_of(b, tries, deep + 1)?;
        let mut asked = None;
        if end == Truth::Holds {
            match self.outright_or_tried(b, tries, deep + 1)? {
                Ok(p) => {
                    let (cx, place) = (self.cx, self.a_place());
                    let x = self.bind(place, Name(0), dom).0;
                    self.cx = cx;
                    return Ok(Ok(self.lam(place, &[x], p, Of::Type(ty))));
                }
                Err(split) => asked = split,
            }
        }
        // (a denial of numbers that the arithmetic alone leaves open is decided by its split)
        if self.says(b) == Says::Empty
            && let Some(split) = self.unsettled(a, deep)
            && let Some((x, y)) = match (self.says(a), split) {
                (Says::Le(..), Split::Order(x, y)) => Some((y, x)),
                (Says::Eq(x, y), _) if self.is_a_number(x) => {
                    Some(if self.value(x) < self.value(y) {
                        (x, y)
                    } else {
                        (y, x)
                    })
                }
                _ => None,
            }
            && let above = self.suc(x)
            && self.follows_le(above, y)?.is_none()
        {
            return Ok(Err(Some(split)));
        }
        let assumed = self.under(|s, place| {
            let x = s.assume(place, Name(0), dom, From::Case)?.0;
            s.see_statement(b);
            s.settle()?;
            while s.clash().is_none() && s.read_what_is_equated() {
                s.settle()?;
            }
            let found = match s.clash() {
                Some(no) => Some(s.absurd(no, s.ty(b))),
                None => s.outright_or_tried(b, false, deep + 1)?.ok(),
            };
            Ok(found.map(|p| s.lam(place, &[x], p, Of::Type(ty))))
        });
        if let Some(p) = assumed? {
            return Ok(Ok(p));
        }
        if let (Says::Le(..), Some(split)) | (Says::Eq(..), Some(split @ Split::Equal(..))) =
            (self.says(a), self.unsettled(a, deep))
        {
            return Ok(Err(Some(split)));
        }
        if tries && let Some(p) = self.as_a_goal(it)? {
            return Ok(Ok(p));
        }
        let open = |it| {
            if let Truth::Open(split) = it {
                Some(split)
            } else {
                None
            }
        };
        let first = self.truth_of(a, false, deep + 1)?;
        Ok(Err(open(first)
            .or(asked)
            .or(open(end))
            .or_else(|| self.unsettled(a, deep))))
    }

    /// An order or an equation of numbers on which the statement depends, and which is not known either way.
    fn unsettled(&mut self, it: St, deep: u32) -> Option<Split> {
        self.probe();
        self.toil(1);
        match self.says(it) {
            _ if deep > DEEP => None,
            Says::Le(a, b) => (self.is_said(it) == Known::Open).then_some(Split::Order(a, b)),
            Says::Eq(a, b) => self.numbers_between(a, b, deep),
            Says::Each | Says::Sum => {
                let mut inner = self.inner(it);
                inner.dedup();
                (inner.into_iter()).find_map(|it| self.unsettled(it, deep + 1))
            }
            _ => None,
        }
    }

    fn numbers_between(&mut self, a: N, b: N, deep: u32) -> Option<Split> {
        self.probe();
        self.toil(1);
        if self.same(a, b) || deep > DEEP {
            None
        } else if self.is_a_number(a) {
            (self.is_a_number(b) && !self.known_apart(a, b)).then_some(Split::Equal(a, b))
        } else {
            let mut pairs = self.like_fields(a, b)?;
            pairs.dedup();
            (pairs.into_iter()).find_map(|(x, y)| self.numbers_between(x, y, deep + 1))
        }
    }

    /// The proof, found elsewhere, names nothing but what is bound around the case at hand.
    pub fn serves_here(&self, p: P) -> bool {
        let last = self.proofs.places(self.proofs.row(p).needs).next();
        last.is_none_or(|it| self.way.places.binary_search(&it).is_ok())
    }

    /// An order that was lacked, holds at the values and names what is at hand: a try cannot lean on values, so it is made a case.
    pub fn an_order_that_was_lacked(&mut self) -> Try<Option<Split>> {
        while let Some(&(a, b)) = self.of_premises.lacked.get(self.premises.lacked.at()) {
            self.premises.lacked.0 += 1;
            let here = [a, b].into_iter().all(|n| self.is_in_scope(self.shown(n)));
            if here && self.value(a) <= self.value(b) && self.follows_le(a, b)?.is_none() {
                return Ok(Some(Split::Order(a, b)));
            }
        }
        Ok(None)
    }

    /// Tries to prove it with all means, once in a case. Once tries have lost `A_TRY` they are put off, and at twice that no more are
    /// made for lemmas that were asked for.
    pub fn as_a_goal(&mut self, it: St) -> Try<Option<P>> {
        let (ground, last, kept) = (self.ground, self.premises.last.0, &self.of_premises);
        if let Some(&known) = kept.proved.get(&it)
            && self.serves_here(known)
        {
            return Ok(Some(known));
        }
        let (kept, trying) = (&mut self.of_premises, &self.premises.trying);
        let asked = self.premises.of_an_ask.0;
        if trying.contains(&it) {
            return Ok(None);
        } else if !ground && trying.len() >= TRIES {
            self.broken.at(Count::Comparisons);
            return Ok(None);
        } else if asked && kept.lost[1] >= 2 * A_TRY {
            self.cut(Count::Comparisons);
            return Ok(None);
        } else if !last && (ground || kept.lost[usize::from(asked)] >= A_TRY) {
            kept.put_off = true;
            if !ground {
                self.broken.at(Count::Comparisons);
            }
            return Ok(None);
        } else if ground && !self.is_lighter(it) {
            return Ok(None);
        }
        // (one that asks for a value has more candidates at each stage; any other is tried once more with the final means)
        let (stage, late) = (self.way.stage.0, self.way.stage.0 >= FINAL);
        let stage = if self.held_inside(it).a_value {
            stage
        } else {
            late.into()
        };
        let stage = stage << 1 | u64::from(self.has_last_keys());
        if !(self.premises.tried).insert((it, self.way.depth.0, last, self.epoch() << 8 | stage)) {
            if self.of_premises.cut.contains(&it) {
                self.broken.at(Count::Comparisons);
            }
            return Ok(None);
        }
        let steps = match self.says(it) {
            _ if ground => u64::MAX,
            Says::Record => A_SHORT_TRY,
            _ if last || late => A_SHORT_TRY,
            _ => A_TRY,
        };
        // (half of the steps that are left stay for the work around it)
        let half = self.until.saturating_sub(self.steps()) / 2;
        let steps = if ground { steps } else { steps.min(half) };
        let (began, deep) = (self.steps(), self.premises.trying.len());
        let since = self.breaks();
        let done = self.a_try(steps, |s| {
            s.premises.trying.push(it);
            s.witnesses.free.0 |=
                !(std::mem::take(&mut s.witnesses.for_the_goal.0) || s.shows_all());
            (s.premises.last.0, s.premises.of_an_ask.0) = (false, false);
            s.prove(it)
        });
        match done.is_err() && self.breaks() > since {
            true => self.of_premises.cut.insert(it),
            false => self.of_premises.cut.remove(&it),
        };
        if done.is_err() && deep == 0 {
            self.of_premises.lost[usize::from(asked)] += self.steps() - began;
        }
        (self.of_premises.proved).extend(done.iter().map(|&p| (it, p)));
        if let Ok(p) = &done
            && (self.says(it) == Says::Opaque || self.is_shut(it))
        {
            self.know(it, *p, From::Instance)?;
        }
        match done {
            Err(Stop::Count(Count::Steps)) if ground => Err(Stop::Count(Count::Steps)),
            done => Ok(done.ok()),
        }
    }

    /// Beside a fact that binds a variable each try brings new premises, so a try has to be smaller than the one around it.
    fn is_lighter(&mut self, it: St) -> bool {
        let Some(&around) = self.premises.trying.last() else {
            return true;
        };
        let mut all = 0..self.facts.functions.len();
        if !all.any(|k| self.says(self.facts.functions[k].says) == Says::ForAll) {
            return true;
        }
        // (a statement of one form at other terms is the same try again)
        let form = |s: &mut Self, it| {
            let ty = s.type_term(it);
            s.head(s.spine(ty).0)
        };
        let own = form(self, it);
        if !matches!(self.says(it), Says::Implies(..))
            && !matches!(own, Head::Data(..) | Head::Path)
            && (self.premises.trying.so_far().into_iter()).any(|it| form(self, it) == own)
        {
            return false;
        }
        let [its, outer] =
            [it, around].map(|it| self.weight(self.ty(it), self.cx.depth, &mut PARTS.clone()));
        its < outer
    }

    /// How many function and record types it is made of.
    fn weight(&mut self, ty: Val, depth: u32, left: &mut u32) -> u32 {
        self.descend();
        *left = left.saturating_sub(1);
        let ty = self.force(ty);
        let m = &mut *self.tc.m;
        let parts = match m.view(ty) {
            _ if *left == 0 => return 0,
            View::Pi(..) => {
                let dom = m.pi_dom(ty);
                let x = m.variable(depth, dom).1;
                vec![dom, m.pi_cod(ty, x)]
            }
            View::Record(..) | View::RecTy(..) => {
                let whole = m.var(depth as usize, ty);
                Vec::from_iter((0..m.tele(ty, FIELDS).len()).map(|k| m.field_type(ty, whole, k)))
            }
            View::Data(d, .., args) if m.data(d).info().plain => {
                return args.iter().map(|it| self.weight(it, depth, left)).sum();
            }
            _ => return 0,
        };
        1 + (parts.into_iter().map(|it| self.weight(it, depth + 1, left))).sum::<u32>()
    }

    /// The values do not speak against it. They tell nothing of a type that is known only as a whole.
    fn may_hold(&mut self, it: St, deep: u32) -> Try<bool> {
        self.probe();
        match self.says(it) {
            Says::Opaque if self.computed(it).is_err() => Ok(true),
            Says::Each if deep < DEEP => (self.parts(it).iter())
                .try_fold(true, |all, &part| Ok(all && self.may_hold(part, deep + 1)?)),
            _ => Ok(self.truth_of(it, true, deep)? != Truth::Fails),
        }
    }

    /// Whether it says more than the values do. An equation that is not known always does.
    fn is_news(&mut self, it: St, deep: u32) -> Try<bool> {
        self.probe();
        match self.says(it) {
            Says::Eq(a, b) => Ok(!self.same(a, b)),
            Says::Le(a, b)
                if self.premises.out_of_sight.0 && !(self.is_seen(a) && self.is_seen(b)) =>
            {
                Ok(true)
            }
            // (a law of an equal type was taken at the goal's variables only as it was stated)
            Says::ForAll if self.ground => Ok(self.known(it).is_none()),
            Says::Implies(..) if self.premises.out_of_sight.0 => Ok(self.at_hand(it).is_none()),
            Says::Implies(a, b) if deep < DEEP => Ok(self.may_hold(a, deep)?
                && self.is_news(b, deep + 1)?
                && self.at_hand(it).is_none()),
            Says::Sum if deep < DEEP && self.at_hand(it).is_none() => {
                for side in self.sides(it).iter().flatten() {
                    let news = |some, &part| Ok(some || self.is_news(part, deep + 1)?);
                    if !side.iter().try_fold(false, news)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            Says::Each if self.witnesses.by_name.0 && self.predicate(it).is_some() => {
                Ok(self.at_hand(it).is_none())
            }
            Says::Each if deep < DEEP => {
                self.toil(1);
                for &part in self.parts(it).chunk_by(|a, b| a == b).map(|same| &same[0]) {
                    if self.is_news(part, deep + 1)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            _ => Ok(self.truth_of(it, false, deep)? != Truth::Holds),
        }
    }

    /// Where what waits ends in the goal, or in a record with it as a field, and just one premise is short, an order that is not
    /// refuted: the split on it. Not beside a truncation, which could close the other case and so choose a value.
    pub fn stands_before_the_goal(&mut self, goal: Goal) -> Try<Option<Split>> {
        if self.has_a_shut_truncation() && self.chooses() {
            return Ok(None);
        }
        self.toil(self.premises.all.len() as u64);
        for k in 0..self.premises.all.len() {
            let it = self.premises.all[k].clone();
            let mut gives = vec![it.end];
            if self.says(it.end) == Says::Each {
                gives.extend(self.inner(it.end));
            }
            let wanted =
                |s: &mut Self, it| s.say_the_same(it, goal.part) || s.say_the_same(it, goal.is);
            if self.premises.concluded.contains(&(k as u32))
                || !gives.into_iter().any(|it| wanted(self, it))
            {
                continue;
            }
            let mut short = Vec::new();
            for &p in &it.premises {
                let has = match self.says(p) {
                    Says::Le(a, b) => self.follows_le(a, b)?.is_some(),
                    _ => self.truth_of(p, true, 0)? == Truth::Holds,
                };
                short.extend((!has).then(|| self.says(p)));
            }
            if let [Says::Le(a, b)] = short[..] {
                let above = self.suc(b);
                if self.follows_le(above, a)?.is_none() {
                    return Ok(Some(Split::Order(a, b)));
                }
            }
        }
        Ok(None)
    }

    fn say_the_same(&mut self, it: St, other: St) -> bool {
        match (self.says(it), self.says(other)) {
            (Says::Le(a, b), Says::Le(x, y)) | (Says::Eq(a, b), Says::Eq(x, y)) => {
                self.same(a, x) && self.same(b, y)
            }
            (Says::Opaque, Says::Opaque) => {
                let (a, b) = (self.type_term(it), self.type_term(other));
                self.same(a, b)
            }
            _ => false,
        }
    }

    /// The sides of the equations among the premises of what waits.
    pub fn equations_asked(&mut self) -> Vec<(N, N)> {
        let all = Vec::from_iter(self.premises.all.iter().flat_map(|it| it.premises.clone()));
        let sides = |it| match self.says(it) {
            Says::Eq(a, b) => Some((a, b)),
            _ => None,
        };
        all.into_iter().filter_map(sides).collect()
    }

    /// Concludes what can be concluded, the oldest first. Whether anything was added.
    /// What needs no try goes first. While a record is sought by its name, tries wait until no split is left.
    pub fn conclude(&mut self) -> Try<bool> {
        Ok(self.conclude_so(false)? || !self.witnesses.by_name.0 && self.conclude_so(true)?)
    }

    pub fn conclude_so(&mut self, tries: bool) -> Try<bool> {
        let (mut more, joined) = (false, self.equal.joined.len());
        // (what was judged beside the same facts, classes, values and means is not judged again)
        let (from, mut asked) = match self.premises.judged_at.0 == self.what_premises_go_by(tries) {
            true => (self.premises.judged.at(), *self.premises.asked.get()),
            false => (0, [None; 2]),
        };
        for k in from..self.premises.all.len() {
            if self.premises.concluded.contains(&(k as u32)) {
                continue;
            }
            let it = self.premises.all[k].clone();
            let stands = self.truth_of_all(&it.premises, true, 0)?;
            if stands == Truth::Fails || !self.is_news(it.end, 0)? {
                continue;
            } else if let Truth::Open(split) = stands {
                asked[1] = asked[1].or(Some(split));
                continue;
            }
            match self.concluded(&it, tries && !more)? {
                Ok(()) => {
                    self.premises.concluded.insert(k as u32);
                    more = true;
                    self.follow()?;
                }
                Err(split) => asked[0] = asked[0].or(split),
            }
            if self.clash().is_some() {
                return Ok(true);
            }
            self.has_steps()?;
        }
        if *self.premises.asked.get() != asked {
            self.premises.asked.set(asked);
        }
        more |= self.equal.joined.len() > joined;
        self.premises.judged.0 = if more {
            0
        } else {
            self.premises.all.len() as u64
        };
        self.premises.judged_at.0 = self.what_premises_go_by(tries);
        Ok(more)
    }

    /// A number that changes with anything on which the standing of a premise turns.
    fn what_premises_go_by(&mut self, tries: bool) -> u64 {
        let (it, way) = (&self.premises, &self.way);
        let switches = [it.last, it.out_of_sight, it.idle]
            .map(|it| u64::from(it.0))
            .iter()
            .sum::<u64>()
            + way.stage.0
            + way.depth.0;
        let grown =
            (self.equal.joined.len() + self.facts.all.len()) as u64 + switches + self.epoch();
        (grown + self.version_of_the_values()) << 1 | u64::from(tries)
    }

    /// Makes its end a fact, if its premises are proved.
    fn concluded(&mut self, it: &Waits, tries: bool) -> Try<Result<(), Option<Split>>> {
        let brought = std::mem::replace(&mut self.terms.brought, it.brought);
        let done = self.applied(it, tries).and_then(|found| match found {
            Ok((end, by)) => self.know(end, by, it.from).map(Ok),
            Err(split) => Ok(Err(split)),
        });
        self.terms.brought = brought;
        done
    }

    fn applied(&mut self, it: &Waits, tries: bool) -> Try<Result<(St, P), Option<Split>>> {
        let mut proofs = match self.proofs_of(&it.premises, tries, 0)? {
            Ok(all) => all.into_iter(),
            Err(split) => return Ok(Err(split)),
        };
        let (mut args, (f, mut ty)) = (Vec::new(), it.f);
        for term in &it.terms {
            let (dom, pi) = self.tc.term_pi(ty).expect("an argument");
            let (arg, x) = match (*term, it.named) {
                (Some(x), _) => (self.val(x, dom), x),
                (None, false) => (proofs.next().expect("a proof"), Val::STAR),
                // (the types are made anew, at the proofs themselves)
                (None, true) => {
                    let premise = self.stated(dom);
                    match self.outright_or_tried(premise, true, 0)? {
                        Ok(p) => (p, self.as_value(p, dom)),
                        Err(split) => return Ok(Err(split)),
                    }
                }
            };
            args.push(if it.named { self.val(x, dom) } else { arg });
            ty = self.tc.m.pi_cod(pi, x);
        }
        let end = if it.named { self.stated(ty) } else { it.end };
        it.lemma.map(|k| self.of_premises.applied.insert(k));
        let of = Of::Type(self.ty(end));
        let by = match args.is_empty() {
            true => f,
            false => self.app(f, &args, of),
        };
        self.notes_a_use(by, it.f, &it.terms);
        Ok(Ok((end, by)))
    }

    /// Asks for elements of the premises that are known only as wholes and are not at hand, where the end would be news.
    pub fn premises_want_elements(&mut self) -> Try {
        for k in 0..self.premises.all.len() {
            let it = self.premises.all[k].clone();
            if !self.premises.concluded.contains(&(k as u32)) && self.is_news(it.end, 0)? {
                for &premise in &it.premises {
                    let whole = self.says(premise) == Says::Opaque || self.is_shut(premise);
                    if whole && self.at_hand(premise).is_none() {
                        self.wants_an_element(premise);
                    }
                }
            }
        }
        Ok(())
    }

    /// A late means: concludes orders that hold at the values only because their terms are not in sight, and implications.
    pub fn ends_out_of_sight(&mut self) -> Try<bool> {
        let new = !std::mem::replace(&mut self.premises.out_of_sight.0, true);
        Ok(new && (self.conclude()? || self.a_premise_asks().is_some()))
    }

    /// A late means: the tries that were put off become due. Once tries have cost much in vain, that waits for the `last` means.
    pub fn tries_put_off(&mut self, last: bool) -> bool {
        (last || self.ground || self.of_premises.lost.iter().all(|&it| it < A_TRY))
            && self.of_premises.put_off
            && !std::mem::replace(&mut self.premises.last.0, true)
    }

    /// In each new case the tries of `grind_qf` wait until nothing else is left.
    pub fn tries_wait_again(&mut self) {
        self.premises.last.0 &= !self.ground;
    }

    /// A decision between numbers that alone keeps an instance from telling what the term, or the record of which it is a field, is.
    pub fn would_tell(&mut self, mut n: N) -> Option<Split> {
        while matches!(self.head(n), Head::Proj(_)) {
            n = self.kid(n, 0);
        }
        (0..self.premises.all.len()).find_map(|k| {
            let it = self.premises.all[k].clone();
            self.toil(1);
            let tells = matches!(self.says(it.end), Says::Eq(a, _) if self.same(a, n));
            (tells && !self.premises.concluded.contains(&(k as u32))).then_some(())?;
            let mut open = None;
            for &p in &it.premises {
                let (denied, says) = match self.says(p) {
                    Says::Implies(a, end) if self.is_bottom(end) => (true, self.says(a)),
                    says => (false, says),
                };
                match says {
                    Says::Eq(a, b) if self.is_a_number(a) => {
                        let (yes, no) = (self.same(a, b), self.known_apart(a, b));
                        let fails = match yes || no {
                            true => yes == denied,
                            false => open.replace(Split::Equal(a, b)).is_some(),
                        };
                        (!fails).then_some(())?;
                    }
                    Says::Le(a, b) if !denied && self.follows_le(a, b).ok()?.is_some() => {}
                    _ => return None,
                }
            }
            open
        })
    }

    /// The split for which a premise asks first.
    pub fn a_premise_asks(&self) -> Option<Split> {
        let [holds, open] = *self.premises.asked.get();
        holds.or(open)
    }
}
