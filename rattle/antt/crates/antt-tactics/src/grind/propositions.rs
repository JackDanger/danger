// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Opening and proving truncations, and joining two proofs of a proposition. `hlevel` proves that a type is a proposition.

use super::facts::{Fact, From};
use super::proof::{Of, P, Pf};
use super::read::quoted;
use super::says::{Says, St};
use super::search::Goal;
use super::terms::{Head, N};
use super::told::OrBroken;
use super::trail::kept;
use super::trail::{Number, Once, Stack, Table, undone};
use super::{FOR_PROPOSITIONS, Search, Try};
use crate::hlevel;
use crate::lemma::Lemma;
use antt_values::cube::FIELDS;
use antt_values::{Binder, ConId, Entry, Lenv, Map, Name, Node, Scope, Set, Tm, Val, View};
use std::rc::Rc;

/// The steps that `hlevel` has in a search, and those of a try with truncations or proofs.
const FOR_LEVELS: u64 = 100_000;
const A_TRY: u64 = 30_000;

undone! {
    pub struct Propositions {
        /// the truncations at hand, and how many have been opened
        pub truncated: Stack<Fact>,
        opened: Number,
        known: Table<St, Option<P>>,
        /// goals that were tried beside truncations, or from what they hold
        tried: Once<(St, u64)>,
    }
}

/// What lasts for the search.
#[derive(Default)]
pub struct Kept {
    /// the steps that `hlevel` has taken
    took: u64,
    /// it has proved something
    found: bool,
    looked: bool,
    /// whether an entry ends in a level, once that is asked
    listed: Option<bool>,
    /// whether a type asks for no value, is plainly a proposition, or ends in a level
    no_values: Map<St, bool>,
    plain: Map<St, bool>,
    levels: Map<St, bool>,
}

impl Search<'_, '_, '_> {
    /// For the prelude's `∥ A ∥₁`: `A`, and the constructor.
    pub fn truncates(&mut self, it: St) -> Option<(Val, ConId)> {
        let head = self.former(it);
        let View::Data(d, _, _, args) = self.view(head) else {
            return None;
        };
        let data = self.tc.m.data(d);
        (args.len() == 1 && data.cons.len() == 2 && data.cons[1].dims == 1).then_some(())?;
        let rec = self.tc.built_in(FOR_PROPOSITIONS[0])?;
        let (mut ty, mut last) = (self.tc.m.type_text(rec), None);
        while let Node::Pi(dom, rest) = self.tc.m.node(ty) {
            (ty, last) = (rest, Some(dom));
        }
        let head = self.tc.m.node(self.tc.m.terms.head_of(last?));
        matches!(head, Node::Data(it, ..) if it == d).then_some((args.get(0), data.first_con))
    }

    /// The same, if `Means::proofs` is on; else that is noted as wanted.
    pub fn holds_inside(&mut self, it: St) -> Option<(Val, ConId)> {
        let found = self.truncates(it).filter(|_| !self.call.for_search)?;
        self.met.wants.proofs = true;
        self.how.means.proofs.then_some(found)
    }

    pub fn has_a_shut_truncation(&self) -> bool {
        self.propositions.opened.at() < self.propositions.truncated.len()
    }

    /// Two terms differed in what may be proofs, and no type was shown to be a proposition.
    pub fn proofs_stay_apart(&self) -> bool {
        self.met.proofs_apart && !self.of_propositions.found
    }

    /// A proof that any two elements of the type are equal.
    pub fn is_a_proposition(&mut self, it: St) -> Option<P> {
        kept!(self.propositions.known, it, {
            self.by_hlevel(it).map(|(proof, wanted)| {
                let proof = self.tc.m.later_in(self.cx.env, proof);
                self.val(proof, wanted)
            })
        })
    }

    /// The same as a term of the context in hand, with its type.
    fn by_hlevel(&mut self, it: St) -> Option<(Tm, Val)> {
        self.is_a_statement(it).ok()?.then_some(())?;
        let at_hand = self.levels_as_values();
        let (cx, call, ty) = (self.cx, self.call, self.ty(it));
        let entry = |s: &mut Self, listed: &super::list::Listed| {
            let f = &listed.function;
            let at_0 = s.tc.at_level_0(call.cx, (f.term, f.ty), &f.levels).1;
            let here = s.tc.m.shift(f.term, cx.depth - call.cx.depth);
            (
                Lemma::Term(here),
                Rc::from(&f.in_brackets[..]),
                at_0,
                f.levels.len(),
            )
        };
        let mut entries = Vec::from_iter(call.list.iter().map(|it| entry(self, it)));
        let listed = entries.len();
        for (value, its) in at_hand {
            let term = (self.tc.reading(cx, value)).filter(|_| self.tc.reading(cx, its).is_some());
            entries.extend(term.map(|t| (Lemma::Term(t), Rc::default(), its, 0)));
        }
        let says_one = |s: &mut Self, it: &(Lemma, Rc<[bool]>, Val, usize)| {
            hlevel::says_a_level(s.tc, cx, it.2)
        };
        let needs_a_lemma = self.says(it) != Says::Empty
            && matches!(self.says(it), Says::Opaque | Says::Le(..))
            && self.truncates(it).is_none();
        if needs_a_lemma && entries.len() == listed && !entries.iter().any(|it| says_one(self, it))
        {
            return None;
        }
        self.is_in_scope(ty).then_some(())?;
        // (x y : A) → x ≡ y
        let [a, inner, family, x, y] = [0, 1, 3, 1, 0].map(|k| self.tc.m.out().var(k));
        let path = self.tc.path_type(family, x, y);
        let text = self.tc.m.out().pis(&[a, inner], path);
        let wanted = self.tc.m.eval_with(Scope::empty(Lenv::NONE), &[ty], text);
        let left = FOR_LEVELS.saturating_sub(self.of_propositions.took);
        let began = self.steps();
        let reach = self.tc.reach.len();
        let bound = self.bound_here().into_iter();
        let terms = bound.filter(|&l| self.tc.m.entry_at(cx, l) == Entry::Var);
        let terms = Vec::from_iter(terms);
        self.tc.reach.extend(terms);
        let found = self.tc.a_look(left, |tc| {
            let rules = hlevel::rules_of(tc, cx, &entries)?;
            hlevel::by_these_rules(tc, cx, &rules, wanted)
        });
        self.tc.reach.truncate(reach);
        let took = self.steps() - began;
        (self.of_propositions.took, self.until) =
            (self.of_propositions.took + took, self.until + took);
        self.of_propositions.found |= matches!(found, Some(Some(_)));
        Some((found.or_broken(&self.broken)??, wanted))
    }

    /// Whether the term may be a proof and `Means::proofs` is on. If only the first, the means is noted as wanted.
    pub fn may_be_a_proof(&mut self, n: N) -> bool {
        let ty = self.type_of(n);
        if ty == Val::NONE || self.call.for_search {
            return false;
        }
        let it = self.stated(ty);
        let looks_so = *(self.of_propositions.no_values.entry(it))
            .or_insert_with(|| super::plain::no_value(self.tc, &self.kit, self.cx, ty));
        let may = looks_so || self.says(it) == Says::Opaque && !self.levels_at_hand().is_empty();
        self.met.wants.proofs |= may;
        may && self.how.means.proofs
    }

    /// By its form alone.
    pub fn is_plainly_a_proposition(&mut self, it: St) -> bool {
        let ty = self.ty(it);
        *(self.of_propositions.plain.entry(it))
            .or_insert_with(|| super::plain::a_proposition(self.tc, &self.kit, self.cx, ty))
    }

    /// An entry or a function at hand says that a type is a proposition, a set or the like.
    pub fn a_level_is_said(&mut self) -> bool {
        let (call, tc) = (self.call, &mut *self.tc);
        let says = |it: &super::list::Listed| hlevel::says_a_level(tc, call.cx, it.function.ty);
        let listed =
            *(self.of_propositions.listed).get_or_insert_with(|| call.list.iter().any(says));
        listed || !self.levels_at_hand().is_empty()
    }

    /// Joins the arguments and fields that prove one proposition, however deep they stand. Whether there were such.
    pub fn join_proofs(&mut self) -> Try<bool> {
        if !self.how.means.proofs || !self.a_level_is_said() {
            return Ok(false);
        }
        let (mut met, mut proofs) = (Set::default(), Vec::new());
        self.toil(self.terms.len() as u64);
        for n in (0..self.terms.len() as u32).map(N) {
            let from = match self.head(n) {
                _ if !self.is_added(n) => continue,
                Head::App => 1,
                Head::Con(_)
                | Head::Rec(_)
                | Head::Data(..)
                | Head::Record(..)
                | Head::Code(..) => 0,
                _ => continue,
            };
            for x in Vec::from(&self.fields(n)[from..]) {
                if met.insert(x)
                    && !self.is_a_former(x)
                    && !self.is_a_number(x)
                    && self.may_be_a_proof(x)
                {
                    let ty = self.type_of(x);
                    let says = self.stated(ty);
                    let ty = self.type_term(says);
                    self.add(ty);
                    proofs.push((x, ty));
                }
            }
            self.has_steps()?;
        }
        self.follow()?;
        let (mut first, mut any) = (Map::default(), false);
        for (x, ty) in proofs {
            let other = *first.entry(self.root(ty)).or_insert(x);
            if !self.same(other, x)
                && let Some(path) = self.equal_proofs(other, x)
            {
                self.join(path);
                any = true;
            }
        }
        Ok(any)
    }

    /// The functions at hand that say that a type is a proposition, a set or the like.
    fn levels_at_hand(&mut self) -> Vec<Fact> {
        let mut all = Vec::from(&*self.facts.functions);
        self.toil(all.len() as u64);
        all.retain(|it| {
            let ty = self.ty(it.says);
            *(self.of_propositions.levels.entry(it.says))
                .or_insert_with(|| hlevel::says_a_level(self.tc, self.cx, ty))
        });
        all
    }

    /// The values of those that are not listed, with their types. The context may grow by variables that stand for them.
    fn levels_as_values(&mut self) -> Vec<(Val, Val)> {
        let all = self.levels_at_hand().into_iter();
        let value = |it: Fact| {
            let ty = self.ty(it.says);
            (self.as_value(it.by, ty), ty)
        };
        (all.filter(|it| !matches!(it.from, From::List(_)))
            .map(value))
        .collect()
    }

    /// Joins two values of one constructor or record type whose fields are the same, but for proofs whose types move with them.
    pub fn join_over_proofs(&mut self, a: N, b: N) -> Option<()> {
        let [ty, other] = [a, b].map(|n| self.type_of(n));
        self.one_type(ty, other).then_some(())?;
        let head = self.force(ty);
        (!self.has_a_private_field(head)).then_some(())?;
        let which = match self.head(a) {
            Head::Con(c) => self.tc.m.con_ref(c).at,
            _ => FIELDS,
        };
        let pairs = Vec::from_iter(
            self.fields(a)
                .iter()
                .copied()
                .zip(self.fields(b).iter().copied()),
        );
        let paths = Vec::from_iter(pairs.iter().map(|&(x, y)| {
            (x != y && self.same(x, y)).then(|| {
                let (path, says) = (self.explain(x, y), self.equation(x, y));
                self.as_value(path, self.ty(says))
            })
        }));
        self.levels_as_values();
        let outer = self.cx;
        let (cx, i) = self.tc.m.assume(outer, Val::INTERVAL);
        let mut at = Vec::new();
        for (k, (&(x, y), path)) in pairs.iter().zip(paths).enumerate() {
            let path = match path {
                None if x == y => None,
                None => {
                    let family = self.tc.m.entry_type(head, which, k, |_, j| at[j]);
                    let it = self.stated(family);
                    let level = self.tc.m.sort_of(cx.depth, family).level().ok()?;
                    self.cx = cx;
                    let equal = self.by_hlevel(it);
                    self.cx = outer;
                    let lines = [quoted(self.tc.m, cx, family, Val::NONE)?, equal?.0]
                        .map(|t| self.tc.mk(Node::Lam(Binder::Dim, t)));
                    let ends = [x, y].map(|n| {
                        let ty = self.type_of(n);
                        quoted(self.tc.m, outer, self.shown(n), ty)
                    });
                    let over = self.tc.built_in(FOR_PROPOSITIONS[1])?;
                    let over = self.tc.def(over, &[level]);
                    let path = self.tc.app(over, &[lines[0], lines[1], ends[0]?, ends[1]?]);
                    Some(self.tc.m.eval_in(outer.env, path))
                }
                path => path,
            };
            at.push(path.map_or(self.shown(x), |it| self.tc.m.ext_at(it, &[i])));
        }
        let body = match self.head(a) {
            Head::Con(c) => self.tc.m.con_value(c, &at),
            _ => self.tc.m.record_value(self.tc.m.labels(head), &at),
        };
        let body = quoted(self.tc.m, cx, body, ty)?;
        let (path, says) = (self.tc.path(body), self.equation(a, b));
        self.tc.check(outer, path, self.ty(says)).ok()?;
        let path = self.tc.m.later_in(outer.env, path);
        let path = self.val(path, self.ty(says));
        let path = self.as_path(path, a, b);
        self.join(path);
        Some(())
    }

    /// The path between two elements of one proposition.
    pub fn equal_proofs(&mut self, a: N, b: N) -> Option<P> {
        let on = self.may_be_a_proof(a);
        let [ty, other] = [a, b].map(|n| self.type_of(n));
        let it = self.stated(ty);
        let looks_so = self.of_propositions.no_values.get(&it) == Some(&true);
        (on || looks_so && !self.met.proofs_apart).then_some(())?;
        (other != Val::NONE && self.one_type(ty, other)).then_some(())?;
        self.met.proofs_apart |= looks_so;
        let equal = on.then(|| self.is_a_proposition(it))??;
        let both = [self.term(a), self.term(b)];
        Some(self.app(equal, &both, Of::Path(a, b)))
    }

    /// Where a proposition is to be proved, the next truncation at hand gives what it holds. Elsewhere see `beside_truncations`.
    pub fn open_a_truncation(&mut self, goal: Goal) -> Try<Option<P>> {
        self.probe();
        if !self.how.means.proofs || !self.has_a_shut_truncation() {
            return Ok(None);
        }
        let Some(equal) = self.is_a_proposition(goal.is) else {
            return self.beside_truncations(goal);
        };
        let it = self.propositions.truncated[self.propositions.opened.at()];
        let (inside, _) = self.truncates(it.says).expect("a truncation");
        let ty = self.ty(goal.is);
        let levels = [inside, ty].map(|ty| self.tc.m.sort_of(self.cx.depth, ty).level().ok());
        self.propositions.opened.0 += 1;
        let ([Some(l), Some(k)], Some(rec)) = (levels, self.tc.built_in(FOR_PROPOSITIONS[0]))
        else {
            return self.open_a_truncation(goal);
        };
        self.under(|s, place| {
            let (x, _) = s.assume(place, Name(0), inside, it.from)?;
            let body = s.close(goal)?;
            if !s.proofs.names(body, place) {
                return Ok(Some(body));
            }
            let rec = s.tc.def(rec, &[l, k]);
            let rec = s.pf(Pf::Tm(rec), Of::Untold);
            let from = s.lam(place, &[x], body, Of::Untold);
            let args = [s.a_type(inside), s.a_type(ty), equal, from, it.by];
            Ok(Some(s.app(rec, &args, Of::Type(ty))))
        })
    }

    /// At the first dead end, a short try under `Means::proofs`, which stays on if it succeeds.
    pub fn a_look_inside(&mut self, goal: Goal) -> Option<P> {
        let due = self.tries == 0 && !self.how.means.proofs && !self.how.means.holds_back;
        if !due
            || self.call.for_search
            || !(self.has_a_shut_truncation() || self.a_level_is_said())
            || std::mem::replace(&mut self.of_propositions.looked, true)
        {
            return None;
        }
        self.how.means.proofs = true;
        let found = self.a_stage(A_TRY, |s| s.close(goal)).ok();
        self.how.means.proofs = found.is_some();
        found
    }

    /// For a goal that is no proposition: by way of ⊥, and not in a case that a late means has made, if a choice hangs on it.
    fn beside_truncations(&mut self, goal: Goal) -> Try<Option<P>> {
        let shut = self.propositions.truncated.len() as u64;
        let late = self.way.stage.0 > 0 && self.chooses();
        if late || !(self.propositions.tried).insert((goal.is, shut << 16 | self.way.depth.0)) {
            return Ok(None);
        }
        let (is, ty) = (self.stated(self.kit.absurd), self.ty(goal.is));
        if let Ok(no) = self.a_try(A_TRY, |s| s.close(Goal { is, ..goal })) {
            return Ok(Some(self.absurd((no, self.kit.absurd), ty)));
        }
        Ok(None)
    }

    /// A goal `∥ A ∥₁` from `A`: as a try, once in a case; or, if `last`, with all that is left.
    pub fn by_what_it_holds(&mut self, goal: Goal, last: bool) -> Try<Option<P>> {
        let Some((inside, c)) = self.holds_inside(goal.is) else {
            return Ok(None);
        };
        let (it, ty) = (self.stated(inside), self.ty(goal.is));
        let inside = |s: &mut Self| {
            s.witnesses.free.0 = true;
            s.prove(it)
        };
        let p = match last {
            true => self.under(|s, _| inside(s))?,
            false if !self.propositions.tried.insert((it, u64::MAX)) => return Ok(None),
            false => match self.a_stage(A_TRY, inside) {
                Ok(p) => p,
                Err(_) => return Ok(None),
            },
        };
        Ok(Some(self.pf(Pf::Con(c, [p].into()), Of::Type(ty))))
    }
}
