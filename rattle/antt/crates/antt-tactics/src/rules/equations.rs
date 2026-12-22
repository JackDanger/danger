// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Lemmas as equations and facts, and the index by which a place finds the equations that may fit it.

use super::copies::{Laid, at_records, copies};
use super::{Copied, Fact, Given, NoEquation, Opened, Rules, Taken, Unfit, Unopened};
use crate::added::*;
use crate::lemma::{Arg, Lemma, those_in_brackets};
use crate::matcher::{Heads, Key, Last, lasts_may_fit};
use crate::tc::Tc;
use antt_tree::looks::ForATest;
use antt_values::{DefId, Map, Name, Subst, Val, View};
use std::cell::{OnceCell, RefCell};
use std::rc::Rc;

/// What a step by an equation gives.
#[derive(Clone, Copy, PartialEq)]
pub enum Gives {
    Path,
    /// a pair of converse functions
    Iff,
    /// a proof of the side that is found, for which `Unit` is put
    Proof,
}

#[derive(Clone)]
pub struct Equation {
    pub of: Copied,
    /// marked `←`
    pub back: bool,
    pub gives: Gives,
    /// The side that is found and the other, over `of.open`. A proof has `NONE` for the other.
    pub from: Val,
    pub to: Val,
    /// the type of both; `NONE` unless it gives a path
    pub ty: Val,
    /// the open arguments in `⦃ ⦄`
    pub in_brackets: Vec<Key>,
    /// of `from`
    pub heads: Heads,
    pub known: Rc<Known>,
}

/// What is worked out of an equation when it is first asked.
#[derive(Default)]
pub struct Known {
    pub permutes: OnceCell<bool>,
    /// without and with function parts
    pub nests: [OnceCell<bool>; 2],
    pub congruence: OnceCell<Option<crate::iff::Congruence>>,
}

impl Equation {
    fn new(tc: &mut Tc, of: Copied, back: bool, gives: Gives, [from, to, ty]: [Val; 3]) -> Self {
        Equation {
            in_brackets: those_in_brackets(&of.args, &of.in_brackets),
            heads: tc.heads(Some(&of.open), from),
            known: Rc::default(),
            of,
            back,
            gives,
            from,
            to,
            ty,
        }
    }

    /// The round that tries it.
    fn round(&self) -> Round {
        match (self.gives, self.back) {
            (Gives::Path, false) => Round::Unmarked,
            (Gives::Path, true) => Round::Marked,
            _ => Round::Iff,
        }
    }

    pub(super) fn under(&self, tc: &mut Tc, face: Subst) -> Equation {
        let of = self.of.under(tc, face);
        let [from, to, ty] = [self.from, self.to, self.ty].map(|it| tc.m.subst(it, face));
        let heads = match from == self.from {
            true => self.heads.clone(),
            false => tc.heads(Some(&of.open), from),
        };
        // (whether it permutes goes by the equation as the call has it)
        let known = match [from, to] == [self.from, self.to] || self.gives == Gives::Proof {
            true => self.known.clone(),
            false => Rc::new(Known {
                permutes: crate::simp::apply::permutes(tc, self).into(),
                ..Known::default()
            }),
        };
        Equation {
            of,
            from,
            to,
            ty,
            heads,
            known,
            ..self.clone()
        }
    }
}

/// Whether the line of a path type, in head form, is one type all along.
fn is_constant(tc: &mut Tc, path: Val, at_0: Val) -> bool {
    let View::Ext(_, family, _) = tc.m.view(path) else {
        return false;
    };
    !tc.m.terms.mentions(family, 0, 1) || {
        let (under, i) = tc.m.assume(tc.cx, Val::INTERVAL);
        let at = tc.m.run_of(&[i]);
        let at_i = tc.m.family(path, at);
        tc.m.conv_ty(under.depth as usize, at_i, at_0)
    }
}

/// The copy, whose type ends in `end`, as an equation.
fn equation(tc: &mut Tc, (of, end): (Copied, Val), back: bool) -> Result<Equation, Unfit> {
    let head = tc.m.force(end);
    let (gives, (a, b, ty)) = match tc.m.view(head) {
        View::Ext(..) => (Gives::Path, tc.ends(head).ok_or(Unfit::NoEnds)?),
        _ => {
            let (a, b) = tc.converse(tc.cx, head).ok_or(Unfit::NoEnds)?;
            (Gives::Iff, (a, b, Val::NONE))
        }
    };
    if gives == Gives::Path && !is_constant(tc, head, ty) {
        return Err(Unfit::LineVaries);
    }
    let [from, to] = if back { [b, a] } else { [a, b] };
    let it = Equation::new(tc, of, back, gives, [from, to, ty]);
    if it.heads.last == Last::Any && it.heads.defs.is_empty() {
        return Err(Unfit::Bare(match (gives, &it.of.lemma) {
            (Gives::Iff, _) => CONVERSE,
            (_, Lemma::Con(_)) => "AConstructor",
            _ => "ADefinitionOrATerm",
        }));
    }
    Ok(it)
}

/// Whether a fact's conclusion shows some argument, and is no universe, variable or empty type.
fn may_become_unit(tc: &mut Tc, of: &Copied, proves: Val) -> bool {
    let head = tc.m.force(proves);
    !matches!(tc.m.view(head), View::Type(_) | View::Var(_))
        && !matches!(tc.m.view(head), View::Data(d, ..) if tc.m.data(d).cons.is_empty())
        && !of.shown_in(tc, proves).terms.is_empty()
}

const CONVERSE: &str = "ConverseFunctions";

pub fn opened(
    tc: &mut Tc,
    heads: Vec<(Unopened, Laid)>,
    givens: &[Given],
    at_need: bool,
) -> Result<Opened, NoEquation> {
    let records = at_records(tc, givens);
    let (mut equations, mut facts, mut passed) = (Vec::new(), Vec::new(), None);
    // the facts that may turn their statements into `Unit`, each with the number of equations before it
    let mut proving = Vec::new();
    for (it, laid) in heads {
        for (mut of, end) in copies(tc, (&it, laid), (givens, &records), at_need) {
            let given = match it.taken {
                Taken::Equation { given } => given,
                Taken::Fact { given, proves } => {
                    of.settled_by.extend(given);
                    proving.extend(proves.then_some((equations.len(), facts.len())));
                    facts.push(Fact {
                        of,
                        proves: end,
                        fitted: Rc::default(),
                        heads: Rc::default(),
                    });
                    continue;
                }
            };
            let entry = it.entry;
            match equation(tc, (of, end), it.back) {
                Ok(it) => equations.push(it),
                Err(why @ Unfit::Bare(is)) if is == CONVERSE || !it.back && given.is_some() => {
                    passed.get_or_insert(NoEquation { entry, why });
                }
                Err(why) => return Err(NoEquation { entry, why }),
            }
        }
    }
    if equations.iter().any(|it| it.gives == Gives::Iff) {
        let (mut others, mut placed) = (std::mem::take(&mut equations).into_iter(), 0);
        for (at, n) in proving {
            let Fact { of, proves, .. } = &facts[n];
            if may_become_unit(tc, of, *proves) {
                equations.extend(others.by_ref().take(at - placed));
                placed = at;
                let sides = [*proves, Val::NONE, Val::NONE];
                equations.push(Equation::new(tc, of.clone(), false, Gives::Proof, sides));
            }
        }
        equations.extend(others);
    }
    Ok((equations, facts, passed))
}

/// The name by which the lemma binds argument `k`.
fn binder(tc: &mut Tc, of: &Copied, k: usize) -> Name {
    let rest = tc.open_some(of.whole, &of.settled, k).1;
    let pi = tc.term_pi(rest);
    pi.map_or(Name(0), |it| tc.m.terms.binder(tc.m.text_in(it.1)))
}

/// An argument that no place tells, and that is no premise.
fn unshown(tc: &mut Tc, it: &Equation, rules: &Rules) -> Option<Unfit> {
    let (cx, end) = tc.under_its_arguments(tc.cx, it.of.whole, &it.of.settled);
    let (a, b, ty) = tc.ends(end)?;
    let (side, vars) = (if it.back { b } else { a }, it.of.vars(false));
    let shown = tc.candidate(cx, vars, (it.from, it.ty), (side, Some(ty)));
    let shown = shown.unwrap_or_default();
    let mut beneath = None;
    for (k, arg) in it.of.args.iter().enumerate() {
        let Arg::Open(var) = arg else { continue };
        let told = shown.of(var.key).or(it.of.proposed[k]).is_some();
        if told || it.of.premise(tc).get(k) == Some(&true) {
            continue;
        }
        let read = || tc.beneath(cx, vars, (it.from, side), &shown).0;
        let late =
            shown.unread && (beneath.get_or_insert_with(read).iter()).any(|it| it.0 == var.key);
        if !(late && rules.reads_late()) {
            return Some(Unfit::Unshown(binder(tc, &it.of, k), late));
        }
    }
    None
}

pub fn for_a_search(
    tc: &mut Tc,
    kept: Vec<Unopened>,
    rules: &Rules,
) -> (Vec<Equation>, Vec<(NoEquation, bool)>) {
    let givens = &rules.has.givens;
    let records = at_records(tc, givens);
    let (mut all, mut unfit) = (Vec::new(), Vec::new());
    for it in kept {
        let laid = tc.open_some(it.ty, &[], usize::MAX);
        let end = tc.m.force(laid.1);
        if !matches!(tc.m.view(end), View::Ext(1, ..)) {
            continue;
        }
        for (mut of, end) in copies(tc, (&it, laid), (givens, &records), false) {
            // (so that the premises are worked out once)
            let same = |fact: &&Fact| fact.of.lemma == of.lemma && fact.of.is_plain();
            if let Some(fact) = rules.has.facts.iter().find(same).filter(|_| of.is_plain()) {
                of.premise = fact.of.premise.clone();
            }
            let one = equation(tc, (of, end), it.back);
            match one.and_then(|one| unshown(tc, &one, rules).map_or(Ok(one), Err)) {
                Ok(one) => all.push(one),
                Err(_) if rules.listed[it.entry].by.is_some() => {}
                Err(why) => {
                    let entry = it.entry;
                    unfit.push((NoEquation { entry, why }, it.back));
                }
            }
        }
    }
    (all, unfit)
}

/// Which equations a round tries.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum Round {
    Unmarked,
    Marked,
    /// those that give no path
    Iff,
}

/// The equations in the list's order, with an index by heads.
#[derive(Default)]
pub struct Equations {
    all: Vec<Equation>,
    /// of each round
    index: [Index; 3],
    /// for a test, the index is set aside
    every: bool,
}

/// All lists are ascending.
#[derive(Default)]
struct Index {
    all: Vec<usize>,
    by_def: Map<DefId, Vec<usize>>,
    /// for each last form that a place has had, those that may fit by it alone
    by_last: RefCell<Map<Last, Rc<[usize]>>>,
    /// those whose side eliminates a variable
    eliminated: Vec<usize>,
}

impl std::ops::Deref for Equations {
    type Target = [Equation];
    fn deref(&self) -> &[Equation] {
        &self.all
    }
}

impl Equations {
    pub fn new(tc: &mut Tc, all: Vec<Equation>) -> Equations {
        let mut index = <[Index; 3]>::default();
        for (n, it) in all.iter().enumerate() {
            let of = &mut index[it.round() as usize];
            of.all.push(n);
            for &d in &it.heads.defs {
                of.by_def.entry(d).or_default().push(n);
            }
            (of.eliminated).extend((it.heads.last == Last::Eliminated).then_some(n));
        }
        let every = tc.looks.for_a_test(ForATest::EveryEquation).is_some();
        Equations { all, index, every }
    }

    /// Whether the round has an equation.
    pub fn has(&self, round: Round) -> bool {
        !self.index[round as usize].all.is_empty()
    }

    /// The numbers, ascending, of the equations of the round that may fit a place with these heads. `stuck_call`: as `walk::Here` has it.
    /// `late`, for `search`: whether late fits count, which is asked only if an equation could fit no other way.
    pub fn may_fit(
        &self,
        tc: &mut Tc,
        round: Round,
        (place, stuck_call): (&Heads, bool),
        late: Option<&dyn Fn() -> bool>,
    ) -> Vec<usize> {
        let index = &self.index[round as usize];
        let by_last = || {
            tc.m.meter.tick(index.all.len() as u64 / 64);
            // (an instance that is looked up may unfold to anything)
            let may = |it: &Equation| {
                lasts_may_fit(it.heads.last, place.last)
                    || it.heads.last == Last::UnderAProjection && !it.in_brackets.is_empty()
            };
            Rc::from_iter(index.all.iter().copied().filter(|&n| may(&self.all[n])))
        };
        let mut known = index.by_last.borrow_mut();
        let mut all = known.entry(place.last).or_insert_with(by_last).to_vec();
        let by_def = place.defs.iter().filter_map(|d| index.by_def.get(d));
        all.extend(by_def.flatten());
        if self.every {
            all.extend((index.all.iter()).filter(|n| !index.eliminated.contains(n)));
        }
        for &n in index.eliminated.iter().filter(|_| !stuck_call) {
            let its = &self.all[n].heads;
            let may = match late {
                None => self.every || its.under == place.under,
                Some(late) => !all.contains(&n) && its.may_fit_late(tc, place) && late(),
            };
            all.extend(may.then_some(n));
        }
        all.sort_unstable();
        all.dedup();
        all
    }
}
