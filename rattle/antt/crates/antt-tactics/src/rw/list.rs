// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The list of a call, sorted: equations, givens, definitions to open, rules for side conditions.

use super::open::{marked, settle};
use super::told::entry;
use crate::iff::{Converses, End};
use crate::lemma::Lemma;
use crate::list::{Entry, Function, Head, Is, Opened, Read};
use crate::no::{Class, Fields, Part};
use crate::rules::ReadsRules;
use crate::search::Lent;
use crate::walk::IN_THE_CASES;
use crate::{No, Res, Tc};
use antt_tree::Place;
use antt_tree::call::{For, Remark};
use antt_tree::finding::Kind;
use antt_tree::syntax::TmId;
use antt_values::{BlankId, DefId, Tm, Val, View};
use std::cell::OnceCell;

pub struct Equation {
    pub text: TmId,
    pub at: Place,
    /// it has the mark `←`
    pub back: bool,
    pub entry: Opened,
    /// its place among the givens, if it is one too
    pub given: Option<usize>,
    /// the definition of which it is the bare name, if no ruleset has brought it
    pub named: Option<DefId>,
}

/// An entry that can stand where an equation lacks an argument of its type.
pub struct Given {
    pub entry: Opened,
    pub val: Val,
    /// it has filled one
    pub filled: bool,
    /// its place among the equations, if it is one too
    pub equation: Option<usize>,
}

/// An entry that is no equation, of which a note tells if it is of no use.
struct Spare {
    text: TmId,
    at: Place,
    /// by the call's author, and not by a ruleset
    written: bool,
    /// what it names, so that an entry listed twice is told once
    thing: Result<DefId, Tm>,
    given: Option<usize>,
    ty: Val,
    /// what it is if it does not end in `↔`
    is: Idle,
    /// whether it does, once that has been asked
    an_iff: OnceCell<bool>,
}

#[derive(Clone, Copy, PartialEq)]
enum Idle {
    AnIff,
    /// a name whose calls cannot be opened
    Shut(DefId),
    AFunction,
    /// no note tells of it
    AFact,
}

#[derive(Default)]
pub struct List {
    pub equations: Vec<Equation>,
    /// in the order of the list
    pub givens: Vec<Given>,
    /// the definitions whose calls are opened
    pub opened: Vec<DefId>,
    pub lent: Lent,
    spare: Vec<Spare>,
}

impl List {
    pub fn read(tc: &mut Tc, given: &crate::Given, tactic: &'static str) -> Res<List> {
        let (mut list, all) = (List::default(), given.list.as_deref().unwrap_or(&[]));
        for it in all {
            let forced = it.back || all.len() == 1;
            match &it.is {
                Is::Name(heads) => list.name(tc, it, heads.first(), forced)?,
                Is::Where(f, term) => list.local(tc, it, (f, term.as_ref()), forced)?,
                Is::Term(term) => list.term(tc, it, term, forced)?,
            }
        }
        if !list.equations.is_empty() {
            return Ok(list);
        }
        let named = |it: &Entry| match &it.is {
            Is::Name(heads) => Some((it.text, tc.definition(heads.first()?)?.0)),
            _ => None,
        };
        let named = all.iter().find_map(named);
        let more = match list.spare.iter().find(|it| it.idle(tc) == Idle::AnIff) {
            Some(it) => Part::Form(NO_IFF, it.quoted()),
            None => super::to_compute_with(named),
        };
        let (kind, code) = (Kind::RewriteNeedsPath, "rw-list-has-no-equation");
        Err(No::new(kind, Class::CallIllFormed, code, given.list_at)
            .with("tactic", Part::Word(tactic))
            .with("@more", more))
    }

    /// A definition's bare name. `forced`: it is an equation whatever its type.
    fn name(&mut self, tc: &mut Tc, it: &Entry, head: Option<&Head>, forced: bool) -> Res {
        let known = head.and_then(|head| Some((head, tc.definition(head)?)));
        let Some((head, (d, sealed))) = known else {
            let (kind, class) = (Kind::DependsOnUnadmitted, Class::EntryUnusable);
            return Err(No::new(kind, class, "", it.at));
        };
        let as_a_term = |tc: &mut Tc| {
            let kept = || No::new(Kind::CannotInfer, Class::Kept, "", it.at);
            tc.named_opened(it.text, head).ok_or_else(kept)
        };
        let f = if forced {
            None
        } else {
            tc.named_function(head)
        };
        let Some(f) = f.filter(|f| !ends_in_a_path(tc, f.ty)) else {
            let entry = as_a_term(tc)?;
            self.equation(tc, it, entry, Some(d));
            return Ok(());
        };
        let (unfolds, a_function) = (tc.unfolds_here(d), is_a_function(tc, f.ty));
        let ty = f.ty;
        if unfolds {
            self.opened.push(d);
            self.opened.extend(tc.holder(d));
        }
        // (a sealed name may be listed to be opened, and as a term it would leave its levels open)
        let given = if a_function || sealed && !unfolds && !f.levels.is_empty() {
            let rule = Lemma::Def(head.clone(), d);
            self.lent.rules.push((it.text, rule, f));
            None
        } else {
            let entry = as_a_term(tc)?;
            Some(self.given(tc, entry, None))
        };
        let is = match !unfolds && (a_function || sealed) {
            true => Idle::Shut(d),
            false => Idle::AFact,
        };
        if !unfolds || given.is_some() {
            self.adds_spare(it, Ok(d), given, (ty, is));
        }
        Ok(())
    }

    /// The name of a `where` function: the function, and the name as a term.
    fn local(
        &mut self,
        tc: &mut Tc,
        it: &Entry,
        (whole, term): (&Read, Option<&Read>),
        forced: bool,
    ) -> Res {
        let f = (!forced).then(|| tc.function(whole));
        let Some(f) = f.filter(|f| !ends_in_a_path(tc, f.ty)) else {
            let entry = tc.opened(term.unwrap_or(whole));
            self.equation(tc, it, entry, None);
            return Ok(());
        };
        let head = tc.m.terms.head_of(whole.term);
        self.opened.extend(tc.m.terms.def(head).map(|it| it.0));
        if is_a_function(tc, f.ty) {
            self.lent.rules.push((it.text, Lemma::Term(f.term), f));
            return Ok(());
        }
        let entry = tc.opened(term.unwrap_or(whole));
        let (thing, given) = (entry.term, self.given(tc, entry, None));
        self.adds_spare(it, Err(thing), Some(given), (f.ty, Idle::AFact));
        Ok(())
    }

    fn term(&mut self, tc: &mut Tc, it: &Entry, term: &Read, forced: bool) -> Res {
        let entry = tc.opened(term);
        if forced || ends_in_a_path(tc, entry.ty) {
            self.equation(tc, it, entry, None);
            return Ok(());
        }
        // (no match will come to tell a check its goal)
        if has_a_check(tc, &entry) {
            settle(tc, &entry, true)?;
        }
        let a_function = is_a_function(tc, entry.ty);
        if a_function && tc.a_plain_point(it.text, entry.term).is_none() {
            let f = Function {
                term: entry.term,
                ty: entry.ty,
                levels: Vec::new(),
                in_brackets: entry.in_brackets.clone(),
            };
            self.lent.rules.push((it.text, Lemma::Term(f.term), f));
        }
        let is = match a_function {
            true => Idle::AFunction,
            false => Idle::AFact,
        };
        let (thing, ty) = (entry.term, entry.ty);
        let given = self.given(tc, entry, None);
        self.adds_spare(it, Err(thing), Some(given), (ty, is));
        Ok(())
    }

    fn equation(&mut self, tc: &mut Tc, it: &Entry, entry: Opened, named: Option<DefId>) {
        let a_fact = !is_a_function(tc, entry.ty) && !has_a_check(tc, &entry);
        let k = self.equations.len();
        let given = a_fact.then(|| self.given(tc, entry.clone(), Some(k)));
        self.equations.push(Equation {
            text: it.text,
            at: it.at,
            back: it.back,
            entry,
            given,
            named: named.filter(|_| it.by.is_none()),
        });
    }

    fn given(&mut self, tc: &mut Tc, entry: Opened, equation: Option<usize>) -> usize {
        self.lent.terms.push((entry.text, entry.term, entry.ty));
        self.givens.push(Given {
            val: tc.m.later_in(tc.cx.env, entry.term),
            entry,
            filled: false,
            equation,
        });
        self.givens.len() - 1
    }

    fn adds_spare(
        &mut self,
        it: &Entry,
        thing: Result<DefId, Tm>,
        given: Option<usize>,
        (ty, is): (Val, Idle),
    ) {
        self.spare.push(Spare {
            text: it.text,
            at: it.at,
            written: it.by.is_none(),
            thing,
            given,
            ty,
            is,
            an_iff: OnceCell::new(),
        });
    }

    /// Equation `k` has filled an argument, so it is not applied.
    pub fn has_filled(&self, k: usize) -> bool {
        (self.equations[k].given).is_some_and(|g| self.givens[g].filled)
    }

    /// No equation after `k` is still to be applied.
    pub fn is_the_last(&self, k: usize) -> bool {
        (k + 1..self.equations.len()).all(|j| self.has_filled(j))
    }

    /// A hole from outside the call, or in an equation.
    pub fn is_a_hole(&self, tc: &Tc, b: BlankId) -> bool {
        let mut own = self.equations.iter().flat_map(|it| &it.entry.blanks);
        let outside = tc.open.get(b.0 as usize).map(|it| it.stands);
        (outside.or_else(|| Some(own.find(|it| it.0 == b)?.1))).is_some_and(For::is_a_hole)
    }

    /// The spare entries of which no mention has been used.
    fn idle(&self) -> impl Iterator<Item = &Spare> {
        let served = |it: &Spare| {
            it.given.is_some_and(|g| self.givens[g].filled) || self.lent.of_use(it.text)
        };
        let any = move |thing| (self.spare.iter()).any(|it| it.thing == thing && served(it));
        self.spare.iter().filter(move |it| !any(it.thing))
    }

    /// What is added to a refusal: the first idle entry that its author may have meant to rewrite or to open.
    pub fn besides(&self, tc: &mut Tc) -> Option<(&'static str, Fields)> {
        self.idle().find_map(|it| match it.idle(tc) {
            Idle::AnIff => Some((NO_IFF, it.quoted())),
            Idle::Shut(d) => Some(("besides", it.shut(tc, d)?)),
            Idle::AFunction | Idle::AFact => None,
        })
    }

    /// Called once the call has its term. What fills an argument does so by its value, so each given goes to the kernel as it is written; the core sees to the
    /// texts that the call has not opened.
    pub fn ends(&mut self, tc: &mut Tc) -> Res {
        for it in &self.givens {
            if it.equation.is_none() || it.filled {
                settle(tc, &it.entry, true)?;
                tc.dropped(it.entry.text, it.entry.term, it.entry.ty);
            }
        }
        let mut told = Vec::new();
        for it in self.idle().filter(|it| it.written) {
            if told.contains(&it.thing) {
                continue;
            }
            told.push(it.thing);
            match it.idle(tc) {
                Idle::AFact => {}
                Idle::AnIff => tc.note(it.at, NO_IFF, it.quoted()),
                Idle::AFunction => tc.note(it.at, "rw-made-no-use-of", it.quoted()),
                Idle::Shut(d) => {
                    if let Some(fields) = it.shut(tc, d) {
                        tc.note(it.at, "shut-and-idle", fields);
                    }
                }
            }
        }
        // (a call whose last term is refused is made again in the run that seeks advice)
        if tc.seeks_advice()
            && let Some((code, fields)) = self.besides(tc)
        {
            tc.later.push((Remark::Advice, (tc.at, code, fields)));
        }
        Ok(())
    }
}

pub const NO_IFF: &str = "rw-takes-no-iff";

impl Spare {
    /// To tell an `↔` may take long, so only an idle entry is asked, on steps that change no verdict.
    fn idle(&self, tc: &mut Tc) -> Idle {
        let ask = || tc.for_a_note(IN_THE_CASES, |tc| tc.ends_in(tc.cx, self.ty)) == Some(End::Iff);
        match self.an_iff.get_or_init(ask) {
            true => Idle::AnIff,
            false => self.is,
        }
    }

    fn quoted(&self) -> Fields {
        vec![entry(self.text)]
    }

    fn shut(&self, tc: &mut Tc, d: DefId) -> Option<Fields> {
        let no = tc.to_open(d, self.at).err()?;
        Some(vec![("refusal", Part::No(no))])
    }
}

fn has_a_check(tc: &Tc, entry: &Opened) -> bool {
    !marked(tc, entry, For::Check).is_empty()
}

fn ends_in_a_path(tc: &mut Tc, ty: Val) -> bool {
    let end = tc.under_its_arguments(tc.cx, ty, &[]).1;
    let end = tc.m.force(end);
    matches!(tc.m.view(end), View::Ext(1, ..))
}

/// Whether it is a function type, of a term, a dimension, a cofibration or a proof.
fn is_a_function(tc: &mut Tc, ty: Val) -> bool {
    let ty = tc.m.force(ty);
    matches!(tc.m.view(ty), View::Pi(..))
}
