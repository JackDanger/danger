// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The side conditions of `simp` and `rw`: the same search, with no later means.

use super::proof::Proof;
use super::seeker::Seeker;
use super::table::Came;
use crate::added::*;
use crate::lemma::Lemma;
use crate::list::Function;
use crate::no::Res;
use crate::rules::{FITS, Given, HEIGHT, Lists, Rules, Taken, Unopened};
use crate::tc::Tc;
use antt_tree::syntax::TmId;
use antt_values::{Cx, Entry, Tm, Val, View};
use std::rc::Rc;

/// Searches for `ty` in `cx` on the fits that `rules` has left. The givens that a proof uses go on `rules.tried`.
/// A failure tells whether the fits ran out (`true`), or the `height` (`false`), or neither.
pub fn condition(
    tc: &mut Tc,
    cx: Cx,
    rules: &mut Rules,
    ty: Val,
    height: u32,
) -> Res<Result<Val, Option<bool>>> {
    tc.tells_what_is_open(tc.at);
    let made = rules.search.makings.len();
    let came = Seeker::new(tc, rules, cx).deepens(ty, height)?;
    let used = (came.as_ref().ok()).map(|it| rules.search.used_by(it.by));
    rules.tried.extend(used.into_iter().flatten());
    rules.search.makings.truncate(made);
    Ok(came.map(|it| it.val))
}

impl Seeker<'_, '_, '_> {
    /// `simp`'s rounds at a goal that is a path. What they ask for has the height that is left.
    pub(super) fn by_rounds(&mut self, goal: Val, height: u32) -> Res<Came> {
        let head = self.tc.m.force(goal);
        if !matches!(self.tc.m.view(head), View::Ext(..)) || self.rules.has.equations.is_empty() {
            return Ok(Came::default());
        }
        let (left, cuts) = (self.rules.left.0, self.rules.cut.len());
        self.rules.left.0 = height;
        let proof = self.rules.by_simp(self.tc, self.cx, goal)?;
        self.rules.left.0 = left;
        let cut = self.rules.cut.drain(cuts..).any(|it| !it.0);
        Ok(Came {
            proof: proof.map(Proof::plain),
            cut,
            varies: cut,
        })
    }
}

/// The innermost variable of a type whose elements η makes equal. Any one will do, so the other hypotheses are not asked for.
pub fn its_one_element(tc: &mut Tc, cx: Cx, ty: Val) -> Option<Val> {
    tc.m.only_element(cx.depth, ty)?;
    let since = (tc.cx.depth..cx.depth).rev();
    let levels = Vec::from_iter(since.chain(tc.reach.iter().rev().copied()));
    levels.into_iter().find_map(|l| {
        let its = tc.m.type_at(cx, l);
        let plain = tc.m.entry_at(cx, l) == Entry::Var && its != Val::NONE;
        (plain && tc.m.first_open(its).is_none() && tc.m.conv_ty(cx.depth as usize, its, ty))
            .then(|| tc.m.value_at(cx, l))
    })
}

/// The entries of `rw` that are no equations.
#[derive(Default)]
pub struct Lent {
    /// text, term and type
    pub terms: Vec<(TmId, Tm, Val)>,
    /// the functions; of a term, the text is also among `terms`
    pub rules: Vec<(TmId, Lemma, Function)>,
    /// as the first condition that needs them finds them, with the text of each entry
    read: Option<(Lists, Vec<TmId>)>,
    used: Vec<TmId>,
}

impl Lent {
    /// Some condition has taken up this entry.
    pub fn of_use(&self, text: TmId) -> bool {
        self.used.contains(&text)
    }

    /// The entries in which no blank is open.
    fn lists(&self, tc: &mut Tc) -> (Lists, Vec<TmId>) {
        let (cx, mut texts, mut givens) = (tc.cx, Vec::new(), Vec::new());
        for &(text, term, ty) in &self.terms {
            let term = tc.m.zonk(cx, term);
            let val = tc.m.eval_in(cx.env, term);
            if tc.m.first_open(val).is_none() && tc.m.first_open(ty).is_none() {
                let mut it = Given::new(val, ty, Some(texts.len()));
                it.variable = tc.m.terms.var(term).map(|x| cx.depth - 1 - x);
                givens.push(it);
                texts.push(text);
            }
        }
        let (names, terms): (Vec<_>, Vec<_>) =
            (self.rules.iter()).partition(|it| !matches!(it.1, Lemma::Term(_)));
        let mut heads = Vec::new();
        for (text, lemma, f) in names.into_iter().chain(terms) {
            let given = texts[..givens.len()].iter().position(|it| it == text);
            let val = tc.m.eval_in(cx.env, f.term);
            if given.is_none() && tc.m.first_open(val).is_some() {
                continue;
            }
            let (entry, proves) = (given.unwrap_or(texts.len()), false);
            texts.extend(given.is_none().then_some(*text));
            let taken = Taken::Fact { given, proves };
            let lemma = match *lemma {
                Lemma::Term(term) => Lemma::Term(tc.m.zonk(cx, term)),
                ref name => name.clone(),
            };
            heads.push(Unopened::new(lemma, f, entry, false, taken));
        }
        let facts = tc.opened_all(heads, &givens, false);
        let facts = facts.map_or(Rc::default(), |it| it.1.into());
        let equations = Rc::default();
        let has = Lists {
            equations,
            givens,
            facts,
        };
        (has, texts)
    }

    /// One condition where the call stands, on bounds of its own; the constant path goes first. A note on open hypotheses goes to `at`.
    pub fn side_condition(
        &mut self,
        tc: &mut Tc,
        ty: Val,
        at: antt_tree::Place,
    ) -> Res<Result<Val, Option<bool>>> {
        if let Some(path) = tc.refl(tc.cx, ty) {
            return Ok(Ok(tc.m.eval_in(tc.cx.env, path)));
        }
        tc.tells_what_is_open(at);
        let read = self.read.take().unwrap_or_else(|| self.lists(tc));
        let (has, texts) = self.read.insert(read);
        let mut rules = Rules::of(has.clone(), Rc::default(), Rc::default());
        rules.left = (HEIGHT, tc.more(FITS.into()) as u32);
        let came = condition(tc, tc.cx, &mut rules, ty, HEIGHT)?;
        let fitted = rules.has.facts.iter().filter(|it| it.fitted.get());
        let closed = rules.tried.iter().map(|&k| rules.has.givens[k].entry);
        let used = fitted.map(|it| it.of.entry).chain(closed.flatten());
        self.used.extend(used.map(|k| texts[k]));
        Ok(came)
    }
}
