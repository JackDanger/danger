// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An impl's bounds that several of a function's calls need, as each call in a chain of iterators does.
//! They become a lemma, `NAME-bounds-N`, that holds at any lifetimes which are alive. So do bounds of
//! which a later call needs one again.

use super::Need;
use super::kept::is_method_of_impl;
use crate::Role;
use crate::builder::Builder;
use crate::callees::relaxed::Span;
use crate::items::{Callable, Member};
use crate::terms::expr::{Binder, Expr, Exprs, Node, count};
use crate::terms::findings::free_variables;
use crate::terms::instances::Type;
use base::{ItemId, ItemIndex};
use statements::Constraint;
use std::cell::Cell;

#[derive(Drop)]
struct Bounds<'a> {
    contract: Expr<'a>,
    generics: Expr<'a>,
    /// The constraints, if no contract has them. Then the two fields above are only a key.
    listed: Option<Expr<'a>>,
    /// The logic's `Shown`, from the first call that needs them.
    proof: Expr<'a>,
    /// The earlier bounds that this proof cites, by the names that it has for them.
    cited: Vec<(Binder<'a>, usize)>,
    use_count: u32,
    /// Whether a proof cites them as the logic's `Kept`.
    are_kept: bool,
    /// At the lifetimes of a call. There is none unless they are worth one.
    lemma: Option<Expr<'a>>,
}

/// A constraint that an impl's method meets.
#[derive(Clone, Copy)]
pub(crate) struct Met<'a> {
    /// See `meaning_of_need`.
    what: Expr<'a>,
    position: usize,
}

#[derive(Drop)]
pub(crate) struct Reused<'a> {
    all: Vec<Bounds<'a>>,
    by_method: ItemIndex,
    /// The positions of the bounds that have each, and of its constraint among those.
    methods: Vec<(usize, usize)>,
    by_witness: ItemIndex,
    /// Those that the current call needs.
    pub(super) of_call: Vec<Met<'a>>,
    /// Whether the proof that is being made has a call's `regions`, `during` and `lasts`.
    pub(crate) is_in_call: bool,
    /// Whether what is being shown has to hold for `during`.
    pub(crate) is_for_a_call: bool,
    /// The positions of the function's own constraints that say nothing of a floor.
    pub(crate) own_facts: Vec<Expr<'a>>,
    /// Whether a proof cites the definitions of `own.rt`.
    pub(super) cites_own: Cell<bool>,
}

/// It is given around a proof that isn't from the function's own givens, which the lemmas are from.
pub(crate) const OTHER_GIVENS: &str = "other-givens";

/// Of a method at its generic arguments.
fn key_of<'a>(x: &'a Exprs, contract: Expr<'a>, generics: Expr<'a>) -> ItemId {
    ItemId::from_bits(x.pair(contract, generics).number() as u64)
}

const LIFETIMES: [&str; 3] = ["regions", "during", "lasts"];

impl<'a> Reused<'a> {
    pub(crate) fn new() -> Self {
        Reused {
            all: Vec::new(),
            by_method: ItemIndex::new(),
            methods: Vec::new(),
            by_witness: ItemIndex::new(),
            of_call: Vec::new(),
            is_in_call: false,
            is_for_a_call: false,
            own_facts: Vec::new(),
            cites_own: Cell::new(false),
        }
    }

    pub(crate) fn lemma(
        &self,
        x: &'a Exprs,
        contract: Expr<'a>,
        generics: Expr<'a>,
    ) -> Option<Expr<'a>> {
        let position = self.by_method.get(key_of(x, contract, generics))?;
        self.all.get(position)?.lemma
    }
}

impl<'a> Builder<'a> {
    /// Whether bounds that are shown here, for this long, mean the same in another call.
    pub(super) fn may_reuse(&self, span: Span<'a>) -> bool {
        let described = &self.calling.described;
        self.reused.is_in_call
            && span == Span::TheCall
            && described.arguments == 0
            && described.in_bound.is_empty()
            && self.has_one_entry()
    }

    /// Gives their position, unless the proof needs more than a call's lifetimes and these earlier bounds.
    pub(super) fn note_bounds(
        &mut self,
        (contract, generics): (Expr<'a>, Expr<'a>),
        proof: Expr<'a>,
        earlier: &[(Binder<'a>, usize)],
        methods: &[Met<'a>],
    ) -> Option<usize> {
        let x = self.exprs;
        let key = key_of(x, contract, generics);
        if let Some(position) = self.reused.by_method.get(key) {
            let known = self.reused.all.get_mut(position)?;
            known.use_count = known.use_count.saturating_add(1);
            return Some(position);
        }

        let usual = [
            "entry",
            "declarations",
            "generics",
            "regions",
            "during",
            "lasts",
        ];
        let mut cited = Vec::new();
        for variable in free_variables(x, &[generics, proof])? {
            if let Some(it) = earlier.iter().find(|it| it.0 == variable) {
                cited.push(*it);
            } else if !usual.iter().any(|name| variable == x.common(name)) {
                return None;
            }
        }

        let position = self.reused.all.len();
        self.reused.by_method.insert(key, position);
        self.reused.all.push(Bounds {
            contract,
            generics,
            listed: None,
            proof,
            cited,
            use_count: 1,
            are_kept: false,
            lemma: None,
        });
        for it in methods {
            let key = ItemId::from_bits(it.what.number() as u64);
            if self.reused.by_witness.get(key).is_none() {
                self.reused
                    .by_witness
                    .insert(key, self.reused.methods.len());
                self.reused.methods.push((position, it.position));
            }
        }
        Some(position)
    }

    /// A call's own bounds, which a lemma may replace.
    pub(crate) fn reusable_needs(
        &mut self,
        callee: Callable<'a>,
        generics: Expr<'a>,
        proof: Expr<'a>,
    ) -> Expr<'a> {
        let methods = std::mem::take(&mut self.reused.of_call);
        if methods.is_empty() || !self.may_reuse(Span::TheCall) {
            return proof;
        }
        let (x, contract) = (self.exprs, self.offered_contract(callee));
        match self.note_bounds((contract, generics), proof, &[], &methods) {
            Some(_) => x.apply(x.needs_mark(), &[contract, generics, proof]),
            None => proof,
        }
    }

    /// Cites earlier bounds that have this need, or else adds it to `methods`. A call that assumes what is
    /// alive has other givens, and a recursive function limits what members promise.
    pub(super) fn shown_earlier(
        &mut self,
        need: &Need<'a>,
        span: Span<'a>,
        position: usize,
        methods: &mut Vec<Met<'a>>,
    ) -> Option<Expr<'a>> {
        let (Need::Method(witness, member) | Need::GenericMethod(witness, member)) = need else {
            return None;
        };
        if !self.may_cite_earlier(need, span) {
            return None;
        }

        let what = self.meaning_of_need(witness, *member)?;
        let key = ItemId::from_bits(what.number() as u64);
        let Some(found) = self.reused.by_witness.get(key) else {
            methods.push(Met { what, position });
            return None;
        };
        let &(bounds, position) = self.reused.methods.get(found)?;
        self.cite_kept(bounds, position)
    }

    pub(crate) fn may_cite_earlier(&self, need: &Need<'a>, span: Span<'a>) -> bool {
        is_method_of_impl(need)
            && self.may_reuse(span)
            && self.destroyed.is_none()
            && !self.own.summary().states_alive()
            && !self.planned.is_recursive()
    }

    /// An impl's generic method, as bounds that have only that. Each of an impl's generic methods shows the
    /// impl's bounds under its own arguments, so those of nested impls would double at each depth.
    pub(crate) fn keep_alone(
        &mut self,
        witness: &Type<'a>,
        member: Member<'a>,
        proof: Expr<'a>,
    ) -> Option<Expr<'a>> {
        let (x, what) = (self.exprs, self.meaning_of_need(witness, member)?);
        let (mut terms, value, variables) = self.in_own_scope(witness).ok()?;
        let asked = Constraint::GenericMethod(value, member.index, member.declared);
        let stated = terms.constraint(self.plan.summaries(), &asked, variables.len());
        let stated = self.unless_refused(self.import(&stated.ok()?, &variables))?;
        let listed = x.list(&[self.logic("RattleTyping.Relaxed", "unrelaxed", &[stated])]);

        let (met, shown) = (Met { what, position: 0 }, self.each_shown(&[proof]));
        let bounds = self.note_bounds((what, listed), shown, &[], &[met])?;
        self.reused.all.get_mut(bounds)?.listed = Some(listed);
        self.cite_kept(bounds, 0)
    }

    fn cite_kept(&mut self, bounds: usize, position: usize) -> Option<Expr<'a>> {
        self.reused.all.get_mut(bounds)?.are_kept = true;

        let x = self.exprs;
        let kept = self.at_lifetimes(self.cite_inner(&format!("kept-{bounds}")));
        let sides = [x.the("during"), self.bounds_lifetime()];
        let span = self.logic("RattleOwnership.Lifetime", "meet", &sides);
        let evidence = [
            kept,
            x.number(count(position)),
            self.identity(),
            x.call("within_itself", &[span]),
        ];
        Some(self.by_evidence(x.call("from_kept", &evidence)))
    }

    /// All that decides what its constraint says.
    fn meaning_of_need(&mut self, witness: &Type<'a>, member: Member<'a>) -> Option<Expr<'a>> {
        self.check_stated().ok()?;
        let (x, (_, arguments)) = (self.exprs, self.trait_of(witness)?);
        let mut parts = vec![
            x.add(Node::Number(member.declared.id().to_bits())),
            member.assumes.unwrap_or(x.unit()),
            self.unless_refused(self.concrete(witness))?,
            self.unless_refused(self.members(witness))
                .unwrap_or(x.unit()),
        ];
        parts.extend_from_slice(&witness.lifetimes);
        for it in &arguments {
            parts.push(match self.unless_refused(self.source_type(it)) {
                Some(source) => source,
                None => self.unless_refused(self.concrete(it))?,
            });
        }
        Some(x.nested(&parts, x.unit()))
    }

    /// Takes back the refusal that making this term led to, if there is one.
    fn unless_refused(&self, term: Expr<'a>) -> Option<Expr<'a>> {
        match self.refusal.replace(None) {
            Some(_) => None,
            None => Some(term),
        }
    }

    fn at_lifetimes(&self, lemma: Expr<'a>) -> Expr<'a> {
        let x = self.exprs;
        x.apply(lemma, &[x.the("regions"), x.the("during"), x.the("lasts")])
    }

    /// Those that are needed again, and those that they cite.
    pub(crate) fn declare_reused_bounds(&mut self) {
        let (x, mut all) = (self.exprs, std::mem::take(&mut self.reused.all));
        let mut are_wanted = vec![false; all.len()];
        for (position, it) in all.iter().enumerate().rev() {
            if it.use_count > 1 || it.are_kept || are_wanted.get(position) == Some(&true) {
                for wanted in it.cited.iter().map(|it| it.1).chain([position]) {
                    if let Some(flag) = are_wanted.get_mut(wanted) {
                        *flag = true;
                    }
                }
            }
        }

        let mut lemmas: Vec<Option<Expr<'a>>> = Vec::new();
        for (it, is_wanted) in all.iter_mut().zip(are_wanted) {
            if is_wanted {
                let mut proof = it.proof;
                for &(binder, position) in &it.cited {
                    if let Some(&Some(lemma)) = lemmas.get(position) {
                        proof = x.add(Node::Let(binder, lemma, proof));
                    }
                }
                let constraints = match it.listed {
                    Some(listed) => listed,
                    None => self.constraints_at(it.contract, it.generics),
                };
                let lemma = self.declare_unread(
                    &format!("bounds-{}", lemmas.len()),
                    Role::Lemma,
                    self.bounds_claim(constraints),
                    x.function(&LIFETIMES, proof),
                );
                let shown = self.at_lifetimes(lemma);
                it.lemma = Some(shown);
                if it.are_kept {
                    self.declare_kept(lemmas.len(), constraints, shown);
                }
            }
            lemmas.push(it.lemma);
        }
        self.reused.all = all;
    }

    fn declare_kept(&mut self, number: usize, constraints: Expr<'a>, shown: Expr<'a>) {
        let (x, lifetimes) = (self.exprs, "RattleOwnership.Lifetime");
        let region = x.apply(x.the("regions"), &[x.the("position")]);
        let lasts = self.logic(lifetimes, "◌⊑◌", &[x.the("during"), region]);
        let lasts = x.pi(x.common("position"), x.library("Natural"), lasts);

        let ty = self.logic(
            "RattleChecker.Generics.Evidence",
            "Kept",
            &[self.own_givens()],
        );
        let ty = x.pi(x.common("lasts"), lasts, ty);
        let ty = x.pi(
            x.common("during"),
            self.logic(lifetimes, "Lifetime", &[]),
            ty,
        );
        let regions = self.logic("RattleDescriptions.Callable", "Regions", &[]);
        let kept = x.value(&[
            ("during", x.the("during")),
            ("constraints", constraints),
            ("shown", shown),
        ]);
        self.declare_unread(
            &format!("kept-{number}"),
            Role::Abbreviation,
            x.pi(x.common("regions"), regions, ty),
            x.function(&LIFETIMES, kept),
        );
    }

    fn constraints_at(&self, contract: Expr<'a>, generics: Expr<'a>) -> Expr<'a> {
        let instance = self.logic("RattleTyping.Givens", "instance_at", &[contract, generics]);
        self.exprs.field(instance, "constraints")
    }

    fn bounds_claim(&self, constraints: Expr<'a>) -> Expr<'a> {
        let at_regions = self.exprs.function(&["regions"], constraints);
        let about = [self.own_givens(), at_regions];
        self.logic("RattleChecker.Contracts", "BoundsShown", &about)
    }
}
