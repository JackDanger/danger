// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Claims that hold by the form of a contract, and so are no goals.

use crate::builder::Builder;
use crate::certificate::wordings::{is_true, is_true_at, member_in, term_of};
use crate::items::Callable;
use crate::terms::expr::{Expr, Node, Word};
use antt::Part;
use statements::{Summary, Wording, does_nothing, has_picked_ghosts};
use types::{Head, HeadRef, ImplRef, Owner, OwnerRef, PartRef, TraitRef};

fn only_clause<'s>(method: &'s Summary) -> Option<&'s Wording> {
    let mut found = None;
    for wording in &method.wordings {
        if wording.part.as_str() != "allowance" {
            if found.is_some() {
                return None;
            }
            found = Some(wording);
        }
    }
    found
}

/// What a whole clause may be.
#[derive(Clone, Copy, PartialEq, Eq)]
#[total]
enum Just {
    True,
    False,
    /// The panics of a function that has no effects.
    NoEffects,
}

/// There is none if the impl takes that supertrait from one of its bounds.
fn supertrait_impl<'a>(owner: ImplRef<'a>, name: &str) -> Option<ImplRef<'a>> {
    let parts = owner.trait_of()?.parts();
    for (index, witness) in owner.witnesses() {
        if let Some(PartRef::Witness(bound)) = parts.get(index as usize)
            && bound.subject.head() == Head::Parameter(0)
            && bound.of.item().name() == name
            && let HeadRef::Impl(found) = witness.head_ref()
        {
            return Some(found);
        }
    }
    None
}

fn supertrait<'a>(of: TraitRef<'a>, name: &str) -> Option<TraitRef<'a>> {
    for part in of.parts() {
        if let PartRef::Witness(bound) = part
            && bound.subject.head() == Head::Parameter(0)
            && bound.of.item().name() == name
        {
            return Some(bound.of);
        }
    }
    None
}

impl<'a> Builder<'a> {
    /// For a clause that is `⊤`, an implication to one or from one that is `⊥`, and any claim after a `⊥`.
    pub(crate) fn plain_proof(&self, claim: Expr<'a>) -> Option<Expr<'a>> {
        let x = self.exprs;
        let Some((premise, conclusion)) = x.split(claim, "Entails") else {
            if self.is_just(claim, Just::True) {
                return Some(if self.is_of_member(claim) {
                    x.lifted(x.unit())
                } else {
                    x.unit()
                });
            }
            return Some(x.call("from_empty", &[self.known_absurdity()?]));
        };

        let proof = if self.is_just(conclusion, Just::True) {
            x.constantly(x.unit())
        } else if self.is_just(premise, Just::False) {
            x.function(&["never"], x.call("from_empty", &[x.the("never")]))
        } else if self.is_just(premise, Just::NoEffects) {
            x.function(&["never"], x.call("from_no_effects", &[x.the("never")]))
        } else {
            return None;
        };
        Some(x.call(
            "entailment",
            &[x.as_written(premise), x.as_written(conclusion), proof],
        ))
    }

    /// A known fact that is `⊥`, like what `abort()` ensures or what a `!` comes with.
    pub(crate) fn known_absurdity(&self) -> Option<Expr<'a>> {
        self.asked.parts.absurd_one(&self.state.path)
    }

    pub(crate) fn is_absurd(&self, claim: Expr<'a>) -> bool {
        claim == self.exprs.library("Empty")
            || self.is_just(claim, Just::False) && !self.is_of_member(claim)
    }

    /// Then its `ensures` is `⊤`.
    pub(crate) fn keeps_empty_default(&self) -> bool {
        if let OwnerRef::Trait(of, _) = &self.own.declared.owner() {
            let relied = statements::relied_defaults(self.plan.summaries(), self.own.declared);
            return !relied.is_empty() && self.empty_member(*of, self.own.clauses()).is_some();
        }
        if let Some(of) = self.own.implemented()
            && let Some(member) = self.empty_member(of, self.own.clauses())
        {
            return self.keeps_default(self.own, member);
        }
        false
    }

    /// The proof of a `Hasher`'s method's one clause, if its impl leaves the member there at its constant
    /// default. Core picks those so that each clause holds by computation.
    pub(crate) fn ensured_by_any_hasher(&self) -> Option<Expr<'a>> {
        let (x, of) = (self.exprs, self.own.implemented()?);
        if of.item().krate() != "core" || of.item().name() != "Hasher" {
            return None;
        }

        let (member, proof) = match self.own.item().name() {
            "finish" => ("digest", x.unit()),
            _ => ("state", x.refl()),
        };
        self.keeps_default(self.own, member).then_some(proof)
    }

    /// Whether it is a method of an impl that leaves this ghost member to its trait.
    pub(crate) fn keeps_default(&self, method: Callable<'a>, member: &str) -> bool {
        match method.signature().owner() {
            Owner::Impl(owner) => self.plan.summaries().keeps_default(owner, member),
            _ => false,
        }
    }

    pub(crate) fn is_empty_by_default(&self, of: TraitRef<'_>, method: &Summary) -> bool {
        self.empty_member(of, method).is_some()
    }

    /// A proof of a method's `ensures` in a generic member's own bound, if defaults make `⊤` of each clause.
    pub(crate) fn ensured_by_defaults(
        &self,
        of: TraitRef<'_>,
        method: &Summary,
    ) -> Option<Expr<'a>> {
        let (x, mut answers) = (self.exprs, Vec::new());
        if method.ensures_fields.is_empty() {
            only_clause(method)?;
            self.check_empty_when_given(of, term_of(method, "ensures")?)?;
            return Some(x.unit());
        }

        for field in &method.ensures_fields {
            let part = format!("ensures-{}", field.as_str());
            self.check_empty_when_given(of, term_of(method, &part)?)?;
            answers.push((field.as_str(), x.unit()));
        }
        Some(x.value(&answers))
    }

    fn check_empty_when_given(&self, mut of: TraitRef<'_>, clause: Part<'_>) -> Option<()> {
        let mut member = member_in(clause)?;
        if let Some(path) = member.strip_prefix("Self-") {
            let (name, its_member) = path.split_once(".")?;
            of = supertrait(of, name)?;
            member = its_member;
        }
        (!has_picked_ghosts(of) && self.has_empty_default(of, member, clause)).then_some(())
    }

    /// The member whose default makes `⊤` of a trait's method's one clause, which is an `ensures`.
    fn empty_member<'s>(&self, of: TraitRef<'_>, method: &'s Summary) -> Option<&'s str> {
        let clause = only_clause(method)?;
        let member = member_in(clause.term())?;
        if clause.part.as_str() == "ensures" && self.has_empty_default(of, member, clause.term()) {
            Some(member)
        } else {
            None
        }
    }

    fn has_empty_default(&self, of: TraitRef<'_>, member: &str, clause: Part<'_>) -> bool {
        if let Some(summary) = self.plan.summary(of.id())
            && let Some(default) = term_of(summary, member)
        {
            return is_true_at(clause, default);
        }
        false
    }

    /// A proof of an impl's `ensures`, if each clause applies a member that is `⊤` for its `Self`.
    pub(crate) fn ensured_by_empty_members(&self) -> Option<Expr<'a>> {
        let (x, method) = (self.exprs, self.own.clauses());
        if method.ensures_fields.is_empty() {
            self.check_empty(term_of(method, "ensures")?)?;
        }

        let mut answers = Vec::new();
        for field in &method.ensures_fields {
            let part = format!("ensures-{}", field.as_str());
            self.check_empty(term_of(method, &part)?)?;
            answers.push((field.as_str(), x.unit()));
        }
        Some(x.value(&answers))
    }

    /// The clause's member may be a supertrait's, like `Self-Deref.deref_gives`.
    fn check_empty(&self, clause: Part<'_>) -> Option<()> {
        let OwnerRef::Impl(mut owner) = self.own.declared.owner() else {
            return None;
        };
        let mut member = member_in(clause)?;
        if let Some(path) = member.strip_prefix("Self-") {
            let (name, its_member) = path.split_once(".")?;
            owner = supertrait_impl(owner, name)?;
            member = its_member;
        }

        if self
            .plan
            .summaries()
            .keeps_default(owner.item().id(), member)
            && self.has_empty_default(owner.trait_of()?, member, clause)
        {
            Some(())
        } else {
            None
        }
    }

    /// Whether it cites a contract's clause that is only this.
    fn is_just(&self, claim: Expr<'a>, what: Just) -> bool {
        match self.cited_clause(claim) {
            Some((function, part)) => self.clause_is(function, &self.exprs.text(part), what),
            None => false,
        }
    }

    /// A closure's `requires` and `ensures` go through its `pre` and `post`, which lift them once more.
    fn is_of_member(&self, claim: Expr<'a>) -> bool {
        match self.cited_clause(claim) {
            Some((function, part)) => {
                function.declared.is_of_closure()
                    && function.declared.is_method()
                    && !self.exprs.text(part).ends_with("_if")
            }
            None => false,
        }
    }

    fn cited_clause(&self, claim: Expr<'a>) -> Option<(Callable<'a>, Word<'a>)> {
        let (x, mut head) = (self.exprs, claim);
        loop {
            if let Some(clause) = self.clause_at(head) {
                return Some(clause);
            }
            let Node::Apply(function, _) = x.node(head) else {
                return None;
            };
            head = function;
        }
    }

    fn clause_is(&self, callee: Callable<'a>, part: &str, what: Just) -> bool {
        // An `async fn`'s clauses are about its future, and a trait's guarantees are each impl's to pick.
        let is_guarantee = part.ends_with("_if");
        if self.is_hidden_method(callee)
            || is_guarantee
                && (matches!(callee.signature().owner(), Owner::Trait(..))
                    || self.is_hidden_method(callee))
        {
            return false;
        }

        let own = callee.summary();
        if part == "panics_only_if" && own.has_limit && !limits_panics_apart(own) {
            return what == Just::NoEffects && does_nothing(own);
        }

        for summary in [own, if is_guarantee { own } else { callee.clauses() }] {
            if let Some(term) = term_of(summary, part) {
                return match what {
                    Just::True => is_true(term),
                    Just::False => term.is_name("⊥"),
                    Just::NoEffects => false,
                };
            }
        }

        // Unless it comes from a `spec`, one that isn't written allows any panic.
        let has_total_if = term_of(own, "total_if").is_some();
        part == "panics_only_if"
            && what == Just::True
            && !own.never_panics
            && (has_total_if || !own.has_guarantees)
    }
}

/// Whether it has a `panics_only_if` beside its limit. Its panic then gives both, the clause second.
pub(crate) fn limits_panics_apart(function: &Summary) -> bool {
    let has = |part: &str| function.wordings.iter().any(|it| it.part.as_str() == part);
    has("limit") && has("panics_only_if")
}
