// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A type that several parts of a value have gets one law in a row of the table, and its facts get a name.
//! Without them, a law would double at each depth of nested `Vec`s.

use super::shared::{Lemma, replaced};
use crate::Role;
use crate::builder::Builder;
use crate::terms::digests::{are_equal, has_parameters};
use crate::terms::expr::{Binder, Expr, Node, sum};
use crate::terms::instances::Type;
use crate::terms::sizes::Counted;
use std::slice::from_ref;

/// Fewer facts or parts than these are written out.
const FEWEST_FACTS: usize = 2;

const FEWEST_PARTS: u32 = 64;

const FEWEST_PARTS_SHARED: u32 = 6;

/// Who has the facts, by a law.
#[derive(Clone, Copy, PartialEq)]
#[total]
pub(super) enum Holder {
    Owner,
    Reader,
    /// The law is a type argument's `HasFacts`.
    Either,
}

#[derive(Drop)]
pub(super) struct About<'a> {
    ty: Type<'a>,
    /// If its law may be a lemma, the type at any lifetimes.
    general: Option<Type<'a>>,
    /// The laws from this one on could be cited before its law was begun.
    first_cited: usize,
    /// Which of its parts count.
    counted: Counted,
    holder: Holder,
    /// The function's `declaration_count` before its law was made.
    declared_before: usize,
}

#[derive(Drop)]
struct Law<'a> {
    about: About<'a>,
    /// How much making it added to that count.
    declared: usize,
    facts: Expr<'a>,
    binder: Binder<'a>,
    proof: Expr<'a>,
    /// The same, in a form whose type antt infers.
    typed: Expr<'a>,
    is_reused: bool,
}

#[derive(Drop)]
struct SharedLaw<'a> {
    about: About<'a>,
    declared: usize,
    facts: Expr<'a>,
    lemma: Lemma<'a>,
}

#[derive(Drop)]
pub(crate) struct Repeated<'a> {
    /// Those of the row that is being described.
    laws: Vec<Law<'a>>,
    /// A lemma can't cite those before this one.
    first_cited: usize,
    pub(crate) may_share: bool,
    shared: Vec<SharedLaw<'a>>,
    /// How many of the named are the function's own.
    own_count: usize,
    /// The type and the body of each definition, and how to cite it.
    named: Vec<(Expr<'a>, Expr<'a>, Expr<'a>)>,
    /// Whether `T-facts` go by their names. Goals have them written out.
    pub(super) are_cited: bool,
    /// What making each reused law again would have added to `declaration_count`.
    not_declared: usize,
}

impl<'a> About<'a> {
    /// The type that its law is made for.
    pub(super) fn described(&self) -> &Type<'a> {
        self.general.as_ref().unwrap_or(&self.ty)
    }

    fn at(&self, ty: &Type<'a>) -> Self {
        About {
            ty: ty.clone(),
            general: None,
            first_cited: self.first_cited,
            counted: self.counted,
            holder: self.holder,
            declared_before: self.declared_before,
        }
    }

    fn is(&self, other: &About<'a>) -> bool {
        self.counted == other.counted
            && self.holder == other.holder
            && are_equal(from_ref(&self.ty), from_ref(&other.ty))
    }
}

impl<'a> Repeated<'a> {
    pub(crate) fn new() -> Self {
        Repeated {
            laws: Vec::new(),
            first_cited: 0,
            may_share: false,
            shared: Vec::new(),
            own_count: 0,
            named: Vec::new(),
            are_cited: false,
            not_declared: 0,
        }
    }

    /// How many definitions there would be if nothing were shared. Names that goals show have that number.
    pub(crate) fn count_unshared(&self, declared: usize) -> usize {
        sum(declared, self.not_declared).saturating_sub(self.own_count)
    }

    fn reuse(&mut self, about: &About<'a>) -> Option<(Expr<'a>, Binder<'a>)> {
        for it in self.laws.iter_mut().skip(self.first_cited) {
            if it.about.is(about) {
                it.is_reused = true;
                self.not_declared = sum(self.not_declared, it.declared);
                return Some((it.facts, it.binder));
            }
        }
        None
    }

    /// With its facts.
    fn lemma(&mut self, general: &About<'a>) -> Option<(Expr<'a>, Lemma<'a>)> {
        let it = self.shared.iter().find(|it| it.about.is(general))?;
        self.not_declared = sum(self.not_declared, it.declared);
        Some((it.facts, it.lemma.clone()))
    }

    fn name(&self, ty: Expr<'a>, body: Expr<'a>) -> Option<Expr<'a>> {
        Some(self.named.iter().find(|it| it.0 == ty && it.1 == body)?.2)
    }
}

impl<'a> Builder<'a> {
    /// `shown` says which parts count toward its size.
    pub(super) fn law_about(
        &mut self,
        ty: &Type<'a>,
        (counted, shown): (Counted, Counted),
        holder: Holder,
    ) -> About<'a> {
        let may_share = !has_parameters(ty)
            && self.tables.repeated.may_share
            && self.has_parts(ty, shown, FEWEST_PARTS_SHARED);
        About {
            ty: ty.clone(),
            general: if may_share { self.general(ty) } else { None },
            first_cited: self.tables.repeated.first_cited,
            counted,
            holder,
            declared_before: self.declaration_count(),
        }
    }

    /// There is none unless its lifetimes give the type back.
    fn general(&self, ty: &Type<'a>) -> Option<Type<'a>> {
        let (general, lifetimes) = (self.numbered(ty, &mut 0), self.lifetimes_in(ty));
        let again = self.with_lifetimes(&general, &self.changed_positions(&lifetimes));
        are_equal(from_ref(&again), from_ref(ty)).then_some(general)
    }

    fn has_parts(&mut self, ty: &Type<'a>, counted: Counted, fewest: u32) -> bool {
        matches!(self.size_of_value(ty, counted), Some(it) if it.parts >= fewest)
    }

    /// Whether a struct or an enum is large enough.
    pub(super) fn is_worth_keeping(&mut self, about: &About<'a>, shown: Counted) -> bool {
        about.general.is_some() || self.has_parts(&about.ty, shown, FEWEST_PARTS)
    }

    /// The facts, and what stands for the law. If there are none, its law is begun.
    pub(super) fn earlier_law(&mut self, about: &About<'a>) -> Option<(Expr<'a>, Expr<'a>)> {
        if let Some((facts, binder)) = self.tables.repeated.reuse(about) {
            return Some((facts, self.exprs.bound(binder)));
        }
        let general = about.at(about.general.as_ref()?);
        if let Some((facts, lemma)) = self.tables.repeated.lemma(&general) {
            let proof = self.by_lemma(&lemma, &self.lifetimes_in(&about.ty));
            let law = self.add_law(about.at(&about.ty), facts, proof, proof);
            return Some((facts, law));
        }
        self.tables.repeated.first_cited = self.tables.repeated.laws.len();
        None
    }

    /// Gives what stands for the law, which proves the claim of the type that is described.
    pub(super) fn keep_law(
        &mut self,
        about: About<'a>,
        facts: Expr<'a>,
        mut claim: Expr<'a>,
        mut proof: Expr<'a>,
    ) -> Expr<'a> {
        let x = self.exprs;
        if let Some(general) = &about.general {
            proof = self.with_kept_laws(proof);
            self.tables.repeated.first_cited = about.first_cited;

            let lifetimes = self.lifetimes_in(&about.ty);
            if let Some(lemma) = self.share_law(claim, proof, lifetimes.len()) {
                let proof = self.by_lemma(&lemma, &lifetimes);
                let count = self.declaration_count();
                self.tables.repeated.shared.push(SharedLaw {
                    about: about.at(general),
                    declared: count.saturating_sub(about.declared_before),
                    facts,
                    lemma,
                });
                return self.add_law(about, facts, proof, proof);
            }
            let pairs = self.changed_positions(&lifetimes);
            (claim, proof) = (replaced(x, claim, &pairs), replaced(x, proof, &pairs));
        }
        self.add_law(about, facts, proof, x.call("as_typed", &[claim, proof]))
    }

    fn add_law(
        &mut self,
        about: About<'a>,
        facts: Expr<'a>,
        proof: Expr<'a>,
        typed: Expr<'a>,
    ) -> Expr<'a> {
        let (binder, count) = (self.exprs.fresh("law"), self.declaration_count());
        self.tables.repeated.laws.push(Law {
            declared: count.saturating_sub(about.declared_before),
            about,
            facts,
            binder,
            proof,
            typed,
            is_reused: false,
        });
        self.exprs.bound(binder)
    }

    /// Ends a row's law or a lemma. Each of the others cites only earlier ones.
    pub(super) fn with_kept_laws(&mut self, mut whole: Expr<'a>) -> Expr<'a> {
        let repeated = &mut self.tables.repeated;
        while repeated.laws.len() > repeated.first_cited
            && let Some(it) = repeated.laws.pop()
        {
            whole = self.exprs.add(if it.is_reused {
                Node::Let(it.binder, it.typed, whole)
            } else {
                Node::Given(it.binder, it.proof, whole)
            });
        }
        whole
    }

    /// A struct's or an enum's `Facts`, and what stands for its law.
    pub(super) fn keep_data_law(
        &mut self,
        about: About<'a>,
        (written, proof): (Expr<'a>, Expr<'a>),
    ) -> (Expr<'a>, Expr<'a>) {
        let (x, module) = (self.exprs, "RattleGenerated.Ranges");
        let facts = self.named("facts", self.logic(module, "TypeFacts", &[]), written);
        let form = if about.holder == Holder::Owner {
            "OwnedIn"
        } else {
            "SharedIn"
        };
        let sides = [x.the("during"), self.type_name(about.described()), facts];
        let claim = self.logic(module, form, &sides);
        (facts, self.keep_law(about, facts, claim, proof))
    }

    /// A type argument's `T-facts`, which join this many.
    pub(super) fn name_holds(&mut self, ty: &Type<'a>, holds: Expr<'a>, count: usize) -> Expr<'a> {
        if count < FEWEST_FACTS {
            return holds;
        }
        self.named("holds", self.claims_about(ty), holds)
    }

    pub(super) fn name_of_holds(&self, ty: &Type<'a>, holds: Expr<'a>) -> Option<Expr<'a>> {
        let repeated = &self.tables.repeated;
        if repeated.are_cited {
            repeated.name(self.claims_about(ty), holds)
        } else {
            None
        }
    }

    fn claims_about(&self, ty: &Type<'a>) -> Expr<'a> {
        let x = self.exprs;
        x.arrow(self.value_type(ty), x.add(Node::Universe(0)))
    }

    /// A definition can't name an opened type.
    fn named(&mut self, kind: &str, ty: Expr<'a>, body: Expr<'a>) -> Expr<'a> {
        if let Some(earlier) = self.tables.repeated.name(ty, body) {
            return earlier;
        }
        if self.has_openings() {
            return body;
        }
        let shared = if self.tables.repeated.may_share {
            self.share_by_hash(kind, Role::Abbreviation, ty, body)
        } else {
            None
        };
        let name = match shared {
            Some(it) => it,
            None => {
                let count = self.tables.repeated.own_count;
                self.tables.repeated.own_count = sum(count, 1);
                let suffix = format!("{kind}-{count}");
                match self.future {
                    Some(future) => self.declare_carried(future.items, &suffix, ty, body),
                    None => self.declare_inner(&suffix, Role::Abbreviation, ty, body),
                }
            }
        };
        self.tables.repeated.named.push((ty, body, name));
        name
    }
}
