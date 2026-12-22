// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A static that has a name is read once for its crate, and each borrow cites that.

use super::Read;
use super::values::Tested;
use crate::builder::Builder;
use crate::terms::expr::{Binder, Expr, Exprs, Node};
use crate::terms::instances::Type;
use crate::{Role, SharedGoal, Unsupported};
use antt::Term;
use base::ItemId;
use goals::{Declared, Reach, Use, linking};
use std::collections::{BTreeMap, BTreeSet};

/// A static with no more elements than this, no pointer and no invariant is quicker to read again.
const FEW_ELEMENTS: u64 = 16;

/// What a borrow of a static gives the checker.
#[derive(Clone, Copy)]
pub(super) struct Shown<'a> {
    pub(super) reader: Expr<'a>,
    /// What the law needs, and its proof.
    pub(super) claim: Expr<'a>,
    pub(super) valid: Expr<'a>,
    pub(super) law: Expr<'a>,
    /// That the reader takes the static's value.
    pub(super) is_accepted: Expr<'a>,
    /// The logic's `IsLent`, if the crate shares all of this.
    pub(super) lends: Option<Expr<'a>>,
    pub(super) has_tables: bool,
    /// Whether the reader has the name of a private field's type, which needs a setting.
    pub(super) reads_by_name: bool,
}

impl<'a> Shown<'a> {
    /// The checker's rule, and the proofs that it takes last.
    pub(super) fn as_callee(&self, x: &'a Exprs) -> (&'static str, Vec<Expr<'a>>) {
        match self.lends {
            Some(it) => ("shown_callee", vec![it]),
            None => ("static_callee", vec![x.refl(), self.law, self.is_accepted]),
        }
    }
}

/// All of a static's values of one type that has an invariant.
#[derive(Drop)]
struct OfType<'a> {
    ty: Type<'a>,
    is_declared: Expr<'a>,
    binder: Binder<'a>,
    seen: BTreeSet<u32>,
    /// Those that need a goal, by their variants.
    asked: BTreeMap<u32, Asked<'a>>,
    /// The others' models, claims and proofs.
    proved: Vec<[Expr<'a>; 3]>,
}

#[derive(Drop)]
struct Asked<'a> {
    models: Vec<Expr<'a>>,
    /// As their author wrote them.
    claims: Vec<Expr<'a>>,
}

impl<'a> OfType<'a> {
    /// There is none if a claim isn't raised from what an author wrote.
    fn add(&mut self, x: &'a Exprs, tested: &Tested<'a>) -> Option<()> {
        for (model, variant, it) in &tested.values {
            if !self.seen.insert(model.number()) {
                continue;
            }
            if let Some(proof) = it.proof {
                let raised = x.convert(it.claim, proof, true);
                self.proved.push([*model, it.claim, raised]);
                continue;
            }

            let mut asked = self.asked.remove(variant).unwrap_or(Asked {
                models: Vec::new(),
                claims: Vec::new(),
            });
            asked.models.push(*model);
            asked.claims.push(x.written(it.claim)?);
            self.asked.insert(*variant, asked);
        }
        Some(())
    }

    fn models(&self, x: &'a Exprs) -> Expr<'a> {
        let mut all = Vec::new();
        for asked in self.asked.values() {
            all.extend_from_slice(&asked.models);
        }
        all.extend(self.proved.iter().map(|[model, ..]| *model));
        x.list(&all)
    }

    /// The proof of each claim, in that order. It takes an answer for each variant, and gives the others back.
    fn proof(&self, x: &'a Exprs, mut answers: Expr<'a>) -> (Expr<'a>, Expr<'a>) {
        let (mut claim, mut proof, mut lists) = (x.library("Trivial"), x.unit(), Vec::new());
        for [_, own, raised] in self.proved.iter().rev() {
            claim = x.call("Both", &[*own, claim]);
            proof = x.pair(*raised, proof);
        }
        for asked in self.asked.values() {
            lists.push((x.list(&asked.claims), x.field(answers, "0")));
            answers = x.field(answers, "1");
        }
        while let Some((list, answer)) = lists.pop() {
            proof = x.call("raised_before", &[list, claim, answer, proof]);
            claim = x.call("RaisedBefore", &[list, claim]);
        }
        (proof, answers)
    }
}

impl<'a> Builder<'a> {
    /// It asks for the invariants.
    pub(super) fn show_static(
        &mut self,
        id: ItemId,
        ty: &Type<'a>,
    ) -> Result<(&'a Declared, Shown<'a>), Unsupported> {
        if let Some(it) = self.plan.read_only(id)
            && let Some(shown) = self.show_again(it.declared())
        {
            return Ok((it.declared(), shown));
        }
        // A check that is declared on the way is the function's own.
        let before = self.declaration_count();
        let mut read = self.read_static(id, ty)?;
        if self.declaration_count() == before && self.is_worth_sharing(&read) {
            if let Some(shown) = self.show_once(&read, ty) {
                return Ok((read.declared, shown));
            }
            // The attempt may have filled the reading's holes.
            read = self.read_static(id, ty)?;
        }
        read.walk.claims.test_separately(self.exprs);
        let shown = Shown {
            reader: read.reading.reader,
            claim: self.all_claims(&read.walk.claims),
            law: self.whole_law(&read, ty),
            valid: self.ask_claims(&read.walk.claims),
            is_accepted: self.exprs.refl(),
            lends: None,
            has_tables: read.walk.claims.has_tables,
            reads_by_name: read.walk.reads_by_name,
        };
        Ok((read.declared, shown))
    }

    /// It takes `valid`. Finding each target among the function's uses takes many steps, so then it is a lemma.
    fn whole_law(&mut self, read: &Read<'a>, ty: &Type<'a>) -> Expr<'a> {
        let (x, walk, reading) = (self.exprs, &read.walk, read.reading);
        let law = x.function(&["valid"], reading.law);
        if !walk.has_targets {
            return law;
        }

        let mir = self.import(&read.declared.mir(), &[]);
        let reads = x.call("ReadsIn", &[mir, self.type_name(ty), reading.reader]);
        let claim = x.arrow(self.all_claims(&walk.claims), reads);
        let suffix = format!("reads-{}", self.declaration_count());
        self.declare_inner(&suffix, Role::Lemma, claim, law)
    }

    fn is_worth_sharing(&self, read: &Read<'a>) -> bool {
        let walk = &read.walk;
        let is_small = !walk.has_targets
            && walk.claims.tested.is_empty()
            && walk.element_count <= FEW_ELEMENTS;
        !is_small && !walk.is_particular && self.may_share(read.declared)
    }

    fn show_once(&mut self, read: &Read<'a>, ty: &Type<'a>) -> Option<Shown<'a>> {
        let (x, walk, declared) = (self.exprs, &read.walk, read.declared);
        let [types, statics, has_statics] = self.uses_of_static(declared)?;
        let tested = self.by_type(&walk.claims.tested)?;
        let law = self.with_valid_values(read, &tested)?;
        let reader = self.once_for(
            declared,
            "reader",
            Role::Abbreviation,
            x.library("ConstantReader"),
            read.reading.reader,
        )?;
        let claim = match self.share_invariants(declared, &tested)? {
            Some(it) => self.once_for(
                declared,
                "invariants-hold",
                Role::Abbreviation,
                x.add(Node::UniverseAboveLevel(0)),
                x.apply(self.import(&statements::logic("Raised"), &[]), &[it]),
            )?,
            None => x.library("Trivial"),
        };

        let givens = x.the("givens");
        let held = [x.the("has-types"), x.the("has-statics")];
        let narrowed = x.apply(x.call("using_only", &[givens, types, statics]), &held);
        let mir = self.import(&declared.mir(), &[]);
        let reads = x.arrow(claim, x.call("ReadsIn", &[mir, self.type_name(ty), reader]));
        let reads = x.arrow(x.call("Holding", &[givens, statics]), reads);
        let reads = x.arrow(x.call("Holding", &[givens, types]), reads);
        let law = self.once_for(
            declared,
            "reads",
            Role::Lemma,
            self.with_builtins(x.pi(x.common("givens"), x.library("Givens"), reads)),
            x.function(
                &["givens", "has-types", "has-statics", "answers"],
                x.given("own-givens", narrowed, law),
            ),
        )?;

        let initial = x.field(mir, "initial");
        let accepts = x.apply(x.field(reader, "accepts"), &[initial]);
        let is_accepted = self.once_for(
            declared,
            "is_accepted",
            Role::Lemma,
            x.call("Equal", &[x.library("Boolean"), accepts, x.truth(true)]),
            x.refl(),
        )?;

        let about = [self.type_name(ty), mir, reader, claim];
        let shown = [
            x.refl(),
            x.apply(x.apply(law, &[givens]), &held),
            is_accepted,
        ];
        let lends = x.apply(x.call("IsLent", &[givens]), &about);
        let lends = x.arrow(x.call("Holding", &[givens, statics]), lends);
        let lends = x.arrow(x.call("Holding", &[givens, types]), lends);
        self.once_for(
            declared,
            "lends",
            Role::Lemma,
            self.with_builtins(x.pi(x.common("givens"), x.library("Givens"), lends)),
            x.function(
                &["givens", "has-types", "has-statics"],
                x.apply(x.apply(x.call("is_lent", &[narrowed]), &about), &shown),
            ),
        )?;

        let mut parts = Vec::new();
        for claims in asked_in(&tested) {
            let mut each = Vec::new();
            for claim in claims {
                each.push((self.export_shared(*claim)?, self.text(*claim)));
            }
            parts.push(each);
        }
        self.cite_reading(declared, [types, has_statics], parts)
    }

    /// The same, if this function has read it already.
    fn show_again(&mut self, declared: &Declared) -> Option<Shown<'a>> {
        self.part_of_static(declared, "lends")?;
        if !self.may_share(declared) {
            return None;
        }
        let [types, _, has_statics] = self.uses_of_static(declared)?;
        self.cite_reading(declared, [types, has_statics], Vec::new())
    }

    fn cite_reading(
        &mut self,
        declared: &Declared,
        [types, has_statics]: [Expr<'a>; 2],
        parts: Vec<Vec<(Term, String)>>,
    ) -> Option<Shown<'a>> {
        let (x, own) = (self.exprs, self.own_givens());
        let held = [
            own,
            x.call("found_each", &[own, types, x.refl()]),
            has_statics,
        ];
        let mut shown = Shown {
            reader: self.part_of_static(declared, "reader")?,
            claim: x.library("Trivial"),
            valid: x.unit(),
            law: x.apply(self.part_of_static(declared, "reads")?, &held),
            is_accepted: self.part_of_static(declared, "is_accepted")?,
            lends: Some(x.apply(self.part_of_static(declared, "lends")?, &held)),
            has_tables: false,
            reads_by_name: false,
        };
        if let Some(goal) = self.part_of_static(declared, "invariants-goal") {
            shown.claim = self.part_of_static(declared, "invariants-hold")?;
            shown.valid = x.lifted(self.ask_invariants(declared, parts, goal));
        }
        Some(shown)
    }

    fn by_type(&self, each: &[Tested<'a>]) -> Option<Vec<OfType<'a>>> {
        let (x, mut all) = (self.exprs, Vec::<OfType<'a>>::new());
        for tested in each {
            let mut is_new = true;
            for it in &all {
                is_new &= !self.is_same_type(&it.ty, &tested.ty);
            }
            if is_new {
                all.push(OfType {
                    ty: tested.ty.clone(),
                    is_declared: tested.is_declared,
                    binder: x.fresh("are-valid"),
                    seen: BTreeSet::new(),
                    asked: BTreeMap::new(),
                    proved: Vec::new(),
                });
            }
            for it in &mut all {
                if self.is_same_type(&it.ty, &tested.ty) {
                    it.add(x, tested)?;
                }
            }
        }
        Some(all)
    }

    /// Has each reader take all the values of its type. Gives the law, with `answers` and `own-givens` free.
    fn with_valid_values(&mut self, read: &Read<'a>, all: &[OfType<'a>]) -> Option<Expr<'a>> {
        let (x, mut shown) = (self.exprs, Vec::new());
        let mut answers = x.lowered(x.the("answers"));
        for it in all {
            let models = self.once_for(
                read.declared,
                &format!("values-{}", shown.len()),
                Role::Abbreviation,
                x.call("ListOf", &[x.library("Model")]),
                it.models(x),
            )?;
            for tested in &read.walk.claims.tested {
                if self.is_same_type(&it.ty, &tested.ty) {
                    x.fill(tested.models, models);
                    x.fill(tested.proof, x.bound(it.binder));
                }
            }

            let (proof, others) = it.proof(x, answers);
            let is_declared = self.without_own_givens(it.is_declared);
            let parts = [models, is_declared, x.constantly(proof)];
            shown.push((it.binder, x.call("are_valid", &parts)));
            answers = others;
        }

        let mut law = self.without_own_givens(read.reading.law);
        while let Some((binder, value)) = shown.pop() {
            law = x.add(Node::Let(binder, value, law));
        }
        Some(law)
    }

    /// A promoted value has no name, and only its function reads it. A closure's contract may have its value.
    fn may_share(&self, declared: &Declared) -> bool {
        let id = declared.id();
        if self.asked.reading.is_some() {
            return false;
        }
        self.plan.items().find(id).is_some()
            || lower::value_id(self.own.id()) == id
            || self
                .source
                .closures()
                .iter()
                .any(|it| it.id() == id && it.name() == lower::VALUE)
    }

    /// What its law may use of types and of statics, and that this function has the latter. There is
    /// none unless it has them all.
    fn uses_of_static(&mut self, declared: &Declared) -> Option<[Expr<'a>; 3]> {
        let (x, id) = (self.exprs, declared.id());
        if !self.plan.asked_beside(id).is_empty() {
            return None;
        }
        let (mut types, mut statics) = (Vec::new(), self.plan.uses_of(id, Reach::Partial));
        statics.retain(|it| it.0.is_of_static());
        for used in self.plan.static_uses(id) {
            match used.0 {
                Use::Layout(_) | Use::Ownership(_) | Use::Impl(_) => types.push(used),
                Use::Static(other) | Use::ReadOnly(other) if other != id => statics.push(used),
                _ => {}
            }
        }
        let own = BTreeSet::from_iter(self.planned.uses().iter().copied());
        if !types.iter().all(|it| own.contains(&it.0))
            || !statics.iter().all(|it| own.contains(&it.0))
        {
            return None;
        }

        let rule = if are_in_a_row(&statics, self.planned.uses()) {
            "found_in_a_row"
        } else {
            "found_each"
        };
        let types = self.share_uses(declared, "types-used", self.plan.with_linked(types))?;
        let statics = self.share_uses(declared, "statics-used", goals::listed(statics))?;
        let has_statics = x.call(rule, &[self.own_givens(), statics, x.refl()]);
        Some([types, statics, has_statics])
    }

    fn share_uses(&mut self, declared: &Declared, suffix: &str, all: Term) -> Option<Expr<'a>> {
        if let Some(found) = self.part_of_static(declared, suffix) {
            return Some(found);
        }
        let (ty, all) = (self.import(&linking("Uses"), &[]), self.import(&all, &[]));
        self.once_for(declared, suffix, Role::Abbreviation, ty, all)
    }

    fn without_own_givens(&self, law: Expr<'a>) -> Expr<'a> {
        let pairs = [(self.own_givens(), self.exprs.the("own-givens"))];
        crate::callees::relaxed::substituted(self.exprs, law, &pairs)
    }

    /// Its one goal, if it has any. It has a product for each type and variant, of a claim for each value.
    fn share_invariants(
        &mut self,
        declared: &Declared,
        tested: &[OfType<'a>],
    ) -> Option<Option<Expr<'a>>> {
        let (x, lists) = (self.exprs, asked_in(tested));
        if lists.is_empty() {
            return Some(None);
        }
        let mut all = x.library("NoFields");
        for claims in lists.iter().rev() {
            all = x.call("Both", &[x.call("EachOf", &[x.list(claims)]), all]);
        }
        let (role, sort) = (Role::Abbreviation, x.add(Node::UniverseOfBody));
        let goal = self.once_for(declared, "invariants-goal", role, sort, all)?;
        Some(Some(goal))
    }

    /// The function's own goal has the crate's answer by default.
    fn ask_invariants(
        &mut self,
        declared: &Declared,
        parts: Vec<Vec<(Term, String)>>,
        goal: Expr<'a>,
    ) -> Expr<'a> {
        let subject = self.plan.name_among_crates(declared);
        let name = format!("invariants_of-{subject}");
        if !self.asked.shared.iter().any(|it| it.goal == name) {
            self.asked.shared.push(SharedGoal {
                goal: name.clone(),
                subject: declared.id(),
                answer: format!("{subject}-invariants"),
                parts,
            });
        }
        self.ask_once(&name, goal)
    }

    /// That whatever equals the static's model decodes to its `NAME-value`.
    pub(super) fn decodes_once(
        &mut self,
        declared: &Declared,
        ty: &Type<'a>,
        reader: Expr<'a>,
        known: Expr<'a>,
    ) -> Option<Expr<'a>> {
        // Such a word computes only in a function that knows the size of a pointer.
        if self.plan.holds_a_negative_word(declared.id()) {
            return None;
        }

        let (x, source) = (self.exprs, self.source_anywhere(ty));
        let (declarations, model) = (x.the("declarations"), x.the("model"));
        let target = x.field(declarations, "target");
        let decode = x.call("decode_on", &[source, declarations, target, x.ends()]);
        let own = x.call("static_model", &[self.import(&declared.mir(), &[]), reader]);
        let is_own = x.call("Equal", &[x.library("Model"), model, own]);
        let sides = [self.value_type(ty), x.apply(decode, &[model]), known];

        let claim = x.arrow(is_own, x.call("Equal", &sides));
        let claim = x.pi(x.common("model"), x.library("Model"), claim);
        let claim = x.pi(x.common("ends"), x.library("Ends"), claim);
        let proof = x.along(x.apply(decode, &[x.on(x.the("is_own"))]));
        self.once_for(
            declared,
            "decodes",
            Role::Lemma,
            self.with_builtins(claim),
            x.function(&["ends", "model", "is_own"], proof),
        )
    }

    fn part_of_static(&self, declared: &Declared, suffix: &str) -> Option<Expr<'a>> {
        let subject = self.plan.name_among_crates(declared);
        self.find_shared(&format!("{subject}-{suffix}"))
    }

    fn once_for(
        &mut self,
        declared: &Declared,
        suffix: &str,
        role: Role,
        ty: Expr<'a>,
        body: Expr<'a>,
    ) -> Option<Expr<'a>> {
        let name = format!("{}-{suffix}", self.plan.name_among_crates(declared));
        match self.find_shared(&name) {
            Some(it) => Some(it),
            None => self.declare_shared(&name, role, ty, body),
        }
    }
}

fn asked_in<'t, 'a>(tested: &'t [OfType<'a>]) -> Vec<&'t [Expr<'a>]> {
    let mut lists = Vec::new();
    for it in tested {
        lists.extend(it.asked.values().map(|asked| asked.claims.as_slice()));
    }
    lists
}

/// Among the function's uses of statics, which the logic's list has together.
fn are_in_a_row(wanted: &[(Use, Term)], own: &[Use]) -> bool {
    let (mut left, mut has_begun) = (wanted.iter(), false);
    let mut next = left.next();
    for used in own.iter().filter(|it| it.is_of_static()) {
        match next {
            Some(it) if it.0 == *used => (next, has_begun) = (left.next(), true),
            Some(_) if has_begun => return false,
            _ => {}
        }
    }
    next.is_none()
}
