// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Proves that a derived `clone` ensures its `is_clone`, by the steps of core's `specs/Derive/Clones.antt`.
//!
//! Each call says how a field's clone relates to it, and a match says what the original is made of.

use crate::builder::Builder;
use crate::callees::recursion::replaced;
use crate::terms::expr::{Expr, Node};
use base::{ItemId, ItemPath};
use types::{DataRef, HeadRef, KindRef, LangItem, Origin, OwnerRef, TypeRef, Variant};

/// What is known at a return.
#[derive(Drop)]
struct Facts<'a> {
    /// Each call's result and what it ensures, with the fields in written order.
    calls: Vec<(Expr<'a>, Expr<'a>)>,
    /// The positions of the calls that don't just copy.
    not_copied: Vec<usize>,
    /// The original as a variant of its fields, and the proof that it is that. A record has none.
    made: Option<(Expr<'a>, Expr<'a>)>,
}

#[derive(Drop)]
struct Cloned<'a> {
    name: String,
    original: Expr<'a>,
    clone: Expr<'a>,
    fact: Expr<'a>,
}

impl<'a> Builder<'a> {
    /// Gives nothing unless this is such a method.
    pub(crate) fn is_a_clone(&self, clone: Expr<'a>) -> Option<Expr<'a>> {
        let (x, (subject, lemmas)) = (self.exprs, self.cloned_type()?);
        let HeadRef::Named(ty) = subject.head_ref() else {
            let mut facts: Vec<Expr<'a>> = self
                .facts_of_clones()
                .calls
                .iter()
                .map(|it| it.1)
                .collect();
            let last = facts.pop()?;
            return Some(x.nested(&facts, last));
        };
        if statements::clones_by_copy(ty) {
            return Some(x.refl());
        }
        if self.is_unseen(HeadRef::Named(ty)) {
            let never = x.apply(x.global(&lemmas, "from_never"), &[x.the("premises")]);
            return Some(x.pair(x.unit(), x.function(&["premises"], never)));
        }

        let original = x.field(self.state.parameters.first()?.original.typed.term, "now");
        let facts = self.facts_of_clones();
        let (variant, fields) = self.cloned_fields(ty, original, &facts)?;

        let related = if statements::relates_fields(ty, self.has_model(HeadRef::Named(ty))) {
            self.fields_related(ty, variant, &fields)
        } else {
            x.unit()
        };
        let proof = x.pair(related, self.equal_if_fields_are(variant, &fields, clone));

        let Some((made, is)) = facts.made else {
            return Some(proof);
        };
        let relation = self.cite_at(self.own, "relation", &self.itself().arguments);
        Some(x.apply(
            x.global(&lemmas, "at_variant"),
            &[relation, original, made, clone, is, proof],
        ))
    }

    /// A path from the clone's invariant to the original's, if each field that it reads was just copied.
    pub(crate) fn back_to_originals(
        &self,
        ty: ItemId,
        variant: usize,
        invariant: Expr<'a>,
    ) -> Option<Expr<'a>> {
        let (x, mut paths) = (self.exprs, Vec::new());
        let facts = self.facts_of_clones();
        for (field, &(clone, fact)) in facts.calls.iter().enumerate() {
            if !facts.not_copied.contains(&field) {
                paths.push((clone, x.on(fact)));
            } else if self.plan.summaries().is_constrained(ty, variant, field) {
                return None;
            }
        }
        Some(x.along(replaced(x, invariant, &paths)))
    }

    /// Whether this is the `ensures` of a `clone` that just copies.
    fn is_of_copy(&self, mut clause: Expr<'a>) -> bool {
        while self.clause_at(clause).is_none() {
            let Node::Apply(function, _) = self.exprs.node(clause) else {
                return false;
            };
            clause = function;
        }

        if let Some((callee, _)) = self.clause_at(clause)
            && let KindRef::Function(function) = callee.seen.item().kind()
            && let OwnerRef::Impl(it) = function.owner()
        {
            return it.item().lang() == Some(LangItem::CloneForCopy)
                || it.get().origin() == Origin::Derived
                    && matches!(it.self_ty().head_ref(), HeadRef::Named(ty) if statements::clones_by_copy(ty));
        }
        false
    }

    /// With the module of lemmas.
    fn cloned_type(&self) -> Option<(TypeRef<'a>, ItemPath)> {
        if self.is_derived("clone")
            && self.own.clauses().has_ensures
            && let KindRef::Function(function) = self.own.seen.item().kind()
            && let OwnerRef::Impl(owner) = function.owner()
            && let Some(it) = owner.with_trait()
        {
            let lemmas = statements::deriving_module(it.bound.of).child("Clones");
            return Some((it.bound.subject, lemmas));
        }
        None
    }

    /// Each one's result and what it ensures.
    pub(super) fn calls_so_far(&self) -> Vec<(Expr<'a>, Expr<'a>)> {
        let Facts { calls, .. } = self.facts_of_clones();
        calls
    }

    fn facts_of_clones(&self) -> Facts<'a> {
        let (x, mut facts) = (
            self.exprs,
            Facts {
                calls: Vec::new(),
                not_copied: Vec::new(),
                made: None,
            },
        );
        for entry in &self.state.entries() {
            let parts = self.asked.parts.of(*entry);
            for part in parts {
                if part.binder.name == x.word("ensures")
                    && let Some(result) = parts.first()
                {
                    if !self.is_of_copy(part.ty) {
                        facts.not_copied.push(facts.calls.len());
                    }
                    facts.calls.push((result.term, part.term));
                } else if part.binder.name == x.word("is")
                    && let Node::Apply(_, made) = x.node(part.ty)
                {
                    facts.made = Some((made, part.term));
                }
            }
        }
        facts
    }

    fn cloned_fields(
        &self,
        ty: DataRef<'a>,
        whole: Expr<'a>,
        facts: &Facts<'a>,
    ) -> Option<(&'a Variant, Vec<Cloned<'a>>)> {
        let (x, mut arguments, mut variant) = (
            self.exprs,
            Vec::new(),
            ty.get().variants().first()?,
        );
        if let Some((mut maker, _)) = facts.made {
            while let Node::Apply(function, argument) = x.node(maker) {
                arguments.push(argument);
                maker = function;
            }
            variant = self.variant_made_by(ty, maker)?;
            arguments.truncate(variant.fields().len());
        }

        let mut fields = Vec::new();
        for field in variant.fields() {
            let name = statements::field_name(field);
            let original = arguments.pop().unwrap_or(x.field(whole, &name));
            let (clone, fact) = *facts.calls.get(field.position() as usize)?;
            fields.push(Cloned {
                name,
                original,
                clone,
                fact,
            });
        }
        Some((variant, fields))
    }

    /// The variant that a match found the receiver to be, and the proof.
    pub(super) fn matched_variant(&self, ty: DataRef<'a>) -> Option<(&'a Variant, Expr<'a>)> {
        let (mut maker, is) = self.facts_of_clones().made?;
        while let Node::Apply(function, _) = self.exprs.node(maker) {
            maker = function;
        }
        Some((self.variant_made_by(ty, maker)?, is))
    }

    fn variant_made_by(&self, ty: DataRef<'a>, maker: Expr<'a>) -> Option<&'a Variant> {
        let Node::Global(_, word) = self.exprs.node(maker) else {
            return None;
        };
        let text = self.exprs.text(word);
        let (_, name) = text.as_str().rsplit_once("-make-")?;
        for variant in ty.get().variants() {
            if variant.name() == name {
                return Some(variant);
            }
        }
        None
    }

    fn fields_related(
        &self,
        ty: DataRef<'a>,
        variant: &Variant,
        fields: &[Cloned<'a>],
    ) -> Expr<'a> {
        let (x, mut each, mut clones) = (self.exprs, Vec::new(), Vec::new());
        for it in fields {
            let related = x.field(self.clone_step(variant, it), "related");
            each.push((
                it.name.as_str(),
                x.apply(related, &[it.original, it.clone, it.fact]),
            ));
            clones.push(it.clone);
        }

        if !ty.get().is_enum() {
            return x.value(&each);
        }
        clones.push(x.refl());
        x.nested(&clones, x.value(&each))
    }

    fn equal_if_fields_are(
        &self,
        variant: &Variant,
        fields: &[Cloned<'a>],
        clone: Expr<'a>,
    ) -> Expr<'a> {
        let (x, mut paths) = (self.exprs, Vec::new());
        let premises = x.fresh("premises");
        for it in fields {
            let equal = x.field(self.clone_step(variant, it), "equal");
            let path = x.apply(equal, &[x.bound(premises), it.original, it.clone, it.fact]);
            paths.push((it.clone, x.on(path)));
        }
        x.lambda(premises, x.along(replaced(x, clone, &paths)))
    }

    fn clone_step(&self, variant: &Variant, field: &Cloned<'a>) -> Expr<'a> {
        let steps = self.cite_at(
            self.own,
            &format!("steps-{}", variant.name()),
            &self.itself().arguments,
        );
        self.exprs.field(steps, &field.name)
    }
}
