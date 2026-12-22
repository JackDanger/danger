// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which of a type's lifetimes can lose an atom that never ends, and the law that says so.
//!
//! A value whose fields are visible is rebuilt from them. Anything else, and all that is behind a
//! reference, needs a name that is `elastic`.

use crate::builder::Builder;
use crate::terms::expr::{Binder, Expr, Exprs, Node};
use crate::terms::forms::Form;
use crate::terms::instances::Type;
use crate::walks::{Fold, Pending, Visit};
use types::{Access, DataRef, Head, HeadRef, LangItem, ProofView, Variance};

#[derive(Drop)]
enum Part<'a> {
    Value(Type<'a>),
    Name(Type<'a>),
    Proved(Expr<'a>),
}

/// How the proofs for a type's parts give its own, by a rule.
#[derive(Drop)]
enum ByParts<'a> {
    Only(Expr<'a>),
    Arguments(Expr<'a>),
    /// With each variant's number of fields, and the type.
    Variants(Expr<'a>, Vec<usize>, Type<'a>),
}

/// The law of a type that is rebuilt from its fields. One that several fields have is proved once.
#[derive(Drop)]
struct Rebuilt<'a> {
    ty: Type<'a>,
    binder: Binder<'a>,
    proof: Expr<'a>,
    is_reused: bool,
}

/// Each cites only earlier ones.
fn with_laws<'a>(x: &'a Exprs, laws: &[Rebuilt<'a>], mut whole: Expr<'a>) -> Expr<'a> {
    for it in laws.iter().rev() {
        whole = x.add(if it.is_reused {
            Node::Let(it.binder, it.proof, whole)
        } else {
            Node::Given(it.binder, it.proof, whole)
        });
    }
    whole
}

fn shows_fields(data: DataRef<'_>) -> bool {
    let variants = data.get().variants();
    data.get().proof_view() != ProofView::Custom
        && !variants.is_empty()
        && !variants.iter().any(|it| it.has_hidden_fields())
}

/// It errs toward no. A head is elastic only if it can be stated without its crate's other types.
fn has_elastic_head(data: DataRef<'_>) -> bool {
    let mut pending = vec![data];
    while let Some(next) = pending.pop() {
        if next.get().proof_view() != ProofView::Plain || !shows_fields(next) {
            return false;
        }

        let mut parts = Vec::new();
        for (variant, mut fields) in next.variants() {
            if !variant.fields().iter().all(|it| it.is_public()) {
                return false;
            }
            parts.append(&mut fields);
        }
        while let Some(part) = parts.pop() {
            match (part.head_ref(), part.head()) {
                (HeadRef::Named(it), _) if it.item().krate() != next.item().krate() => {
                    pending.push(it)
                }
                (
                    _,
                    Head::Scalar(_)
                    | Head::Parameter(_)
                    | Head::Tuple
                    | Head::Reference(Access::Shared | Access::Unique),
                ) => {}
                _ => return false,
            }
            for child in part.children() {
                parts.push(child);
            }
        }
    }
    true
}

impl<'a> Builder<'a> {
    /// Each of a general type's lifetimes, in order, and whether it can.
    pub(crate) fn elastic_lifetimes(&mut self, ty: &Type<'a>) -> Vec<(Expr<'a>, bool)> {
        self.check_size(ty);
        let (mut rigid, mut pending) = (Vec::new(), Pending::of(Part::Value(ty.clone())));
        let mut seen = Vec::new();
        while let Some(next) = pending.next() {
            match &next {
                Part::Value(it) if !self.is_first_visit(it, &mut seen) => {}
                Part::Value(it) => pending.enter(self.parts_of_value(it)),
                Part::Name(it) if self.has_elastic_name(it) => {
                    for (position, part) in self.named_arguments(it) {
                        match part {
                            Some(inner) if self.is_covariant_in(it, position) => {
                                pending.enter_one(Part::Name(inner.clone()))
                            }
                            Some(inner) => rigid.append(&mut self.lifetimes_in(inner)),
                            None => {}
                        }
                    }
                }
                Part::Name(it) => rigid.append(&mut self.lifetimes_in(it)),
                Part::Proved(_) => {}
            }
        }

        let (mut variances, mut all) = (Vec::new(), Vec::new());
        self.variances_in(ty, Variance::Covariant, &mut variances);
        for (lifetime, variance) in &variances {
            all.push((
                *lifetime,
                *variance == Variance::Covariant && !rigid.contains(lifetime),
            ));
        }
        all
    }

    fn is_rebuilt(&self, ty: &Type<'a>) -> bool {
        match ty.named {
            HeadRef::Named(it) => !self.is_like_reference(ty) && shows_fields(self.seen(it)),
            _ => ty.head == Head::Tuple,
        }
    }

    fn is_like_reference(&self, ty: &Type<'a>) -> bool {
        match ty.named {
            HeadRef::Named(it) => matches!(
                it.item().lang(),
                Some(LangItem::RefSlice | LangItem::MutSlice | LangItem::RefStr)
            ),
            _ => matches!(
                ty.head,
                Head::Reference(Access::Shared | Access::Unique | Access::Pinned)
            ),
        }
    }

    /// An interface doesn't say whether an `impl Owns` is elastic, so of those this knows only `Box`.
    fn has_elastic_name(&self, ty: &Type<'a>) -> bool {
        self.is_like_reference(ty)
            || match ty.named {
                HeadRef::Named(it) => self.is_sized_box(it) || has_elastic_head(it),
                _ => ty.head == Head::Tuple,
            }
    }

    fn is_sized_box(&self, data: DataRef<'_>) -> bool {
        let form = data.get().dyn_form();
        form.is_some() && form == self.plan.items().lang(LangItem::BoxDyn)
    }

    fn is_covariant_in(&self, ty: &Type<'a>, position: usize) -> bool {
        let index = position.checked_sub(ty.lifetimes.len());
        self.variance(ty.named, position) == Variance::Covariant
            && !matches!(index, Some(it) if self.bound_at(ty.named, it).is_some())
    }

    fn parts_of_value(&mut self, ty: &Type<'a>) -> Vec<Part<'a>> {
        if let Form::Array { element, .. } = ty.form() {
            return vec![Part::Value(element.clone())];
        }
        if !self.is_rebuilt(ty) {
            return vec![Part::Name(ty.clone())];
        }

        let mut parts = Vec::new();
        for fields in self.field_types(ty) {
            for field in fields {
                parts.push(Part::Value(field));
            }
        }
        parts
    }

    // The law. `elastic` has the lifetimes that it is about.

    /// Gives the row's information, and its law.
    pub(crate) fn describe_lengthening(
        &mut self,
        ty: &Type<'a>,
        info: Expr<'a>,
    ) -> (Expr<'a>, Expr<'a>) {
        let (x, mut elastic, mut listed) = (self.exprs, Vec::new(), Vec::new());
        for (lifetime, is_elastic) in self.elastic_lifetimes(ty) {
            listed.push(x.library(if is_elastic { "covariant" } else { "unvarying" }));
            if is_elastic {
                elastic.push(lifetime);
            }
        }
        for _ in self.further_lifetimes(ty) {
            listed.push(x.library("unvarying"));
        }
        (
            x.call("elastic_type", &[x.list(&listed), info]),
            self.lengthens(ty, &elastic),
        )
    }

    fn lengthens(&mut self, ty: &Type<'a>, elastic: &[Expr<'a>]) -> Expr<'a> {
        let (mut fold, mut visit) = (Fold::new(), Visit::Enter(Part::Value(ty.clone())));
        let (x, mut laws) = (self.exprs, Vec::new());
        loop {
            visit = match visit {
                Visit::Enter(Part::Value(it)) if let Some(law) = self.reuse(&mut laws, &it) =>
                    fold.value(law),
                Visit::Enter(Part::Value(it)) if self.has_any(&it, elastic) => fold.after(
                    self.parts_of_value(&it),
                    self.rule_for_value(&it, elastic),
                ),
                Visit::Enter(Part::Value(it)) => {
                    let rule = self.by_its_name(&it, &it);
                    fold.after(vec![Part::Name(it)], rule)
                }
                Visit::Enter(Part::Name(it)) => self.enter_name(&mut fold, &it, elastic),
                Visit::Enter(Part::Proved(proof)) => fold.value(proof),
                Visit::Leave(rule, parts) => {
                    let mut proof = self.lengthens_by(&rule, parts);
                    if let ByParts::Variants(_, _, ty) = &rule {
                        let binder = x.fresh("lengthens");
                        laws.push(Rebuilt {
                            ty: ty.clone(),
                            binder,
                            proof,
                            is_reused: false,
                        });
                        proof = x.bound(binder);
                    }
                    fold.value(proof)
                }
                Visit::Done(proof) => {
                    return x.function(&["immortal", "regions"], with_laws(x, &laws, proof));
                }
            };
        }
    }

    fn reuse(&self, laws: &mut [Rebuilt<'a>], ty: &Type<'a>) -> Option<Expr<'a>> {
        for it in laws {
            if self.is_same_part(&it.ty, ty) {
                it.is_reused = true;
                return Some(self.exprs.bound(it.binder));
            }
        }
        None
    }

    fn has_any(&self, ty: &Type<'a>, elastic: &[Expr<'a>]) -> bool {
        for lifetime in &self.lifetimes_in(ty) {
            if elastic.contains(lifetime) {
                return true;
            }
        }
        false
    }

    fn with_immortal(&self, ty: &Type<'a>, elastic: &[Expr<'a>]) -> Type<'a> {
        let (x, mut pairs) = (self.exprs, Vec::new());
        for lifetime in elastic {
            pairs.push((
                *lifetime,
                x.call("also_until", &[x.the("immortal"), *lifetime]),
            ));
        }
        self.with_lifetimes(ty, &pairs)
    }

    fn by_its_name(&self, shorter: &Type<'a>, ty: &Type<'a>) -> ByParts<'a> {
        let x = self.exprs;
        ByParts::Only(x.call(
            "name_lengthens",
            &[
                x.the("immortal"),
                self.type_name(shorter),
                self.type_name(ty),
            ],
        ))
    }

    fn rule_for_value(&mut self, ty: &Type<'a>, elastic: &[Expr<'a>]) -> ByParts<'a> {
        let (x, shorter) = (self.exprs, self.with_immortal(ty, elastic));
        if let Form::Array { length, .. } = ty.form() {
            return ByParts::Only(x.call(
                "array_lengthens",
                &[self.has_slices(), self.constant(length)],
            ));
        }
        if !self.is_rebuilt(ty) {
            return self.by_its_name(&shorter, ty);
        }

        let mut counts = Vec::new();
        for fields in &self.field_types(ty) {
            counts.push(fields.len());
        }
        let rule = x.call(
            "data_lengthens",
            &[
                x.the("immortal"),
                self.declared(&shorter),
                self.declared(ty),
                x.refl(),
                x.refl(),
            ],
        );
        ByParts::Variants(rule, counts, ty.clone())
    }

    /// That shortening those lifetimes gives a subtype of shortening all of it.
    fn enter_name(
        &self,
        fold: &mut Fold<Part<'a>, ByParts<'a>, Expr<'a>>,
        ty: &Type<'a>,
        elastic: &[Expr<'a>],
    ) -> Visit<Part<'a>, ByParts<'a>, Expr<'a>> {
        let (x, name) = (self.exprs, self.type_name(ty));
        if !self.has_any(ty, elastic) {
            return fold.value(x.call("sub_shortened", &[x.the("immortal"), name]));
        }

        let (rule, borrowed) = match ty.form() {
            Form::Reference(Access::Shared, it) => ("sub_ref", it),
            Form::Slice {
                is_mut: false,
                elements,
            } => ("sub_ref_slice", elements),
            Form::Reference(..) | Form::Slice { .. } => return fold.value(x.library("sub_same")),
            _ => {
                let rule = x.call(
                    "sub_declared",
                    &[
                        self.type_name(&self.with_immortal(ty, elastic)),
                        x.call("shortened", &[x.the("immortal"), name]),
                        x.refl(),
                    ],
                );
                return fold.after(self.parts_of_name(ty, elastic), ByParts::Arguments(rule));
            }
        };
        fold.after(
            vec![Part::Name(borrowed.target.clone())],
            ByParts::Only(x.call(rule, &[self.is_shortened(borrowed.lifetime, elastic)])),
        )
    }

    fn parts_of_name(&self, ty: &Type<'a>, elastic: &[Expr<'a>]) -> Vec<Part<'a>> {
        let (x, mut parts) = (self.exprs, Vec::new());
        for (position, part) in self.named_arguments(ty) {
            parts.push(
                match (
                    self.is_covariant_in(ty, position),
                    part,
                    ty.lifetimes.get(position),
                ) {
                    (true, Some(it), _) => Part::Name(it.clone()),
                    (true, _, Some(it)) => Part::Proved(x.call(
                        "sub_region",
                        &[self.is_shortened(*it, elastic)],
                    )),
                    _ => Part::Proved(x.library("sub_same")),
                },
            );
        }
        parts
    }

    fn is_shortened(&self, lifetime: Expr<'a>, elastic: &[Expr<'a>]) -> Expr<'a> {
        let x = self.exprs;
        if elastic.contains(&lifetime) {
            x.library("same_lifetime_within")
        } else {
            x.call("append_right", &[x.the("immortal"), lifetime])
        }
    }

    fn lengthens_by(&self, rule: &ByParts<'a>, mut parts: Vec<Expr<'a>>) -> Expr<'a> {
        let x = self.exprs;
        match rule {
            ByParts::Only(rule) => x.apply(*rule, &parts),
            ByParts::Arguments(rule) => {
                let mut rest = x.library("sub_nothing");
                while let Some(argument) = parts.pop() {
                    rest = x.call("sub_args", &[argument, rest]);
                }
                x.apply(*rule, &[rest])
            }
            ByParts::Variants(rule, counts, _) => {
                let mut variants = x.library("no_pairs");
                for count in counts.iter().rev() {
                    let (first, mut fields) = (
                        parts.len().saturating_sub(*count),
                        x.library("no_pairs"),
                    );
                    while parts.len() > first
                        && let Some(field) = parts.pop()
                    {
                        fields = x.call("next_pair", &[field, fields]);
                    }
                    variants = x.call("next_pair", &[fields, variants]);
                }
                x.apply(*rule, &[variants])
            }
        }
    }
}
