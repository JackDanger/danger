// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An impl's associated types and supertraits, where it takes them from its own bounds.

use crate::Unsupported;
use crate::builder::Builder;
use crate::callees::bounds::Need;
use crate::callees::families::PartOfRoot;
use crate::items::Callable;
use crate::terms::expr::{Expr, count};
use crate::terms::forms::Form;
use crate::terms::instances::Type;
use crate::terms::refusals::Flaw;
use crate::walks::{Fold, Pending, Visit};
use statements::part_of_impl;
use types::{Access, DataRef, FAMILY_TYPE, Head, HeadRef, Receiver, TypeRef};

#[derive(Clone, Drop)]
struct Part<'a> {
    witness: Type<'a>,
    index: u32,
    /// The logic's `Trail`, in the impl that names it.
    trail: Vec<u32>,
}

/// A part that is shown from others.
#[derive(Drop)]
enum Waiting<'a> {
    /// With those that its impl names in it.
    Passed(Part<'a>, Vec<Part<'a>>),
    OfRoot(PartOfRoot<'a>),
}

/// A `Need::Part`, and the logic's `PartIs` for it.
pub(crate) type Assumed<'a> = (Need<'a>, Expr<'a>);

const BOUND_OF_FAMILY: &str = "this bound of a generic associated type";

impl<'a> Builder<'a> {
    /// The logic's `PartIs`.
    pub(crate) fn show_part(
        &mut self,
        witness: &Type<'a>,
        index: u32,
        premises: Expr<'a>,
    ) -> Result<Expr<'a>, Unsupported> {
        self.show_part_given(witness, index, premises, &[])
    }

    /// The same where these parts of picked witnesses are given.
    pub(crate) fn show_part_given(
        &mut self,
        witness: &Type<'a>,
        index: u32,
        premises: Expr<'a>,
        given: &[Assumed<'a>],
    ) -> Result<Expr<'a>, Unsupported> {
        let root = Part {
            witness: witness.clone(),
            index,
            trail: Vec::new(),
        };
        let (mut fold, mut visit) = (Fold::new(), Visit::Enter(root));
        loop {
            visit = match visit {
                Visit::Enter(part) => self.begin_part(&mut fold, part, premises, given)?,
                Visit::Leave(waiting, shown) => fold.value(self.end_part(
                    &waiting, &shown, premises,
                )?),
                Visit::Done(proof) => return Ok(proof),
            };
        }
    }

    /// A header may leave a part of an impl as it is written, and then MIR has a term for it.
    pub(crate) fn show_written_part(&mut self, whole: &Type<'a>, index: u32) -> Option<Expr<'a>> {
        let mut start = whole;
        while let Form::Part(_, outer) = start.form() {
            start = outer;
        }
        if !matches!(start.head, Head::Impl(_)) {
            return None;
        }

        let (premises, witness) = (self.premises_of_terms(), self.normalized(whole));
        self.show_part(&witness, index, premises).ok()
    }

    /// For showing the value of one of MIR's terms.
    pub(crate) fn premises_of_terms(&self) -> Expr<'a> {
        match self.openings.current() {
            Some(_) => self.premises(),
            None => self.exprs.the("premises"),
        }
    }

    /// Whether the impls that the function uses give it by computing.
    pub(crate) fn is_known_part(
        &mut self,
        witness: &Type<'a>,
        index: u32,
    ) -> Result<bool, Unsupported> {
        let part = Part {
            witness: witness.clone(),
            index,
            trail: Vec::new(),
        };
        Ok(!self.is_assumed(witness) && !self.comes_from_a_bound(&part)?)
    }

    /// A box is freed after a method has taken its value. That reads the table's `Self`, so it has to compute.
    pub(crate) fn check_sized(
        &mut self,
        table: &Type<'a>,
        method: Callable<'a>,
    ) -> Result<(), Unsupported> {
        let takes_self = matches!(
            method.signature().receiver(),
            Some(Receiver::Reference(Access::Owning | Access::OwningPinned))
        );
        let subject = Part {
            witness: table.clone(),
            index: 0,
            trail: Vec::new(),
        };
        if takes_self && (self.is_assumed(table) || self.comes_from_a_bound(&subject)?) {
            return self.unsupported(
                "a generic type as a `dyn` whose only trait takes `self` by value or as `pin self` (add `Drop` to the `dyn`)",
            );
        }
        Ok(())
    }

    fn begin_part(
        &mut self,
        fold: &mut Fold<Part<'a>, Waiting<'a>, Expr<'a>>,
        part: Part<'a>,
        premises: Expr<'a>,
        given: &[Assumed<'a>],
    ) -> Result<Visit<Part<'a>, Waiting<'a>, Expr<'a>>, Unsupported> {
        let (x, need) = (self.exprs, Need::Part(part.witness.clone(), part.index));
        if let Some(proof) = self.proof_among(given, &need) {
            return Ok(fold.value(proof));
        }
        if self.comes_from_a_bound(&part)? {
            let named = self.named_parts(&part)?;
            return Ok(fold.after(named.clone(), Waiting::Passed(part, named)));
        }

        let in_mir = x.number(self.part_in_mir(&part.witness, part.index)?);
        if let Some((position, _)) = &self.opened_constraint(&need) {
            return Ok(fold.value(x.call("given_part", &[self.own_givens(), *position, x.refl()])));
        }
        if let Some(position) = self.position_of_need(&need) {
            let rule = self.own_part_rule(position, &need);
            return Ok(fold.value(x.call(rule, &[premises, position, x.refl()])));
        }
        if self.root_of(&part.witness).is_none() {
            return Ok(fold.value(x.call(
                "impl_part",
                &[premises, self.concrete(&part.witness), in_mir, x.refl()],
            )));
        }

        let Some((of_root, awaited)) = self.part_of_root(&part.witness, part.index, in_mir) else {
            return self.unsupported(BOUND_OF_FAMILY);
        };
        let mut parts = Vec::new();
        for (witness, index) in awaited {
            parts.push(Part {
                witness,
                index,
                trail: Vec::new(),
            });
        }
        Ok(fold.after(parts, Waiting::OfRoot(of_root)))
    }

    fn proof_among(&self, given: &[Assumed<'a>], wanted: &Need<'a>) -> Option<Expr<'a>> {
        for (need, proof) in given {
            if self.is_same_need(need, wanted) {
                return Some(*proof);
            }
        }
        None
    }

    fn end_part(
        &mut self,
        waiting: &Waiting<'a>,
        shown: &[Expr<'a>],
        premises: Expr<'a>,
    ) -> Result<Expr<'a>, Unsupported> {
        let (whole, given) = match waiting {
            Waiting::Passed(whole, given) => (whole, given),
            Waiting::OfRoot(part) => {
                return match self.show_part_of_root(part, shown, premises) {
                    Some(proof) => Ok(proof),
                    None => self.unsupported(BOUND_OF_FAMILY),
                };
            }
        };
        let (x, mut each) = (self.exprs, Vec::new());
        for (it, proof) in given.iter().zip(shown.iter()) {
            each.push(self.given_part(it, *proof)?);
        }

        let (witness, index, part) = self.cite_part(whole)?;
        Ok(x.call(
            "passed_part",
            &[premises, witness, index, part, x.list(&each), x.refl()],
        ))
    }

    /// The logic's `GivenPart`.
    fn given_part(&mut self, it: &Part<'a>, proof: Expr<'a>) -> Result<Expr<'a>, Unsupported> {
        let x = self.exprs;
        let trail: Vec<Expr<'a>> = it.trail.iter().map(|step| x.number(*step)).collect();
        let (witness, index, part) = self.cite_part(it)?;
        Ok(x.value(&[
            ("trail", x.list(&trail)),
            ("witness", witness),
            ("index", index),
            ("part", part),
            ("is_part", proof),
        ]))
    }

    /// The list of those for these parts, which a struct or an enum names.
    pub(crate) fn given_parts(
        &mut self,
        whole: &Type<'a>,
        named: &[TypeRef<'a>],
    ) -> Result<Expr<'a>, Unsupported> {
        let mut each = Vec::new();
        for ty in named {
            if let Some(it) = &self.named_part(whole, *ty)? {
                let proof = self.show_part(&it.witness, it.index, self.premises())?;
                each.push(self.given_part(it, proof)?);
            }
        }
        Ok(self.exprs.list(&each))
    }

    /// The same for each of its inner parts, since another crate hides which ones it names.
    pub(crate) fn all_given_parts(
        &mut self,
        data: DataRef<'a>,
        whole: &Type<'a>,
    ) -> Result<Expr<'a>, Unsupported> {
        let (mut all, mut each, mut in_mir) = (Vec::new(), Vec::new(), 0u32);
        for argument in &whole.parts {
            all.push((argument.clone(), vec![in_mir]));
            in_mir = in_mir.saturating_add(self.is_in_mir(argument) as u32);
        }

        for inner in &data.inner_parts() {
            let owner = self.found(all.get(inner.owner).cloned(), Flaw::NoArgument)?;
            let mut part = self.add_given_part(owner, inner.index, &mut each)?;
            if inner.lifetime.is_some() {
                part = self.add_given_part(part, FAMILY_TYPE, &mut each)?;
            }
            all.push(part);
        }
        Ok(self.exprs.list(&each))
    }

    /// It adds nothing if MIR lacks the part. It gives the part and its trail.
    fn add_given_part(
        &mut self,
        (witness, mut trail): (Type<'a>, Vec<u32>),
        index: u32,
        each: &mut Vec<Expr<'a>>,
    ) -> Result<(Type<'a>, Vec<u32>), Unsupported> {
        let value = self.part_at_static(&witness, index);
        if self.is_in_mir(&witness) && self.is_in_mir(&value) {
            trail.push(self.part_in_mir(&witness, index)?);
            let proof = self.show_part(&witness, index, self.premises())?;
            let part = Part {
                witness,
                index,
                trail: trail.clone(),
            };
            each.push(self.given_part(&part, proof)?);
        }
        Ok((value, trail))
    }

    pub(crate) fn premises(&self) -> Expr<'a> {
        self.exprs.field(self.exprs.the("entry"), "premises")
    }

    /// Its witness, its index and its value, as MIR has them.
    fn cite_part(&mut self, it: &Part<'a>) -> Result<(Expr<'a>, Expr<'a>, Expr<'a>), Unsupported> {
        let index = self.exprs.number(self.part_in_mir(&it.witness, it.index)?);
        let value = self.resolved_part(&it.witness, it.index);
        Ok((self.concrete(&it.witness), index, self.concrete(&value)))
    }

    pub(crate) fn resolved_part(&mut self, witness: &Type<'a>, index: u32) -> Type<'a> {
        let written = self.part_of_witness(witness, index);
        self.normalized(&written)
    }

    /// The same, with `'static` for the lifetimes that it takes if it is a family or a `for<..>` bound.
    fn part_at_static(&mut self, witness: &Type<'a>, index: u32) -> Type<'a> {
        let part = self.resolved_part(witness, index);
        match &self.in_own_scope(&part) {
            Ok((terms, value, _)) if terms.scope.is_family(value) || !value.given().is_empty() =>
                self.at_static(&part),
            _ => part,
        }
    }

    /// Whether finding it reaches one of the function's own bounds, so that it doesn't compute.
    fn comes_from_a_bound(&mut self, part: &Part<'a>) -> Result<bool, Unsupported> {
        let mut pending = self.named_parts(part)?;
        while let Some(it) = pending.pop() {
            if self.is_assumed(&it.witness) {
                return Ok(true);
            }
            pending.append(&mut self.named_parts(&it)?);
        }
        Ok(false)
    }

    /// Whether finding it reaches one of these.
    pub(crate) fn comes_from_given(
        &mut self,
        witness: &Type<'a>,
        index: u32,
        given: &[Assumed<'a>],
    ) -> Result<bool, Unsupported> {
        let mut pending = vec![Part {
            witness: witness.clone(),
            index,
            trail: Vec::new(),
        }];
        while let Some(it) = pending.pop() {
            let need = Need::Part(it.witness.clone(), it.index);
            if self.proof_among(given, &need).is_some() {
                return Ok(true);
            }
            pending.append(&mut self.named_parts(&it)?);
        }
        Ok(false)
    }

    /// The parts of its own bounds that an impl names in this one, each once.
    fn named_parts(&mut self, whole: &Part<'a>) -> Result<Vec<Part<'a>>, Unsupported> {
        let mut named: Vec<Part<'a>> = Vec::new();
        if let HeadRef::Impl(implementation) = whole.witness.named
            && let Some(written) = part_of_impl(implementation, whole.index)
        {
            let mut pending = Pending::of(written);
            while let Some(ty) = pending.next() {
                if let Some(part) = self.named_part(&whole.witness, ty)?
                    && !named.iter().any(|it| it.trail == part.trail)
                {
                    named.push(part);
                }
                // MIR doesn't say what a reference points to.
                if !matches!(ty.head(), Head::Reference(_)) {
                    pending.enter(ty.children().collect());
                }
            }
        }
        Ok(named)
    }

    fn named_part(
        &mut self,
        owner: &Type<'a>,
        mut ty: TypeRef<'a>,
    ) -> Result<Option<Part<'a>>, Unsupported> {
        if let (Head::Apply(_), None, Some(outer)) = (
            ty.head(),
            ty.only_child(),
            ty.children().next(),
        )
            && let Head::Parameter(parameter) = outer.head()
            && self.is_assumed(&self.argument_at(&owner.parts, parameter))
        {
            return self.unsupported(
                "an impl or a closure's result that gives types to a bound's generic associated type",
            );
        }

        let mut steps = Vec::new();
        while let (Head::Part(index) | Head::Apply(index), Some(inner)) = (
            ty.head(),
            ty.only_child(),
        ) {
            steps.push(index);
            ty = inner;
        }
        let (Head::Parameter(parameter), false) = (ty.head(), steps.is_empty()) else {
            return Ok(None);
        };

        let mut in_mir = Vec::new();
        for earlier in owner.parts.iter().take(parameter as usize) {
            if self.is_in_mir(earlier) {
                in_mir.push(earlier);
            }
        }
        let mut trail = vec![count(in_mir.len())];
        let (mut witness, mut found) = (self.argument_at(&owner.parts, parameter), None);
        while let Some(index) = steps.pop() {
            let value = self.part_at_static(&witness, index);
            if !self.is_in_mir(&witness) || !self.is_in_mir(&value) {
                return Ok(None);
            }
            trail.push(self.part_in_mir(&witness, index)?);
            found = Some(Part {
                witness: std::mem::replace(&mut witness, value),
                index,
                trail: trail.clone(),
            });
        }
        Ok(found)
    }

    /// MIR has nothing for a marker's witness.
    fn is_in_mir(&self, argument: &Type<'a>) -> bool {
        match self.in_own_scope(argument) {
            Ok((mut terms, value, _)) => self.tried(terms.is_marker(&value)) != Some(true),
            Err(_) => true,
        }
    }
}
