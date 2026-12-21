// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Making types, requiring things of them, and reporting errors.

mod named_impls;
mod solving;

ghost {
  from Rattle.typeck.specs.Ids use
    Builds, Grows, HasError, HasExpr, HasFunction, HasHead, HasInstance, HasItem, HasTrait, HasTy,
    HasTys, Makes, NamesTrait
};
ghost { from Rattle.types.specs.Closure.Closed use parameters_at };
ghost { from Rattle.types.specs.Known use AreEnough };
ghost { from Rattle.types.specs.Table use Has };
ghost { from RattleLemmas.Options use IfSome };

use super::Checker;
use crate::{Error, Expr, ExprKind, Run};
use base::{ItemId, SmallVec, Span, checked};
use types::{Goal, Head, Item, LangItem, Parameter, Scalar, Ty, UnknownKind};
use walk::{Preorder, Seen};

impl Checker<'_> {
    pub(super) fn fresh(&mut self) -> Ty
        ensures { Makes self.old.cx self.new.cx result }
    {
        self.cx.fresh(UnknownKind::Any)
    }

    pub(super) fn scalar(&mut self, scalar: Scalar) -> Ty
        ensures { Makes self.old.cx self.new.cx result }
    {
        self.cx.leaf(Head::Scalar(scalar))
    }

    pub(super) fn tuple_type(&mut self, fields: &[Ty]) -> Ty
        requires { HasTys self.old.cx fields.now }
        ensures { Makes self.old.cx self.new.cx result }
    {
        if fields.is_empty() {
            self.cx.unit()
        } else {
            self.cx.tuple(fields)
        }
    }

    pub(super) fn unit(&mut self, span: Span) -> Expr
        ensures { Builds self.old.cx self.new.cx result }
    {
        self.cx.add(ExprKind::Constant(0), self.cx.unit(), span)
    }

    /// A type's head, after solving whatever may reveal it.
    #[inline]
    pub(super) fn head(&mut self, ty: Ty) -> Head
        requires { HasTy self.old.cx ty }
        ensures { Grows self.old.cx self.new.cx × HasHead self.new.cx result }
    {
        let head = self.head_so_far(ty);
        if self.cx.postponed().is_empty() {
            return head;
        }
        self.resume_for_argument(ty);
        self.cx.head(ty)
    }

    /// The same, for code that can leave a trait's argument to the rest of the body.
    #[inline]
    pub(super) fn head_so_far(&mut self, ty: Ty) -> Head
        requires { HasTy self.old.cx ty }
        ensures { Grows self.old.cx self.new.cx × HasHead self.new.cx result }
    {
        if self.has_unsolved() && self.cx.unknown_kind(ty).is_some() {
            self.solve();
            if !self.cx.postponed().is_empty() {
                self.resume_for(ty);
            }
        }
        self.cx.head(ty)
    }

    #[inline]
    pub(super) fn expect(&mut self, span: Span, found: Ty, expected: Ty)
        requires { HasTy self.old.cx found × HasTy self.old.cx expected }
        ensures { self.new.cx ≡ self.old.cx }
    {
        if !self.cx.unify(found, expected) {
            self.report(span, Error::MismatchedTypes { expected, found });
        }
    }

    /// A type from an item's table, at these arguments.
    pub(super) fn instantiate(
        &mut self,
        span: Span,
        item: &Item,
        declared: Ty,
        arguments: &[Ty],
    ) -> Ty
        requires {
            HasItem self.old.cx item.now
            × Has item.now.table declared
            × HasTys self.old.cx arguments.now
            × AreEnough item.now arguments.now
        }
        ensures { Makes self.old.cx self.new.cx result }
    {
        let instance = self.cx.instantiate(item, declared, arguments);
        self.cx.defer(span);
        instance
    }

    /// A function's type at these arguments, with its result and then its parameters.
    pub(super) fn instantiate_function(
        &mut self,
        span: Span,
        id: ItemId,
        arguments: &[Ty],
    ) -> (Ty, SmallVec<Ty>)
        requires {
            HasFunction self.old.cx id
            × HasTys self.old.cx arguments.now
            × (parameters_at self.old.cx.items id ≤ length arguments.now)
        }
        ensures {
            Makes self.old.cx self.new.cx result.0
            × HasTys self.new.cx result.1
            × (1 ≤ length result.1)
        }
    {
        let (item, signature) = self.cx.signature(id);
        let instance = self
            .cx
            .instantiate_function(item, signature.ty(), arguments);
        self.cx.defer(span);
        instance
    }

    /// Stores a function's generic arguments in the tree.
    #[inline]
    pub(super) fn add_instance(&mut self, function: &Item, arguments: &[Ty]) -> Run
        requires {
            HasItem self.old.cx function.now
            × HasFunction self.old.cx function.now.path.id
            × HasTys self.old.cx arguments.now
            × AreEnough function.now arguments.now
        }
        ensures {
            Grows self.old.cx self.new.cx × HasInstance self.new.cx function.now.path.id result
        }
    {
        self.cx.add_types(arguments)
    }

    /// The type and the result of a function that the tree names.
    pub(super) fn called_type(&mut self, span: Span, id: ItemId, instance: Run) -> (Ty, Ty)
        requires { HasInstance self.old.cx id instance }
        ensures { Makes self.old.cx self.new.cx result.0 × HasTy self.new.cx result.1 }
    {
        let arguments = SmallVec::from_slice(self.cx.types(instance));
        let (ty, parts) = self.instantiate_function(span, id, arguments.as_slice());
        (ty, parts.as_slice()[0])
    }

    pub(super) fn require_bounds(&mut self, span: Span, item: &Item, arguments: &[Ty])
        requires {
            HasItem self.old.cx item.now
            × HasTys self.old.cx arguments.now
            × AreEnough item.now arguments.now
        }
        ensures { Grows self.old.cx self.new.cx }
    {
        self.cx.require_bounds(item, arguments);
        self.cx.defer(span);
    }

    /// Requires the bounds of each struct and enum in a type.
    #[inline(always)]
    pub(super) fn require_well_formed(&mut self, span: Span, ty: Ty)
        requires { HasTy self.old.cx ty }
        ensures { Grows self.old.cx self.new.cx }
    {
        if !self.cx.children(ty).is_empty() {
            self.require_within(span, ty);
        }
    }

    fn require_within(&mut self, span: Span, ty: Ty)
        requires { HasTy self.old.cx ty }
        ensures { Grows self.old.cx self.new.cx }
    {
        let (mut parts, mut seen) = (Preorder::new(ty), Seen::new());
        while let Some(part) = parts.next() {
            let children = self.cx.children(part);
            if !children.is_empty() && seen.is_new(part) {
                parts.enter(children);
                self.require_declared_bounds(span, self.cx.resolve(part));
            }
        }
    }

    fn require_declared_bounds(&mut self, span: Span, ty: Ty)
        requires { HasTy self.old.cx ty }
        ensures { Grows self.old.cx self.new.cx }
    {
        let (head, children) = self.cx.node(ty);
        let Head::Named(id) = head else {
            return;
        };
        let arguments = SmallVec::from_slice(children);
        let (item, definition) = self.cx.definition(id);
        if matches!(
            item.generics().parameters().last(),
            Some(Parameter::Witness(_))
        ) {
            self.postpone_witnesses(item, ty);
        }
        for &declared in definition.bounds() {
            let bound = self.instantiate(span, item, declared, arguments.as_slice());
            self.require(span, bound);
        }
    }

    /// Returns the witness.
    pub(super) fn require(&mut self, span: Span, bound: Ty) -> Ty
        requires { HasTy self.old.cx bound }
        ensures { Makes self.old.cx self.new.cx result }
    {
        let witness = self.fresh();
        self.cx.add_goal(span, Goal::Holds { bound, witness });
        witness
    }

    pub(super) fn require_trait(&mut self, span: Span, trait_id: ItemId, arguments: &[Ty]) -> Ty
        requires { HasTrait self.old.cx trait_id × HasTys self.old.cx arguments.now }
        ensures { Makes self.old.cx self.new.cx result }
    {
        let bound = self.cx.bound(trait_id, true, arguments);
        self.require(span, bound)
    }

    /// The first associated type of a witness's trait.
    pub(super) fn output_of(&mut self, span: Span, trait_id: ItemId, witness: Ty) -> Ty
        requires { HasTrait self.old.cx trait_id × HasTy self.old.cx witness }
        ensures { Makes self.old.cx self.new.cx result }
    {
        let ty = self.fresh();
        if let Some(index) = self.output_index(trait_id) {
            self.cx.add_goal(span, Goal::Part { witness, index, ty });
        }
        ty
    }

    /// Which part of the trait that is.
    pub(super) fn output_index(&self, trait_id: ItemId) -> Option<u32>
        requires { HasTrait self.now.cx trait_id }
    {
        let parts = self.cx.trait_of(trait_id).parts();
        for index in 1..parts.len() {
            if matches!(&parts[index], types::Part::Type(_)) {
                return Some(checked::to_u32(index));
            }
        }
        None
    }

    /// Whether it has an unknown that no number's default would settle.
    pub(super) fn has_open_type(&self, ty: Ty) -> bool
        requires { HasTy self.now.cx ty }
    {
        self.cx.any_part(&[ty], |part| {
            self.cx.unknown_kind(part) == Some(UnknownKind::Any)
        })
    }

    /// Solves a written type's goals at once, so that `Set<Point>` can't become a `Set<ByX>`.
    #[inline]
    pub(super) fn solve_written(&mut self, span: Span)
        ensures { Grows self.old.cx self.new.cx }
    {
        if self.cx.has_new_goals() {
            self.cx.defer(span);
            self.solve();
        }
    }

    /// The lang item that a type is an instance of.
    #[inline(always)]
    pub(super) fn lang_of(&self, ty: Ty) -> Option<LangItem>
        requires { HasTy self.now.cx ty }
    {
        match self.cx.head(ty) {
            // But for its literal, a `&CStr` is a struct like any other.
            Head::Named(id) => match self.cx.item(id).lang() {
                Some(LangItem::RefCStr) => None,
                other => other,
            },
            _ => None,
        }
    }

    /// A lang item's trait, if the type may implement it.
    pub(super) fn candidate(&self, lang: LangItem, ty: Ty) -> Option<ItemId>
        requires { HasTy self.now.cx ty × NamesTrait lang }
        ensures { IfSome result (HasTrait self.now.cx) }
    {
        let trait_id = self.cx.lang(lang)?;
        if self.cx.has_candidate(trait_id, ty) {
            Some(trait_id)
        } else {
            None
        }
    }

    #[cold]
    pub(super) fn report(&mut self, span: Span, error: Error)
        requires { HasError self.old.cx error }
        ensures { self.new.cx ≡ self.old.cx }
    {
        // After another error, an unknown type is usually one that it hid.
        if matches!(error, Error::AnnotationNeeded) && self.cx.has_reported() {
            return;
        }
        self.cx.report(span, error);
    }

    /// Reports an error, and returns a stand-in that causes no more.
    #[cold]
    pub(super) fn reject(&mut self, span: Span, error: Error) -> Expr
        requires { HasError self.old.cx error }
        ensures { Builds self.old.cx self.new.cx result }
    {
        self.report(span, error);
        self.stand_in(span)
    }

    /// A call or a pattern can double a type, so this stops one before a check visits all its nodes.
    pub(super) fn unless_too_large(&mut self, expr: Expr) -> Expr
        requires { HasExpr self.old.cx expr }
        ensures { Builds self.old.cx self.new.cx result }
    {
        let was_reported = self.cx.limit_reached().is_some() && self.cx.has_reported();
        if !self.cx.is_too_large_to_infer(self.cx.ty(expr)) {
            expr
        } else if was_reported {
            self.stand_in(self.cx.span(expr))
        } else {
            self.reject(
                self.cx.span(expr),
                Error::Reached(limits::Limit::SearchDepth),
            )
        }
    }

    #[cold]
    pub(super) fn stand_in(&mut self, span: Span) -> Expr
        ensures { Builds self.old.cx self.new.cx result }
    {
        let ty = self.error_type();
        self.cx.add(ExprKind::Unreachable, ty, span)
    }

    #[cold]
    pub(super) fn error_type(&mut self) -> Ty
        ensures { Makes self.old.cx self.new.cx result }
    {
        self.expect_an_error();
        self.cx.leaf(Head::Error)
    }

    /// For a case that only an earlier error should lead to.
    #[cold]
    pub(super) fn expect_an_error(&self) {
        if !self.cx.has_reported() {
            self.cx.note_flaw();
        }
    }

    /// Rejects a use of a type, unless that type is unknown or an error already.
    #[cold]
    pub(super) fn reject_type(&mut self, span: Span, ty: Ty, error: Error) -> Expr
        requires { HasTy self.old.cx ty × HasError self.old.cx error }
        ensures { Builds self.old.cx self.new.cx result }
    {
        if self.cx.has_error(ty) {
            return self.stand_in(span);
        }
        let is_unknown = self.cx.unknown_kind(ty) == Some(UnknownKind::Any);
        self.reject(
            span,
            if is_unknown {
                Error::AnnotationNeeded
            } else {
                error
            },
        )
    }
}
