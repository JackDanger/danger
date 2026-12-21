// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `operand?`, which becomes a `match`.

ghost { from Rattle.typeck.specs.Forms use HasFallible };
ghost {
  from Rattle.typeck.specs.Ids use
    Builds, Grows, HasAnyTy, HasData, HasExpr, HasPattern, HasTy, HasTys, Makes
};
ghost { from Rattle.types.specs.Closure.Closed use parameters_at };
ghost { from Rattle.types.specs.Closure.Mentions use parameters_of_lang };
ghost { from RattleLemmas.Options use IfSome };

use crate::checker::Checker;
use crate::{Arm, Error, Expr, ExprKind, Origin, Pattern};
use base::{ItemId, SmallVec, Span};
use types::{Goal, Head, LangItem, Ty, UnknownKind};
use walk::{Preorder, Seen};

/// What is open just before a `?` whose type nothing decides becomes `()`.
#[derive(Drop)]
pub(crate) struct Undecided {
    /// The type and the span of each `?`.
    tries: Vec<(Ty, Span)>,
    /// Each bound that waits, and its first unknown.
    bounds: Vec<(Ty, Ty)>,
}

impl Undecided {
    fn tried_behind(&self, error: Error) -> Option<Span> {
        let Error::UnsatisfiedBound(bound) = error else {
            return None;
        };
        let unknown = self.bounds.iter().find(|it| it.0 == bound)?.1;
        Some(self.tries.iter().find(|it| it.0 == unknown)?.1)
    }
}

/// The variants of `Option` and of `Poll`.
const EMPTY: u32 = 0;

const FULL: u32 = 1;

/// The type of a `?`'s operand.
#[derive(Clone, Copy)]
struct Fallible {
    id: ItemId,
    /// The variant that goes on, and what it holds.
    success: u32,
    value: Ty,
    /// What the other holds, with its index among the type's arguments.
    failure: Option<(usize, Ty)>,
}

impl Checker<'_> {
    /// On a `Poll`, it applies to the `Result` inside, which may be in an `Option`.
    pub(crate) fn question(&mut self, span: Span, operand: Expr) -> Expr
        requires { HasExpr self.old.cx operand }
        ensures { Builds self.old.cx self.new.cx result }
    {
        let Some((is_ready, ready)) = self.payload_of(span, LangItem::Poll, operand) else {
            return self.plain_question(span, operand);
        };
        let item = self.payload_of(span, LangItem::Option, ready);
        let result = match item {
            Some((_, value)) => value,
            None => ready,
        };
        self.head(self.cx.ty(result));
        if self.lang_of(self.cx.ty(result)) != Some(LangItem::Result) {
            return self.reject_type(
                span,
                self.cx.ty(result),
                Error::CannotTry(self.cx.ty(operand)),
            );
        }

        let mut value = self.plain_question(span, result);
        if let Some((is_some, _)) = item {
            value = self.with_payload(span, ready, is_some, value);
        }
        self.with_payload(span, operand, is_ready, value)
    }

    /// The argument of a type that is this lang item.
    fn argument_of(&mut self, lang: LangItem, ty: Ty) -> Option<Ty>
        requires { HasTy self.old.cx ty × (parameters_of_lang lang ≡ Some 1) }
        ensures { Grows self.old.cx self.new.cx × HasAnyTy self.new.cx result }
    {
        self.head(ty);
        self.cx.only_argument(lang, ty)
    }

    /// The pattern `Some(it)` or `Ready(it)`, and `it`.
    fn payload_of(&mut self, span: Span, lang: LangItem, whole: Expr) -> Option<(Pattern, Expr)>
        requires { HasExpr self.old.cx whole × (parameters_of_lang lang ≡ Some 1) }
        ensures {
            Grows self.old.cx self.new.cx
            × IfSome result (λ it. HasPattern self.new.cx it.0 × HasExpr self.new.cx it.1)
        }
    {
        let ty = self.cx.ty(whole);
        let payload = self.argument_of(lang, ty)?;
        let (pattern, values) = self.match_variant(span, ty, FULL, &[payload]);
        Some((pattern, values.as_slice()[0].1))
    }

    /// `match whole { pattern => Some(value), None => None }`, or the same for a `Poll`.
    fn with_payload(&mut self, span: Span, whole: Expr, pattern: Pattern, value: Expr) -> Expr
        requires {
            HasExpr self.old.cx whole × HasPattern self.old.cx pattern × HasExpr self.old.cx value
        }
        ensures { Builds self.old.cx self.new.cx result }
    {
        let from = self.cx.ty(whole);
        let (head, &[_]) = self.cx.node(from) else {
            return self.reject(span, Error::MissingLangItem);
        };
        let ty = self.cx.make(head, &[], &[self.cx.ty(value)]);
        let (is_empty, _) = self.match_variant(span, from, EMPTY, &[]);
        let full = self.construct(span, ty, FULL, &[(0, value)]);
        let empty = self.construct(span, ty, EMPTY, &[]);
        let arms = self.cx.add_arms(&[
            Arm::new(pattern, None, full),
            Arm::new(is_empty, None, empty),
        ]);
        self.cx
            .add(ExprKind::Match(Origin::AsIs, whole, arms), ty, span)
    }

    /// A function that returns a `Poll` is ready with its error.
    fn as_result(&mut self, span: Span, failure: Expr) -> Expr
        requires { HasExpr self.old.cx failure }
        ensures { Builds self.old.cx self.new.cx result }
    {
        let whole = self.cx.frame().result;
        let Some(ready) = self.argument_of(LangItem::Poll, whole) else {
            return failure;
        };
        let mut value = failure;
        if self.lang_of(ready) == Some(LangItem::Option) {
            value = self.construct(span, ready, FULL, &[(0, failure)]);
        }
        self.construct(span, whole, FULL, &[(0, value)])
    }

    /// The part of the function's result that an `Err` becomes.
    fn fallible_part(&mut self) -> Ty
        ensures { Makes self.old.cx self.new.cx result }
    {
        let whole = self.cx.frame().result;
        match self.argument_of(LangItem::Poll, whole) {
            Some(ready) => self.argument_of(LangItem::Option, ready).unwrap_or(ready),
            None => whole,
        }
    }

    /// A `match` that returns `None`, the `Break`, or the error as the function's own.
    fn plain_question(&mut self, span: Span, operand: Expr) -> Expr
        requires { HasExpr self.old.cx operand }
        ensures { Builds self.old.cx self.new.cx result }
    {
        let ty = self.cx.ty(operand);
        self.head(ty);

        let Some(fallible) = self.as_fallible(ty) else {
            return self.reject_type(span, ty, Error::CannotTry(ty));
        };

        let value_ty = fallible.value;
        let (on_success, values) = self.match_variant(span, ty, fallible.success, &[value_ty]);
        let (on_failure, returned) = self.failure_of(span, ty, fallible);
        let result = self.as_result(span, returned);
        let jump = self.return_checked(span, result);
        let leaves = self.cx.add(ExprKind::NeverToAny(jump), value_ty, span);
        if self.cx.unknown_kind(value_ty).is_some() {
            self.cx.keep_tried(value_ty);
        }

        let arms = self.cx.add_arms(&[
            Arm::new(on_success, None, values.as_slice()[0].1),
            Arm::new(on_failure, None, leaves),
        ]);
        self.cx.add(
            ExprKind::Match(Origin::Question, operand, arms),
            value_ty,
            span,
        )
    }

    fn as_fallible(&self, ty: Ty) -> Option<Fallible>
        requires { HasTy self.now.cx ty }
        ensures { IfSome result (HasFallible self.now.cx) }
    {
        let (head, arguments) = self.cx.node(ty);
        let Head::Named(id) = head else {
            return None;
        };
        if self.cx.is_lang(id, LangItem::Option) {
            Some(Fallible {
                id,
                success: FULL,
                value: arguments[0],
                failure: None,
            })
        } else if self.cx.is_lang(id, LangItem::Result) {
            Some(Fallible {
                id,
                success: 0,
                value: arguments[0],
                failure: Some((1, arguments[1])),
            })
        } else if self.cx.is_lang(id, LangItem::ControlFlow) {
            Some(Fallible {
                id,
                success: 0,
                value: arguments[1],
                failure: Some((0, arguments[0])),
            })
        } else {
            None
        }
    }

    /// The pattern of the variant that returns, and what it returns.
    fn failure_of(&mut self, span: Span, ty: Ty, fallible: Fallible) -> (Pattern, Expr)
        requires { HasTy self.old.cx ty × HasFallible self.old.cx fallible }
        ensures { Builds self.old.cx self.new.cx result.1 × HasPattern self.new.cx result.0 }
    {
        let (returned_ty, arguments) = self.returned_type(span, fallible.id);
        let Some((index, held)) = fallible.failure else {
            let (is_none, _) = self.match_variant(span, ty, EMPTY, &[]);
            return (is_none, self.construct(span, returned_ty, EMPTY, &[]));
        };

        let (pattern, errors) = self.match_variant(span, ty, 1, &[held]);
        let error = self.passed_on(
            errors.as_slice()[0].1,
            fallible.id,
            arguments.as_slice()[index],
        );
        (pattern, self.construct(span, returned_ty, 1, &[(0, error)]))
    }

    /// The operand's type, with the arguments that the function's result has.
    fn returned_type(&mut self, span: Span, id: ItemId) -> (Ty, SmallVec<Ty>)
        requires { HasData self.old.cx id }
        ensures {
            Makes self.old.cx self.new.cx result.0
            × HasTys self.new.cx result.1
            × (length result.1 ≡ parameters_at self.old.cx.items id)
        }
    {
        let item = self.cx.item(id);
        let arguments = self.cx.fresh_arguments(item);
        let returned_ty = self.cx.make(Head::Named(id), &[], arguments.as_slice());
        let wanted = match item.lang() {
            Some(LangItem::Result) => self.fallible_part(),
            _ => self.cx.frame().result,
        };
        self.expect(span, returned_ty, wanted);
        (returned_ty, arguments)
    }

    /// What a `Break` holds keeps its type.
    fn passed_on(&mut self, error: Expr, holder: ItemId, to: Ty) -> Expr
        requires { HasExpr self.old.cx error × HasTy self.old.cx to }
        ensures { Builds self.old.cx self.new.cx result }
    {
        if self.cx.is_lang(holder, LangItem::Result) {
            return self.converted(error, to);
        }
        self.expect(self.cx.span(error), self.cx.ty(error), to);
        error
    }

    pub(crate) fn undecided(&self) -> Undecided {
        let mut found = Undecided {
            tries: Vec::new(),
            bounds: Vec::new(),
        };
        if self.cx.has_tried() && !self.cx.pending().is_empty() {
            self.add_tries(&mut found.tries);
            self.add_open_bounds(&mut found.bounds);
        }
        found
    }

    fn add_tries(&self, tries: &mut Vec<(Ty, Span)>) {
        for index in 0..self.cx.len() {
            let expr = self.cx.nth(index);
            if matches!(self.cx.kind(expr), ExprKind::Match(Origin::Question, _, _)) {
                tries.push((self.cx.resolve(self.cx.ty(expr)), self.cx.span(expr)));
            }
        }
    }

    fn add_open_bounds(&self, bounds: &mut Vec<(Ty, Ty)>) {
        for &(_, goal) in self.cx.pending() {
            if let Goal::Holds { bound, .. } = goal
                && let Some(unknown) = self.first_open_part(bound)
            {
                bounds.push((bound, unknown));
            }
        }
    }

    fn first_open_part(&self, ty: Ty) -> Option<Ty>
        requires { HasTy self.now.cx ty }
    {
        let (mut parts, mut seen) = (Preorder::new(ty), Seen::new());
        while let Some(part) = parts.next() {
            if self.cx.unknown_kind(part) == Some(UnknownKind::Any) {
                return Some(self.cx.resolve(part));
            }
            if seen.is_new(self.cx.resolve(part)) {
                parts.enter(self.cx.children(part));
            }
        }
        None
    }

    /// If one of those bounds fails with `()`, the type that it needed was never given.
    pub(crate) fn blame_tried(&mut self, undecided: &Undecided)
        ensures { self.new.cx ≡ self.old.cx }
    {
        if undecided.bounds.is_empty() {
            return;
        }
        let reported = self.cx.take_errors();
        for &(span, error) in reported.as_slice() {
            match undecided.tried_behind(error) {
                Some(tried) => self.report(tried, Error::AnnotationNeeded),
                None => self.cx.report(span, error),
            }
        }
    }

    /// `From::from(error)`, unless that is plainly the identity.
    fn converted(&mut self, error: Expr, to: Ty) -> Expr
        requires { HasExpr self.old.cx error × HasTy self.old.cx to }
        ensures { Builds self.old.cx self.new.cx result }
    {
        let (from, span) = (self.cx.ty(error), self.cx.span(error));
        if self.head(from) == self.cx.head(to)
            && self.cx.may_unify(from, to)
            && (!self.cx.has_unknown(from) || self.has_open_type(from))
            && ((!self.cx.has_unknown(from) && !self.cx.has_unknown(to))
                || self.fitting_impls(LangItem::From, &[to, from]) <= 1)
            && !self.has_import(LangItem::From, &[to, from])
        {
            self.expect(span, from, to);
            return error;
        }

        let Some(trait_id) = self.cx.lang(LangItem::From) else {
            return self.reject(span, Error::MissingLangItem);
        };
        let Some(method) = self.trait_method(span, trait_id, &[to, from]) else {
            return self.reject(span, Error::MissingLangItem);
        };
        let operands = self.cx.add_exprs(&[error]);
        self.cx.add(ExprKind::Call(method.0, operands), to, span)
    }
}
