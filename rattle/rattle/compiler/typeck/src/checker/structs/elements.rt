// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Literals of tuples and arrays, whose elements are checked in turn.

ghost { from Rattle.syntax.specs.Ast use Sort };
ghost { from Rattle.syntax.specs.Views use many_of };
ghost { from Rattle.typeck.specs.Forms use Continues, HasElements, count_of };
ghost { from Rattle.typeck.specs.Ids use Builds, Grows, HasAnyTy, HasExpr, HasField, HasTy };
ghost { from Rattle.types.specs.Ranges use count };

use super::{ElementTypes, Elements};
use crate::checker::Checker;
use crate::checker::calls::Arguments;
use crate::checker::steps::{Rest, Step, done};
use crate::tree::Filling;
use crate::{Error, Expr, ExprKind};
use base::{SmallVec, Span, checked};
use types::{Head, Ty};

impl<'src> Checker<'src> {
    pub(crate) fn tuple(
        &mut self,
        span: Span,
        written: Arguments<'src>,
        expected: Option<Ty>,
    ) -> Step
        requires { HasAnyTy self.old.cx expected }
        ensures { Continues self.old.cx self.new.cx result }
    {
        if written.is_empty() {
            return done(self.unit(span));
        }

        let mut types = SmallVec::new();
        let count = count_of(written);
        'types: while types.len() < count {
            types.push(self.fresh());
        }
        let ty = self.tuple_type(types.as_slice());
        self.anticipate(ty, expected);
        let each = self.cx.add_types(types.as_slice());
        self.next_element(Elements {
            span,
            ty,
            types: ElementTypes::Each(each),
            is_joined: false,
            is_open: false,
            written,
            next: 0,
            fields: Filling::new(written.len()),
        })
    }

    pub(crate) fn array(
        &mut self,
        span: Span,
        written: Arguments<'src>,
        expected: Option<Ty>,
    ) -> Step
        requires { HasAnyTy self.old.cx expected }
        ensures { Continues self.old.cx self.new.cx result }
    {
        let length = self.cx.leaf(Head::Number(written.len() as u64));
        let (ty, element) = self.array_type(length, expected);

        // The first mustn't decide the expected type, since a later one may weaken it.
        if written.len() > 1
            && self.cx.unknown_kind(element) == Some(types::UnknownKind::Any)
            && matches!(
                written.element(0).kind(),
                syntax::ExprKind::Path(_)
                    | syntax::ExprKind::Closure(_)
                    | syntax::ExprKind::AsyncClosure(_)
                    | syntax::ExprKind::Borrow { .. }
            )
        {
            let (own, open) = self.array_type(length, None);
            return self.elements(span, own, open, true, written);
        }
        self.elements(span, ty, element, expected.is_none(), written)
    }

    fn elements(
        &mut self,
        span: Span,
        ty: Ty,
        element: Ty,
        is_open: bool,
        written: Arguments<'src>,
    ) -> Step
        requires { HasTy self.old.cx ty × HasTy self.old.cx element }
        ensures { Continues self.old.cx self.new.cx result }
    {
        self.next_element(Elements {
            span,
            ty,
            types: ElementTypes::Shared(element),
            is_joined: false,
            is_open,
            written,
            next: 0,
            fields: Filling::new(written.len()),
        })
    }

    fn next_element(&mut self, first: Elements<'src>) -> Step
        requires { HasElements self.old.cx first }
        ensures { Continues self.old.cx self.new.cx result }
    {
        let begun = self.after_literals(first);
        if begun.next >= count_of(begun.written) {
            let kind = ExprKind::Construct(0, begun.fields.run());
            return done(self.cx.add(kind, begun.ty, begun.span));
        }

        let ty = match begun.types {
            ElementTypes::Shared(element) => element,
            ElementTypes::Each(types) => self.cx.type_in(types, begun.next),
        };
        let later = Elements {
            next: begun.next + 1,
            ..begun
        };
        let (source, rest) = (
            element_at(begun.written, begun.next),
            Rest::Element(later, position_of(begun)),
        );
        if begun.is_joined
            || matches!(begun.types, ElementTypes::Shared(_))
                && matches!(self.cx.head(ty), Head::Closure(_))
        {
            return self.expr(source, None, rest);
        }
        if begun.is_open && self.has_weaker_type(ty) {
            return self.expr(source, Some(ty), rest);
        }
        self.coerced(source, ty, rest)
    }

    /// Literals of a known scalar type need no steps.
    fn after_literals(&mut self, mut begun: Elements<'src>) -> Elements<'src>
        requires { HasElements self.old.cx begun }
        ensures { Grows self.old.cx self.new.cx × HasElements self.new.cx result }
    {
        while begun.next < count_of(begun.written) && !begun.is_joined {
            let source = element_at(begun.written, begun.next);
            let syntax::ExprKind::Literal(token) = source.kind() else {
                break;
            };
            let ty = match begun.types {
                ElementTypes::Shared(element) => element,
                ElementTypes::Each(types) => self.cx.type_in(types, begun.next),
            };
            if !matches!(self.cx.head(ty), Head::Scalar(_)) {
                break;
            }
            let literal = self.literal(self.at(source.span()), token, false, Some(ty));
            let field = (position_of(begun), self.coerce(literal, ty));
            begun.fields = self.cx.fill_field(begun.fields, field);
            begun.next += 1;
        }
        begun
    }

    pub(crate) fn after_element(&mut self, begun: Elements<'src>, field: (u32, Expr)) -> Step
        requires { HasElements self.old.cx begun × HasField self.old.cx field }
        ensures { Continues self.old.cx self.new.cx result }
    {
        if let ElementTypes::Shared(element) = begun.types
            && self.may_weaken(begun, element)
        {
            return self.after_weaker_element(begun, element, field);
        }
        let fields = self.cx.fill_field(begun.fields, field);
        self.next_element(Elements { fields, ..begun })
    }

    fn may_weaken(&self, begun: Elements<'src>, element: Ty) -> bool
        requires { HasTy self.now.cx element }
    {
        match self.cx.head(element) {
            Head::Closure(_) => true,
            _ if self.has_weaker_type(element) => begun.is_open && begun.next > 1,
            _ => begun.is_joined,
        }
    }

    /// This one isn't coerced yet, since it may weaken the type of them all.
    fn after_weaker_element(
        &mut self,
        mut begun: Elements<'src>,
        earlier: Ty,
        field: (u32, Expr),
    ) -> Step
        requires {
            HasElements self.old.cx begun × HasTy self.old.cx earlier × HasField self.old.cx field
        }
        ensures { Continues self.old.cx self.new.cx result }
    {
        let mut element = earlier;
        if let Some(weaker) = self.weaker_type(earlier, field.1) {
            begun = self.with_element_type(begun, weaker);
            element = weaker;
        }
        let value = self.coerce(field.1, element);
        let fields = self.cx.fill_field(begun.fields, (field.0, value));
        self.next_element(Elements { fields, ..begun })
    }

    /// Coerces an array's elements so far.
    fn with_element_type(&mut self, begun: Elements<'src>, element: Ty) -> Elements<'src>
        requires { HasElements self.old.cx begun × HasTy self.old.cx element }
        ensures { Grows self.old.cx self.new.cx × HasElements self.new.cx result }
    {
        let earlier = SmallVec::from_slice(self.cx.fields(begun.fields.run()));
        let mut fields = Filling::new(begun.written.len());
        for &(index, value) in earlier.as_slice() {
            let coerced = self.coerce(value, element);
            fields = self.cx.fill_field(fields, (index, coerced));
        }
        let length = self.cx.leaf(Head::Number(begun.written.len() as u64));
        Elements {
            ty: self.cx.make(Head::Array, &[], &[element, length]),
            types: ElementTypes::Shared(element),
            is_joined: matches!(self.cx.head(element), Head::Function { .. }),
            fields,
            ..begun
        }
    }

    pub(crate) fn repeat(
        &mut self,
        span: Span,
        source: syntax::Expr<'src>,
        count: syntax::Expr<'src>,
        expected: Option<Ty>,
    ) -> Step
        requires { HasAnyTy self.old.cx expected }
        ensures { Continues self.old.cx self.new.cx result }
    {
        let length = match self.cx.resolve_length(count) {
            Ok(length) => length,
            Err((place, error)) => {
                return done(self.reject(self.at(place), Error::Unresolved(error)));
            }
        };
        let (ty, element) = self.array_type(length, expected);
        self.coerced(
            source,
            element,
            Rest::Repeated {
                span,
                ty,
                element,
                length,
            },
        )
    }

    pub(crate) fn repeat_after_value(
        &mut self,
        span: Span,
        ty: Ty,
        element: Ty,
        count: Ty,
        value: Expr,
    ) -> Expr
        requires {
            HasTy self.old.cx ty
            × HasTy self.old.cx element
            × HasTy self.old.cx count
            × HasExpr self.old.cx value
        }
        ensures { Builds self.old.cx self.new.cx result }
    {
        if self.cx.head(count) == Head::Number(1) {
            let array = self.construct(span, ty, 0, &[(0, value)]);
            return self.called(span, array);
        }
        let Some(copy) = self.cx.lang(types::LangItem::Copy) else {
            return self.reject(span, Error::MissingLangItem);
        };
        if !self.cx.is_constant(value) {
            self.require_trait(span, copy, &[element]);
        }
        self.cx.add(ExprKind::Repeat(value, count), ty, span)
    }

    /// With the type of its elements.
    fn array_type(&mut self, length: Ty, expected: Option<Ty>) -> (Ty, Ty)
        requires { HasTy self.old.cx length × HasAnyTy self.old.cx expected }
        ensures {
            Grows self.old.cx self.new.cx × HasTy self.new.cx result.0 × HasTy self.new.cx result.1
        }
    {
        self.has_long_array |=
            matches!(self.cx.head(length), Head::Number(it) if it >= limits::MIN_COPIED_ELEMENTS);
        let element = self.fresh();
        let ty = self.cx.make(Head::Array, &[], &[element, length]);
        self.anticipate(ty, expected);
        (ty, element)
    }
}

#[inline]
fn position_of(begun: Elements<'_>) -> u32 {
    checked::to_u32(begun.next)
}

#[inline]
fn count_of(written: Arguments<'_>) -> usize
    ensures { result ≡ count_of (many_of Sort.expr written) }
{
    written.len()
}

#[inline]
fn element_at(written: Arguments<'_>, index: usize) -> syntax::Expr<'_>
    requires { index < count_of (many_of Sort.expr written) }
{
    written.element(index)
}
