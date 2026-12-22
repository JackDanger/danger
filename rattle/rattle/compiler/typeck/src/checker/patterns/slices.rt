// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Patterns for the elements of a slice or an array.
//!
//! No type is unsized, so a slice's are matched against the `&[T]` or the `&mut [T]` itself.

ghost { from Rattle.typeck.specs.Ids use Grows, HasError, HasPattern, HasTy, Makes };
ghost { from Rattle.typeck.specs.Patterns use HasElements, HasStep, HasTest };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Results use IfErr, IfOk };

use super::fields::Whole;
use super::steps::{Step, Waiting};
use super::{Source, Subject, Test};
use crate::checker::Checker;
use crate::node::{ARRAY_REST, element_number};
use crate::tree::Filling;
use crate::{Error, ExprKind, Feature, Pattern, PatternKind};
use base::{SmallVec, Span, checked};
use syntax::{List, PatternKind as Kind, escapes};
use types::{Access, Head, IntTy, LangItem, Scalar, Ty, UnknownKind};

#[derive(Clone, Copy)]
pub(crate) struct Elements<'src> {
    slice: Test<'src>,
    element: Ty,
    /// An array's.
    length: Option<usize>,
    written: List<'src, Source<'src>>,
    next: usize,
    rest: Option<u32>,
    pub(super) filled: Filling,
}

impl Elements<'_> {
    fn rest_length(&self) -> Option<usize> {
        Some(
            self.length?
                .saturating_sub(self.written.len().saturating_sub(1)),
        )
    }
}

impl<'src> Checker<'src> {
    /// Checks a pattern, and brings its names into scope.
    pub(crate) fn bind_scrutinee(
        &mut self,
        source: Source<'src>,
        ty: Ty,
        is_unsized: bool,
    ) -> Pattern
        requires { HasTy self.old.cx ty }
        ensures { Grows self.old.cx self.new.cx × HasPattern self.new.cx result }
    {
        let subject = Subject {
            is_unsized,
            is_written_unsized: is_unsized,
            ..Subject::new(ty, self.cx.names().len())
        };
        self.whole_pattern(source, subject)
    }

    pub(crate) fn slice_of(&mut self, ty: Ty) -> Option<(Access, Ty)>
        requires { HasTy self.old.cx ty }
        ensures { Grows self.old.cx self.new.cx × IfSome result (λ it. HasTy self.new.cx it.1) }
    {
        self.head(ty);
        self.cx.as_slice(ty)
    }

    pub(super) fn slice_pattern(
        &mut self,
        test: Test<'src>,
        written: List<'src, Source<'src>>,
        access: Access,
        element: Ty,
    ) -> Step<'src>
        requires { HasTest self.old.cx test × HasTy self.old.cx element }
        ensures { Grows self.old.cx self.new.cx × HasStep self.new.cx result }
    {
        let subject = if test.subject.is_unsized {
            test.subject
        } else {
            test.subject.through(access)
        };
        self.next_element_pattern(Elements {
            slice: Test { subject, ..test },
            element,
            length: None,
            written,
            next: 0,
            rest: None,
            filled: Filling::new(written.len()),
        })
    }

    pub(super) fn next_element_pattern(&mut self, mut elements: Elements<'src>) -> Step<'src>
        requires { HasElements self.old.cx elements }
        ensures { Grows self.old.cx self.new.cx × HasStep self.new.cx result }
    {
        let slice = elements.slice.subject;
        let element = slice.part(elements.element);
        for index in elements.next..elements.written.len() {
            let (position, source) = (
                self.position_of(elements, index),
                elements.written.element(index),
            );
            let part = if elements.rest.is_none() && is_rest(source) {
                elements.rest = Some(position);
                self.rest_pattern(source, slice, element.ty, elements.rest_length())
            } else if let Some(plain) = self.plain_pattern(source, element) {
                plain
            } else {
                elements.next = index + 1;
                return self.inner_compound(source, element, Waiting::Element(elements, position));
            };
            elements.filled = self.cx.fill_subpattern(elements.filled, (position, part));
        }

        let kind = match self.cx.head(slice.ty) {
            Head::Array => PatternKind::Construct(0, elements.filled.run()),
            _ => PatternKind::Slice(
                elements.filled.run(),
                elements.rest,
                slice.is_written_unsized,
            ),
        };
        Step::Done(self.accept_test(elements.slice, kind, None))
    }

    /// A slice's patterns are numbered as they are written, and an array's by their elements.
    fn position_of(&self, elements: Elements<'src>, index: usize) -> u32 {
        let Some(length) = elements.length else {
            return checked::to_u32(index);
        };
        let left = elements.written.len().saturating_sub(index);
        match elements.written.get(index) {
            _ if elements.rest.is_some() => element_number(length.saturating_sub(left), length),
            Some(source) if is_rest(source) => ARRAY_REST,
            _ => element_number(index, length),
        }
    }

    pub(super) fn array_pattern(
        &mut self,
        test: Test<'src>,
        written: List<'src, Source<'src>>,
    ) -> Step<'src>
        requires { HasTest self.old.cx test }
        ensures { Grows self.old.cx self.new.cx × HasStep self.new.cx result }
    {
        let ty = test.subject.ty;
        if self.cx.has_error(ty) {
            return Step::Done(self.skip_test(test));
        }
        self.infer_length(ty, written);
        match self.matched_array(ty, written) {
            Ok((element, length))
                if names_rest(written) && written.len() <= length.saturating_add(1) =>
                self.next_element_pattern(Elements {
                    slice: test,
                    element,
                    length: Some(length),
                    written,
                    next: 0,
                    rest: None,
                    filled: Filling::new(written.len()),
                }),
            Ok((element, length)) => self.positional_fields(
                test,
                Whole::ArrayOf(element),
                written,
                length,
            ),
            Err(error) => Step::Done(self.reject_test(test, error)),
        }
    }

    /// With no `..`, the pattern says how long the array is.
    fn infer_length(&mut self, ty: Ty, written: List<'src, Source<'src>>)
        requires { HasTy self.old.cx ty }
        ensures { Grows self.old.cx self.new.cx }
    {
        if first_rest(written).is_none() && self.cx.has_unknown(ty) {
            let element = self.fresh();
            let array = self.array_of(element, written.len());
            if self.cx.may_unify(ty, array) {
                self.cx.unify(ty, array);
            }
        }
    }

    pub(crate) fn array_of(&mut self, element: Ty, length: usize) -> Ty
        requires { HasTy self.old.cx element }
        ensures { Makes self.old.cx self.new.cx result }
    {
        let number = self.cx.leaf(Head::Number(length as u64));
        self.cx.make(Head::Array, &[], &[element, number])
    }

    /// Its element and its length. Only an array whose length is known can be matched.
    fn matched_array(&self, ty: Ty, written: List<'src, Source<'src>>) -> Result<(Ty, usize), Error>
        requires { HasTy self.now.cx ty }
        ensures { IfOk result (λ it. HasTy self.now.cx it.0) × IfErr result (HasError self.now.cx) }
    {
        if self.cx.unknown_kind(ty) == Some(UnknownKind::Any) {
            return Err(Error::AnnotationNeeded);
        }
        let Some((element, count)) = self.cx.as_array(ty) else {
            return Err(Error::HasNoElements(ty));
        };

        match self.cx.head(count) {
            Head::Number(length) => Ok((element, length as usize)),
            _ => Err(Error::Unsupported(Feature::UnknownLengthPattern)),
        }
    }

    /// `b"ab"` is `&[b'a', b'b']`.
    pub(super) fn byte_string_pattern(
        &mut self,
        span: Span,
        text: syntax::Literal<'_>,
        ty: Ty,
    ) -> Pattern
        requires { HasTy self.old.cx ty }
        ensures { Grows self.old.cx self.new.cx × HasPattern self.new.cx result }
    {
        let Some(bytes) = escapes::bytes_of(text) else {
            return self.reject_pattern(
                span,
                Error::InvalidLiteral(syntax::LiteralError::InvalidByte),
            );
        };
        let byte_ty = self.scalar(Scalar::Int(IntTy::U8));
        let mut elements = SmallVec::new();
        for &byte in &bytes {
            let value = self.cx.add(ExprKind::Constant(byte as u64), byte_ty, span);
            let element = self
                .cx
                .add_pattern(PatternKind::Equal(value), byte_ty, span);
            elements.push((checked::to_u32(elements.len()), element));
        }
        let parts = self.cx.add_subpatterns(elements.as_slice());

        if let Some((Access::Shared, element)) = self.slice_of(ty) {
            self.expect(span, byte_ty, element);
            return self
                .cx
                .add_pattern(PatternKind::Slice(parts, None, false), ty, span);
        }
        let array_ty = self.array_of(byte_ty, bytes.len());
        let reference_ty = self.cx.reference(Access::Shared, array_ty);
        self.expect(span, reference_ty, ty);
        let array = self
            .cx
            .add_pattern(PatternKind::Construct(0, parts), array_ty, span);
        self.cx.add_pattern(PatternKind::Deref(array), ty, span)
    }

    /// For a slice's elements, `ref all` is `[ref all @ ..]`.
    pub(super) fn whole_slice_pattern(&mut self, source: Source<'src>, slice: Subject) -> Pattern
        requires { HasTy self.old.cx slice.ty }
        ensures { Grows self.old.cx self.new.cx × HasPattern self.new.cx result }
    {
        let span = self.at(source.span());
        if self.as_binding(source).is_some()
            && let Some((_, element)) = self.slice_of(slice.ty)
        {
            let all = self.rest_pattern(source, slice, element, None);
            let parts = self.cx.add_subpatterns(&[(0, all)]);
            let kind = PatternKind::Slice(parts, Some(0), slice.is_written_unsized);
            return self.cx.add_pattern(kind, slice.ty, span);
        }
        self.report(span, Error::UnsizedPattern);
        self.recover(source, slice)
    }

    /// `..`, `name @ ..` or just the name.
    fn rest_pattern(
        &mut self,
        source: Source<'src>,
        slice: Subject,
        element: Ty,
        length: Option<usize>,
    ) -> Pattern
        requires { HasTy self.old.cx slice.ty × HasTy self.old.cx element }
        ensures { Grows self.old.cx self.new.cx × HasPattern self.new.cx result }
    {
        let span = self.at(source.span());
        let binding = match source.kind() {
            Kind::Rest => return self.cx.add_pattern(PatternKind::Wild, slice.ty, span),
            Kind::At { binding, .. } => binding,
            _ => source,
        };
        let Some(binder) = self.as_binding(binding) else {
            return self.reject_pattern(span, Error::WrongConstructor);
        };

        if let Some(count) = length {
            let ty = self.array_of(element, count);
            return self.binding(binder, None, slice.part(ty));
        }

        let kind = match binder.mode(slice) {
            Some(Access::Shared) => LangItem::RefSlice,
            Some(Access::Unique) => LangItem::MutSlice,
            _ => {
                self.report(span, Error::UnsizedPattern);
                return self.recover(source, slice);
            }
        };
        match self.wide_type(kind, element) {
            Some(ty) => self.typed_binding(binder, ty, None, slice),
            None => self.reject_pattern(span, Error::MissingLangItem),
        }
    }
}

fn first_rest<'src>(written: List<'src, Source<'src>>) -> Option<Source<'src>> {
    for index in 0..written.len() {
        if is_rest(written.element(index)) {
            return Some(written.element(index));
        }
    }
    None
}

fn names_rest<'src>(written: List<'src, Source<'src>>) -> bool {
    matches!(first_rest(written), Some(rest) if !matches!(rest.kind(), Kind::Rest))
}

fn is_rest(source: Source<'_>) -> bool {
    match source.kind() {
        Kind::At { pattern, .. } => matches!(pattern.kind(), Kind::Rest),
        kind => matches!(kind, Kind::Rest),
    }
}
