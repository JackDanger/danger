// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Patterns, with default binding modes.

mod bindings;
mod fields;
mod slices;
mod steps;

ghost {
  from Rattle.typeck.specs.Ids use
    Grows, HasAnyTy, HasError, HasExpr, HasField, HasPattern, HasPatternKind, HasTy, HasTys
};
ghost { from Rattle.typeck.specs.Patterns use HasAlternatives, HasStep, HasTest };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Quantifiers use All };

use super::Checker;
use super::pins::is_shared_pin;
use crate::tree::Filling;
use crate::{Declaration, Error, Expr, ExprKind, Feature, Pattern, PatternKind, Run};
use base::{SmallVec, Span, checked};
use resolve::Value;
use steps::Step;
pub(crate) use steps::Waiting;
use syntax::{List, Literal};
use types::{Access, Form, Head, Ty, Variance, Variant};
use walk::Preorder;

type Source<'src> = syntax::Pattern<'src>;

/// What a pattern is matched against.
#[derive(Clone, Copy)]
pub(crate) struct Subject {
    ty: Ty,
    /// How a plain name binds, once the pattern has gone through a reference.
    by: Option<Access>,
    /// Whether that is by `&pin const`.
    is_shared_pin: bool,
    /// Whether it is what the slice `ty` points to. That has no type of its own.
    is_unsized: bool,
    /// Whether the scrutinee itself is that, and no `&` has led to it.
    is_written_unsized: bool,
    /// Whether a written `&` has led to it.
    is_pointee: bool,
    /// Whether it is a part of a value whose type is an error, and so may be behind a reference.
    follows_error: bool,
    /// Where this pattern's names start, among those in scope.
    first_name: usize,
    /// Where those of an earlier alternative start, which this one has to bind again.
    repeats: Option<usize>,
}

/// A pattern that looks at the value.
#[derive(Clone, Copy)]
pub(crate) struct Test<'src> {
    source: Source<'src>,
    subject: Subject,
    /// The types of the references that led to the subject, outermost first.
    references: Run,
}

/// An or-pattern, after its first alternative.
#[derive(Clone, Copy)]
pub(crate) struct Alternatives<'src> {
    span: Span,
    written: List<'src, Source<'src>>,
    next: usize,
    subject: Subject,
    first_name: usize,
    variable_count: usize,
    filled: Filling,
}

impl Subject {
    fn new(ty: Ty, first_name: usize) -> Self
        ensures { result.ty ≡ ty }
    {
        Subject {
            ty,
            by: None,
            is_shared_pin: false,
            is_unsized: false,
            is_written_unsized: false,
            is_pointee: false,
            follows_error: false,
            first_name,
            repeats: None,
        }
    }

    fn part(self, ty: Ty) -> Self
        ensures { result.ty ≡ ty }
    {
        Subject {
            ty,
            is_unsized: false,
            is_written_unsized: false,
            ..self
        }
    }

    /// A field is pinned only if it is marked `pin`.
    fn field(self, ty: Ty, variant: &Variant, index: u32) -> Self
        ensures { result.ty ≡ ty }
    {
        match (variant.fields().get(index as usize), self.by) {
            (Some(field), _) if field.is_pinned() => self.part(ty),
            (_, Some(Access::Pinned)) => self.through(Access::Unique).part(ty),
            (_, Some(access)) => self.through(access).part(ty),
            (_, None) => self.part(ty),
        }
    }

    /// For a pattern that goes through a reference without a `&`.
    fn through(self, access: Access) -> Self
        ensures { result.ty ≡ self.ty }
    {
        let by = match self.by {
            Some(Access::Shared) => Access::Shared,
            _ => access,
        };
        Subject {
            by: Some(by),
            is_shared_pin: false,
            ..self
        }
    }
}

impl<'src> Checker<'src> {
    /// Checks a pattern, and brings its names into scope.
    pub(super) fn bind(&mut self, source: Source<'src>, ty: Ty) -> Pattern
        requires { HasTy self.old.cx ty }
        ensures { Grows self.old.cx self.new.cx × HasPattern self.new.cx result }
    {
        self.bind_after(source, ty, self.cx.names().len())
    }

    /// The same, where the names from `first_name` on may not be bound again.
    pub(super) fn bind_after(&mut self, source: Source<'src>, ty: Ty, first_name: usize) -> Pattern
        requires { HasTy self.old.cx ty }
        ensures { Grows self.old.cx self.new.cx × HasPattern self.new.cx result }
    {
        self.whole_pattern(source, Subject::new(ty, first_name))
    }

    fn pattern(&mut self, source: Source<'src>, subject: Subject) -> Step<'src>
        requires { HasTy self.old.cx subject.ty }
        ensures { Grows self.old.cx self.new.cx × HasStep self.new.cx result }
    {
        match self.plain_pattern(source, subject) {
            Some(pattern) => Step::Done(pattern),
            None => Step::Compound(source, subject),
        }
    }

    /// Most patterns are a name or `_`, and take no steps.
    fn plain_pattern(&mut self, source: Source<'src>, subject: Subject) -> Option<Pattern>
        requires { HasTy self.old.cx subject.ty }
        ensures { Grows self.old.cx self.new.cx × IfSome result (HasPattern self.new.cx) }
    {
        use syntax::PatternKind as Kind;

        let span = self.at(source.span());
        if subject.is_unsized
            && !matches!(source.kind(), Kind::Wildcard | Kind::Or(_) | Kind::Slice(_))
        {
            return Some(self.whole_slice_pattern(source, subject));
        }
        if let Some(binder) = self.as_binding(source) {
            return Some(self.binding(binder, None, subject));
        }
        match source.kind() {
            Kind::Wildcard => Some(self.cx.add_pattern(PatternKind::Wild, subject.ty, span)),
            _ => None,
        }
    }

    fn compound_pattern(&mut self, source: Source<'src>, subject: Subject) -> Step<'src>
        requires { HasTy self.old.cx subject.ty }
        ensures { Grows self.old.cx self.new.cx × HasStep self.new.cx result }
    {
        use syntax::PatternKind as Kind;

        let span = self.at(source.span());
        match source.kind() {
            Kind::At { binding, pattern } => self.inner_pattern(
                pattern,
                subject,
                Waiting::Bound(span, binding, subject),
            ),
            Kind::Or(alternatives) => self.alternatives(span, alternatives, subject),
            Kind::Reference { is_mutable, target } => self.reference_pattern(
                span, is_mutable, target, subject,
            ),
            // A string is a reference already, so it goes through no other.
            Kind::Literal {
                is_negative: false,
                literal,
            } if let Ok(Literal::String(_) | Literal::RawString(_)) = literal.value() => {
                let value = self.literal(span, literal, false, None);
                let kind = self.equal_to(value, subject);
                Step::Done(self.cx.add_pattern(kind, subject.ty, span))
            }
            Kind::Literal {
                is_negative: false,
                literal,
            } if let Ok(
                text @ (Literal::ByteString(_) | Literal::RawByteString(_)),
            ) = literal.value() => Step::Done(self.byte_string_pattern(span, text, subject.ty)),
            Kind::Literal { literal, .. }
                if let Ok(Literal::CString(_) | Literal::RawCString(_)) = literal.value() =>
                Step::Done(self.reject_pattern(span, Error::CStringPattern)),
            _ => self.test(source, subject),
        }
    }

    fn reference_pattern(
        &mut self,
        span: Span,
        is_mutable: bool,
        target: Source<'src>,
        subject: Subject,
    ) -> Step<'src>
        requires { HasTy self.old.cx subject.ty }
        ensures { Grows self.old.cx self.new.cx × HasStep self.new.cx result }
    {
        if subject.by.is_some() && !self.cx.settings().resetting_patterns {
            self.report(span, Error::ModifierBehindReference);
        }
        let access = if is_mutable {
            Access::Unique
        } else {
            Access::Shared
        };
        if matches!(self.slice_of(subject.ty), Some((found, _)) if found == access) {
            let elements = Subject {
                by: None,
                is_unsized: true,
                is_pointee: true,
                ..subject
            };
            return self.pattern(target, elements);
        }

        let ty = self.fresh();
        let reference = self.cx.reference(access, ty);
        self.expect(span, reference, subject.ty);
        let pointee = Subject {
            ty,
            by: None,
            is_pointee: true,
            ..subject
        };
        self.inner_pattern(target, pointee, Waiting::Pointee(span, subject.ty))
    }

    #[inline]
    fn behind(&mut self, reference: Subject, can_wait: bool) -> Option<Subject>
        requires { HasTy self.old.cx reference.ty }
        ensures { Grows self.old.cx self.new.cx × IfSome result (λ it. HasTy self.new.cx it.ty) }
    {
        if can_wait && matches!(self.head_so_far(reference.ty), Head::Unknown(_)) {
            return None;
        }
        if let Some((access, pointee)) = self.as_reference(reference.ty) {
            return Some(reference.through(access).part(pointee));
        }
        let pinned = self.as_shared_pin(reference.ty)?;
        Some(Subject {
            is_shared_pin: true,
            ..reference.through(Access::Shared).part(pinned)
        })
    }

    /// Looks through any references first.
    fn test(&mut self, source: Source<'src>, mut subject: Subject) -> Step<'src>
        requires { HasTy self.old.cx subject.ty }
        ensures { Grows self.old.cx self.new.cx × HasStep self.new.cx result }
    {
        use syntax::PatternKind as Kind;

        let can_wait = matches!(source.kind(), Kind::Literal { .. } | Kind::Range { .. });
        let mut references = Filling::new(1);
        'references: while let Some(pointee) = self.behind(subject, can_wait) {
            references = self.cx.fill_type(references, subject.ty);
            subject = pointee;
        }

        let follows_error = subject.follows_error
            || matches!(self.cx.head(subject.ty), Head::Error);
        let test = Test {
            source,
            subject: Subject {
                follows_error,
                ..subject
            },
            references: references.run(),
        };
        match source.kind() {
            Kind::Tuple(fields) => self.tuple_pattern(test, fields),
            Kind::Variant { path, fields } => self.positional_pattern(test, path, fields),
            Kind::Struct {
                path,
                fields,
                has_rest,
            } => self.struct_pattern(test, path, fields, has_rest),
            Kind::Range {
                start: Some(start),
                end,
                is_inclusive,
            } if end.is_some() || !is_inclusive => self.inner_pattern(
                start,
                subject,
                Waiting::RangeStart(test, end, is_inclusive),
            ),
            Kind::Range {
                start: None,
                end: Some(end),
                is_inclusive,
            } => self.inner_pattern(end, subject, Waiting::RangeEnd(test, None, is_inclusive)),
            Kind::Literal {
                is_negative,
                literal,
            } => {
                let span = self.at(source.span());
                let value = self.literal(span, literal, is_negative, Some(subject.ty));
                let kind = self.equal_to(value, subject);
                Step::Done(self.accept_test(test, kind, None))
            }
            Kind::Path(path) => Step::Done(self.path_pattern(test, path)),
            Kind::Slice(elements) if let Some((access, element)) = self.slice_of(subject.ty) =>
                self.slice_pattern(test, elements, access, element),
            Kind::Slice(elements) => self.array_pattern(test, elements),
            _ => Step::Done(self.reject_test(test, Error::WrongConstructor)),
        }
    }

    fn after_range(
        &mut self,
        test: Test<'src>,
        low: Option<Pattern>,
        high: Option<Pattern>,
        is_inclusive: bool,
    ) -> Pattern
        requires {
            HasTest self.old.cx test
            × IfSome low (HasPattern self.old.cx)
            × IfSome high (HasPattern self.old.cx)
        }
        ensures { Grows self.old.cx self.new.cx × HasPattern self.new.cx result }
    {
        let (from, to) = (self.constant_in(low), self.constant_in(high));
        if from.is_some() == low.is_some() && to.is_some() == high.is_some() {
            self.accept_test(test, PatternKind::Between(from, to, is_inclusive), None)
        } else {
            self.reject_test(test, Error::WrongConstructor)
        }
    }

    fn constant_in(&self, pattern: Option<Pattern>) -> Option<Expr>
        requires { IfSome pattern (HasPattern self.now.cx) }
        ensures { IfSome result (HasExpr self.now.cx) }
    {
        match self.cx.pattern_kind(pattern?) {
            PatternKind::Equal(value) => Some(value),
            _ => None,
        }
    }

    /// `path` is the type that the pattern's path names, if it has one.
    fn accept_test(&mut self, test: Test<'src>, kind: PatternKind, path: Option<Ty>) -> Pattern
        requires {
            HasTest self.old.cx test × HasPatternKind self.old.cx kind × HasAnyTy self.old.cx path
        }
        ensures { Grows self.old.cx self.new.cx × HasPattern self.new.cx result }
    {
        let pattern = self
            .cx
            .add_pattern(kind, test.subject.ty, self.at(test.source.span()));
        if let Some(written) = path
            && self.cx.names_lifetime_or_level(written)
        {
            self.cx
                .set_written_type(pattern, Variance::Covariant, written);
            self.annotate_variables(pattern, written);
        }
        self.end_test(test, pattern)
    }

    fn reject_test(&mut self, test: Test<'src>, error: Error) -> Pattern
        requires { HasTest self.old.cx test × HasError self.old.cx error }
        ensures { Grows self.old.cx self.new.cx × HasPattern self.new.cx result }
    {
        self.report(self.at(test.source.span()), error);
        self.skip_test(test)
    }

    /// For `()`, or once an error has been reported.
    fn skip_test(&mut self, test: Test<'src>) -> Pattern
        requires { HasTest self.old.cx test }
        ensures { Grows self.old.cx self.new.cx × HasPattern self.new.cx result }
    {
        let pattern = self.recover(test.source, test.subject);
        self.end_test(test, pattern)
    }

    fn end_test(&mut self, test: Test<'src>, mut pattern: Pattern) -> Pattern
        requires { HasTest self.old.cx test × HasPattern self.old.cx pattern }
        ensures { Grows self.old.cx self.new.cx × HasPattern self.new.cx result }
    {
        let references = SmallVec::from_slice(self.cx.types(test.references));
        'references: for &reference in references.as_slice().iter().rev() {
            let span = self.at(test.source.span());
            pattern = self.pointing_to(span, reference, pattern);
        }
        pattern
    }

    fn pointing_to(&mut self, span: Span, ty: Ty, pointee: Pattern) -> Pattern
        requires { HasTy self.old.cx ty × HasPattern self.old.cx pointee }
        ensures { Grows self.old.cx self.new.cx × HasPattern self.new.cx result }
    {
        let kind = PatternKind::Deref(pointee);
        let Some(reference) = self.as_pin_ref(ty) else {
            return self.cx.add_pattern(kind, ty, span);
        };
        let inner = self.cx.add_pattern(kind, reference, span);
        let fields = self.cx.add_subpatterns(&[(0, inner)]);
        self.cx
            .add_pattern(PatternKind::Construct(0, fields), ty, span)
    }

    fn reject_pattern(&mut self, span: Span, error: Error) -> Pattern
        requires { HasError self.old.cx error }
        ensures { Grows self.old.cx self.new.cx × HasPattern self.new.cx result }
    {
        self.report(span, error);
        let ty = self.error_type();
        self.cx.add_pattern(PatternKind::Wild, ty, span)
    }

    // Alternatives

    fn alternatives(
        &mut self,
        span: Span,
        written: List<'src, Source<'src>>,
        subject: Subject,
    ) -> Step<'src>
        requires { HasTy self.old.cx subject.ty }
        ensures { Grows self.old.cx self.new.cx × HasStep self.new.cx result }
    {
        let Some(first) = written.get(0) else {
            self.cx.note_flaw();
            let run = self.cx.add_subpatterns(&[]);
            return Step::Done(self.cx.add_pattern(PatternKind::Or(run), subject.ty, span));
        };
        let waiting = Waiting::FirstAlternative {
            span,
            written,
            subject,
            first_name: self.cx.names().len(),
        };
        self.inner_pattern(first, subject, waiting)
    }

    fn after_first_alternative(
        &mut self,
        span: Span,
        written: List<'src, Source<'src>>,
        subject: Subject,
        first_name: usize,
        first: Pattern,
    ) -> Step<'src>
        requires { HasTy self.old.cx subject.ty × HasPattern self.old.cx first }
        ensures { Grows self.old.cx self.new.cx × HasStep self.new.cx result }
    {
        let end = self.cx.names().len();
        let filled = self
            .cx
            .fill_subpattern(Filling::new(written.len()), (0, first));
        self.next_alternative(Alternatives {
            span,
            written,
            next: 1,
            subject: Subject {
                first_name: end,
                repeats: Some(first_name),
                ..subject
            },
            first_name,
            variable_count: self.cx.variables().len(),
            filled,
        })
    }

    fn next_alternative(&mut self, mut alternatives: Alternatives<'src>) -> Step<'src>
        requires { HasAlternatives self.old.cx alternatives }
        ensures { Grows self.old.cx self.new.cx × HasStep self.new.cx result }
    {
        let (index, subject) = (alternatives.next, alternatives.subject);
        if index >= alternatives.written.len() {
            let kind = PatternKind::Or(alternatives.filled.run());
            return Step::Done(self.cx.add_pattern(kind, subject.ty, alternatives.span));
        }
        alternatives.next += 1;
        self.inner_pattern(
            alternatives.written.element(index),
            subject,
            Waiting::LaterAlternative(alternatives, checked::to_u32(index)),
        )
    }

    fn after_later_alternative(
        &mut self,
        mut alternatives: Alternatives<'src>,
        index: u32,
        alternative: Pattern,
    ) -> Step<'src>
        requires { HasAlternatives self.old.cx alternatives × HasPattern self.old.cx alternative }
        ensures { Grows self.old.cx self.new.cx × HasStep self.new.cx result }
    {
        let (start, end) = (alternatives.first_name, alternatives.subject.first_name);
        if self.cx.names().len().checked_sub(end) != end.checked_sub(start)
            || self.cx.variables().len() != alternatives.variable_count
        {
            self.report(
                self.cx.pattern_span(alternative),
                Error::InconsistentBindings,
            );
        }
        self.cx.truncate_names(end);
        alternatives.filled = self
            .cx
            .fill_subpattern(alternatives.filled, (index, alternative));
        self.next_alternative(alternatives)
    }

    // Constants and constructors

    /// A constant that is a reference is compared with the subject's own.
    fn constant_pattern(&mut self, test: Test<'src>, value: Expr) -> Pattern
        requires { HasTest self.old.cx test × HasExpr self.old.cx value }
        ensures { Grows self.old.cx self.new.cx × HasPattern self.new.cx result }
    {
        let (span, ty) = (self.cx.span(value), self.cx.ty(value));
        if matches!(self.cx.head(ty), Head::Reference(_))
            && let &[outermost, ..] = self.cx.types(test.references)
        {
            self.expect(span, ty, outermost);
            return self
                .cx
                .add_pattern(PatternKind::Equal(value), outermost, span);
        }
        let kind = self.equal_to(value, test.subject);
        self.accept_test(test, kind, None)
    }

    fn equal_to(&mut self, value: Expr, subject: Subject) -> PatternKind
        requires { HasExpr self.old.cx value × HasTy self.old.cx subject.ty }
        ensures { (self.new.cx ≡ self.old.cx) × HasPatternKind self.new.cx result }
    {
        self.expect(self.cx.span(value), self.cx.ty(value), subject.ty);
        PatternKind::Equal(value)
    }

    fn path_pattern(&mut self, test: Test<'src>, path: syntax::Path<'src>) -> Pattern
        requires { HasTest self.old.cx test }
        ensures { Grows self.old.cx self.new.cx × HasPattern self.new.cx result }
    {
        let span = self.at(test.source.span());
        match self.resolve_value(path) {
            Some(Value::Item(id, arguments)) => {
                if self.cx.item(id).constant().is_none() {
                    return self.reject_test(test, Error::WrongConstructor);
                }
                let value = self.item(span, id, arguments.as_slice());
                self.constant_pattern(test, value)
            }
            Some(Value::Constructor(ty, variant)) if self.has_form(ty, variant, Form::Unit) => {
                self.expect(span, ty, test.subject.ty);
                let kind = PatternKind::Construct(variant, self.cx.add_subpatterns(&[]));
                self.accept_test(test, kind, Some(ty))
            }
            Some(Value::Constructor(..) | Value::ConstParameter(_)) => self.reject_test(
                test,
                Error::WrongConstructor,
            ),
            None => self.skip_test(test),
        }
    }

    // Patterns that the checker makes up

    /// A pattern that binds a variable with no name, and that variable.
    pub(super) fn unnamed(&mut self, span: Span, ty: Ty, is_mutable: bool) -> (Pattern, Expr)
        requires { HasTy self.old.cx ty }
        ensures {
            Grows self.old.cx self.new.cx
            × HasPattern self.new.cx result.0
            × HasExpr self.new.cx result.1
        }
    {
        let variable = self
            .cx
            .add_variable(Declaration::new(Span::new(0, 0), ty, is_mutable, false));
        let pattern = self
            .cx
            .add_pattern(PatternKind::Binding(variable, None, None), ty, span);
        (pattern, self.cx.add(ExprKind::Variable(variable), ty, span))
    }

    /// A pattern that binds each field to a variable with no name, and those variables.
    pub(super) fn match_variant(
        &mut self,
        span: Span,
        ty: Ty,
        variant: u32,
        types: &[Ty],
    ) -> (Pattern, SmallVec<(u32, Expr)>)
        requires { HasTy self.old.cx ty × HasTys self.old.cx types.now }
        ensures {
            Grows self.old.cx self.new.cx
            × HasPattern self.new.cx result.0
            × All (HasField self.new.cx) result.1
            × (length result.1 ≡ length types.now)
        }
    {
        let (mut patterns, mut values) = (SmallVec::new(), SmallVec::new());
        for index in 0..types.len() {
            let (pattern, value) = self.unnamed(span, types[index], false);
            patterns.push((checked::to_u32(index), pattern));
            values.push((checked::to_u32(index), value));
        }

        let written = self.cx.add_subpatterns(patterns.as_slice());
        let run = self.nest_subpatterns(span, ty, written);
        (
            self.cx
                .add_pattern(PatternKind::Construct(variant, run), ty, span),
            values,
        )
    }
}

pub(super) fn has_ref(source: Source) -> bool {
    let mut walk = Preorder::new(source);
    while let Some(part) = walk.next() {
        if let syntax::PatternKind::Binding {
            by_reference: true,
            ..
        } = part.kind()
        {
            return true;
        }
        walk.enter(subpatterns(part).as_slice());
    }
    false
}

fn subpatterns<'src>(source: Source<'src>) -> SmallVec<Source<'src>> {
    use syntax::PatternKind as Kind;

    let mut found = SmallVec::new();
    match source.kind() {
        Kind::At { binding, pattern } => found.extend_from_slice(&[binding, pattern]),
        Kind::Reference { target, .. } => found.push(target),
        Kind::Tuple(list)
        | Kind::Slice(list)
        | Kind::Or(list)
        | Kind::Variant { fields: list, .. } => {
            for index in 0..list.len() {
                found.push(list.element(index));
            }
        }
        Kind::Struct { fields, .. } => {
            for index in 0..fields.len() {
                found.push(fields.element(index).pattern());
            }
        }
        _ => {}
    }
    found
}
