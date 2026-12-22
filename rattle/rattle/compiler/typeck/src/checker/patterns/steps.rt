// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Checking nested patterns without recursion, in the same way as expressions.

ghost { from Rattle.typeck.specs.Ids use Grows, HasPattern, HasTy };
ghost { from Rattle.typeck.specs.Patterns use HasStep, HasWaitingPattern };

use super::fields::{Named, Positional};
use super::slices::Elements;
use super::{Alternatives, Source, Subject, Test};
use crate::checker::Checker;
use crate::{Pattern, PatternKind};
use base::Span;
use syntax::List;
use types::Ty;

#[derive(Clone, Copy)]
pub(super) enum Step<'src> {
    /// A pattern to check, which isn't plain.
    Compound(Source<'src>, Subject),
    /// The innermost pattern that waits can go on.
    Done(Pattern),
}

/// What a pattern waits for. A `u32` is the position of that subpattern.
#[derive(Clone, Copy)]
pub(crate) enum Waiting<'src> {
    /// What comes after this binding's `@`.
    Bound(Span, Source<'src>, Subject),
    /// What is behind a reference of this type.
    Pointee(Span, Ty),
    /// It has the end, and whether that is included.
    RangeStart(Test<'src>, Option<Source<'src>>, bool),
    /// It has the checked start.
    RangeEnd(Test<'src>, Option<Pattern>, bool),
    FirstAlternative {
        span: Span,
        written: List<'src, Source<'src>>,
        subject: Subject,
        first_name: usize,
    },
    LaterAlternative(Alternatives<'src>, u32),
    PositionalField(Positional<'src>, u32),
    NamedField(Named<'src>, u32),
    Element(Elements<'src>, u32),
}

impl<'src> Checker<'src> {
    pub(super) fn whole_pattern(&mut self, source: Source<'src>, subject: Subject) -> Pattern
        requires { HasTy self.old.cx subject.ty }
        ensures { Grows self.old.cx self.new.cx × HasPattern self.new.cx result }
    {
        if let Some(plain) = self.plain_pattern(source, subject) {
            return plain;
        }
        let mut step = Step::Compound(source, subject);
        'steps: loop {
            step = match step {
                Step::Compound(inner, part) => self.compound_pattern(inner, part),
                Step::Done(pattern) => match self.cx.pop_waiting_pattern() {
                    Some(waiting) => self.resume_pattern(&waiting, pattern),
                    None => return pattern,
                },
            };
        }
    }

    #[inline(always)]
    pub(super) fn inner_pattern(
        &mut self,
        source: Source<'src>,
        subject: Subject,
        outer: Waiting<'src>,
    ) -> Step<'src>
        requires { HasTy self.old.cx subject.ty × HasWaitingPattern self.old.cx outer }
        ensures { Grows self.old.cx self.new.cx × HasStep self.new.cx result }
    {
        self.cx.push_waiting_pattern(outer);
        self.pattern(source, subject)
    }

    #[inline(always)]
    pub(super) fn inner_compound(
        &mut self,
        source: Source<'src>,
        subject: Subject,
        outer: Waiting<'src>,
    ) -> Step<'src>
        requires { HasTy self.old.cx subject.ty × HasWaitingPattern self.old.cx outer }
        ensures { Grows self.old.cx self.new.cx × HasStep self.new.cx result }
    {
        self.cx.push_waiting_pattern(outer);
        Step::Compound(source, subject)
    }

    #[inline]
    fn resume_pattern(&mut self, waiting: &Waiting<'src>, inner: Pattern) -> Step<'src>
        requires { HasWaitingPattern self.old.cx waiting.now × HasPattern self.old.cx inner }
        ensures { Grows self.old.cx self.new.cx × HasStep self.new.cx result }
    {
        match *waiting {
            Waiting::Bound(span, binding, subject) => Step::Done(self.after_bound(
                span, binding, subject, inner,
            )),
            Waiting::Pointee(span, ty) => Step::Done(
                self.cx.add_pattern(PatternKind::Deref(inner), ty, span),
            ),
            Waiting::RangeStart(test, Some(end), is_inclusive) => self.inner_pattern(
                end,
                test.subject,
                Waiting::RangeEnd(test, Some(inner), is_inclusive),
            ),
            Waiting::RangeStart(test, None, _) => Step::Done(self.after_range(
                test,
                Some(inner),
                None,
                false,
            )),
            Waiting::RangeEnd(test, start, is_inclusive) => Step::Done(self.after_range(
                test,
                start,
                Some(inner),
                is_inclusive,
            )),
            Waiting::FirstAlternative {
                span,
                written,
                subject,
                first_name,
            } => self.after_first_alternative(span, written, subject, first_name, inner),
            Waiting::LaterAlternative(alternatives, index) => self.after_later_alternative(
                alternatives,
                index,
                inner,
            ),
            Waiting::PositionalField(mut fields, field) => {
                fields.filled = self.cx.fill_subpattern(fields.filled, (field, inner));
                self.next_positional_pattern(fields)
            }
            Waiting::NamedField(mut fields, field) => {
                fields.filled = self.cx.fill_subpattern(fields.filled, (field, inner));
                self.next_named_pattern(fields)
            }
            Waiting::Element(mut elements, position) => {
                elements.filled = self.cx.fill_subpattern(elements.filled, (position, inner));
                self.next_element_pattern(elements)
            }
        }
    }
}
