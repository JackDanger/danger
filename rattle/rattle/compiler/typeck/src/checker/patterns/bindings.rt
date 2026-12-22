// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Patterns that bind a name.

ghost { from Rattle.typeck.specs.Ids use Grows, HasPattern, HasTy, HasVariable };
ghost { from RattleLemmas.Options use IfSome };

use super::{Source, Subject, subpatterns};
use crate::checker::Checker;
use crate::checker::operators::access_of;
use crate::checker::pins::is_shared_pin;
use crate::{Declaration, Error, Pattern, PatternKind, Variable};
use base::Span;
use syntax::Ident;
use types::{Access, Ty};
use walk::Postorder;

/// A pattern that is only a name.
#[derive(Clone, Copy)]
pub(super) struct Binder<'src> {
    name: Ident<'src>,
    by_reference: bool,
    access: syntax::Access,
    hides_item: bool,
}

impl<'src> Binder<'src> {
    fn plain(name: Ident<'src>, hides_item: bool) -> Self {
        Binder {
            name,
            by_reference: false,
            access: syntax::Access::plain(),
            hides_item,
        }
    }

    /// The kind of reference that it binds by, if any.
    pub(super) fn mode(self, subject: Subject) -> Option<Access> {
        if self.by_reference {
            Some(access_of(self.access))
        } else if self.access.is_mutable() || self.access.is_pinned() {
            None
        } else {
            subject.by
        }
    }
}

impl<'src> Checker<'src> {
    pub(crate) fn bind_name(&mut self, name: Ident<'src>, ty: Ty) -> Pattern
        requires { HasTy self.old.cx ty }
        ensures { Grows self.old.cx self.new.cx × HasPattern self.new.cx result }
    {
        self.bind_alone(Binder::plain(name, false), ty)
    }

    fn bind_alone(&mut self, binder: Binder<'src>, ty: Ty) -> Pattern
        requires { HasTy self.old.cx ty }
        ensures { Grows self.old.cx self.new.cx × HasPattern self.new.cx result }
    {
        self.binding(binder, None, Subject::new(ty, self.cx.names().len()))
    }

    /// `binding @ inner`
    pub(super) fn after_bound(
        &mut self,
        span: Span,
        binding: Source<'src>,
        subject: Subject,
        inner: Pattern,
    ) -> Pattern
        requires { HasTy self.old.cx subject.ty × HasPattern self.old.cx inner }
        ensures { Grows self.old.cx self.new.cx × HasPattern self.new.cx result }
    {
        match self.as_binding(binding) {
            Some(binder) => self.binding(binder, Some(inner), subject),
            None => self.reject_pattern(span, Error::WrongConstructor),
        }
    }

    /// Binds the names of a pattern that has an error, so that their uses add no more.
    pub(super) fn recover(&mut self, source: Source<'src>, subject: Subject) -> Pattern
        requires { HasTy self.old.cx subject.ty }
        ensures { Grows self.old.cx self.new.cx × HasPattern self.new.cx result }
    {
        let mut walk = Postorder::new(source);
        'walk: loop {
            match walk.step() {
                walk::Step::Enter(part) => {
                    if let Some(binder) = self.as_binding(part) {
                        let ty = self.error_type();
                        self.bind_alone(Binder::plain(binder.name, binder.hides_item), ty);
                    }
                    walk.open(part, subpatterns(part).as_slice());
                }
                walk::Step::Leave(part) => {
                    let span = self.at(part.span());
                    walk.finish(self.cx.add_pattern(PatternKind::Wild, subject.ty, span));
                }
                walk::Step::Done => return walk.result(),
            }
        }
    }

    pub(super) fn as_binding(&mut self, source: Source<'src>) -> Option<Binder<'src>>
        ensures { self.new.cx ≡ self.old.cx }
    {
        match source.kind() {
            syntax::PatternKind::Binding {
                by_reference,
                access,
                name,
            } => Some(Binder {
                name,
                by_reference,
                access,
                hides_item: self.cx.is_item_pattern(name.as_str()),
            }),
            syntax::PatternKind::Path(path) => {
                let name = path.as_ident()?;
                if self.cx.is_item_pattern(name.as_str()) || name.is_path_fragment() {
                    None
                } else {
                    Some(Binder::plain(name, false))
                }
            }
            _ => None,
        }
    }

    pub(super) fn binding(
        &mut self,
        binder: Binder<'src>,
        inner: Option<Pattern>,
        subject: Subject,
    ) -> Pattern
        requires { IfSome inner (HasPattern self.old.cx) × HasTy self.old.cx subject.ty }
        ensures { Grows self.old.cx self.new.cx × HasPattern self.new.cx result }
    {
        let ty = match binder.mode(subject) {
            _ if subject.follows_error => self.error_type(),
            Some(kind) if subject.is_shared_pin || is_shared_pin(binder.access) => {
                let reference = self.cx.reference(kind, subject.ty);
                self.pin_ref(self.at(binder.name.span()), reference)
            }
            Some(kind) => self.cx.reference(kind, subject.ty),
            None => subject.ty,
        };
        self.typed_binding(binder, ty, inner, subject)
    }

    /// With the variable's type.
    pub(super) fn typed_binding(
        &mut self,
        binder: Binder<'src>,
        ty: Ty,
        inner: Option<Pattern>,
        subject: Subject,
    ) -> Pattern
        requires {
            HasTy self.old.cx ty
            × IfSome inner (HasPattern self.old.cx)
            × HasTy self.old.cx subject.ty
        }
        ensures { Grows self.old.cx self.new.cx × HasPattern self.new.cx result }
    {
        let Binder {
            name,
            by_reference,
            access,
            hides_item,
        } = binder;
        let span = self.at(name.span());
        if hides_item {
            return self.reject_pattern(span, Error::Unresolved(resolve::Error::HidesItem));
        }
        if subject.by.is_some()
            && (access.is_pinned()
                || ((by_reference || access.is_mutable())
                    && !self.cx.settings().resetting_patterns))
        {
            self.report(span, Error::ModifierBehindReference);
        }

        // Only a function's own parameters are outside its body.
        if span.len() == 4 && self.offset > 0 && name.as_str() == "self" {
            self.report(span, Error::NotAVariableName);
        }

        let declaration = Declaration::new(
            span,
            ty,
            access.is_mutable() && !by_reference,
            access.is_pinned() && !by_reference,
        )
        .keeping(by_reference && !subject.is_pointee);
        let variable = self.declare(declaration, subject);
        self.keep_name(variable);
        self.cx.add_pattern(
            PatternKind::Binding(variable, binder.mode(subject), inner),
            subject.ty,
            span,
        )
    }

    /// A later alternative of a pattern uses the first one's variable.
    #[inline]
    fn declare(&mut self, declaration: Declaration, subject: Subject) -> Variable
        requires { HasTy self.old.cx declaration.ty }
        ensures { Grows self.old.cx self.new.cx × HasVariable self.new.cx result }
    {
        let span = declaration.name();
        if self.name_from(span, subject.first_name).is_some() {
            self.report(span, Error::RepeatedBinding);
        }
        let Some(start) = subject.repeats else {
            return self.cx.add_variable(declaration);
        };
        let Some(earlier) = self.name_from(span, start) else {
            return self.cx.add_variable(declaration);
        };

        let declared = self.cx.declaration(earlier);
        if declared.is_mutable() != declaration.is_mutable() {
            self.report(span, Error::InconsistentBindings);
        }
        self.expect(span, declaration.ty, declared.ty);
        earlier
    }
}
