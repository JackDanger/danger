// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The generic arguments written on a method's name.

ghost { from Rattle.typeck.specs.Ids use Grows, HasAnyTy, HasItem, HasTy, HasTys };
ghost { from RattleLemmas.Quantifiers use All };

use super::inherited_count;
use crate::checker::Checker;
use crate::{Error, Feature};
use base::{SmallVec, Span};
use types::{Item, Parameter, Scalar, Ty};

impl<'src> Checker<'src> {
    /// `method::<A, B>`. If that has a lifetime or a level, this gives the instance as it is written.
    pub(super) fn written_arguments(
        &mut self,
        method: &Item,
        segment: syntax::Segment<'src>,
        types: &[Ty],
    ) -> Option<Ty>
        requires {
            HasItem self.old.cx method.now
            × HasTys self.old.cx types.now
            × (length types.now ≡ length method.now.generics.parameters)
        }
        ensures { Grows self.old.cx self.new.cx × HasAnyTy self.new.cx result }
    {
        let syntax::SegmentArguments::Angle(written) = segment.arguments() else {
            return None;
        };
        if written.len() == 0 {
            return None;
        }

        let span = self.at(segment.name().span());
        if self.has_impl_name(written) {
            return self.named_arguments(method, segment, types);
        }

        let prefix = match self.cx.resolve_method_prefix(method, segment) {
            Ok(count) => count,
            Err((place, error)) => {
                self.report(self.at(place), Error::Unresolved(error));
                return None;
            }
        };
        if prefix > 0 && prefix == written.len() {
            return self.cx.method_as_written(method, types, &[]);
        }

        let own = self.writable_arguments(method, types);
        if written.len().checked_sub(prefix) != Some(own.len()) {
            let expected = own.len();
            self.report(span, Error::WrongGenericCount { expected });
            return None;
        }

        let mut all_given = SmallVec::new();
        for position in 0..own.len() {
            let (const_type, ty) = own.as_slice()[position];
            let argument = written.get(prefix.saturating_add(position));
            self.take_argument(span, argument, const_type, ty, &mut all_given)?;
        }
        self.cx
            .method_as_written(method, types, all_given.as_slice())
    }

    /// Gives it to the parameter whose argument is `ty`, and adds it to `taken`.
    fn take_argument(
        &mut self,
        span: Span,
        written: Option<syntax::GenericArgument<'src>>,
        const_type: Option<Scalar>,
        ty: Ty,
        taken: &mut SmallVec<Ty>,
    ) -> Option<()>
        requires { HasTy self.old.cx ty × HasTys self.old.cx taken.old }
        ensures { Grows self.old.cx self.new.cx × HasTys self.new.cx taken.new }
    {
        let given = match (const_type, written) {
            (Some(scalar), Some(argument)) => self.resolve_const_argument(argument, scalar),
            (_, Some(syntax::GenericArgument::Type(argument))) => self.resolve_type(argument),
            _ => {
                self.report(span, Error::Unresolved(resolve::Error::WrongArguments));
                return None;
            }
        };
        self.cx.unify(ty, given);
        taken.push(given);
        Some(())
    }

    /// Those that `method::<..>` gives, each with its type if it is a constant.
    fn writable_arguments(&self, method: &Item, types: &[Ty]) -> SmallVec<(Option<Scalar>, Ty)>
        requires {
            HasTys self.now.cx types.now
            × (length types.now ≡ length method.now.generics.parameters)
        }
        ensures { All (λ it. HasTy self.now.cx it.1) result }
    {
        let (parameters, mut own) = (method.generics().parameters(), SmallVec::new());
        for index in inherited_count(method)..parameters.len() {
            let parameter = &parameters[index];
            if !parameter.is_impl_trait() && !matches!(parameter, Parameter::Witness(_)) {
                let const_type = match parameter {
                    Parameter::Const(_) => Some(method.generics().const_type(index)),
                    _ => None,
                };
                own.push((const_type, types[index]));
            }
        }
        own
    }
}
