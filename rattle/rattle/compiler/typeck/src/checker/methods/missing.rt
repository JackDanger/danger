// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The error for a method that wasn't found.

ghost { from Rattle.typeck.specs.Ids use Builds, Grows, HasAnyTy, HasMethod, HasTy };
ghost { from RattleLemmas.Quantifiers use All };

use super::Checker;
use crate::{Error, Expr};
use base::Span;
use resolve::Method;
use types::{Owner, Ty};

impl<'src> Checker<'src> {
    /// `last` is the type at which the search ended.
    #[cold]
    pub(super) fn reject_method(
        &mut self,
        span: Span,
        name: &str,
        receiver: Ty,
        last: Ty,
        in_scope: &[Method<'src>],
    ) -> Expr
        requires {
            HasTy self.old.cx receiver
            × HasTy self.old.cx last
            × All (HasMethod self.old.cx) in_scope.now
        }
        ensures { Builds self.old.cx self.new.cx result }
    {
        let pointee = self.innermost_pointee(receiver);
        if self.has_method_for_unsized(pointee, name) {
            return self.reject_type(span, last, Error::UnsizedArgument);
        }

        let unmet = match self.unmet_bound(pointee, in_scope) {
            None => self.unmet_bound(last, in_scope),
            found => found,
        };
        match unmet {
            Some(bound) => self.reject_type(span, last, Error::UnmetMethod { receiver, bound }),
            None => self.reject_type(span, last, Error::NoSuchMethod(receiver)),
        }
    }

    fn innermost_pointee(&self, ty: Ty) -> Ty
        requires { HasTy self.now.cx ty }
        ensures { HasTy self.now.cx result }
    {
        let mut pointee = ty;
        'references: while let Some((_, inner)) = self.cx.as_reference(pointee) {
            pointee = inner;
        }
        pointee
    }

    /// A bound that would give the type one of these methods, and that fails only for another's sake.
    fn unmet_bound(&mut self, ty: Ty, methods: &[Method<'src>]) -> Option<Ty>
        requires { HasTy self.old.cx ty × All (HasMethod self.old.cx) methods.now }
        ensures { Grows self.old.cx self.new.cx × HasAnyTy self.new.cx result }
    {
        for &method in methods {
            if let Some(bound) = self.unmet_for(method, ty) {
                return Some(bound);
            }
        }
        None
    }

    fn unmet_for(&mut self, method: Method, ty: Ty) -> Option<Ty>
        requires { HasMethod self.old.cx method × HasTy self.old.cx ty }
        ensures { Grows self.old.cx self.new.cx × HasAnyTy self.new.cx result }
    {
        let (Owner::Trait(trait_id, _) | Owner::Final(trait_id)) = method.signature.owner() else {
            return None;
        };
        self.cx.near_miss(trait_id, ty)
    }
}
