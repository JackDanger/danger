// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a `match` tells its arms about the expected type.

ghost { from Rattle.typeck.specs.Ids use Grows, HasAnyTy, HasTy };

use crate::Error;
use crate::checker::Checker;
use base::Span;
use syntax::List;
use types::{Head, LangItem, Ty};

impl<'src> Checker<'src> {
    /// What is known after every arm's pattern, and before any arm's code.
    #[inline]
    pub(crate) fn for_arms(
        &mut self,
        span: Span,
        arms: List<'src, syntax::Arm<'src>>,
        subject: Ty,
        is_unsized: bool,
        expected: Option<Ty>,
    ) -> Option<Ty>
        requires { HasTy self.old.cx subject × HasAnyTy self.old.cx expected }
        ensures { Grows self.old.cx self.new.cx × HasAnyTy self.new.cx result }
    {
        let before = self.for_branch(expected);
        if expected.is_none() || before.is_some() || !self.cx.has_unknown(subject) {
            return before;
        }

        // These copies of the patterns stay unused.
        let outer_names = self.cx.names().len();
        for index in 0..arms.len() {
            self.bind_scrutinee(arms.element(index).pattern(), subject, is_unsized);
            self.cx.truncate_names(outer_names);
        }

        // No pattern may decide whether an arm's call coerces its argument or its result.
        let known = self.for_branch(expected)?;
        if self.has_pointer(known) && has_compound_arm(arms) {
            self.report(span, Error::AnnotationNeeded);
        }
        Some(known)
    }

    fn has_pointer(&self, ty: Ty) -> bool
        requires { HasTy self.now.cx ty }
    {
        self.cx.any_part(&[ty], |term| {
            matches!(
                self.cx.head(term),
                Head::Reference(_) | Head::Pointer { .. } | Head::Function { .. } | Head::Dyn
            ) || matches!(
                self.lang_of(term),
                Some(LangItem::RefSlice | LangItem::MutSlice | LangItem::RefStr)
            )
        })
    }
}

/// Whether some arm is more than a literal or a name.
fn has_compound_arm<'src>(arms: List<'src, syntax::Arm<'src>>) -> bool {
    for index in 0..arms.len() {
        if !matches!(
            arms.element(index).body().kind(),
            syntax::ExprKind::Literal(_) | syntax::ExprKind::Path(_)
        ) {
            return true;
        }
    }
    false
}
