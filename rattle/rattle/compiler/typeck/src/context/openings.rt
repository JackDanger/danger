// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The types that `dyn`s hide.

ghost { from Rattle.typeck.specs.Ids use Grows, HasTy };
ghost { from RattleLemmas.Options use IfSome };

use super::Context;
use crate::Opening;
use base::{SmallVec, Span};
use types::{Head, Lifetime, Ty};

impl Context<'_> {
    /// The type that `object` hides at this call, and the opening's copy of it, if the solver knows of
    /// them. If not, the call is noted for the next time that the body is checked.
    pub(crate) fn open(
        &mut self,
        call: Span,
        variable: Option<Span>,
        object: Ty,
    ) -> Option<(Ty, Ty)>
        requires { HasTy self.old object }
        ensures {
            Grows self.old self.new
            × IfSome result (λ it. HasTy self.new it.0 × HasTy self.new it.1)
        }
    {
        let Some(known) = find(&self.tree.openings, call) else {
            self.note_opening(call, variable, object);
            return None;
        };
        let copy = self.object_of(known)?;
        if known.variable != variable || !self.unify(copy, object) {
            return None;
        }
        Some((self.leaf(Head::Parameter(known.start)), copy))
    }

    fn note_opening(&mut self, call: Span, variable: Option<Span>, object: Ty)
        requires { HasTy self.old object }
        ensures { Grows self.old self.new }
    {
        if find(&self.openings, call).is_some() {
            return;
        } else if let Some(same) = of_variable(&self.openings, variable) {
            return self.openings.push(Opening { call, ..same });
        }

        let bounds = SmallVec::from_slice(self.children(object));
        if let Some((start, end)) = self.next_parameters(bounds.len()) {
            let copy = self.make(Head::Dyn, &[Lifetime::Inferred], bounds.as_slice());
            self.openings.push(Opening {
                call,
                variable,
                object: copy,
                start,
                end,
            });
        }
    }

    /// What `open` gave for this call.
    pub(crate) fn opened_at(&mut self, call: Span) -> Option<(Ty, Ty)>
        ensures { Grows self.old self.new × IfSome result (λ it. HasTy self.new it.0 × HasTy self.new it.1) }
    {
        let known = find(&self.tree.openings, call)?;
        let copy = self.object_of(known)?;
        Some((self.leaf(Head::Parameter(known.start)), copy))
    }

    /// Whether a type mentions what this call opens.
    pub(crate) fn needs_opening(&self, call: Span, ty: Ty) -> bool
        requires { HasTy self.now ty }
    {
        let Some(known) = find(&self.tree.openings, call) else {
            return false;
        };
        for parameter in known.start..known.end {
            if self.contains(ty, Head::Parameter(parameter)) {
                return true;
            }
        }
        false
    }

    /// Whether an earlier check of the body found that this call needs the hidden type.
    pub(crate) fn must_open(&self, call: Span) -> bool {
        find(&self.tree.openings, call).is_some()
    }

    fn next_parameters(&self, bound_count: usize) -> Option<(u32, u32)> {
        let mut start = u32::try_from(self.solver.parameter_count()).ok()?;
        for opening in &self.openings {
            start = start.max(opening.end);
        }
        let end = start.checked_add(u32::try_from(bound_count).ok()?)?;
        if end < limits::MAX_TERMS {
            Some((start, end + 1))
        } else {
            None
        }
    }

    /// The `dyn` that hides this type.
    pub(crate) fn hider_of(&self, ty: Ty) -> Option<Ty>
        requires { HasTy self.now ty }
        ensures { IfSome result (HasTy self.now) }
    {
        for &opening in &self.tree.openings {
            if self.head(ty) == Head::Parameter(opening.start) {
                return self.object_of(opening);
            }
        }
        None
    }

    fn object_of(&self, opening: Opening) -> Option<Ty>
        ensures { IfSome result (HasTy self.now) }
    {
        if !self.inference.table().has(opening.object) {
            self.note_flaw();
            return None;
        }
        Some(opening.object)
    }
}

fn of_variable(openings: &[Opening], variable: Option<Span>) -> Option<Opening> {
    for &opening in openings {
        if variable.is_some() && opening.variable == variable {
            return Some(opening);
        }
    }
    None
}

fn find(openings: &[Opening], call: Span) -> Option<Opening> {
    for &opening in openings {
        if opening.call == call {
            return Some(opening);
        }
    }
    None
}
