// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A witness's trait, and its methods.

use crate::builder::Builder;
use crate::callees::bounds::Called;
use crate::items::Member;
use crate::terms::instances::Type;
use crate::terms::recalled::Topic;
use types::{Head, HeadRef, Level, TraitRef};

impl<'a> Builder<'a> {
    pub(crate) fn is_assumed(&self, witness: &Type<'a>) -> bool {
        matches!(
            witness.head,
            Head::Parameter(_) | Head::Part(_) | Head::Apply(_)
        )
    }

    /// Its trait, and the arguments of that trait.
    pub(crate) fn trait_of(&mut self, witness: &Type<'a>) -> Option<(TraitRef<'a>, Vec<Type<'a>>)> {
        let HeadRef::Impl(it) = witness.named else {
            return self.find_trait_of(witness);
        };
        let question = self.question(Topic::ArgumentsOfTrait, witness);
        if let Some(known) = self.recalled.types_for(&question) {
            return Some((it.trait_of()?, known));
        }
        let found = self.find_trait_of(witness)?;
        self.keep_answer(&question, found.1.clone());
        Some(found)
    }

    fn find_trait_of(&mut self, witness: &Type<'a>) -> Option<(TraitRef<'a>, Vec<Type<'a>>)> {
        let own = self.itself();
        let (mut terms, value, variables) = self.in_own_scope(witness).ok()?;
        let ((of, at), mut arguments) = (self.tried(terms.scope.bound_of(&value))?, Vec::new());

        for argument in &at.values {
            arguments.push(self.translate(&mut terms, argument, &own, &variables));
        }
        Some((of, arguments))
    }

    /// The levels at which it has its trait.
    pub(crate) fn levels_of_trait(&self, witness: &Type<'a>) -> Vec<Level> {
        let mut levels = Vec::new();
        if let Ok((mut terms, value, _)) = self.in_own_scope(witness)
            && let Some((_, at)) = self.tried(terms.scope.bound_of(&value))
        {
            for level in &at.levels {
                levels.push(level.in_header().unwrap_or(Level::LOGIC));
            }
        }
        levels
    }

    /// An impl's own function, or else the trait's method for a bound. Its own lifetimes go by position.
    pub(crate) fn method_of(
        &mut self,
        witness: &Type<'a>,
        member: Member<'a>,
    ) -> Option<Called<'a>> {
        self.method_at(witness, member, &[])
    }

    /// The same, with the method's own generic arguments.
    pub(crate) fn method_at(
        &mut self,
        witness: &Type<'a>,
        member: Member<'a>,
        own: &[Type<'a>],
    ) -> Option<Called<'a>> {
        let (_, of_trait) = self.trait_of(witness)?;
        let (found, levels, mut arguments) = match witness.named {
            HeadRef::Impl(owner)
                if member.declared.is_supplied() && member.given_by(owner).is_none() => {
                (member.declared, self.levels_of_trait(witness), of_trait)
            }
            HeadRef::Impl(owner) => (
                member.given_by(owner)?,
                witness.decided_levels(),
                witness.parts.clone(),
            ),
            _ if self.is_assumed(witness) => {
                (member.declared, self.levels_of_trait(witness), of_trait)
            }
            _ => return None,
        };
        let function = self.callable_at(found, &levels).ok()?;

        arguments.extend_from_slice(own);

        let mut lifetimes = if found.id() == member.declared.id() {
            Vec::new()
        } else {
            witness.lifetimes.clone()
        };
        let length = member.lifetime_count();
        let own_count = function
            .item()
            .generics()
            .lifetimes()
            .len()
            .checked_sub(lifetimes.len())?;
        let first = length.saturating_sub(own_count);
        lifetimes.extend_from_slice(&self.call_lifetimes(first..first.saturating_add(own_count)));
        let bound = if self.is_assumed(witness) {
            Some((witness.clone(), member.index))
        } else {
            None
        };
        if arguments.len() == function.item().generics().parameters().len() {
            Some(Called {
                function,
                lifetimes,
                arguments,
                bound,
            })
        } else {
            None
        }
    }
}
