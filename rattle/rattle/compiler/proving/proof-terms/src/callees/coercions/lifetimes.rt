// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A `dyn` that is more or less general in its lifetimes than the impl that it is made from.

use crate::Unsupported;
use crate::builder::Builder;
use crate::callees::higher_ranked::Ranked;
use crate::callees::objects::{Listed, Picked};
use crate::terms::expr::{Expr, Node};
use crate::terms::instances::Type;

impl<'a> Builder<'a> {
    /// There is none if the `dyn` has the method just as its witness does.
    pub(super) fn ranked_method(
        &mut self,
        listed: &Listed<'a>,
        hidden: &Type<'a>,
        found: &Type<'a>,
    ) -> Result<Option<Ranked<'a>>, Unsupported> {
        let picked = self.next_arguments(listed.binds);
        let by_bound = Picked::by_bound(&picked);
        let lifetimes = self.trait_lifetimes(listed, &by_bound);
        let (wanted, _) = self.bound_arguments(listed, hidden, &by_bound);
        let witness = self.fitted_at(found, &lifetimes, &wanted);

        let fixed = self.lifetimes_fixed(&witness, listed.member(), &lifetimes, &wanted)?;
        if fixed == picked {
            return Ok(None);
        }
        let member = self.as_listed(listed, found)?;
        Ok(Some(Ranked::for_dyn(witness, member, listed.binds, fixed)))
    }

    /// An impl's methods work only while its lifetimes last, and so do those that they use.
    pub(super) fn check_impls_last(&self) -> Result<(), Unsupported> {
        let x = self.exprs;
        for bound in &self.calling.described.bounds {
            if let Node::Pair(shorter, longer) = x.node(*bound)
                && shorter == x.number(0)
                && let Node::Number(position) = x.node(longer)
                && let Some(index) = (position as usize).checked_sub(1)
                && !self.lasts_forever(self.at_position("regions", index))
            {
                return self.unsupported(
                    "a coercion to a `dyn` that outlives a lifetime of the impl that it uses",
                );
            }
        }
        Ok(())
    }

    fn lasts_forever(&self, lifetime: Expr<'a>) -> bool {
        for key in &self.keys_in(self.region_in_call(lifetime)) {
            if !self.is_implied_key(self.key(None), *key) {
                return false;
            }
        }
        true
    }
}
