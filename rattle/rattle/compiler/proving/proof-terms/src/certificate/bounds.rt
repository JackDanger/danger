// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The bounds between a function's lifetime parameters.

use crate::Unsupported;
use crate::builder::Builder;
use crate::callees::calls::lifetime_bounds;
use crate::certificate::entry::Bound;
use crate::terms::expr::{Expr, Exprs, count};
use types::Variance;

const EQUAL_LIFETIMES: &str =
    "a type that is invariant in a lifetime, used at another that equals it; write them as one";

/// It counts from 1, and is 0 if there is none.
fn last_mention<'a>(x: &'a Exprs, regions: &[Expr<'a>], key: u32) -> usize {
    let mut found = 0;
    for (position, region) in regions.iter().enumerate() {
        if *region == x.list(&[x.number(key)]) {
            found = position + 1;
        }
    }
    found
}

pub(crate) fn has_bound<'a>(bounds: &[Bound<'a>], shorter: u32, longer: u32) -> bool {
    for bound in bounds {
        if bound.keys.0 == shorter && bound.keys.1 == longer {
            return true;
        }
    }
    shorter == longer
}

impl<'a> Builder<'a> {
    /// The checker compares a lifetime that can't vary by its keys, so each region is written in one way. Of
    /// two lifetimes that outlive each other, it keeps the one that it prefers.
    pub(super) fn note_implied_keys(&mut self) -> Result<(), Unsupported> {
        let (x, bounds, preferred) = (self.exprs, self.own_bounds()?, self.preferred_regions());
        for bound in &bounds {
            let (shorter, longer) = bound.keys;
            let are_equal = has_bound(&bounds, longer, shorter)
                || x.number(shorter) == self.key(None);
            if are_equal && shorter != longer && last_mention(x, &preferred, longer) > 0 {
                self.doubt = self.doubt.or(Some(EQUAL_LIFETIMES));
            }
            if !are_equal
                || last_mention(x, &preferred, longer) < last_mention(x, &preferred, shorter)
            {
                self.implied_keys
                    .push((x.number(shorter), x.number(longer)));
            }
        }
        Ok(())
    }

    /// The best is last. No step can rename a lifetime that the header is invariant in.
    fn preferred_regions(&mut self) -> Vec<Expr<'a>> {
        let (mut regions, mut in_header) = (Vec::new(), Vec::new());
        let result = self.plain_type(self.function.result());
        self.variances_in(&result, Variance::Covariant, &mut in_header);
        for variable in self.function.parameters() {
            let ty = self.variable_type(variable, &[]);
            regions.extend_from_slice(&self.lifetimes_in(&ty));
            let outer = if self.is_receiver(self.function.places().of(variable)) {
                Variance::Invariant
            } else {
                Variance::Covariant
            };
            self.variances_in(&ty, outer, &mut in_header);
        }

        regions.push(self.exprs.list(&[self.key(None)]));
        for (region, variance) in in_header {
            if variance == Variance::Invariant {
                regions.push(region);
            }
        }
        regions
    }

    /// With all that follow from them.
    pub(crate) fn own_bounds(&self) -> Result<Vec<Bound<'a>>, Unsupported> {
        let (x, mut bounds) = (self.exprs, Vec::new());
        // An `async fn`'s bounds are those of its future's impls.
        if !self.is_async() {
            for it in &lifetime_bounds(self.own) {
                bounds.push(Bound {
                    keys: (self.stated_key(it.0), self.stated_key(it.1)),
                    proof: x.call(
                        "outlives_at",
                        &[x.the("entry"), x.number(count(bounds.len()))],
                    ),
                });
            }
            let hidden = self.own_hidden_bounds(bounds.len());
            bounds.extend_from_slice(&hidden);
        }
        bounds.extend_from_slice(&self.impl_bounds()?);

        let (written, joints, mut next) = (bounds.clone(), self.own_joints()?, 0usize);
        while let Some(first) = bounds.get(next).copied() {
            self.add_joint_bounds(&joints, first.keys.0, &mut bounds);
            for second in &written {
                if first.keys.1 == second.keys.0
                    && !has_bound(&bounds, first.keys.0, second.keys.1)
                {
                    bounds.push(Bound {
                        keys: (first.keys.0, second.keys.1),
                        proof: x.call("within_in_turn", &[first.proof, second.proof]),
                    });
                }
            }
            next += 1;
        }
        Ok(bounds)
    }
}
