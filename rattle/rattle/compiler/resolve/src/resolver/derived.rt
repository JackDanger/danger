// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Gives an impl the functions that nobody writes, such as a `#[derived]` impl's.

ghost { from Rattle.resolve.specs.Presence use Advances, AreLocated, AreMade, IsLocated, Replaces };
ghost { from Rattle.types.specs.Closure.Closed use HasTraits };
ghost { from RattleLemmas.Quantifiers use All };

use super::Resolver;
use crate::steps;
use parallel::cheap_cuts;
use pool::Pool;

impl<'s> Resolver<'s> {
    pub(super) fn derive_methods(&mut self, pool: &Pool)
        requires given { IsLocated self.old }
        requires traits { HasTraits self.old.definitions.items }
        ensures { Advances self.old self.new }
    {
        let (definitions, all) = (&self.definitions, self.locations.as_slice());
        let batches = pool.map(
            &cheap_cuts(pool, all.len()),
            |cut|
                requires {
                    (cut.now.end ≤ length all.now)
                    × AreLocated definitions.now.items all.now
                    × HasTraits definitions.now.items
                }
                ensures {
                    All (Replaces definitions.now.items) result.edited
                    × AreMade definitions.now.items result.made
                }
            { steps::derived_methods(definitions, all, *cut) },
        );

        self.add_and_replace(pool, batches);
    }
}
