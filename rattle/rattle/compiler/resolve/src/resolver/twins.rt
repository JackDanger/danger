// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Gives each trait's `dyn` the impls that it derives.

ghost { from Rattle.resolve.specs.Presence use Advances, AreMade, IsLocated };
ghost { from Rattle.types.specs.Closure.Closed use HasTraits };

use super::{Resolver, in_cuts, of_kind};
use crate::collect::{Declared, Kind};
use crate::{attributes, steps};
use pool::Pool;

impl<'s> Resolver<'s> {
    pub(super) fn derive_twins(&mut self, pool: &Pool, declared: &[(Kind, &Declared<'s>)])
        requires given { IsLocated self.old }
        requires traits { HasTraits self.old.definitions.items }
        ensures { Advances self.old self.new }
    {
        let (definitions, all) = (&self.definitions, of_kind(declared, Kind::Trait));
        let traits = all.as_slice();
        let batches = pool.map(
            &in_cuts(pool, traits.len()),
            |cut|
                requires { (cut.now.end ≤ length traits.now) × HasTraits definitions.now.items }
                ensures { AreMade definitions.now.items result.made }
            { steps::twins(definitions, traits, *cut) },
        );
        self.add_all(pool, batches);
    }
}

/// Whether an outline or a field may need a derived impl of this trait.
pub(super) fn has_derived_impls(entry: &Declared<'_>) -> bool {
    steps::is_derivable(attributes::lang(entry.item).unwrap_or(None))
        || types::is_twin(entry.path.first(), entry.path.last())
}
