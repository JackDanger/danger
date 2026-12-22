// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Checks that 32-bit distances reach their targets.

ghost { from Rattle.limits.specs.TheConstants use MAX_OFFSET };
ghost { from Rattle.link.specs.Internal.Sections use padded_total };
ghost { from Rattle.link.specs.Link use all_relocations, definitions_of };
ghost { from Rattle.object.specs.Code use has_near };
ghost { from RattleLemmas.Lists use flat_map };
ghost { from RattleLemmas.Results use IsOk };

use crate::layout::Layout;
use crate::{Error, contents};
use limits::MAX_OFFSET;
use object::{Definition, Object, has_near};

pub fn check(objects: &[Object], layout: &Layout<'_>) -> Result<(), Error>
    ensures {
        IsOk result ↔ (
          has_near (all_relocations (definitions_of objects.now)) ≡ true
          → padded_total layout.now.sizes ≤ MAX_OFFSET)
    }
{
    if is_small(layout) {
        return Ok(());
    }
    let batches = contents::batches(objects);
    check_batches(batches.as_slice())
}

pub fn is_small(layout: &Layout<'_>) -> bool
    ensures { (result ≡ true) ↔ (padded_total layout.now.sizes ≤ MAX_OFFSET) }
{
    layout.sizes().padded_total() <= MAX_OFFSET as u64
}

fn check_batches(batches: &[&[Definition]]) -> Result<(), Error>
    ensures {
        IsOk result
        ↔ (has_near (all_relocations (flat_map (λ batch. batch.now) batches.now)) ≡ false)
    }
{
    for batch in batches {
        check_batch(*batch)?;
    }
    Ok(())
}

/// Checks that its references reach any address.
pub fn check_batch(batch: &[Definition]) -> Result<(), Error>
    ensures { IsOk result ↔ (has_near (all_relocations batch.now) ≡ false) }
{
    for definition in batch {
        if has_near(definition.contents().relocations()) {
            return Err(Error::TooFar(definition.declaration().name().clone()));
        }
    }
    Ok(())
}
