// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Each instance that is called has to be some share's.

ghost { from Rattle.codegen.specs.Internal.Index use Every };
ghost { from Rattle.specialized.specs.Internal.Verdict use versions_of };
ghost { from Rattle.specializing.specs.Internal.Kinds use AreOwned, Finds, FindsMore, IsOwned };
ghost { from RattleLemmas.Results use IfOk };

use super::items::Items;
use crate::share::{Entry, Share, Version};
use apply::by_id::{ById, find};
use codegen::BuildError;
use std::collections::HashMap;

pub(crate) fn check_owned(items: &Items<'_, '_>, shares: &[Share]) -> Result<(), BuildError>
    ensures { IfOk result λ _. Every (AreOwned shares.now) shares.now }
{
    let versions = versions_in(shares);
    for share in shares {
        check_called(share.called(), shares, &versions, items)?;
    }
    Ok(())
}

fn versions_in(shares: &[Share]) -> ById<'_, Version>
    ensures { Finds result (versions_of shares.now) }
{
    let mut table = HashMap::new();
    for share in shares {
        add_all(&mut table, share.versions());
    }
    table
}

fn add_all<'a>(table: &mut ById<'a, Version>, versions: &'a [Version])
    ensures { FindsMore table.old versions.now table.new }
{
    for version in versions {
        add(table, version);
    }
}

fn add<'a>(table: &mut ById<'a, Version>, version: &'a Version)
    ensures { FindsMore table.old [ version.now ] table.new }
{
    table.insert(version.shown().id().to_bits(), version);
}

fn check_called(
    called: &[Entry],
    shares: &[Share],
    versions: &ById<'_, Version>,
    items: &Items<'_, '_>,
) -> Result<(), BuildError>
    requires { Finds versions.now (versions_of shares.now) }
    ensures { IfOk result λ _. Every (IsOwned shares.now) called.now }
{
    for instance in called {
        check_instance(instance, shares, versions, items)?;
    }
    Ok(())
}

/// Ids are hashes, so the descriptions say whether two instances are the same.
fn check_instance(
    instance: &Entry,
    _shares: &[Share],
    versions: &ById<'_, Version>,
    items: &Items<'_, '_>,
) -> Result<(), BuildError>
    requires { Finds versions.now (versions_of _shares.now) }
    ensures { IfOk result λ _. IsOwned _shares.now instance.now }
{
    let id = instance.0;
    let Some(version) = find(versions, id) else {
        return Err(items.why_missing(id));
    };
    let Some(description) = version.description() else {
        return Err(BuildError::SameId(id));
    };
    if !description.is_same(&instance.1) {
        return Err(BuildError::SameId(id));
    }
    Ok(())
}
