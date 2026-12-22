// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Checks that the parts of an executable make up the program that was proved. It compiles nothing.

mod hints;
pub(crate) mod items;
mod owners;

ghost { from Rattle.beside.specs.Beside use IsCompiledBeside };
ghost { from Rattle.codegen.specs.Internal.Index use Every };
ghost { from Rattle.codegen.specs.Internal.Pieces use IsAmong };
ghost { from Rattle.codegen.specs.Program use IsBuiltFrom, code_of };
ghost { from Rattle.specialized.specs.Internal.Verdict use needed_by, shown_in, versions_of };
ghost { from Rattle.specializing.specs.Internal.Kinds use HasThunkless };
ghost { from Rattle.specializing.specs.Internal.Parts use HasLimits, IsLinked, IsLinkedBeside };
ghost { from RattleBehavior.Budget use RuntimeConfig };
ghost { from RattleLemmas.Results use IfOk };
ghost { from RattleMirOptimizer.Foreign use Foreign };
ghost { from RattleTables.Table use gather };
ghost { from std.List use map };

use crate::copy;
use crate::linked::{Linked, declared_in};
use crate::share::{Share, Version};
use apply::by_id::ById;
use apply::{Misfit, by_id};
use base::ItemId;
use codegen::{BuildError, Named, Unit, check_locals, check_origins, pointed};
use items::Items;
use limits::CompilationConfig;
use link::Rope;
use mir::PackedFunction;
use std::collections::HashSet;

/// Gives the linked bytes, if they are the code of these crates.
pub fn executable_for<'a, level l>(
    crates: &[Unit],
    main: ItemId,
    limits: CompilationConfig,
    linked: &'a Linked,
) -> Result<&'a Rope, BuildError>
where
    l >= 1,
    logic l
    ensures same { IfOk result λ bytes. bytes.now ≡ linked.now.code.bytes }
    ensures is_built {
        IfOk result (λ bytes. (config : RuntimeConfig)
          → IsLinked config linked.now
          → IsBuiltFrom limits config (map code_of crates.now) main bytes.now)
    }
{
    let bytes = executable_beside(crates, main, limits, linked)?;
    Ok(bytes)
}

/// The same, whatever code with no MIR was linked.
pub(crate) fn executable_beside<'a, level l>(
    crates: &[Unit],
    main: ItemId,
    limits: CompilationConfig,
    linked: &'a Linked,
) -> Result<&'a Rope, BuildError>
where
    l >= 1,
    logic l
    ensures same { IfOk result λ bytes. bytes.now ≡ linked.now.code.bytes }
    ensures is_built {
        IfOk result (λ bytes. (foreign : Foreign) (config : RuntimeConfig)
          → IsLinkedBeside foreign config linked.now
          → IsCompiledBeside foreign limits config (map code_of crates.now) main bytes.now)
    }
{
    let code = linked.code();
    if code.main().to_bits() != main.to_bits() {
        return Err(BuildError::NoMain);
    }
    if !code.limits().is_same(limits) {
        return Err(BuildError::OtherLimits);
    }
    check_locals(crates, code)?;
    let shares = linked.shares();
    check_limits(shares, limits)?;
    let changed = shown_in(shares);
    let mut items = Items {
        crates,
        functions: table(by_id::functions(crates))?,
        declarations: table(by_id::declarations(crates))?,
        changed: table(by_id::of_items(&changed))?,
        kept: HashSet::new(),
        compiled: hints::declared_in(code),
    };
    items.kept = hints::kept(&items, crates, linked);
    items.check_main(main)?;
    items.check_shares(shares)?;
    owners::check_owned(&items, shares)?;
    let copies = declared_in(shares);
    let needed = all_needed_by(&copies);
    items.check_kept(&needed)?;
    items.check_copies(&copies)?;
    items.check_entry(main, &copies)?;

    let packed = items.packed_versions(shares);
    let (mut unchanged, mut declared) = (Vec::new(), Vec::new());
    items.unchanged_functions(crates, &mut unchanged)?;
    items.kept_declarations(crates, &mut declared)?;
    items.check_scopes(packed.as_slice())?;
    items.check_scopes(unchanged.as_slice())?;

    let mut compiled = Vec::new();
    compiled.push(Unit::new(packed, Vec::new()));
    compiled.push(Unit::new(unchanged, declared));
    check_origins(&compiled, main, code, &thunkless_in(shares), &needed)?;
    Ok(code.bytes())
}

fn check_limits(shares: &[Share], limits: CompilationConfig) -> Result<(), BuildError>
    ensures { IfOk result λ _. Every (HasLimits limits) shares.now }
{
    for share in shares {
        if !share.limits().is_same(limits) {
            return Err(BuildError::OtherLimits);
        }
    }
    Ok(())
}

fn table<'a, T>(made: Result<ById<'a, T>, Misfit>) -> Result<ById<'a, T>, BuildError>
    ensures { IfOk result λ it. made ≡ Ok it }
{
    match made {
        Ok(it) => Ok(it),
        Err(Misfit::SameId(id)) => Err(BuildError::SameId(id)),
        Err(Misfit::Stale(id)) => Err(BuildError::StaleRewrite(id)),
        Err(Misfit::OtherLimits) => Err(BuildError::OtherLimits),
    }
}

fn thunkless_in(shares: &[Share]) -> Vec<ItemId>
    ensures { HasThunkless (versions_of shares.now) result }
{
    let mut ids = Vec::new();
    for share in shares {
        add_thunkless(share.versions(), &mut ids);
    }
    ids
}

fn add_thunkless(versions: &[Version], out: &mut Vec<ItemId>)
    ensures keeps { IsAmong out.old out.new }
    ensures adds { HasThunkless versions.now out.new }
{
    for version in versions {
        add_if_thunkless(version, out);
    }
}

fn add_if_thunkless(version: &Version, out: &mut Vec<ItemId>)
    ensures keeps { IsAmong out.old out.new }
    ensures adds { HasThunkless [ version.now ] out.new }
{
    if version.is_direct() & !version.has_thunk() {
        out.push(version.shown().id());
    }
}

fn all_needed_by(copies: &[Named<PackedFunction>]) -> Vec<ItemId>
    ensures { result ≡ gather needed_by copies.now }
{
    let mut ids = Vec::new();
    for copy in copies {
        add_needed_by(copy, &mut ids);
    }
    ids
}

fn add_needed_by(copy: &Named<PackedFunction>, out: &mut Vec<ItemId>)
    ensures { out.new ≡ out.old ++ needed_by copy.now }
{
    let description = copy.item().get();
    out.push(copy.id());
    pointed::add_body(description.body, out);
    pointed::add_heads(description.generics.terms, out);
}

pub(crate) fn shown_in(shares: &[Share]) -> Vec<Named<PackedFunction>>
    ensures { result ≡ shown_in (versions_of shares.now) }
{
    let mut all = Vec::new();
    for share in shares {
        add_shown(share.versions(), &mut all);
    }
    all
}

fn add_shown(versions: &[Version], out: &mut Vec<Named<PackedFunction>>)
    ensures { out.new ≡ out.old ++ shown_in versions.now }
{
    for version in versions {
        out.push(copy::function(version.shown()));
    }
}
