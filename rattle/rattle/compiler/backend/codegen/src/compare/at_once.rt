// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The same comparison, on all threads.

ghost { from Rattle.codegen.specs.Internal.Index use Every };
ghost {
  from Rattle.codegen.specs.Internal.Sides use
    Covers, CoversCrate, CoversFunction, HasAllCode, IsPlaced, UsedOnesFit
};
ghost { from RattleLemmas.Results use IfOk };
ghost { from RattleLemmas.Tests use IsTrue };

use crate::compare::{Sides, arranged};
use crate::files::Origin;
use crate::{BuildError, Named, Unit};
use base::ItemId;
use mir::PackedFunction;
use pool::Pool;

#[never_panics]
pub(crate) fn covered<'a>(
    crates: &'a [Unit],
    main: ItemId,
    origins: &'a [Origin],
    pool: &Pool,
) -> Result<Sides<'a>, BuildError>
    ensures placed { IfOk result IsPlaced }
    ensures covers {
        IfOk result λ sides. (it : Covers origins.now crates.now main) × (it.sides ≡ sides)
    }
    ensures code { IfOk result HasAllCode }
{
    let sides = arranged(crates, main, origins, &[], in_scopes(crates, pool), true)?;
    check_crates(&sides, crates, pool)?;
    Ok(sides)
}

#[never_panics]
fn in_scopes(crates: &[Unit], pool: &Pool) -> Vec<ItemId> {
    let mut all = Vec::new();
    'crates: for unit in crates {
        let found = pool.map(unit.functions(), |it: &Named<PackedFunction>| scope_ids(it));
        'functions: for mut ids in found {
            all.append(&mut ids);
        }
    }
    all
}

#[never_panics]
fn scope_ids(named: &Named<PackedFunction>) -> Vec<ItemId> {
    let mut ids = Vec::new();
    crate::scopes::add_ids(&named.item().get(), &mut ids);
    ids
}

#[never_panics]
fn check_crates(sides: &Sides<'_>, all: &[Unit], pool: &Pool) -> Result<(), BuildError>
    requires placed { IsPlaced sides.now }
    requires fit { UsedOnesFit sides.now }
    ensures { IfOk result (λ _. Every (CoversCrate sides.now) all.now) }
{
    for it in all {
        check_crate(sides, it, pool)?;
    }
    Ok(())
}

#[never_panics]
fn check_crate(sides: &Sides<'_>, unit: &Unit, pool: &Pool) -> Result<(), BuildError>
    requires placed { IsPlaced sides.now }
    requires fit { UsedOnesFit sides.now }
    ensures { IfOk result (λ _. CoversCrate sides.now unit.now) }
{
    check_functions(sides, unit.functions(), pool)?;
    sides.check_declarations(unit.declarations())?;
    Ok(())
}

/// If any fails, the check in order finds the first.
#[never_panics]
fn check_functions(
    sides: &Sides<'_>,
    all: &[Named<PackedFunction>],
    pool: &Pool,
) -> Result<(), BuildError>
    requires placed { IsPlaced sides.now }
    requires fit { UsedOnesFit sides.now }
    ensures { IfOk result (λ _. Every (CoversFunction sides.now) all.now) }
{
    let answers = pool.map(
        all,
        move |named: &Named<PackedFunction>| -> bool
            requires { IsPlaced sides.now × UsedOnesFit sides.now }
            ensures { IsTrue result → CoversFunction sides.now named.now }
        { is_covered(sides, named) },
    );
    if all_true(&answers) {
        return Ok(());
    }
    sides.check_functions(all)?;
    Ok(())
}

#[never_panics]
fn is_covered(sides: &Sides<'_>, named: &Named<PackedFunction>) -> bool
    requires { IsPlaced sides.now × UsedOnesFit sides.now }
    ensures { IsTrue result → CoversFunction sides.now named.now }
{
    let Ok(()) = sides.check_function(named) else {
        return false;
    };
    true
}

#[never_panics]
fn all_true(answers: &[bool]) -> bool
    ensures { IsTrue result → Every IsTrue answers.now }
{
    for answer in answers {
        if !*answer {
            return false;
        }
    }
    true
}
