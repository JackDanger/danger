// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Defines the functions that were compiled directly.

ghost { from Rattle.codegen.specs.Internal.Definitions use Adds, HasEach };
ghost { from Rattle.specializer.specs.Lending use LendsMore };
ghost { from Rattle.specializer.specs.Library use IsLibrary };
ghost { from Rattle.specializing.specs.Internal.Direct use AreLaidOut, FitsHeader, IsDefined };
ghost { from Rattle.specializing.specs.Internal.Lending use SuitsLender };
ghost {
  from Rattle.specializing.specs.Internal.Placing use
    AreRight, AreSettled, HasPlaced, IsJoinOf, IsPlaced, IsSettled, version_in
};
ghost { from RattleLemmas.Lists use flat_map };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Results use IfOk };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from std.List use map };

use crate::lending::{self, Declarations};
use crate::share::Version;
use crate::worker::Made;
use base::ItemId;
use codegen::define::define;
use codegen::{
    BuildError, Named, Wanted, covers_signature, define_body, define_pointee as define_extras,
};
use layout::Layouts;
use mir::{Function, List, PackedFunction, Ty};
use object::{Code, Contents, Declaration, Definition, Symbol};
use pool::Pool;
use specializer::{Lender, Library};
use std::collections::HashSet;
use tables::Slots;
use x64_backend::{Refusal, Scratch};

/// Defining this many is one thread's task.
const ITEMS_PER_RUN: usize = 256;

#[derive(Drop)]
pub(crate) struct Settled {
    pub(crate) version: Version,
    pub(crate) code: Option<Code>,
}

/// An instance is only called directly, unless it is declared.
pub(crate) fn settle_all(all: Vec<Made>, wanted: &Wanted, declared: &HashSet<u64>) -> Vec<Settled>
    ensures { AreSettled all result }
{
    let mut settled = Vec::with_capacity(all.len());
    for made in all {
        settled.push(settle(made, wanted, declared));
    }
    settled
}

fn settle(made: Made, wanted: &Wanted, declared: &HashSet<u64>) -> Settled
    ensures { IsSettled made result }
{
    let Made {
        shown,
        description,
        origin,
        code,
    } = made;
    let id = shown.id();
    let has_thunk = (description.is_none() & wanted.has(id)) | declared.contains(&id.to_bits());
    let version = Version::new(shown, description, origin, code.is_some(), has_thunk);
    Settled { version, code }
}

pub(crate) fn versions_in(all: Vec<Settled>) -> Vec<Version>
    ensures { result ≡ map version_in all }
{
    let mut versions = Vec::with_capacity(all.len());
    for it in all {
        let Settled { version, .. } = it;
        versions.push(version);
    }
    versions
}

/// Code, with the declarations that its thunks rest on.
#[derive(Drop)]
pub(crate) struct Placed {
    pub(crate) code: Vec<Definition>,
    pub(crate) declarations: Declarations,
}

pub(crate) fn place_all(
    all: &[Settled],
    library: &Library<'_, '_>,
    pool: &Pool,
) -> Result<Placed, BuildError>
    ensures { IfOk result λ it. IsLibrary library.now → HasPlaced library.now.limits all.now it }
{
    let runs = runs_of(all);
    let placed = all_ok(pool.map(
        &runs,
        |run: &&[Settled]|
            ensures { IfOk result λ it. IsLibrary library.now → HasPlaced library.now.limits run.now.now it }
        { place_run(*run, library) },
    ))?;
    Ok(join(placed))
}

fn all_ok(outcomes: Vec<Result<Placed, BuildError>>) -> Result<Vec<Placed>, BuildError>
    ensures { IfOk result λ it. outcomes ≡ map Ok it }
{
    let mut placed = Vec::with_capacity(outcomes.len());
    for outcome in outcomes {
        placed.push(outcome?);
    }
    Ok(placed)
}

fn join(all: Vec<Placed>) -> Placed
    ensures { IsJoinOf all result }
{
    let (mut code, mut declarations) = (Vec::new(), Vec::new());
    for it in all {
        add(it, &mut code, &mut declarations);
    }
    Placed { code, declarations }
}

fn add(placed: Placed, all_code: &mut Vec<Definition>, all_declarations: &mut Declarations)
    ensures code { all_code.new ≡ all_code.old ++ placed.code }
    ensures declarations {
        all_declarations.new ≡ all_declarations.old ++ placed.declarations
    }
{
    let Placed {
        mut code,
        mut declarations,
    } = placed;
    all_code.append(&mut code);
    all_declarations.append(&mut declarations);
}

fn runs_of(all: &[Settled]) -> Vec<&[Settled]>
    ensures { flat_map (λ run. run.now) result ≡ all.now }
{
    let (mut runs, mut rest) = (Vec::new(), all);
    while !rest.is_empty() {
        let (front, back) = rest.split_at(rest.len().min(ITEMS_PER_RUN));
        runs.push(front);
        rest = back;
    }
    runs
}

fn place_run(run: &[Settled], library: &Library<'_, '_>) -> Result<Placed, BuildError>
    ensures { IfOk result λ it. IsLibrary library.now → HasPlaced library.now.limits run.now it }
{
    let (mut lender, mut code) = (Lender::new(library), Vec::new());
    define_run(run, &mut lender, &mut code)?;
    let declarations = lending::lent_by(&lender);
    Ok(Placed { code, declarations })
}

fn define_run<'s>(
    run: &[Settled],
    lender: &mut Lender<'_, 's, '_>,
    out: &mut Vec<Definition>,
) -> Result<(), BuildError>
    ensures lends { LendsMore lender.old lender.new }
    ensures adds {
        IfOk result λ _.
          Adds out.old out.new (HasEach (IsPlaced (SuitsLender lender.new)) run.now)
    }
{
    let mut layouts: Layouts<'s> = Layouts::with_capacity(0);
    let mut scratch = Scratch::new();
    for it in run {
        place(it, lender, &mut layouts, &mut scratch, out)?;
    }
    Ok(())
}

fn place<'s>(
    it: &Settled,
    lender: &mut Lender<'_, 's, '_>,
    layouts: &mut Layouts<'s>,
    scratch: &mut Scratch,
    out: &mut Vec<Definition>,
) -> Result<(), BuildError>
    requires { AreRight lender.old layouts.old }
    ensures lends { LendsMore lender.old lender.new }
    ensures right { AreRight lender.new layouts.new }
    ensures adds {
        IfOk result λ _. Adds out.old out.new (IsPlaced (SuitsLender lender.new) it.now)
    }
{
    let Some(code) = &it.code else {
        return Ok(());
    };
    let (shown, code) = (it.version.shown(), code.clone());
    if it.version.has_thunk() {
        define_pointee(shown, code, lender, layouts, scratch, out)?;
        return Ok(());
    }
    let symbol = Symbol::Function(shown.id());
    define(&declare(shown), symbol, Contents::Code(code), out);
    Ok(())
}

/// Whether it can be given one.
pub(crate) fn has_thunk(shown: &Named<PackedFunction>, library: &Library<'_, '_>) -> bool {
    let (header, mut lender) = (shown.item().get(), Lender::new(library));
    let Ok(layouts) = Layouts::new(&header.generics, &mut lender) else {
        return false;
    };
    let (slots, mut scratch) = (Slots::new(), Scratch::new());
    thunk_for(shown.id(), &header, &layouts, &slots, &mut scratch).is_ok()
}

fn define_pointee<'s>(
    shown: &Named<PackedFunction>,
    code: Code,
    lender: &mut Lender<'_, 's, '_>,
    layouts: &mut Layouts<'s>,
    scratch: &mut Scratch,
    out: &mut Vec<Definition>,
) -> Result<(), BuildError>
    requires { AreRight lender.old layouts.old }
    ensures lends { LendsMore lender.old lender.new }
    ensures right { AreRight lender.new layouts.new }
    ensures adds {
        IfOk result λ _.
          Adds out.old out.new
            (IsDefined (SuitsLender lender.new) shown.now.id shown.now.item code true)
    }
{
    let (id, header) = (shown.id(), shown.item().get());
    if let Err(missing) = layouts.load(&header.generics, lender) {
        return Err(BuildError::Missing(missing.0));
    }
    let slots = Slots::new();
    let thunk = match thunk_for(id, &header, layouts, &slots, scratch) {
        Ok(thunk) => thunk,
        Err(refusal) => return Err(BuildError::refused(shown.name(), refusal)),
    };

    let declared = declare(shown);
    define_body(&declared, id, &thunk, code, out);
    match define_extras(&declared, id, &header, &slots, thunk, true, &[], out) {
        Ok(()) => Ok(()),
        Err(refusal) => Err(BuildError::refused(shown.name(), refusal)),
    }
}

/// No proof covers a thunk that needs a slot.
fn thunk_for(
    id: ItemId,
    header: &Function<'_>,
    layouts: &Layouts<'_>,
    slots: &Slots,
    scratch: &mut Scratch,
) -> Result<Option<(Code, bool)>, Refusal>
    ensures fits { IfOk result (FitsHeader id header.now layouts.now slots.now) }
    ensures has_bytes { IfOk result (λ thunk. IfSome thunk (λ it. 0 < length it.0.bytes)) }
{
    if layouts.shape(header.result).is_none()
        || !are_laid_out(header.parameters.clone(), layouts)
        || !covers_signature(header, layouts)
    {
        return Err(Refusal::Unproved);
    }
    match x64_backend::thunk(id, header, layouts, slots, scratch)? {
        Some((_, true)) => Err(Refusal::Unproved),
        thunk => Ok(thunk),
    }
}

fn are_laid_out(mut all: List<'_, Ty>, layouts: &Layouts<'_>) -> bool
    ensures { IsTrue result → AreLaidOut layouts.now all }
{
    while let Some(ty) = all.next() {
        if layouts.shape(ty).is_none() {
            return false;
        }
    }
    true
}

fn declare(shown: &Named<PackedFunction>) -> Declaration {
    Declaration::new(
        Symbol::Function(shown.id()),
        shown.name().clone(),
        Vec::new(),
    )
}
