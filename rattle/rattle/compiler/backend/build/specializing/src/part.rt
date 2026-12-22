// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The code of one crate, or of all that the crates' own builds have left.

ghost { from Rattle.codegen.specs.Internal.Index use Every };
ghost { from Rattle.codegen.specs.Internal.Pieces use IsPiece };
ghost { from Rattle.specializer.specs.Library use IsLibrary };
ghost { use Rattle.specializing.specs.Internal.Files as spec };
ghost { from Rattle.specializing.specs.Internal.Parts use IsPart };
ghost { from RattleLemmas.Results use IfOk };

use crate::backend::Flat;
use crate::direct::Placed;
use crate::offers::Offers;
use crate::reach::Scope;
use crate::share::Share;
use crate::threads::{self, Work};
use crate::units::{self, Left};
use crate::{copies, direct, fallbacks, order};
use base::ItemId;
use codegen::{BuildError, Piece, Unit, Wanted};
use fallback::Fallback;
use lanes::context::Context;
use lanes::parts_of;
use o3_worker::Worker as Optimizing;
use object::Definition;
use pool::Pool;
use specializer::{Hint, Library, Policy};
use std::collections::HashSet;
use std::marker::Model;
use std::sync::Mutex;

#[derive(Drop)]
pub struct Part {
    share: Share,
    pieces: Vec<Piece>,
    /// Of the functions that were compiled directly.
    code: Vec<Definition>,
    /// What `main` reaches, if this part is the whole program. Otherwise, what it needs of other
    /// crates.
    reached: Vec<ItemId>,
    /// The functions that `flat` left to the one-pass backend.
    one_pass: Vec<ItemId>,
}

impl Model for Part {
    ghost Value = { spec.Part };

    ghost Part = {
        λ share pieces code reached one_pass. record {
          share = share;
          pieces = pieces;
          code = code;
          reached = reached;
          one_pass = one_pass;
        }
    };
}

impl Part {
    #[total]
    pub(crate) fn new(
        share: Share,
        pieces: Vec<Piece>,
        code: Vec<Definition>,
        reached: Vec<ItemId>,
        one_pass: Vec<ItemId>,
    ) -> Self
        ensures {
            result ≡ record {
              share = share;
              pieces = pieces;
              code = code;
              reached = reached;
              one_pass = one_pass;
            }
        }
    {
        Part {
            share,
            pieces,
            code,
            reached,
            one_pass,
        }
    }

    #[total]
    pub(crate) fn share(&self) -> &Share
        ensures { result.now ≡ self.now.share }
    {
        &self.share
    }

    #[total]
    pub(crate) fn pieces(&self) -> &[Piece]
        ensures { result.now ≡ self.now.pieces }
    {
        &self.pieces
    }

    #[total]
    pub(crate) fn code(&self) -> &[Definition]
        ensures { result.now ≡ self.now.code }
    {
        &self.code
    }

    #[total]
    pub(crate) fn reached(&self) -> &[ItemId]
        ensures { result.now ≡ self.now.reached }
    {
        &self.reached
    }

    #[total]
    pub(crate) fn one_pass(&self) -> &[ItemId]
        ensures { result.now ≡ self.now.one_pass }
    {
        &self.one_pass
    }

    #[total]
    pub(crate) fn into_parts(self) -> (Share, Vec<Piece>, Vec<Definition>)
        ensures share { result.0 ≡ self.share }
        ensures pieces { result.1 ≡ self.pieces }
        ensures code { result.2 ≡ self.code }
    {
        let Part {
            share,
            pieces,
            code,
            ..
        } = self;
        (share, pieces, code)
    }
}

/// Compiles the library's own crate, which sees only the generic and the inline bodies of those
/// below. If it has the program's `main`, only what that reaches is compiled.
pub fn compile_crate<level l>(
    crate_id: ItemId,
    main: Option<ItemId>,
    library: &Library<'_, '_>,
    fuel: u32,
    pool: &Pool,
) -> Result<Part, BuildError>
where
    l >= 1,
    logic l
    ensures { IfOk result λ it. IsLibrary library.now → IsPart it }
{
    let scope = Scope {
        crate_id,
        policy: Policy::new(fuel),
        main: None,
        declared: Mutex::new(HashSet::new()),
        is_last: false,
        compiled: HashSet::new(),
        offers: Offers::none(),
    };
    let roots = match main {
        Some(id) => vec![id],
        None => exports_of(library),
    };
    let (mut unread, mut workers) = (Vec::new(), Vec::new());
    let stands_alone = main.is_some();
    let part = compile(
        library,
        &scope,
        roots,
        stands_alone,
        &mut unread,
        &mut workers,
        pool,
    )?;
    Ok(part)
}

/// Compiles what `main` and the earlier parts reach, and those lack. With none, that is the whole
/// program. A copy that may never run mustn't fail it, so a second try buys none.
pub fn compile_rest<level l>(
    main: ItemId,
    library: &Library<'_, '_>,
    earlier: &[Part],
    fuel: u32,
    pool: &Pool,
) -> Result<Part, BuildError>
where
    l >= 1,
    logic l
    ensures { IfOk result λ it. IsLibrary library.now → IsPart it }
{
    let policy = policy_after(earlier, fuel);
    let (mut unread, mut workers) = (Vec::new(), Vec::new());
    let scope = scope_after(earlier, main, policy, Offers::none());
    match compile_rest_under(
        main,
        library,
        earlier,
        &scope,
        &mut unread,
        &mut workers,
        pool,
    ) {
        Err(_) if copies::may_be_bought(policy) => {}
        outcome => return outcome,
    }
    let fewer = scope_after(earlier, main, copies::without(policy), Offers::none());
    compile_rest_under(
        main,
        library,
        earlier,
        &fewer,
        &mut unread,
        &mut workers,
        pool,
    )
}

/// Only a build of the whole program declares copies.
fn policy_after(earlier: &[Part], fuel: u32) -> Policy {
    if earlier.is_empty() {
        Policy::with_exposed(fuel)
    } else {
        Policy::new(fuel)
    }
}

/// It lists in `fallbacks` the functions that a pass gave up on.
pub(crate) fn compile_rest_under<level l>(
    main: ItemId,
    library: &Library<'_, '_>,
    earlier: &[Part],
    scope: &Scope,
    fallbacks: &mut Vec<Fallback>,
    workers: &mut Vec<Optimizing>,
    pool: &Pool,
) -> Result<Part, BuildError>
where
    l >= 1,
    logic l
    ensures { IfOk result λ it. IsLibrary library.now → IsPart it }
{
    let part = compile(
        library,
        scope,
        roots_after(earlier, main),
        earlier.is_empty(),
        fallbacks,
        workers,
        pool,
    )?;
    Ok(part)
}

/// A dependent makes its own copy of any other function that it calls.
fn exports_of(library: &Library<'_, '_>) -> Vec<ItemId> {
    let mut roots = Vec::new();
    for id in library.own_ids() {
        if let Some(it) = library.own_function(*id)
            && !it.is_generic
            && !matches!(it.hint, Hint::Inline | Hint::Always)
        {
            roots.push(*id);
        }
    }
    roots
}

pub(crate) fn scope_after(earlier: &[Part], main: ItemId, policy: Policy, offers: Offers) -> Scope {
    let mut scope = Scope {
        crate_id: ItemId::root("the whole program"),
        policy,
        main: Some(main),
        declared: Mutex::new(HashSet::new()),
        is_last: true,
        compiled: HashSet::new(),
        offers,
    };
    'parts: for part in earlier {
        'pieces: for piece in part.pieces() {
            add_unit(piece.unit(), &mut scope.compiled);
        }
        'versions: for version in part.share().versions() {
            scope.compiled.insert(version.shown().id().to_bits());
        }
    }
    scope
}

/// All of the earlier parts' code is linked, so all that it names has to be defined.
fn roots_after(earlier: &[Part], main: ItemId) -> Vec<ItemId> {
    let mut roots = Vec::new();
    for part in earlier {
        roots.extend_from_slice(part.reached());
    }
    roots.push(main);
    roots
}

fn add_unit(unit: &Unit, out: &mut HashSet<u64>) {
    'functions: for named in unit.functions() {
        out.insert(named.id().to_bits());
    }
    'declarations: for named in unit.declarations() {
        out.insert(named.id().to_bits());
    }
}

/// Unless it stands alone, other code may need any of its thunks and recipes.
fn compile<level l>(
    library: &Library<'_, '_>,
    scope: &Scope,
    mut roots: Vec<ItemId>,
    stands_alone: bool,
    fallbacks: &mut Vec<Fallback>,
    workers: &mut Vec<Optimizing>,
    pool: &Pool,
) -> Result<Part, BuildError>
where
    l >= 1,
    logic l
    ensures { IfOk result λ it. IsLibrary library.now → IsPart it }
{
    if let Some(id) = library.clash() {
        return Err(BuildError::SameId(id));
    }
    add_storage(library, scope, &mut roots);
    roots.retain(|id| scope.compiles(library, *id));
    let Work {
        sources,
        mut declarations,
        mut made,
        called,
        reached,
    } = threads::work(library, scope, &roots, pool)?;
    let (sources, called) = (order::distinct(sources), order::distinct(called));
    order::arrange(&roots, &mut made);

    let Left { units, needed } = units::left_by(&made, &reached, library, scope)?;
    let context = units::context_for(&units, library, pool);
    let offered = units::offered(&made, &units, &scope.offers);
    let mut backends = Flat::for_threads(pool.threads(), workers, &offered);
    let declared = copies::to_declare(scope, &made, library);
    let for_copies = copies::wanted_by(&made, &declared);
    let compiled = pieces_of(
        &units,
        &for_copies,
        &context,
        &mut backends,
        stands_alone,
        pool,
    );
    Flat::put_back(&mut backends, workers);
    let (pieces, wanted) = compiled?;
    copies::check_compiled(scope.policy, &pieces, &for_copies)?;

    let settled = direct::settle_all(made, &wanted, &declared);
    let placed = direct::place_all(&settled, library, pool)?;
    let Placed {
        code,
        declarations: mut for_thunks,
    } = placed;
    declarations.append(&mut for_thunks);
    let versions = direct::versions_in(settled);
    let declarations = order::distinct(declarations);
    let share = Share::new(sources, library.limits(), declarations, versions, called);
    let listed = match (scope.is_last, stands_alone) {
        (true, true) => order::sorted(reached),
        (true, false) => Vec::new(),
        (false, _) => needed,
    };
    if scope.policy.fuel > 0 {
        *fallbacks = fallbacks::of(&units, &share, library, &backends);
    }
    let one_pass = Flat::declined_by(&backends);
    Ok(Part::new(share, pieces, code, listed, one_pass))
}

fn add_storage(library: &Library<'_, '_>, scope: &Scope, roots: &mut Vec<ItemId>) {
    library.add_own_storage(roots);
    if scope.is_last {
        library.add_storage_below(roots);
    }
}

fn pieces_of<level l>(
    units: &[Unit],
    for_copies: &[ItemId],
    context: &Context,
    backends: &mut Vec<Flat>,
    stands_alone: bool,
    pool: &Pool,
) -> Result<(Vec<Piece>, Wanted), BuildError>
where
    l >= 1,
    logic l
    ensures { IfOk result (λ it. Every IsPiece it.0) }
{
    let parts = parts_of(units);
    if stands_alone {
        return lanes::with_wanted(&parts, for_copies, context, backends, pool);
    }
    let pieces = lanes::each_crate(&parts, context, backends, pool)?;
    Ok((pieces, Wanted::all()))
}
