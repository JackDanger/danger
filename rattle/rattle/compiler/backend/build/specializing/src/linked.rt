// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Linking parts.

ghost { from Rattle.beside.specs.Beside use LacksAll };
ghost { from Rattle.codegen.specs.Internal.Index use Every };
ghost {
  from Rattle.specialized.specs.Internal.Verdict use copies_in, copy_in, shown_in, versions_of
};
ghost { use Rattle.specializing.specs.Internal.Files as spec };
ghost {
  from Rattle.specializing.specs.Internal.Parts use AreJoined, IsLinked, IsLinkedBeside, IsPart
};
ghost { from Rattle.x64_linking.specs.Foreign use HoldsForeign };
ghost { from RattleLemmas.Results use IfOk };
ghost { from RattleMirOptimizer.Foreign use Foreign, IsTame };

use crate::part::Part;
use crate::share::{Share, Version};
use crate::verdict::shown_in;
use base::ItemId;
use codegen::{BuildError, Named, Piece, link_with};
use limits::CompilationConfig;
use mir::PackedFunction;
use object::Definition;
use pool::Pool;
use runtime::RuntimeConfig;
use std::marker::Model;

/// An executable, with the origin of all its code. Nothing is proved of it until [`crate::executable_for`].
#[derive(Drop)]
pub struct Linked {
    shares: Vec<Share>,
    code: codegen::Linked,
    reached: Vec<ItemId>,
    one_pass: Vec<ItemId>,
}

impl Model for Linked {
    ghost Value = { spec.Linked };

    ghost Linked = {
        λ shares code reached one_pass. record {
          shares = shares;
          code = code;
          reached = reached;
          one_pass = one_pass;
        }
    };
}

impl Linked {
    #[total]
    pub(crate) fn new(
        shares: Vec<Share>,
        code: codegen::Linked,
        reached: Vec<ItemId>,
        one_pass: Vec<ItemId>,
    ) -> Self
        ensures {
            result ≡ record {
              shares = shares;
              code = code;
              reached = reached;
              one_pass = one_pass;
            }
        }
    {
        Linked {
            shares,
            code,
            reached,
            one_pass,
        }
    }

    #[total]
    pub(crate) fn shares(&self) -> &[Share]
        ensures { result.now ≡ self.now.shares }
    {
        &self.shares
    }

    #[total]
    pub(crate) fn code(&self) -> &codegen::Linked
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

    /// The functions that `flat` left to the one-pass backend, such as shared generic code.
    #[total]
    pub fn one_pass_functions(&self) -> &[ItemId]
        ensures { result.now ≡ self.now.one_pass }
    {
        &self.one_pass
    }

    /// How many functions were compiled without being packed.
    pub fn direct_functions(&self) -> usize {
        let mut count = 0usize;
        'shares: for share in self.shares() {
            'versions: for it in share.versions() {
                count = count.saturating_add(it.is_direct() as usize);
            }
        }
        count
    }
}

/// This doesn't check that the parts fit together.
pub fn link_parts<level l>(
    parts: Vec<Part>,
    main: ItemId,
    limits: CompilationConfig,
    config: RuntimeConfig,
    pool: &Pool,
) -> Result<Linked, BuildError>
where
    l >= 1,
    logic l
    ensures { IfOk result λ it. Every IsPart parts → IsLinked config it }
{
    let linked = link_beside(parts, Vec::new(), main, limits, config, pool)?;
    Ok(linked)
}

/// The same, with the code of functions that have no MIR.
pub(crate) fn link_beside<level l>(
    parts: Vec<Part>,
    mut more: Vec<Definition>,
    main: ItemId,
    limits: CompilationConfig,
    config: RuntimeConfig,
    pool: &Pool,
) -> Result<Linked, BuildError>
where
    l >= 1,
    logic l
    ensures {
        IfOk result λ it.
          Every IsPart parts
          → (foreign : Foreign) → HoldsForeign config.uses_avx512 foreign more
          → IsTame foreign
          → IsLinkedBeside foreign config it
    }
{
    let (mut reached, mut one_pass) = (Vec::new(), Vec::new());
    for part in &parts {
        reached.extend_from_slice(part.reached());
        one_pass.extend_from_slice(part.one_pass());
    }
    let (shares, pieces, mut direct) = join(parts);
    check_ids(more.as_slice(), shares.as_slice())?;
    direct.append(&mut more);
    let copies = declared_in(&shares);
    let code = link_with(pieces, direct, &copies, main, limits, config, pool)?;
    Ok(Linked::new(shares, code, reached, one_pass))
}

fn check_ids(more: &[Definition], shares: &[Share]) -> Result<(), BuildError>
    ensures { IfOk result λ _. LacksAll more.now (shown_in (versions_of shares.now)) }
{
    let changed = shown_in(shares);
    beside::check_ids(more, changed.as_slice())?;
    Ok(())
}

/// The copies that the link puts behind descriptors, with their descriptions.
pub(crate) fn declared_in(shares: &[Share]) -> Vec<Named<PackedFunction>>
    ensures { result ≡ copies_in (versions_of shares.now) }
{
    let mut all = Vec::new();
    for share in shares {
        add_declared(share.versions(), &mut all);
    }
    all
}

fn add_declared(versions: &[Version], out: &mut Vec<Named<PackedFunction>>)
    ensures { out.new ≡ out.old ++ copies_in versions.now }
{
    for version in versions {
        add_if_declared(version, out);
    }
}

fn add_if_declared(version: &Version, out: &mut Vec<Named<PackedFunction>>)
    ensures { out.new ≡ out.old ++ copy_in version.now }
{
    let Some(description) = version.description() else {
        return;
    };
    if version.has_thunk() {
        let shown = version.shown();
        out.push(Named::new(shown.id(), shown.name().clone(), description.clone()));
    }
}

fn join<level l>(parts: Vec<Part>) -> (Vec<Share>, Vec<Piece>, Vec<Definition>)
where
    l >= 1,
    logic l
    ensures { AreJoined parts result.0 result.1 result.2 }
{
    let (mut shares, mut pieces, mut direct) = (Vec::new(), Vec::new(), Vec::new());
    for part in parts {
        add(part, &mut shares, &mut pieces, &mut direct);
    }
    (shares, pieces, direct)
}

fn add(
    part: Part,
    shares: &mut Vec<Share>,
    all_pieces: &mut Vec<Piece>,
    all_code: &mut Vec<Definition>,
)
    ensures share { shares.new ≡ shares.old ++ [ part.share ] }
    ensures pieces { all_pieces.new ≡ all_pieces.old ++ part.pieces }
    ensures code { all_code.new ≡ all_code.old ++ part.code }
{
    let (share, mut pieces, mut code) = part.into_parts();
    shares.push(share);
    all_pieces.append(&mut pieces);
    all_code.append(&mut code);
}
