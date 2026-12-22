// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The three steps' contracts compose.

ghost { from Rattle.codegen.specs.Program use IsBuiltFrom, code_of };
ghost { from RattleLemmas.Results use IfOk };
ghost { from std.List use map };

use base::ItemId;
use codegen::{BuildError, Linked, Neighbors, Unit, compile_piece, executable_for, link_pieces};
use limits::CompilationConfig;
use pool::Pool;
use runtime::RuntimeConfig;

/// The code is that of `unit`, and the theorem is about `proved`.
pub fn build<level l, N: Neighbors>(
    unit: &Unit,
    neighbors: &N,
    proved: &[Unit],
    main: ItemId,
    limits: CompilationConfig,
    config: RuntimeConfig,
    pool: &Pool,
) -> Result<Vec<u8>, BuildError>
where
    l >= 1,
    logic l
    ensures {
        IfOk result (λ bytes. IsBuiltFrom limits config (map code_of proved.now) main bytes)
    }
{
    let piece = compile_piece(unit, neighbors)?;
    let mut pieces = Vec::new();
    pieces.push(piece);

    let linked: Linked = link_pieces(pieces, main, limits, config, pool)?;
    let bytes = executable_for(proved, main, limits, &linked)?;
    Ok(bytes.to_vec())
}
