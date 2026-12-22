// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The steps of a whole-program build, one at a time.

use crate::samples::id;
use base::ItemId;
use codegen::{
    BuildError, Declarations, Draft, Header, Neighbors, NoBackend, Piece, ProvedBackend, Scratch,
    Unit, Wanted, draft_piece, executable_for, link_pieces,
};
use layout::Layouts;
use limits::CompilationConfig;
use mir::Function;
use o3_worker::Worker;
use object::Symbol;
use pool::Pool;
use std::sync::Arc;
use x64_backend::{Compiled, Signatures};

#[derive(Clone, Copy)]
pub enum Level {
    OnePass,
    O3,
}

#[derive(Drop)]
pub struct O3(pub Worker);

impl ProvedBackend for O3 {
    fn compile_proved<'a>(
        &mut self,
        id: ItemId,
        function: &'a Function<'a>,
        layouts: &'a Layouts<'a>,
        signatures: &'a Signatures<'a>,
    ) -> Option<Compiled> {
        self.0.compile(id, function, layouts, signatures).ok()
    }
}

#[derive(Drop)]
struct NoHeaders(Declarations);

impl Neighbors for NoHeaders {
    fn declarations(&self) -> &Declarations {
        &self.0
    }

    fn callees(&self, _unit: &Unit) -> &[ItemId] {
        &[]
    }

    fn header(&self, _id: ItemId) -> Option<&Header> {
        None
    }
}

/// The code of `program`, with the extras that `other` needs.
pub fn pieces(
    program: &Unit,
    other: &Unit,
    level: Level,
    backend: &mut O3,
    pool: &Pool,
) -> Result<Vec<Piece>, BuildError> {
    let wanted = reached(&drafts(other, level, backend, pool)?);
    let mut pieces = Vec::new();
    for draft in drafts(program, level, backend, pool)? {
        pieces.push(draft.finish(&wanted));
    }
    Ok(pieces)
}

/// Each item is a piece by itself.
fn drafts(
    program: &Unit,
    level: Level,
    backend: &mut O3,
    pool: &Pool,
) -> Result<Vec<Draft>, BuildError> {
    let (mut parts, mut declared) = (Vec::new(), Vec::new());
    for it in program.functions() {
        parts.push(Unit::new(vec![it.clone()], Vec::new()));
    }
    for it in program.declarations() {
        parts.push(Unit::new(Vec::new(), vec![it.clone()]));
        declared.push(it);
    }

    let neighbors = NoHeaders(Declarations::new(&declared, CompilationConfig::default(), pool));
    let (mut drafts, mut scratch) = (Vec::new(), Scratch::new());
    for part in parts {
        let unit = Arc::new(part);
        drafts.push(match level {
            Level::OnePass => draft_piece(unit, &neighbors, &mut NoBackend, &mut scratch)?,
            Level::O3 => draft_piece(unit, &neighbors, backend, &mut scratch)?,
        });
    }
    Ok(drafts)
}

fn reached(drafts: &[Draft]) -> Wanted {
    let mut all = Vec::new();
    for draft in drafts {
        all.push(draft);
    }
    Wanted::reached(&all)
}

pub fn finish(program: Unit, pieces: Vec<Piece>, pool: &Pool) -> Result<(), BuildError> {
    let linked = link_pieces(
        pieces,
        id("main"),
        CompilationConfig::default(),
        codegen::runtime_config(),
        pool,
    )?;
    executable_for(
        &[program],
        id("main"),
        CompilationConfig::default(),
        &linked,
    )?;
    Ok(())
}

pub fn defines(pieces: &[Piece], symbol: Symbol) -> bool {
    for piece in pieces {
        for definition in piece.definitions() {
            if definition.symbol() == symbol {
                return true;
            }
        }
    }
    false
}
