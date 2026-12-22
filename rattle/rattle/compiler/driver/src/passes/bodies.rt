// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! From a body's text to what it elaborates to, in two steps.

ghost { from Rattle.typeck.specs.Closed use CanElaborate };
ghost { from Rattle.types.specs.Known use IsItem };

use super::arguments::{Arguments, Progress};
use super::{Text, UNCOMPUTED, check_unless_waiting, elaborate_checked, locate_operations};
use crate::batch::Member;
use crate::error::Failure;
use crate::scope::Scope;
use crate::scratch::{Scratch, Types};
use base::ItemId;
use elaborate::{Elaborated, Locations};
use std::marker::Model;
use syntax::{Input, ParsedFile};
use traits::Solver;
use typeck::Closure;
use types::Tested;

type Reads = Option<Vec<ItemId>>;

/// What an item's bodies are made from.
#[derive(Clone, Copy)]
pub(super) enum Code<'a> {
    None,
    Derived,
    Written(Text<'a>),
}

/// Both steps.
pub(super) fn check_whole(
    scope: &Scope,
    scratch: &mut Scratch,
    tested: &mut Tested<'_>,
    file: &ParsedFile,
    member: Option<&Member>,
    id: ItemId,
    text: Text<'_>,
    arguments: &mut Arguments,
    reads: &mut Reads,
) -> Result<Progress<Box<Elaborated>>, Failure> {
    match check_unless_waiting(scope, scratch, file, id, text, arguments, reads)? {
        Progress::Checked(solved) => Ok(Progress::Checked(solved.elaborate(
            scratch, tested, member, reads,
        )?)),
        Progress::Needs(needed) => Ok(Progress::Needs(needed)),
    }
}

/// After a body's last step.
pub(super) fn refuse_if_waiting(
    scope: &Scope,
    scratch: &mut Scratch,
    id: ItemId,
    is_number: bool,
    reads: &Reads,
) -> Result<(), Failure> {
    let Some(constant) = crate::constants::awaited(scope, id, reads) else {
        return Ok(());
    };
    if !is_number {
        scratch.awaited.insert(id, constant);
    }
    Err(Failure::at_item(id, UNCOMPUTED))
}

/// A body whose types are known. Other bodies may be checked before it is elaborated.
#[derive(Drop)]
pub(super) struct Solved<'a> {
    scope: &'a Scope,
    source: Input<'a>,
    id: ItemId,
    text: Text<'a>,
    solver: Solver<'a>,
    function: Closure,
    types: Box<Types>,
    ghost invariant: {
        IsItem scope.now.definitions.items id
          × CanElaborate scope.now.definitions.items solver.inner
              types.inference.inner types.tree function
    },
}

impl<'a> Model for Solved<'a> {
    ghost Value = { ℕ };

    ghost Solved = {
        λ scope source id text solver function types. id
    };
}

impl<'a> Solved<'a> {
    /// Takes the latest body's types out of the buffers.
    pub(super) fn take(
        scope: &'a Scope,
        scratch: &mut Scratch,
        source: Input<'a>,
        id: ItemId,
        text: Text<'a>,
        solver: Solver<'a>,
        function: Closure,
    ) -> Self
        requires item { IsItem scope.now.definitions.items id }
        requires solved {
            CanElaborate scope.now.definitions.items solver.inner scratch.old.inference.inner
              scratch.old.typeck.tree function
        }
    {
        let types = scratch.take_types();
        Solved {
            scope,
            source,
            id,
            text,
            solver,
            function,
            types,
        }
    }

    /// The second step.
    pub(super) fn elaborate(
        self,
        scratch: &mut Scratch,
        tested: &mut Tested<'_>,
        member: Option<&Member>,
        reads: &mut Reads,
    ) -> Result<Box<Elaborated>, Failure> {
        let Solved {
            scope,
            source,
            id,
            text,
            solver,
            function,
            types,
        } = self;
        scratch.put_back_types(types);
        locate_operations(scope, scratch, member, reads.is_some());
        let outcome = elaborate_checked(
            scope, scratch, tested, &solver, source, id, text, function, reads,
        );
        scratch.elaborate.set_locations(Locations::none());
        refuse_if_waiting(scope, scratch, id, matches!(text, Text::Number(..)), reads)?;
        outcome
    }
}
