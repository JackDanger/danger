// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Offering a function of a proved build to a backend that the caller supplies.

ghost { from Rattle.codegen.specs.Internal.Backend use IsOptimized };
ghost { from Rattle.codegen.specs.Internal.Code use IsCode };
ghost { from RattleLemmas.Options use IfSome };

use base::ItemId;
use layout::Layouts;
use mir::Function;
use x64_backend::{Compiled, Signatures};

/// This crate's proofs rest on the contract alone, so they don't wait for the backend's.
pub trait ProvedBackend<level l>
where
    l >= 1,
    logic l
{
    /// `None` leaves the function to the one-pass backend.
    fn compile_proved<'a>(
        &mut self,
        id: ItemId,
        function: &'a Function<'a>,
        layouts: &'a Layouts<'a>,
        signatures: &'a Signatures<'a>,
    ) -> Option<Compiled>
        ensures has_bytes { IfSome result λ it. 0 < length it.code.bytes }
        ensures is_optimized {
            IfSome result (IsOptimized id function.now layouts.now signatures.now)
        };
}

/// For a build that has only the one-pass backend.
#[derive(Drop)]
pub struct NoBackend;

impl ProvedBackend for NoBackend {
    #[total]
    fn compile_proved<'a>(
        &mut self,
        _id: ItemId,
        _function: &'a Function<'a>,
        _layouts: &'a Layouts<'a>,
        _signatures: &'a Signatures<'a>,
    ) -> Option<Compiled> {
        None
    }
}

#[never_panics]
pub(crate) fn optimize<'a, B: ProvedBackend>(
    backend: &mut B,
    id: ItemId,
    function: &'a Function<'a>,
    layouts: &'a Layouts<'a>,
    signatures: &'a Signatures<'a>,
) -> Option<Compiled>
    ensures { IfSome result (IsCode id function.now layouts.now signatures.now) }
{
    let compiled = backend.compile_proved(id, function, layouts, signatures)?;
    Some(compiled)
}
