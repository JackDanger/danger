// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! One function's machine code, from whichever backend takes it.

mod bounds;
pub(crate) mod optimize;
mod reprs;
pub(crate) mod uncompiled;

ghost { from Rattle.codegen.specs.Internal.Code use IsCode };
ghost { from RattleLemmas.Results use IfOk };

use crate::code::optimize::{ProvedBackend, optimize};
use crate::define::{PROVED_ONLY, Scratch};
use base::ItemId;
pub use bounds::has_few_terms;
use layout::Layouts;
use mir::Function;
pub use reprs::covers_signature;
use x64_backend::{Compiled, Refusal, Signatures, compile};

#[never_panics]
pub(crate) fn compile_function<'a, B: ProvedBackend>(
    id: ItemId,
    function: &'a Function<'a>,
    layouts: &'a Layouts<'a>,
    signatures: &'a Signatures<'a>,
    backend: &mut B,
    scratch: &mut Scratch,
) -> Result<Compiled, Refusal>
    ensures { IfOk result (IsCode id function.now layouts.now signatures.now) }
{
    if !has_few_terms(function) {
        return Err(Refusal::LargeTable);
    }
    if let Some(code) = optimize(backend, id, function, layouts, signatures) {
        return Ok(code);
    }

    let x64 = &mut scratch.x64;
    let code = compile(id, function, layouts, signatures, PROVED_ONLY, x64)?;
    crate::scopes::check_distinct(&code.slots)?;
    Ok(code)
}
