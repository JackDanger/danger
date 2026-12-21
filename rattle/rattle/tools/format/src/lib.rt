// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The formatter.
//!
//! The layout rules have no spec. Instead, [`format`] compares their output with its input, and
//! that comparison is proved against `specs/Formatting.antt`.

#![targets("x86_64-linux")]

ghost { from Rattle.format.specs.Formatting use IsReformatted };
ghost { from RattleLemmas.Results use IfOk };

mod document;
mod rules;
mod tokens;
mod tree;

use base::{SourceFile, Span};

#[derive(Clone, Copy, Debug)]
pub enum Error {
    /// The span counts from `origin`.
    Syntax {
        origin: u32,
        span: Span,
        error: syntax::Error,
    },
    OutputTooLarge,
    /// The new layout would read differently, as `1 .0` would without its space.
    WouldChangeProgram,
}

pub fn format(source: &SourceFile) -> Result<SourceFile, Error>
    ensures { IfOk result (IsReformatted source.now) }
{
    let file = syntax::parse_borrowed(source);
    let nodes = tree::read(&file)?;
    let Ok(text) = String::from_utf8(rules::lay_out(nodes.as_slice())) else {
        return Err(Error::WouldChangeProgram);
    };
    let Ok(output) = SourceFile::new(text) else {
        return Err(Error::OutputTooLarge);
    };

    if tokens::are_same(source.as_str().as_bytes(), output.as_str().as_bytes())
        && syntax::is_same_program(source, &output)
    {
        return Ok(output);
    }
    Err(Error::WouldChangeProgram)
}
