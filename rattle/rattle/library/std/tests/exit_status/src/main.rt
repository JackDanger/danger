// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A `main` that returns an `ExitCode` proves its status.

use std::process::{ExitCode, Termination};

/// Reporting an error prints it, so a `main` that returns a `Result` promises nothing.
#[partial]
#[unconfined]
pub fn reported(is_ok: bool) -> u8
    ensures { result ≡ cond is_ok 0 1 }
{
    let outcome: Result<(), u8> = if is_ok { Ok(()) } else { Err(7) };
    outcome.report().to_u8()
}

fn main() -> ExitCode
    ensures { result ≡ 3 }
{
    let (success, failure) = (ExitCode::SUCCESS.to_u8(), ExitCode::FAILURE.report().to_u8());
    ExitCode::from(success + failure + ExitCode::default().to_u8() + 2)
}
