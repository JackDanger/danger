// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A clause passes a bound's members whole.

ghost { from Rattle.std.specs.Concurrency.Future use RunEnds, RunMayPanic };

use core::future::Future;
use core::task::{Context, Poll};

/// Polls it once, and then drops it.
pub fn try_now<F: Future + Drop>(mut future: F, context: &mut Context<'_>) -> Poll<F::Output>
    requires { F-Future.reaches future future Poll.Pending }
    total_if { RunEnds F-Future F-Drop this-call future }
    panics_only_if { RunMayPanic F-Future F-Drop this-call future }
{
    F::poll(&pin mut future, context)
}
