// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A ghost field that cites a trait with no named impls.

use core::future::Future;

/// What a future gave.
#[keyed_by(Future)]
pub struct Given<F: Future> {
    start: F,
    output: F::Output,
    ghost is_its: { (now : F) × F-Future.reaches start now (Poll.Ready output) },
}

pub fn given<F: Future>(start: F, output: F::Output) -> Given<F>
    requires { (now : F) × F-Future.reaches start now (Poll.Ready output) }
{
    Given { start, output }
}

pub fn open<F: Future>(it: Given<F>) -> (F, F::Output)
    ensures { (now : F) × F-Future.reaches result.0 now (Poll.Ready result.1) }
{
    let Given { start, output } = it;
    (start, output)
}
