// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A prize that only one thread can win, by a `compare_exchange` that isn't `SeqCst`.

use core::marker::Owns;
use core::sync::atomic::{AtomicBool, Ordering};

pub struct Contest(AtomicBool);

unsafe impl Owns for Contest {
    ghost Value = { Unit };
    ghost decode = { λ _ _. tt };
    ghost definition = { specs.definition Self-mir };
}

#[total]
pub fn claim(contest: &Contest) -> bool
    ensures* { specs.prize_if result-mir }
{
    match contest.0.compare_exchange(false, true, Ordering::AcqRel, Ordering::Acquire) {
        Ok(_) => true,
        _ => false,
    }
}
