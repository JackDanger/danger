// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Claims that rest on what reading a clock gives.

use std::time::{Duration, Instant, SystemTime};

pub fn between_two_readings() -> Option<Duration>
    always io { specs.Own specs.AsksLast io.log }
    ensures io { specs.NeverGoesBack io.new → ¬ (result ≡ None) }
{
    let first = Instant::now();
    let second = Instant::now();
    second.checked_duration_since(first)
}

pub fn is_late(start: Instant, allowed: Duration) -> bool
    always io { specs.Own specs.AsksLast io.log }
    ensures io {
        specs.Reads true io.old io.new λ now. result ≡ true → specs.instant start + specs.nanos allowed < now
    }
{
    start.elapsed().as_nanos() > allowed.as_nanos()
}

pub fn has_begun(start: SystemTime) -> bool
    panics_only_if { ⊥ }
    always io { specs.Own specs.AsksLast io.log }
    ensures io {
        specs.Asks false io.old io.new λ it. result ≡ true → (now : ℕ) × (it ≡ Ok now) × specs.system start ≤ now
    }
{
    start.try_elapsed().is_ok()
}
