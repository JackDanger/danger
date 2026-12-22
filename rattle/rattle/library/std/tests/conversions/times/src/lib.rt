// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Deadlines and dates that can be worked out with no clock.

#![total]

use core::ops::Add;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

ghost { from Rattle.std.specs.System.Time use system };

pub fn time_left(start: Instant, now: Instant, patience: Duration) -> Option<Duration>
    ensures { elim result [ Some it ↦ specs.nanos it ≤ specs.nanos patience | None ↦ ⊤ ] }
{
    let deadline = start.checked_add(patience)?;
    now.checked_duration_since(start)?;
    deadline.checked_duration_since(now)
}

pub fn snoozed(alarm: Instant, first: Duration, second: Duration) -> Option<(Duration, bool)>
    ensures { elim result [ Some it ↦ (specs.nanos it.0 ≡ specs.nanos first) × (it.1 ≡ true) | None ↦ ⊤ ] }
{
    let rung = alarm.checked_add(first)?.checked_add(second)?;
    let woken = rung.checked_sub(second).unwrap();
    let early = alarm.duration_since(woken);
    Some((woken.duration_since(alarm), early.is_zero()))
}

pub fn shift_start(week: u16, hour: u8) -> u64
    ensures { result ≡ week * 604800 + hour * 3600 }
{
    let thursday = UNIX_EPOCH.add(Duration::from_secs(week as u64 * 604_800));
    let start = thursday.add(Duration::from_secs(hour as u64 * 3_600));
    let since = start.duration_since(UNIX_EPOCH).unwrap();
    since.as_secs()
}

pub struct Split {
    pub elapsed: Duration,
    pub record: Option<Duration>,
}

pub fn scoreboard(split: &Split, is_aligned: bool) -> String {
    let shown = if is_aligned {
        format!("{:12.3?}", split.elapsed)
    } else {
        format!("{:?}", split.elapsed)
    };
    format!("{shown}, to beat {:?}", split.record)
}

pub fn skew(sent: SystemTime, received: SystemTime) -> (u128, bool)
    ensures apart { result.0 ≡ max (system sent) (system received) - min (system sent) (system received) }
    ensures together { result.1 ≡ eqb (system sent) (system received) }
{
    match received.duration_since(sent) {
        Ok(delay) => (delay.as_nanos(), delay.is_zero()),
        Err(error) => (
            error.duration().as_nanos(),
            sent.duration_since(received).unwrap().is_zero(),
        ),
    }
}
