// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Total callers that compare spans of time, or convert them from floats.

#![total]

use core::time::Duration;

pub fn half_second() -> u128
    ensures { result ≡ 500 }
{
    Duration::from_secs_f64(0.5).as_millis()
}

pub fn or_zero(secs: f64) -> Duration {
    if 0.0 <= secs && secs < 18446744073709551616.0 { Duration::from_secs_f64(secs) } else { Duration::ZERO }
}

pub fn is_same(nanos: u64) -> bool
    ensures { result ≡ true }
{
    Duration::from_nanos(nanos) == Duration::from_nanos(nanos)
}

pub fn left(now: Duration, deadline: Duration) -> u128
    ensures { 0 < result }
{
    if now < deadline { deadline.as_nanos() - now.as_nanos() } else { 1 }
}
