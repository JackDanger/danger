// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use core::time::Duration;

fn total() -> u128
    ensures { result ≡ 3250 }
{
    let mut span = Duration::from_secs(1) + Duration::from_millis(750);
    span *= 4;
    span -= Duration::from_micros(500_000);
    span /= 2;
    span.as_millis()
}

fn remaining(limit: Duration, used: Duration) -> Duration
    ensures { specs.nanos result ≡ specs.nanos limit - specs.nanos used }
{
    if used <= limit { limit - used } else { Duration::ZERO }
}

fn doubled(span: Duration) -> Duration
    ensures { specs.nanos span ≤ specs.nanos result }
{
    if span.as_secs() < 1000 { 2 * span } else { span }
}

fn day() -> u64
    ensures { result ≡ 86400 }
{
    (Duration::from_hours(23) + Duration::from_mins(59) + Duration::new(59, 1_000_000_000)).as_secs()
}
