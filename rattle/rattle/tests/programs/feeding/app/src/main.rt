// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![total]

use sinks::{Both, last, relayed};

fn main() -> u8
    ensures { result ≡ 7 }
{
    let inner = Both { first: 2u8, second: 7u8 };
    relayed(&(), last(&Both { first: 1u8, second: inner }))
}
