// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

fn main() -> u8
    ensures { result ≤ 3 + length this-call.inputs.arguments }
    always io { length (specs.all_calls io.log) ≤ length this-call.inputs.environment }
{
    3
}
