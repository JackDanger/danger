// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

fn main() -> u8
    ensures { result ≡ 3 }
    always io { specs.Own (λ calls. length calls ≤ 5) io.log }
    ensures io { length (specs.all_calls io.log) < result }
{
    3
}
