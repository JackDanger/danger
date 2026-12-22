// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a proof can learn from `join`, `concat` and `replacen`.

fn pair(first: &str, second: &str) -> String
    ensures { result ≡ first.now ++ ([ 44 ] ++ second.now) }
{
    let parts = [first, second];
    parts.as_slice().join(",")
}

fn twice(text: String) -> String
    ensures { result ≡ text ++ text }
{
    let parts = [text.clone(), text];
    parts.as_slice().concat()
}

fn unchanged(text: &str, needle: &str) -> String
    ensures { result ≡ text.now }
{
    text.replacen(needle, "!", 0)
}
