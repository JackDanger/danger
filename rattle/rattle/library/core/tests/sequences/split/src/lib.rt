// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a proof can learn from the iterators over a text's parts.

#![total]

/// The loop ends for any needle, the empty one too.
fn has_empty_part(text: &str, needle: &str) -> bool {
    for part in text.split(needle) {
        if part.is_empty() {
            return true;
        }
    }
    false
}

fn first_part(text: &str) -> &str
    ensures { (rest : List ℕ) × (text.now ≡ result.now ++ rest) }
{
    match text.split(',').next() {
        Some(part) => part,
        None => text,
    }
}

fn whole(text: &str) -> Option<&str>
    ensures { result ≡ Some text }
{
    text.rsplitn(1, ' ').next()
}

fn last_place(text: &str, needle: &str) -> Option<usize>
    ensures { (place : ℕ) → result ≡ Some place → take (length needle.now) (drop place text.now) ≡ needle.now }
{
    Some(text.rmatch_indices(needle).next()?.0)
}

fn longest_line(text: &str) -> usize {
    let mut longest = 0;
    for line in text.lines().rev() {
        if line.len() > longest {
            longest = line.len();
        }
    }
    longest
}

fn first_line(text: &str) -> Option<&str>
    ensures { (line : _) → result ≡ Some line → ¬ (line.now ≡ [ specs.lines.line_feed ]) }
{
    text.lines().next()
}
