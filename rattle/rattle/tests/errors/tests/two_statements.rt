// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// The parser takes `always {` for a clause, so it guesses that the item ends after the call.
fn main() {
    #[cfg(test)]
    fn f<T>() where T: for<'a> always {}
    unreachable!();
}
