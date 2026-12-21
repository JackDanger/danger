// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use crate::first_zero;

#[test]
fn finds_the_first_of_two() {
    assert!(first_zero(&[3, 0, 0]) == 1);
}

#[test]
fn gives_the_length_if_there_is_none() {
    assert!(first_zero(&[3, 4]) == 2);
    assert!(first_zero(&[]) == 0);
}
