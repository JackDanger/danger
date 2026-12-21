// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A bound on references compares them at one type.

pub fn are_equal<T, U>(left: &T, right: &U) -> bool
where
    for<'a> &'a T: PartialEq,
{
    left == right
}
