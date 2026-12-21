// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#[cfg(not(test))]
fn negated() {}

#[cfg_attr(test, total)]
fn marked() {}

#[test]
#[doc = call!(x#"""#)]
fn first() {}

pub fn swallowed() {}

#[test]
#[doc = call!(x#"""#)]
fn second() {}
