// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// Unlike a bound inside a supertrait, a `where` clause has to be met by the trait's users.

trait Unit {
    type Raw;
}

trait Cloning: Unit
where
    Self::Raw: Clone,
{
}

fn cloning<T: Cloning>() {}
