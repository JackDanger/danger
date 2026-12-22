// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Another crate knows what a derive returns.

use models::{Id, Span};
use shapes::{Level, Version};

pub fn goes_by_discriminants() -> bool
    ensures { result ≡ true }
{
    Level::Middle < Level::High
}

pub fn goes_by_the_model(one: &Id, other: &Id) -> bool
    requires { one.now ≡ 3 × other.now ≡ 4 }
    ensures { result ≡ true }
{
    one < other
}

#[derive(PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Release(Version, Option<Level>, Id, Option<Span>);
