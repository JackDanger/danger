// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A `dyn` of a type with some hundred parts leads to its copy.

use core::marker::PhantomData;
use trees::{Mark, Six, through};

fn main() -> u8 {
    through(&Mark::<Six<u8>>(PhantomData))
}
