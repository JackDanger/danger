// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A constant can't see a location, which would differ if each use ran its body again.

#![dialect(Rust)]

use core::panicking::{Location, caller};

#[track_caller]
const fn is_placed() -> bool {
    matches!(caller(), Location::At(..))
}

#[track_caller]
fn placed() -> (String, Location) {
    const { (String::new(), caller()) }
}
