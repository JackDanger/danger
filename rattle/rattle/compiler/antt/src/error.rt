// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Why a check failed.

use crate::Location;

/// Each message is in antt's words, and may end with advice.
#[derive(Debug, Drop)]
pub enum Error {
    /// antt rejected part of a file, a snippet or a definition.
    Rejected { location: Location, message: String },
    /// A definition cites an item that doesn't exist.
    Undefined { location: Location, message: String },
    /// Anything with no location, like interfaces that disagree.
    Other { message: String },
}
