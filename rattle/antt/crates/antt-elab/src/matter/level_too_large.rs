// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `LevelTooLarge`: a universe level, written or inferred, is beyond the kernel's bound.

use super::{Worded, Wording};

shaped! {
/// What is found.
pub enum Finding in LevelTooLarge {
    /// A written level, or a part of one, comes out above `most`, the kernel's bound for written levels.
    BeyondTheBoundForWrittenLevels = "level-beyond-the-bound-for-written-levels" { most: u64 },
    /// A level that the text leaves to antt comes out at `least` or more, which is above `most`, the kernel's bound.
    InferredBeyondTheBound = "inferred-level-beyond-the-bound" { least: u64, most: u64 },
}
}

impl Worded for Finding {
    fn word(&self, to: &mut Wording) {
        match self {
            Finding::BeyondTheBoundForWrittenLevels { most } => {
                to.words("a universe level beyond the kernel's bound of ")
                    .number(*most)
                    .words(" for written levels");
            }
            Finding::InferredBeyondTheBound { least, most } => {
                to.words("antt infers a universe level of at least ")
                    .number(*least)
                    .words(" here, and the kernel takes none above ")
                    .number(*most);
            }
        }
    }
}
