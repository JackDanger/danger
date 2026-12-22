// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Marks that outlast a borrow of the items.

ghost { from Rattle.types.specs.Internal.Library use MarksLibraryIf };
ghost { from Rattle.types.specs.Internal.Stamp use stamped };
ghost { from Rattle.types.specs.Checks.Tested use AreTested };

use crate::items::stamp::Stamp;
use std::sync::Arc;

/// What a [`super::Tested`] had marked. It counts until the items change.
#[derive(Drop)]
pub struct KeptMarks {
    pub(super) stamp: Arc<Stamp>,
    pub(super) marks: Vec<bool>,
    pub(super) has_library: bool,
    ghost fit: {
        length marks
        ≡ length (stamped (stamp)).shared + length (stamped (stamp)).added
    },
    ghost are_tested: { AreTested (stamped (stamp)) marks },
    ghost library: { MarksLibraryIf has_library (stamped (stamp)) marks },
}
