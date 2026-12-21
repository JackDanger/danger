// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

ghost { from Rattle.encoding.specs.Format use ◌>>=◌ };
ghost { from Rattle.object.specs.Formats.Batch use format as format_of_Batch };
ghost { use Rattle.object.specs.Object as spec };
ghost { from RattleLemmas.Lists use slice as slice_range };

use crate::Definition;
use encoding::{DecodeError, Decoder, Encode, Encoder};
use std::marker::Model;
use std::sync::Arc;

/// Definitions that were compiled together. A clone shares them, so making an object copies no code.
#[derive(Drop)]
pub struct Batch {
    all: Arc<Vec<Definition>>,
    start: usize,
    end: usize,
    ghost invariant: {
        (start ≤ end) × (end ≤ length all)
    },
}

impl Model for Batch {
    ghost Value = { List spec.Definition };

    ghost Batch = {
        λ all start end. slice_range all start end
    };
}

impl Batch {
    pub fn new(definitions: Vec<Definition>) -> Self
        ensures { result ≡ definitions }
    {
        Batch {
            start: 0,
            end: definitions.len(),
            all: Arc::new(definitions),
        }
    }

    /// It shares those definitions.
    pub fn part(&self, start: usize, end: usize) -> Self
        requires { (start ≤ end) × (end ≤ length self.now) }
        ensures { result ≡ slice_range self.now start end }
    {
        Batch {
            all: self.all.clone(),
            start: self.start + start,
            end: self.start + end,
        }
    }

    #[inline]
    pub fn definitions(&self) -> &[Definition]
        ensures { result.now ≡ self.now }
    {
        &self.all.as_slice()[self.start..self.end]
    }

    /// Whether both are the same part of what one call of `new` took.
    pub fn is_shared_with(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.all, &other.all) && self.start == other.start && self.end == other.end
    }
}

impl Clone for Batch {
    ghost { from Rattle.core.specs.Traits.Clone use always };

    ghost is_clone = { λ original clone. clone ≡ original };
    ghost exact = { always };

    fn clone(&self) -> Self {
        Batch {
            all: self.all.clone(),
            start: self.start,
            end: self.end,
        }
    }
}

impl Encode for Batch {
    ghost format = { format_of_Batch };

    fn encode(&self, out: &mut Encoder) {
        out.write_list(self.definitions());
    }

    fn decode(input: &mut Decoder<'_>) -> Result<Self, DecodeError> {
        Ok(Batch::new(input.read_list()?))
    }
}
