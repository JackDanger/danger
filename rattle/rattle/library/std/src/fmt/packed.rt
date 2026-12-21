// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Parts of a hole's options that take little room.

use crate::fmt::Alignment;
use core::marker::Model;

/// A width or a precision, if there is one, in one word.
#[derive(Clone, Copy)]
pub(super) struct Count {
    /// One more than the count, or 0 for none.
    above: usize,
}

impl Model for Count {
    ghost Value = { Option ℕ };
    ghost Count = { λ above. cond (eqb above 0) None (Some (above - 1)) };
}

impl Count {
    #[inline]
    pub(super) fn none() -> Count
        ensures { result ≡ None }
    {
        Count { above: 0 }
    }

    /// `usize::MAX` counts as one less. No text is that long.
    #[inline]
    pub(super) fn of(count: usize) -> Count {
        Count {
            above: count.saturating_add(1),
        }
    }

    #[inline]
    pub(super) fn get(self) -> Option<usize>
        ensures { result ≡ self }
    {
        if self.above == 0 {
            None
        } else {
            Some(self.above - 1)
        }
    }
}

/// The alignment, and whether zeros pad a number, in one byte.
#[derive(Clone, Copy)]
pub(super) struct Placing {
    bits: u8,
}

const ALIGNMENT: u8 = 0b011;
const ZERO: u8 = 0b100;

impl Placing {
    #[inline]
    pub(super) fn new() -> Placing {
        Placing { bits: 0 }
    }

    #[inline]
    pub(super) fn alignment(self) -> Option<Alignment> {
        match self.bits & ALIGNMENT {
            0 => None,
            1 => Some(Alignment::Left),
            2 => Some(Alignment::Right),
            _ => Some(Alignment::Center),
        }
    }

    #[inline]
    pub(super) fn has_zero(self) -> bool {
        self.bits & ZERO != 0
    }

    #[inline]
    pub(super) fn with_alignment(self, alignment: Alignment) -> Placing {
        let bits = match alignment {
            Alignment::Left => 1,
            Alignment::Right => 2,
            Alignment::Center => 3,
        };
        Placing {
            bits: self.bits & ZERO | bits,
        }
    }

    #[inline]
    pub(super) fn with_zero(self, has_zero: bool) -> Placing {
        Placing {
            bits: self.bits & ALIGNMENT | if has_zero { ZERO } else { 0 },
        }
    }
}
