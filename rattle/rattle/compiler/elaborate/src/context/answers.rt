// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Remembering what has been worked out for each type.

ghost { from native.List use length as vec_len };

use types::Ty;

/// By entry of the inference table. Clearing it takes no time, however long that is.
#[derive(Drop)]
pub(crate) struct Answers<T> {
    /// Each with the round that it holds for.
    by_type: Vec<(u32, T)>,
    round: u32,
}

impl<T: Copy> Answers<T> {
    pub fn new() -> Self {
        Answers {
            by_type: Vec::new(),
            round: 1,
        }
    }

    pub fn clear(&mut self) {
        match self.round.checked_add(1) {
            Some(next) => self.round = next,
            None => *self = Answers::new(),
        }
    }

    #[inline(always)]
    pub fn get(&self, ty: Ty) -> Option<T> {
        let (round, answer) = *self.by_type.get(ty.index() as usize)?;
        if round == self.round {
            Some(answer)
        } else {
            None
        }
    }

    #[inline(always)]
    pub fn set(&mut self, ty: Ty, answer: T) {
        let index = ty.index() as usize;
        if self.by_type.len() <= index {
            self.grow(index + 1, answer);
        }
        self.by_type[index] = (self.round, answer);
    }

    #[cold]
    #[inline(never)]
    fn grow(&mut self, len: usize, filler: T)
        ensures { vec_len self.new.by_type ≡ len }
    {
        self.by_type.resize(len, (0, filler));
    }
}
