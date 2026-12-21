// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! One variant's fields, and the size that an order of them takes.

use layout::Layout;

/// What a field that can't be seen is taken to be, in size and in alignment.
const LIKELY_BYTES: u64 = 8;

#[derive(Clone, Copy)]
pub struct Field {
    pub(crate) number: u32,
    /// Where it is written, which breaks ties.
    pub(crate) position: u32,
    pub(crate) layout: Layout,
}

pub(crate) fn numbers(fields: &[Field]) -> Vec<u32> {
    let mut all = Vec::new();
    for field in fields {
        all.push(field.number);
    }
    all
}

/// Whether this order is smaller if each field that can't be seen is a word, and no larger if each is
/// a byte. The layouts are by number.
pub fn looks_smaller(layouts: &[Option<Layout>], order: &[u32]) -> bool {
    let mut moved = Vec::new();
    for &number in order {
        if let Some(layout) = layouts.get(number as usize) {
            moved.push(*layout);
        }
    }
    size_if(&moved, LIKELY_BYTES) < size_if(layouts, LIKELY_BYTES)
        && size_if(&moved, 1) <= size_if(layouts, 1)
}

fn size_if(layouts: &[Option<Layout>], unseen_bytes: u64) -> u64 {
    let mut extent = Extent::of(0);
    for found in layouts {
        match *found {
            Some(layout) => extent.add(layout.size(), layout.align()),
            None => extent.add(unseen_bytes, unseen_bytes),
        };
    }
    extent.size()
}

/// The fields that have been placed so far.
#[derive(Clone, Copy)]
pub(crate) struct Extent {
    end: u64,
    align: u64,
}

impl Extent {
    pub(crate) fn of(end: u64) -> Self {
        Extent { end, align: 1 }
    }

    /// Gives the field's offset.
    pub(crate) fn add(&mut self, size: u64, align: u64) -> u64 {
        let offset = round_up(self.end, align);
        self.end = offset.saturating_add(size);
        self.align = self.align.max(align);
        offset
    }

    pub(crate) fn size(self) -> u64 {
        round_up(self.end, self.align)
    }
}

fn round_up(offset: u64, align: u64) -> u64 {
    let mask = align.saturating_sub(1);
    offset.saturating_add(mask) & !mask
}
