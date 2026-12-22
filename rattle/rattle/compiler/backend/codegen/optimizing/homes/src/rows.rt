// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What is known of each local. Statement `n` reads at point `2 n` and writes at the next one.

use crate::{Cut, LARGEST_IN_REGISTERS, LARGEST_OPENED, LARGEST_PAIR};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Form {
    Scalars,
    Words,
    Memory,
    Relay,
    Lent,
}

/// Another local, and how far into the larger of the two the smaller one lies.
#[derive(Clone, Copy)]
pub(crate) struct Relative {
    pub(crate) row: usize,
    pub(crate) offset: u64,
}

#[derive(Clone, Copy)]
pub(crate) struct Mention {
    pub(crate) point: u64,
    /// What a write copies from, or what a read is a field of.
    pub(crate) relative: Option<Relative>,
}

/// What a wide load costs that has to wait for narrower stores.
pub(crate) const STALL: u64 = 16;

/// Each use counts as often as it is thought to run.
#[derive(Clone, Copy)]
pub(crate) struct Uses {
    pub(crate) written: u64,
    /// It comes whole from memory, or goes there.
    pub(crate) loaded: u64,
    pub(crate) stored: u64,
    pub(crate) read_whole: u64,
    /// A part that fits registers is read, at so many places.
    pub(crate) peeked: u64,
    pub(crate) peeks: u64,
    /// What these uses cost if it lives in memory.
    pub(crate) in_memory: u64,
    /// How often wide moves would copy it out of memory.
    pub(crate) copied: u64,
    /// Some statement would store its scalars one by one.
    pub(crate) is_built: bool,
    /// A callee wrote it, last after calls of this weight.
    pub(crate) is_filled: bool,
    pub(crate) calls_before: u64,
    /// How many of its writes the next statement stores.
    pub(crate) relayed: usize,
    /// How many of its writes are from fields, or are stored next.
    pub(crate) built_or_relayed: usize,
    /// Some write builds it inside the value that the next statement builds.
    pub(crate) is_wrapped: bool,
    /// Each write from fields leaves some piece unset.
    pub(crate) is_sparse: bool,
    /// A large local is a field of it.
    pub(crate) has_large_field: bool,
    /// Code writes its scalars one by one.
    pub(crate) is_parted: bool,
    /// Only registers will do, if it fits them, and it shares nothing.
    pub(crate) is_pinned: bool,
    /// How many of its writes load it, and whether some use needs it in the frame.
    pub(crate) loads: usize,
    pub(crate) is_wanted: bool,
}

#[derive(Drop)]
pub(crate) struct Row {
    pub(crate) cut: Cut,
    pub(crate) form: Form,
    pub(crate) is_parameter: bool,
    /// It stands for the storage that the local points to.
    pub(crate) is_storage: bool,
    /// It has the bytes of storage, which starts at these points.
    pub(crate) is_spare: bool,
    /// Stores of less than a word fill this spare, so words would have to be put together.
    pub(crate) is_narrow: bool,
    pub(crate) opens: Vec<Mention>,
    pub(crate) uses: Uses,
    pub(crate) reads: Vec<Mention>,
    pub(crate) writes: Vec<Mention>,
    /// Where each range of points at which the value is needed starts, and the point after it.
    pub(crate) live: Vec<u64>,
}

/// What a link's statement does.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Way {
    /// It copies the part out of the whole.
    Out,
    /// It builds the whole, with the part as a field.
    In,
    /// It returns the part, which is the whole.
    Returned,
    /// The part, which is the whole, arrives as an argument.
    Received,
}

/// A copy that is no code if the part lies this far into the whole.
#[derive(Clone, Copy)]
pub(crate) struct Link {
    pub(crate) whole: usize,
    pub(crate) part: usize,
    pub(crate) offset: u64,
    pub(crate) weight: u64,
    /// How many bytes it moves, by weight.
    pub(crate) gain: u64,
    pub(crate) way: Way,
    /// What the copy costs from memory to memory, by weight.
    pub(crate) copy: u64,
    /// Its ends were in memory, but not in line.
    pub(crate) is_missed: bool,
}

impl Link {
    /// Where the copy comes from, and where it goes.
    pub(crate) fn ends(&self) -> (usize, usize)
        ensures {
            (result ≡ (self.now.whole, self.now.part)) ⊎ (result ≡ (self.now.part, self.now.whole))
        }
    {
        if self.way == Way::Out {
            (self.whole, self.part)
        } else {
            (self.part, self.whole)
        }
    }
}

impl Row {
    pub(crate) fn new(mut cut: Cut, storage: u64) -> Row {
        let is_storage = storage > 0;
        if is_storage {
            cut.size = storage;
        }
        let form = if cut.size > LARGEST_IN_REGISTERS || is_storage {
            Form::Memory
        } else {
            Form::Scalars
        };
        let uses = Uses {
            loads: 0,
            is_wanted: false,
            written: 0,
            loaded: 0,
            stored: 0,
            read_whole: 0,
            peeked: 0,
            peeks: 0,
            in_memory: 0,
            copied: 0,
            is_built: false,
            is_filled: false,
            calls_before: 0,
            relayed: 0,
            built_or_relayed: 0,
            is_wrapped: false,
            is_sparse: true,
            has_large_field: false,
            is_parted: cut.has_float || cut.is_vector,
            is_pinned: cut.is_vector,
        };
        Row {
            cut,
            form,
            is_parameter: false,
            is_storage,
            is_spare: false,
            is_narrow: false,
            opens: Vec::new(),
            uses,
            reads: Vec::new(),
            writes: Vec::new(),
            live: Vec::new(),
        }
    }

    pub(crate) fn is_large(&self) -> bool {
        self.cut.size > LARGEST_PAIR
    }

    /// Whether both registers and memory could hold it.
    pub(crate) fn has_choice(&self) -> bool {
        let fits = self.cut.size <= LARGEST_IN_REGISTERS || self.is_opened();
        let is_free = !(self.is_storage || self.is_spare || self.is_narrow || self.uses.is_pinned);
        let is_placed = self.form == Form::Relay || self.form == Form::Lent;
        self.is_large() && fits && is_free && !is_placed
    }

    /// Whether it only comes from memory and is read in small parts. Then the words that nothing
    /// reads are not loaded.
    fn is_opened(&self) -> bool {
        let uses = &self.uses;
        self.cut.size <= LARGEST_OPENED && uses.read_whole == 0 && uses.written == uses.loaded
    }

    /// Whether only stores of what was just written read it, and registers wouldn't do as well.
    pub(crate) fn suits_relay(&self) -> bool {
        let uses = &self.uses;
        let is_sparse = uses.is_built && uses.is_sparse && uses.loaded == 0;
        let pays = self.cut.size > LARGEST_IN_REGISTERS || uses.has_large_field || is_sparse;
        let is_all = uses.relayed == self.reads.len() && uses.built_or_relayed == self.writes.len();
        uses.relayed > 0 && is_all && pays && !self.cut.is_vector
    }

    pub(crate) fn may_share(&self) -> bool {
        self.form == Form::Memory && !self.uses.is_pinned
    }

    pub(crate) fn is_live(&self, point: u64) -> bool {
        self.live.partition_point(|&bound| bound <= point) % 2 == 1
    }

    /// A callee may write up to a whole word.
    pub(crate) fn room(&self) -> u64 {
        words(self.cut.size).saturating_mul(8)
    }
}

pub(crate) fn words(size: u64) -> u64 {
    size / 8 + (size % 8 != 0) as u64
}

/// How many instructions copy so many bytes in memory.
pub(crate) fn moves(size: u64) -> u64 {
    words(size).saturating_add(1) / 2 * 2
}
