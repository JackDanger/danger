// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The executable's sections. Each one starts on a new page, after a page of headers.

ghost { from Rattle.limits.specs.TheConstants use MAX_IMAGE_BYTES };
ghost { from Rattle.link.specs.Link use IsAlignment, max_footprint };
ghost { from Rattle.link.specs.TheConstants use section-PAGE_BYTES as PAGE_BYTES };

use crate::align::padding_at;
use limits::MAX_IMAGE_BYTES;
use object::Contents;

pub const PAGE_BYTES: u64 = 4096;

/// A page of headers, and a page of padding for each section.
const OVERHEAD_BYTES: u64 = 8 * PAGE_BYTES;

/// The most room that all items take together.
const MAX_FOOTPRINT: u64 = MAX_IMAGE_BYTES - OVERHEAD_BYTES;

/// The size of an entry in `Section::Pointers`.
pub const POINTER_ENTRY_BYTES: u64 = 24;

#[derive(Clone, Copy)]
pub enum Section {
    /// The list of the pointers in statics.
    Pointers,
    Rodata,
    Text,
    Data,
    /// This one and the rest are zeros, which aren't in the file.
    Bss,
    Tables,
    /// Each thread has its own copy of these, laid out in the same way.
    ThreadLocals,
}

impl Section {
    ghost { from Rattle.link.specs.Internal.Sections use room_in, same_section, section_of };
    ghost { from Rattle.link.specs.Link use slot_size };
    ghost { from Rattle.object.specs.Contents use size_of };

    /// A constant that holds pointers is writable, since the runtime fills them in.
    ///
    /// TODO(relro): Make those pages read-only afterwards.
    #[inline]
    pub fn of(contents: &Contents) -> Self
        ensures { result ≡ section_of contents.now }
    {
        match contents {
            Contents::Code(_) => Section::Text,
            Contents::Constant(value) if value.pointers().is_empty() => Section::Rodata,
            Contents::Constant(_) | Contents::Variable(_) => Section::Data,
            Contents::Zeroed(_, _) => Section::Bss,
            Contents::Cache(_, _) => Section::Tables,
            Contents::ThreadLocal(_, _) => Section::ThreadLocals,
        }
    }

    #[inline]
    pub fn holds(self, contents: &Contents) -> bool
        ensures { result ≡ same_section self (section_of contents.now) }
    {
        self as u8 == Section::of(contents) as u8
    }

    /// How many bytes of this section the item takes.
    #[inline]
    pub fn room_for(self, contents: &Contents) -> u128
        ensures value { result ≡ room_in self contents.now }
        ensures is_small { result < 2 ^ 70 }
    {
        if let Section::Pointers = self {
            POINTER_ENTRY_BYTES as u128 * contents.pointers().len() as u128
        } else if self.holds(contents) {
            contents.size() as u128 + Section::slack(contents)
        } else {
            0
        }
    }

    /// How much larger than the item its slot is.
    #[inline]
    pub fn slack(contents: &Contents) -> u128
        ensures value { size_of contents.now + result ≡ slot_size contents.now }
        ensures is_small { result < 2 ^ 65 }
    {
        let odd = contents.size() as u64 % 16;
        let extra = contents.align().saturating_sub(1);
        (extra / 16 * 16) as u128 + ((odd + extra % 16 + 15) / 16 * 16 - odd) as u128
    }
}

/// The slot of the first thread local with the largest alignment, if that is more than a page.
///
/// A thread's copy of the thread locals starts at the first multiple of `align` in its room, up to
/// `align - PAGE_BYTES` bytes in. This item moves to the front, where it needs no padding. That saves
/// as much, so the copy still fits.
#[derive(Clone, Copy)]
pub struct Widest {
    align: u64,
    slot: u64,
    room: u64,
    ghost fits: {
        IsAlignment align
        × (4096 ≤ align)
        × (align ≤ room + 4096)
        × (slot + room ≤ max_footprint)
        × (room ≡ 0 → slot ≡ 0)
    },
}

impl Widest {
    ghost { from Rattle.link.specs.Internal.Sections use moved };

    /// How far a slot is from the first thread local.
    #[inline]
    fn moved(self, slot: u64) -> u64
        requires { slot ≤ MAX_IMAGE_BYTES }
        ensures value { result ≡ moved self slot }
        ensures fits { result ≤ MAX_IMAGE_BYTES }
    {
        let spare = self.align - PAGE_BYTES;
        if slot < self.slot {
            slot + (self.room - spare)
        } else if slot == self.slot {
            0
        } else {
            slot.saturating_sub(spare)
        }
    }
}

/// Where an item is.
#[derive(Clone, Copy)]
pub struct Site {
    pub(crate) address: u64,
    /// How far into its slot the item starts.
    pub(crate) padding: u64,
}

/// The size of each section, which also fixes where each one is.
#[derive(Clone, Copy)]
pub struct Sizes {
    pointers: u64,
    rodata: u64,
    text: u64,
    variables: u64,
    bss: u64,
    tables: u64,
    thread_locals: u64,
    /// The largest alignment, and at least a page.
    align: u64,
    widest: Widest,
    ghost aligns: {
        IsAlignment align × (widest.align ≤ align) × (widest.slot + widest.room ≤ thread_locals)
    },
    ghost fits: {
        pointers + rodata + text + variables + bss + tables + thread_locals + (align - 4096)
        ≤ max_footprint
    },
}

impl Sizes {
    ghost {
      from Rattle.link.specs.Internal.Sections use
        Grows, IsEmpty, end_of, first_local, locals_end, padded_total, room_in, site_at, size_in,
        slot_address, start_of, total as total_
    };
    ghost { from Rattle.link.specs.Link use footprint };
    ghost { from Rattle.object.specs.Contents use align_of };
    ghost { from RattleLemmas.Options use IfSome };

    pub fn new() -> Self
        ensures { IsEmpty result }
    {
        Sizes {
            pointers: 0,
            rodata: 0,
            text: 0,
            variables: 0,
            bss: 0,
            tables: 0,
            thread_locals: 0,
            align: PAGE_BYTES,
            widest: Widest {
                align: PAGE_BYTES,
                slot: 0,
                room: 0,
            },
        }
    }

    /// The sizes with one more item, unless it doesn't fit.
    #[inline]
    pub fn with(&self, contents: &Contents) -> Option<Sizes>
        requires { IsAlignment (align_of contents.now) }
        ensures some { IfSome result (Grows self.now contents.now) }
        ensures none {
            result ≡ None
            → max_footprint + 4096
              < total_ self.now + footprint contents.now + max self.now.align (align_of contents.now)
        }
    {
        let pointers = self.grown(Section::Pointers, contents);
        let rodata = self.grown(Section::Rodata, contents);
        let text = self.grown(Section::Text, contents);
        let variables = self.grown(Section::Data, contents);
        let bss = self.grown(Section::Bss, contents);
        let tables = self.grown(Section::Tables, contents);
        let thread_locals = self.grown(Section::ThreadLocals, contents);

        let total = pointers + rodata + text + variables + bss + tables + thread_locals;
        let align = contents.align();
        let largest = self.align.max(align);
        if total + (largest - PAGE_BYTES) as u128 > MAX_FOOTPRINT as u128 {
            return None;
        }

        let widest = if align > self.widest.align && Section::ThreadLocals.holds(contents) {
            Widest {
                align,
                slot: self.thread_locals,
                room: thread_locals as u64 - self.thread_locals,
            }
        } else {
            self.widest
        };
        Some(Sizes {
            pointers: pointers as u64,
            rodata: rodata as u64,
            text: text as u64,
            variables: variables as u64,
            bss: bss as u64,
            tables: tables as u64,
            thread_locals: thread_locals as u64,
            align: largest,
            widest,
        })
    }

    #[inline(always)]
    fn grown(&self, section: Section, contents: &Contents) -> u128
        ensures value { result ≡ size_in self.now section + room_in section contents.now }
        ensures is_small { result < 2 ^ 80 }
    {
        self.size(section) as u128 + section.room_for(contents)
    }

    #[inline]
    pub fn size(&self, section: Section) -> u64
        ensures value { result ≡ size_in self.now section }
        ensures fits { result ≤ MAX_IMAGE_BYTES }
    {
        match section {
            Section::Pointers => self.pointers,
            Section::Rodata => self.rodata,
            Section::Text => self.text,
            Section::Data => self.variables,
            Section::Bss => self.bss,
            Section::Tables => self.tables,
            Section::ThreadLocals => self.thread_locals,
        }
    }

    #[inline]
    pub fn start(&self, section: Section) -> u64
        ensures value { result ≡ start_of self.now section }
        ensures fits { result + size_in self.now section ≤ MAX_IMAGE_BYTES }
    {
        let pointers = PAGE_BYTES;
        let rodata = pointers + in_pages(self.pointers);
        let text = rodata + in_pages(self.rodata);
        // Most items are code.
        if let Section::Text = section {
            return text;
        }

        let variables = text + in_pages(self.text);
        let bss = variables + in_pages(self.variables);
        let tables = bss + in_pages(self.bss);
        let thread_locals = tables + in_pages(self.tables);

        match section {
            Section::Pointers => pointers,
            Section::Rodata => rodata,
            Section::Text => text,
            Section::Data => variables,
            Section::Bss => bss,
            Section::Tables => tables,
            Section::ThreadLocals => thread_locals,
        }
    }

    pub fn end(&self, section: Section) -> u64
        ensures { result ≡ end_of self.now section }
    {
        self.start(section) + self.size(section)
    }

    /// Where the executable ends in memory.
    pub fn locals_end(&self) -> u64
        ensures { result ≡ locals_end self.now }
    {
        self.start(Section::ThreadLocals) + in_pages(self.thread_locals)
    }

    pub fn align(&self) -> u64
        ensures { result ≡ self.now.align }
    {
        self.align
    }

    pub fn locals_align(&self) -> u64
        ensures { result ≡ self.now.widest.align }
    {
        self.widest.align
    }

    #[inline]
    pub fn first_local(&self) -> u64
        ensures value { result ≡ first_local self.now }
        ensures fits { result ≤ 2 * MAX_IMAGE_BYTES }
    {
        let start = self.start(Section::ThreadLocals);
        start + padding_at(start, self.widest.align)
    }

    #[inline]
    pub fn slot_address(&self, section: Section, slot: u64) -> u64
        requires { slot ≤ MAX_IMAGE_BYTES }
        ensures value { result ≡ slot_address self.now section slot }
        ensures fits { result ≤ 3 * MAX_IMAGE_BYTES }
    {
        if let Section::ThreadLocals = section {
            self.first_local() + self.widest.moved(slot)
        } else {
            self.start(section) + slot
        }
    }

    /// Of an item in this slot of its section.
    #[inline]
    pub fn site(&self, contents: &Contents, slot: u64) -> Site
        requires { (slot ≤ MAX_IMAGE_BYTES) × IsAlignment (align_of contents.now) }
        ensures { result ≡ site_at self.now contents.now slot }
    {
        let start = self.slot_address(Section::of(contents), slot);
        let padding = padding_at(start, contents.align());
        Site {
            address: start + padding,
            padding,
        }
    }

    /// The most memory that the executable takes.
    pub fn padded_total(&self) -> u64
        ensures { result ≡ padded_total self.now }
    {
        let in_file = self.pointers + self.rodata + self.text + self.variables;
        let zeros = self.bss + self.tables + self.thread_locals;
        in_file + zeros + OVERHEAD_BYTES
    }
}

/// A section's size with its padding. There is always some, so that no segment is empty.
#[inline]
pub fn in_pages(size: u64) -> u64
    requires { size ≤ MAX_IMAGE_BYTES }
    ensures { result ≡ (size / PAGE_BYTES + 1) * PAGE_BYTES }
{
    (size / PAGE_BYTES + 1) * PAGE_BYTES
}

impl std::marker::Model for Widest {
    ghost { use Rattle.link.specs.Types.SectionWidest as whole };

    ghost Value = { whole.Widest };
    ghost Widest = { λ align slot room. whole.view align slot room };
}

impl std::marker::Model for Sizes {
    ghost { use Rattle.link.specs.Types.SectionSizes as whole };

    ghost Value = { whole.Sizes };
    ghost Sizes = { λ pointers rodata text variables bss tables thread_locals align widest. whole.view pointers rodata text variables bss tables thread_locals align widest };
}
