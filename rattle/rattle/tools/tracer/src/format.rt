// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a trace holds.
//!
//! A header lists the tags. Chunks follow, each of which one thread fills with entries. An entry is
//! a word, with a tag's number in its top 16 bits, and an event is an entry for each of its fields.

#![dialect(Rust)]

const MAGIC: &str = "Rattle trace 1\n";

pub const PAGE_BYTES: usize = 4096;

pub const CHUNK_BYTES: usize = 65536;

// Offsets into a chunk. The two clocks are read together, which tells how long a tick is.
pub const CHUNK_THREAD: usize = 0;

pub const CHUNK_TICKS: usize = 8;

pub const CHUNK_SECONDS: usize = 16;

pub const CHUNK_NANOSECONDS: usize = 24;

pub const CHUNK_ENTRIES: usize = 32;

pub const MAX_TEXT_BYTES: usize = 64;

// The tags that every trace has. An entry whose tag is 0 ends its chunk.
pub const RETURN_TAG: u16 = 1;

pub const USAGE_TAG: u16 = 2;

/// `README.md` says what a list's kinds mean, and `instrument/always.txt` the others.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Kind {
    Zone,
    Phase,
    Task,
    Thread,
    Kernel,
    Lock,
    Wait,
    Begin,
    End,
    /// A call's zone ends.
    Return,
    /// What the thread has used so far.
    Usage,
    Label,
    Offer,
    Join,
    Await,
    Wake,
    Count,
    Sum,
    Counter,
    Allocate,
    Free,
}

/// A header names a kind by its place here.
const KINDS: [(&str, Kind); 21] = [
    ("zone", Kind::Zone),
    ("phase", Kind::Phase),
    ("task", Kind::Task),
    ("thread", Kind::Thread),
    ("kernel", Kind::Kernel),
    ("lock", Kind::Lock),
    ("wait", Kind::Wait),
    ("begin", Kind::Begin),
    ("end", Kind::End),
    ("return", Kind::Return),
    ("usage", Kind::Usage),
    ("label", Kind::Label),
    ("offer", Kind::Offer),
    ("join", Kind::Join),
    ("await", Kind::Await),
    ("wake", Kind::Wake),
    ("count", Kind::Count),
    ("sum", Kind::Sum),
    ("counter", Kind::Counter),
    ("allocate", Kind::Allocate),
    ("free", Kind::Free),
];

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Field {
    Nothing,
    Ticks,
    /// A word of the arguments, or the result.
    Word,
    /// A `&str` among the arguments. Its entry has the length, and whole words of bytes follow.
    Text,
    /// The thread's page faults so far.
    Faults,
    /// The nanoseconds that the thread has had a processor for.
    Processor,
}

impl Kind {
    pub fn named(name: &str) -> Option<Kind> {
        KINDS.iter().find(|it| it.0 == name).map(|it| it.1)
    }

    pub fn fields(self) -> (Field, Option<Field>) {
        match self {
            Kind::Usage => (Field::Faults, Some(Field::Processor)),
            Kind::Label => (Field::Text, None),
            Kind::Offer | Kind::Join | Kind::Await | Kind::Sum | Kind::Allocate | Kind::Free => (
                Field::Word,
                None,
            ),
            Kind::Wake => (Field::Word, Some(Field::Word)),
            Kind::Count => (Field::Nothing, None),
            Kind::Counter => (Field::Text, Some(Field::Word)),
            Kind::Begin | Kind::End => (Field::Ticks, Some(Field::Text)),
            Kind::Zone
            | Kind::Phase
            | Kind::Task
            | Kind::Thread
            | Kind::Kernel
            | Kind::Lock
            | Kind::Wait
            | Kind::Return => (Field::Ticks, None),
        }
    }

    /// Whether it opens a zone that ends when its function returns.
    pub fn spans_call(self) -> bool {
        self.is_timed() && !matches!(self, Kind::Begin | Kind::End | Kind::Return)
    }

    /// Whether a `Usage` comes before each end of its zone.
    pub fn has_usage(self) -> bool {
        matches!(self, Kind::Phase | Kind::Task | Kind::Thread)
    }

    pub fn is_timed(self) -> bool {
        self.fields().0 == Field::Ticks
    }

    /// How many words of the arguments it reads.
    pub fn words(self) -> usize {
        let (first, second) = self.fields();
        first.words() + second.unwrap_or(Field::Nothing).words()
    }
}

impl Field {
    pub fn words(self) -> usize {
        match self {
            Field::Word => 1,
            Field::Text => 2,
            _ => 0,
        }
    }
}

pub struct Tag {
    pub kind: Kind,
    pub name: String,
}

/// A tag's number is one more than its place.
pub fn first_tags() -> Vec<Tag> {
    vec![Tag { kind: Kind::Return, name: String::new() }, Tag { kind: Kind::Usage, name: String::new() }]
}

pub fn write_header(tags: &[Tag]) -> Vec<u8> {
    let mut bytes = MAGIC.as_bytes().to_vec();
    push(&mut bytes, 2, tags.len() as u64);
    for tag in tags {
        let kind = tag.kind;
        push(
            &mut bytes,
            1,
            KINDS.iter().position(|it| it.1 == kind).unwrap_or(0) as u64,
        );
        push(&mut bytes, 4, tag.name.len() as u64);
        bytes.extend_from_slice(tag.name.as_bytes());
    }
    bytes.resize(round_up(bytes.len(), PAGE_BYTES), 0);
    bytes
}

/// Gives the tags, and where the first chunk starts.
pub fn read_header(bytes: &[u8]) -> Option<(Vec<Tag>, usize)> {
    if !bytes.starts_with(MAGIC.as_bytes()) {
        return None;
    }
    let (mut tags, mut at) = (Vec::new(), MAGIC.len() + 2);
    for _ in 0..read(bytes, MAGIC.len(), 2)? {
        let kind = KINDS.get(read(bytes, at, 1)? as usize)?.1;
        let len = read(bytes, at + 1, 4)? as usize;
        tags.push(Tag {
            kind,
            name: read_text(bytes, at + 5, len)?,
        });
        at += 5 + len;
    }
    Some((tags, round_up(at, PAGE_BYTES)))
}

pub fn round_up(number: usize, unit: usize) -> usize {
    number.div_ceil(unit) * unit
}

/// Reads a little-endian number of `width` bytes.
pub fn read(bytes: &[u8], at: usize, width: usize) -> Option<u64> {
    if at > bytes.len() || bytes.len() - at < width {
        return None;
    }
    let mut number = 0u64;
    for index in 0..width {
        number |= (bytes[at + index] as u64) << (8 * index);
    }
    Some(number)
}

pub fn read_text(bytes: &[u8], at: usize, len: usize) -> Option<String> {
    Some(String::from_utf8_lossy(bytes.get(at..at + len)?).into_owned())
}

pub fn write(bytes: &mut [u8], at: usize, width: usize, number: u64) {
    for index in 0..width {
        bytes[at + index] = (number >> (8 * index)) as u8;
    }
}

pub fn push(bytes: &mut Vec<u8>, width: usize, number: u64) {
    for index in 0..width {
        bytes.push((number >> (8 * index)) as u8);
    }
}
