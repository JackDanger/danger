// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Reading and writing the records of a 64-bit, little-endian ELF file.

ghost { from Rattle.hosted.specs.TheConstants use elf-HEADER_BYTES as HEADER_BYTES };

pub const MAGIC: [u8; 7] = [0x7f, b'E', b'L', b'F', 2, 1, 1];

pub const PAGE_BYTES: u64 = 4096;

pub const ET_REL: u64 = 1;

pub const ET_EXEC: u64 = 2;

pub const ET_DYN: u64 = 3;

const EM_X86_64: u64 = 62;

pub const PT_LOAD: u64 = 1;

pub const PT_DYNAMIC: u64 = 2;

pub const PT_INTERP: u64 = 3;

pub const PT_PHDR: u64 = 6;

const DT_NULL: u64 = 0;

const DT_FLAGS_1: u64 = 0x6fff_fffb;

pub const DF_1_NODELETE: u64 = 0x8;

pub const DF_1_PIE: u64 = 0x0800_0000;

pub const SHT_PROGBITS: u64 = 1;

pub const SHT_SYMTAB: u64 = 2;

pub const SHT_STRTAB: u64 = 3;

pub const SHT_RELA: u64 = 4;

pub const SHT_NOBITS: u64 = 8;

/// A symbol's `info` is this binding plus its type.
pub const STB_GLOBAL: u64 = 0x10;

pub const HEADER_BYTES: u64 = 64;

pub const SEGMENT_BYTES: u64 = 56;

const SECTION_BYTES: u64 = 64;

pub const SYMBOL_BYTES: u64 = 24;

const DYNAMIC_BYTES: u64 = 16;

/// Larger counts and indices of segments and sections have special meanings.
pub const MAX_COUNT: usize = 0xfeff;

#[derive(Clone, Copy)]
pub struct Header {
    pub(crate) kind: u64,
    pub(crate) entry: u64,
    pub(crate) segments: u64,
    pub(crate) sections: u64,
    pub(crate) segment_count: u64,
    pub(crate) section_count: u64,
    /// The index of the section that has the sections' names.
    pub(crate) names: u64,
}

impl Header {
    pub fn read(file: &[u8]) -> Option<Header> {
        if !file.starts_with(&MAGIC) || read(file, 18, 2)? != EM_X86_64 {
            return None;
        }
        Some(Header {
            kind: read(file, 16, 2)?,
            entry: read(file, 24, 8)?,
            segments: read(file, 32, 8)?,
            sections: read(file, 40, 8)?,
            segment_count: read(file, 56, 2)?,
            section_count: read(file, 60, 2)?,
            names: read(file, 62, 2)?,
        })
    }

    /// Overwrites the start of the file.
    pub fn write(&self, file: &mut [u8])
        requires { HEADER_BYTES ≤ length file.old }
    {
        let mut out = MAGIC.to_vec();
        out.resize(16, 0);
        push(&mut out, 2, &[self.kind, EM_X86_64]);
        push(&mut out, 4, &[1]);
        push(&mut out, 8, &[self.entry, self.segments, self.sections]);
        push(&mut out, 4, &[0]);
        push(
            &mut out,
            2,
            &[HEADER_BYTES, SEGMENT_BYTES, self.segment_count],
        );
        push(
            &mut out,
            2,
            &[SECTION_BYTES, self.section_count, self.names],
        );
        overwrite(file, 0, &out);
    }

    pub fn read_segments(&self, file: &[u8]) -> Option<Vec<Segment>> {
        let mut segments = Vec::new();
        for index in 0..self.segment_count {
            segments.push(Segment::read(record(file, self.segments, SEGMENT_BYTES, index)?)?);
        }
        Some(segments)
    }

    pub fn read_sections(&self, file: &[u8]) -> Option<Vec<Section>> {
        let mut sections = Vec::new();
        for index in 0..self.section_count {
            sections.push(Section::read(record(file, self.sections, SECTION_BYTES, index)?)?);
        }
        Some(sections)
    }
}

#[derive(Clone, Copy)]
pub struct Segment {
    pub(crate) kind: u64,
    pub(crate) flags: u64,
    pub(crate) offset: u64,
    pub(crate) address: u64,
    pub(crate) file_size: u64,
    pub(crate) memory_size: u64,
    pub(crate) align: u64,
}

impl Segment {
    fn read(bytes: &[u8]) -> Option<Segment> {
        Some(Segment {
            kind: read(bytes, 0, 4)?,
            flags: read(bytes, 4, 4)?,
            offset: read(bytes, 8, 8)?,
            address: read(bytes, 16, 8)?,
            file_size: read(bytes, 32, 8)?,
            memory_size: read(bytes, 40, 8)?,
            align: read(bytes, 48, 8)?,
        })
    }

    pub fn write(&self, out: &mut Vec<u8>) {
        push(out, 4, &[self.kind, self.flags]);
        push(out, 8, &[self.offset, self.address, self.address]);
        push(out, 8, &[self.file_size, self.memory_size, self.align]);
    }
}

#[derive(Clone, Copy)]
pub struct Section {
    pub(crate) name: u64,
    pub(crate) kind: u64,
    pub(crate) flags: u64,
    pub(crate) address: u64,
    pub(crate) offset: u64,
    pub(crate) size: u64,
    pub(crate) link: u64,
    pub(crate) info: u64,
    pub(crate) align: u64,
    pub(crate) entry_size: u64,
}

impl Section {
    pub fn empty(name: u64, kind: u64) -> Section {
        Section {
            name,
            kind,
            flags: 0,
            address: 0,
            offset: 0,
            size: 0,
            link: 0,
            info: 0,
            align: 0,
            entry_size: 0,
        }
    }

    fn read(bytes: &[u8]) -> Option<Section> {
        Some(Section {
            name: read(bytes, 0, 4)?,
            kind: read(bytes, 4, 4)?,
            flags: read(bytes, 8, 8)?,
            address: read(bytes, 16, 8)?,
            offset: read(bytes, 24, 8)?,
            size: read(bytes, 32, 8)?,
            link: read(bytes, 40, 4)?,
            info: read(bytes, 44, 4)?,
            align: read(bytes, 48, 8)?,
            entry_size: read(bytes, 56, 8)?,
        })
    }

    pub fn write(&self, out: &mut Vec<u8>)
        ensures { length out.old ≤ length out.new }
    {
        push(out, 4, &[self.name, self.kind]);
        push(out, 8, &[self.flags, self.address, self.offset, self.size]);
        push(out, 4, &[self.link, self.info]);
        push(out, 8, &[self.align, self.entry_size]);
    }

    pub fn contents<'a>(&self, file: &'a [u8]) -> Option<&'a [u8]> {
        slice(file, self.offset, self.size)
    }

    /// Returns this section with other contents, which it adds to the file.
    pub fn with_contents(self, file: &mut Vec<u8>, contents: &[u8]) -> Section
        ensures { length file.old ≤ length file.new }
    {
        let offset = align(file);
        file.extend_from_slice(contents);
        Section {
            offset,
            size: contents.len() as u64,
            ..self
        }
    }
}

#[derive(Clone, Copy)]
pub struct Symbol {
    pub(crate) name: u64,
    pub(crate) info: u64,
    pub(crate) section: u64,
    pub(crate) value: u64,
    pub(crate) size: u64,
}

impl Symbol {
    pub fn read(table: &[u8], index: u64) -> Option<Symbol> {
        let bytes = record(table, 0, SYMBOL_BYTES, index)?;
        Some(Symbol {
            name: read(bytes, 0, 4)?,
            info: read(bytes, 4, 1)?,
            section: read(bytes, 6, 2)?,
            value: read(bytes, 8, 8)?,
            size: read(bytes, 16, 8)?,
        })
    }

    pub fn write(&self, out: &mut Vec<u8>) {
        push(out, 4, &[self.name]);
        push(out, 2, &[self.info, self.section]);
        push(out, 8, &[self.value, self.size]);
    }
}

pub fn section_at(sections: &[Section], index: u64) -> Option<Section> {
    sections.get(usize::try_from(index).ok()?).copied()
}

/// The `DF_1_` flags in the contents of a dynamic segment.
pub fn loader_flags(dynamic: &[u8]) -> Option<u64> {
    for index in 0..dynamic.len() as u64 / DYNAMIC_BYTES {
        let entry = record(dynamic, 0, DYNAMIC_BYTES, index)?;
        let tag = read(entry, 0, 8)?;
        if tag == DT_NULL {
            break;
        }
        if tag == DT_FLAGS_1 {
            return read(entry, 8, 8);
        }
    }
    Some(0)
}

/// The bytes from `start` up to the next zero.
pub fn string_at(table: &[u8], start: u64) -> Option<&[u8]> {
    let rest = table.get(usize::try_from(start).ok()?..)?;
    rest.get(..rest.iter().position(|byte| *byte == 0)?)
}

/// Returns where the string starts.
pub fn push_string(table: &mut Vec<u8>, string: &[u8]) -> u64 {
    let start = table.len() as u64;
    table.extend_from_slice(string);
    table.push(0);
    start
}

/// Appends the low `width` bytes of each number.
pub fn push(out: &mut Vec<u8>, width: usize, numbers: &[u64])
    ensures { length out.new ≡ length out.old + width * length numbers.now }
{
    for number in numbers {
        let mut rest = *number;
        for _byte in 0..width {
            out.push((rest % 256) as u8);
            rest /= 256;
        }
    }
}

/// Pads the file to a multiple of 16 bytes, and returns its size.
pub fn align(file: &mut Vec<u8>) -> u64
    ensures { length file.old ≤ length file.new }
{
    for _byte in 0..(16 - file.len() % 16) % 16 {
        file.push(0);
    }
    file.len() as u64
}

pub fn overwrite(file: &mut [u8], start: usize, bytes: &[u8])
    requires { start + length bytes.now ≤ length file.old }
{
    for index in 0..bytes.len() {
        file[start + index] = bytes[index];
    }
}

pub fn slice(bytes: &[u8], start: u64, len: u64) -> Option<&[u8]> {
    let rest = bytes.get(usize::try_from(start).ok()?..)?;
    rest.get(..usize::try_from(len).ok()?)
}

fn record(file: &[u8], table: u64, size: u64, index: u64) -> Option<&[u8]> {
    slice(file, table.checked_add(index.checked_mul(size)?)?, size)
}

fn read(bytes: &[u8], start: u64, width: u64) -> Option<u64> {
    let mut number: u64 = 0;
    for byte in slice(bytes, start, width)?.iter().rev() {
        number = number.wrapping_mul(256).wrapping_add(*byte as u64);
    }
    Some(number)
}
