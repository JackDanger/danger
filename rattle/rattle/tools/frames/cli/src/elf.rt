// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Reads a 64-bit ELF file's functions, and adds sections that aren't loaded.

use crate::bytes::{Out, number_at, slice, string_at};

const MAGIC: &[u8] = b"\x7fELF\x02\x01";

/// The section with Rattle's code, in a program that also has foreign code.
const BESIDE_FOREIGN: &str = ".rattle.text";

// Where the file's header has its fields.
const HEADERS_AT: usize = 40;
const HEADER_COUNT_AT: usize = 60;
const NAMES_INDEX_AT: usize = 62;

const HEADER_SIZE: usize = 64;
const SYMBOL_SIZE: usize = 24;

const PROGRAM_BITS: usize = 1;
const SYMBOL_TABLE: usize = 2;
const STRING_TABLE: usize = 3;
const FUNCTION: u8 = 2;

pub struct Elf<'a> {
    file: &'a [u8],
    sections: Vec<Section<'a>>,
    /// The section that has the sections' names.
    names: usize,
    pub functions: Vec<Function<'a>>,
}

pub struct Function<'a> {
    pub name: &'a str,
    pub address: usize,
    pub code: &'a [u8],
}

struct Section<'a> {
    header: &'a [u8],
    name: usize,
    kind: usize,
    address: usize,
    link: usize,
    contents: &'a [u8],
}

impl<'a> Section<'a> {
    fn read(file: &'a [u8], header: &'a [u8]) -> Option<Section<'a>> {
        Some(Section {
            header,
            name: number_at(header, 0, 4)?,
            kind: number_at(header, 4, 4)?,
            address: number_at(header, 16, 8)?,
            link: number_at(header, 40, 4)?,
            // A section of zeros may lie past the file's end.
            contents: slice(file, number_at(header, 24, 8)?, number_at(header, 32, 8)?).unwrap_or(
                &file[..0],
            ),
        })
    }
}

impl<'a> Elf<'a> {
    pub fn read(file: &'a [u8]) -> Option<Elf<'a>> {
        if !file.starts_with(MAGIC) {
            return None;
        }
        let count = number_at(file, HEADER_COUNT_AT, 2)?;
        let mut sections = Vec::new();
        for header in slice(
            file,
            number_at(file, HEADERS_AT, 8)?,
            count * HEADER_SIZE,
        )?.chunks_exact(HEADER_SIZE)
        {
            sections.push(Section::read(file, header)?);
        }

        let names = number_at(file, NAMES_INDEX_AT, 2).filter(|it| *it < count)?;
        let functions = functions(&sections)?;
        Some(Elf {
            file,
            sections,
            names,
            functions,
        })
    }

    pub fn has_section(&self, name: &str) -> bool {
        self.sections
            .iter()
            .any(|it| self.name_of(it) == Some(name))
    }

    /// They go after the file's end, with new names and headers for all sections.
    pub fn with_sections(&self, added: &[(&str, &[u8])]) -> Vec<u8> {
        let mut out = Out::copy_of(self.file);
        let mut names = Out::copy_of(self.sections[self.names].contents);
        let mut headers = Out::default();

        for section in &self.sections {
            let name = self
                .new_name(section)
                .map_or(section.name, |name| names.string(name));
            headers.number(4, name);
            headers.raw(&section.header[4..]);
        }
        for (name, contents) in added {
            headers.raw(&append(&mut out, names.string(name), PROGRAM_BITS, contents));
        }

        let header = append(
            &mut out,
            self.sections[self.names].name,
            STRING_TABLE,
            &names.bytes,
        );
        headers.bytes[self.names * HEADER_SIZE..][..HEADER_SIZE].copy_from_slice(&header);

        let start = out.len().next_multiple_of(8);
        out.bytes.resize(start, 0);
        out.raw(&headers.bytes);
        out.set(HEADERS_AT, 8, start);
        out.set(HEADER_COUNT_AT, 2, self.sections.len() + added.len());
        out.bytes
    }

    /// `perf` takes all code to lie as far from its address as `.text` does, so that has to be Rattle's.
    fn new_name(&self, section: &Section<'_>) -> Option<&'static str> {
        match self.name_of(section)? {
            ".text" if self.has_section(BESIDE_FOREIGN) => Some(".foreign.text"),
            BESIDE_FOREIGN => Some(".text"),
            _ => None,
        }
    }

    fn name_of(&self, section: &Section<'_>) -> Option<&str> {
        string_at(self.sections[self.names].contents, section.name)
    }
}

/// Gives the section's header.
fn append(out: &mut Out, name: usize, kind: usize, contents: &[u8]) -> Vec<u8> {
    let (flags, address, link, info, alignment, entry_size) = (0, 0, 0, 0, 1, 0);
    let mut header = Out::default();
    header.number(4, name);
    header.number(4, kind);
    for field in [flags, address, out.len(), contents.len()] {
        header.number(8, field);
    }
    header.number(4, link);
    header.number(4, info);
    header.number(8, alignment);
    header.number(8, entry_size);

    out.raw(contents);
    header.bytes
}

fn functions<'a>(sections: &[Section<'a>]) -> Option<Vec<Function<'a>>> {
    let table = sections.iter().find(|it| it.kind == SYMBOL_TABLE)?;
    let names = sections.get(table.link)?.contents;

    let symbols = table
        .contents
        .chunks_exact(SYMBOL_SIZE)
        .filter(|symbol| symbol[4] % 16 == FUNCTION);
    Some(
        symbols
            .filter_map(|symbol| function(symbol, names, sections))
            .collect(),
    )
}

fn function<'a>(symbol: &[u8], names: &'a [u8], sections: &[Section<'a>]) -> Option<Function<'a>> {
    let section = sections.get(number_at(symbol, 6, 2)?)?;
    let address = number_at(symbol, 8, 8)?;
    Some(Function {
        name: string_at(names, number_at(symbol, 0, 4)?)?,
        address,
        code: slice(
            section.contents,
            address.checked_sub(section.address)?,
            number_at(symbol, 16, 8)?,
        )?,
    })
}
