// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Adds the program's sections and symbols to the image's, for debuggers and profilers.
//! Linux loads none of this.

use crate::elf::{self, Header, Section, Symbol};
use crate::program::Program;
use std::collections::BTreeMap;

/// `file` is the image. `program` is to lie from `offset` to `end`, and is loaded at `address`.
/// Returns what is to follow it.
pub fn merge(
    file: &mut Vec<u8>,
    header: &mut Header,
    program: &Program,
    offset: u64,
    address: u64,
    end: u64,
) -> Option<Vec<u8>>
    ensures { length file.old ≤ length file.new }
{
    let mut sections = header.read_sections(file)?;
    let mut names = elf::section_at(&sections, header.names)?
        .contents(file)?
        .to_vec();

    let own = program.sections_in_rest();
    let own_names = elf::section_at(&own, program.names)?.contents(&program.rest)?;

    // Each of the program's sections has its new index here, or 0 if it is left out.
    let (mut indices, mut added) = (Vec::new(), Vec::new());
    for section in &program.sections {
        if section.kind != elf::SHT_PROGBITS && section.kind != elf::SHT_NOBITS {
            indices.push(0);
            continue;
        }

        indices.push(sections.len().checked_add(added.len())? as u64);
        added.push(Section {
            name: names.len() as u64,
            offset: section.offset.checked_add(offset)?,
            address: section.address.checked_add(address)?,
            ..*section
        });
        names.extend_from_slice(".rattle".as_bytes());
        elf::push_string(&mut names, elf::string_at(own_names, section.name)?);
    }

    // New contents go at the end of the image, and then move after the program.
    elf::align(file);
    let image_len = file.len();
    replace(file, &mut sections, header.names, &names)?;

    // A stripped image makes a stripped executable.
    if let Some(mut table) = SymbolTable::read(file, &sections) {
        table.add(&SymbolTable::read(&program.rest, &own)?, &indices, address)?;
        replace(file, &mut sections, table.symbols_index, &table.symbols)?;
        replace(file, &mut sections, table.strings_index, &table.strings)?;
    }

    let start = end.checked_next_multiple_of(16)?;
    let distance = start.checked_sub(image_len as u64)?;
    for section in sections.iter_mut() {
        if section.offset >= image_len as u64 {
            section.offset = section.offset.checked_add(distance)?;
        }
    }
    sections.append(&mut added);

    if sections.len() > elf::MAX_COUNT {
        return None;
    }
    header.sections = elf::align(file).checked_add(distance)?;
    header.section_count = sections.len() as u64;
    for section in &sections {
        section.write(file);
    }

    let mut out = vec![0; usize::try_from(start.checked_sub(end)?).ok()?];
    out.append(&mut file.split_off(image_len));
    Some(out)
}

/// The address of each of the program's symbols whose name has this prefix.
pub fn addresses(program: &Program, prefix: &str) -> Option<BTreeMap<String, u64>> {
    let table = SymbolTable::read(&program.rest, &program.sections_in_rest())?;

    let mut addresses = BTreeMap::new();
    for index in 1..table.symbols.len() as u64 / elf::SYMBOL_BYTES {
        let symbol = Symbol::read(&table.symbols, index)?;
        let name = elf::string_at(&table.strings, symbol.name)?;
        if name.starts_with(prefix.as_bytes()) {
            addresses.insert(String::from(std::str::from_utf8(name).ok()?), symbol.value);
        }
    }
    Some(addresses)
}

fn replace(file: &mut Vec<u8>, sections: &mut [Section], index: u64, contents: &[u8]) -> Option<()>
    ensures { length file.old ≤ length file.new }
{
    let section = sections.get_mut(usize::try_from(index).ok()?)?;
    *section = section.with_contents(file, contents);
    Some(())
}

#[derive(Drop)]
struct SymbolTable {
    symbols: Vec<u8>,
    symbols_index: u64,
    strings: Vec<u8>,
    strings_index: u64,
}

impl SymbolTable {
    fn read(file: &[u8], sections: &[Section]) -> Option<SymbolTable> {
        let index = sections.iter().position(|it| it.kind == elf::SHT_SYMTAB)? as u64;
        let section = elf::section_at(sections, index)?;
        Some(SymbolTable {
            symbols: section.contents(file)?.to_vec(),
            symbols_index: index,
            strings: elf::section_at(sections, section.link)?
                .contents(file)?
                .to_vec(),
            strings_index: section.link,
        })
    }

    /// They all become global, since a table's local symbols have to come first.
    fn add(&mut self, other: &SymbolTable, indices: &[u64], address: u64) -> Option<()> {
        for index in 1..other.symbols.len() as u64 / elf::SYMBOL_BYTES {
            let symbol = Symbol::read(&other.symbols, index)?;
            let moved = Symbol {
                name: symbol.name.checked_add(self.strings.len() as u64)?,
                info: elf::STB_GLOBAL | (symbol.info % 16),
                section: *indices.get(usize::try_from(symbol.section).ok()?)?,
                value: symbol.value.checked_add(address)?,
                size: symbol.size,
            };
            moved.write(&mut self.symbols);
        }

        self.strings.extend_from_slice(&other.strings);
        Some(())
    }
}
