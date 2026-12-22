// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The import table, which is all that the system's linker sees of a Rattle program.
//!
//! It is one section. First comes `main`, or a library's constructor. Then each import and export has
//! a byte that says which it is, its name, a zero and a jump. The system's linker fills in the imports'
//! jumps, and the join fills in the others.

use crate::boundary::{Boundary, LIBC};
use crate::elf::{self, Header, Section, Symbol};
use assembler::Instruction::{Alu, JumpIndirect, Lea};
use assembler::Register::{Rax, Rbx, Rsi};
use assembler::{Address, AluOp, Assembler, RelativeOp, Source};
use base::Name;
use std::collections::BTreeSet;

pub const SECTION_NAME: &str = ".rattle.imports";

/// A `jmp` through the global offset table, which reaches any address. The distance to its entry
/// there is yet to be filled in.
const JUMP: [u8; 6] = [0xff, 0x25, 0, 0, 0, 0];

/// The bytes that start an import's entry and an export's.
const IMPORT: u8 = 0xf4;

const EXPORT: u8 = 0xcc;

const SHF_WRITE_ALLOC: u64 = 0x3;

const SHF_ALLOC_EXECINSTR: u64 = 0x6;

const SHT_INIT_ARRAY: u64 = 14;

const STT_FUNC: u64 = 2;

const STT_SECTION: u64 = 3;

const R_X86_64_64: u64 = 1;

const R_X86_64_GOTPCREL: u64 = 9;

const RELOCATION_BYTES: u64 = 24;

/// A distance counts from its own end, so its addend is -4.
const DISTANCE_ADDEND: u64 = u64::MAX - 3;

// The indices of the object's sections.
const TABLE: u64 = 1;

const SYMBOLS: u64 = 3;

const STRINGS: u64 = 5;

const CONSTRUCTORS: u64 = 6;

/// The one local symbol, which stands for the table.
const TABLE_SYMBOL: u64 = 1;

/// Returns an ELF object with the import table of this program.
pub fn imports(boundary: &Boundary) -> Vec<u8> {
    let (mut names, mut exported) = (BTreeSet::new(), BTreeSet::new());
    for function in LIBC {
        names.insert(function);
    }
    for import in &boundary.imports {
        names.insert(import.as_str());
    }
    for (export, _) in &boundary.exports {
        names.insert(export.as_str());
        exported.insert(export.as_str());
    }

    // An import of an exported name goes through the export's jump.
    let mut writer = Writer::new(boundary.is_library());
    for name in names.iter() {
        if exported.contains(name) {
            writer.export(name);
        } else {
            writer.import(name);
        }
    }
    writer.finish()
}

/// What the table begins with, which ends in a jump to `_start`. A program's `main` first puts in
/// `rbx` the first stack pointer, which is a word below `argv`. It keeps its arguments' registers.
pub fn first_code(is_library: bool) -> Vec<u8> {
    if is_library {
        return jump_into_program();
    }

    let mut asm = Assembler::new();
    asm.emit(Lea(
        Rbx,
        Address {
            base: Rsi,
            offset: -8,
        },
    ));
    let mut bytes = asm.finish_short().bytes().to_vec();
    bytes.append(&mut jump_into_program());
    bytes
}

/// Its last word is for the distance from that word to the target.
fn jump_into_program() -> Vec<u8> {
    let mut asm = Assembler::new();
    let word = asm.new_label();
    asm.jump(RelativeOp::LoadAddress(Rax), word.label());
    asm.emit(Alu(
        AluOp::Add,
        Rax,
        Source::Mem(Address {
            base: Rax,
            offset: 0,
        }),
    ));
    asm.emit(JumpIndirect(Rax));
    asm.bind(word);

    let mut bytes = asm.finish_short().bytes().to_vec();
    bytes.extend_from_slice(&0u64.to_le_bytes());
    bytes
}

/// An import or an export of a linked table.
#[derive(Drop)]
pub struct Entry {
    pub(crate) name: Name,
    pub(crate) is_export: bool,
    /// Where its jump starts and ends, within the table.
    pub(crate) start: u64,
    pub(crate) end: u64,
}

pub fn read_entries(table: &[u8], is_library: bool) -> Option<Vec<Entry>> {
    let mut entries = Vec::new();
    let mut start = first_code(is_library).len() as u64;
    for _count in 0..table.len() {
        if start >= table.len() as u64 {
            break;
        }
        let entry = entry_at(table, start)?;
        start = entry.end;
        entries.push(entry);
    }
    Some(entries)
}

fn entry_at(table: &[u8], offset: u64) -> Option<Entry> {
    let text = elf::string_at(table, offset)?;
    let (kind, name) = text.split_first()?;

    let is_export = *kind == EXPORT;
    let jump_bytes = if is_export {
        jump_into_program().len()
    } else {
        JUMP.len()
    };
    let start = offset.checked_add(text.len() as u64)?.checked_add(1)?;
    Some(Entry {
        name: Name::new(std::str::from_utf8(name).ok()?),
        is_export,
        start,
        end: start.checked_add(jump_bytes as u64)?,
    })
}

#[derive(Drop)]
struct Writer {
    is_library: bool,
    table: Vec<u8>,
    relocations: Vec<u8>,
    symbols: Vec<u8>,
    strings: Vec<u8>,
}

impl Writer {
    fn new(is_library: bool) -> Writer {
        let mut writer = Writer {
            is_library,
            table: first_code(is_library),
            relocations: Vec::new(),
            symbols: vec![0; elf::SYMBOL_BYTES as usize],
            strings: vec![0],
        };
        writer.symbol("", STT_SECTION, TABLE, 0);
        if !is_library {
            writer.symbol("main", elf::STB_GLOBAL | STT_FUNC, TABLE, 0);
        }
        writer
    }

    fn import(&mut self, name: &str) {
        self.label(IMPORT, name);
        let distance = self.table.len() as u64 + 2;
        let symbol = self.symbols.len() as u64 / elf::SYMBOL_BYTES;
        self.symbol(name, elf::STB_GLOBAL, 0, 0);
        self.table.extend_from_slice(&JUMP);

        elf::push(&mut self.relocations, 8, &[distance]);
        elf::push(&mut self.relocations, 4, &[R_X86_64_GOTPCREL, symbol]);
        elf::push(&mut self.relocations, 8, &[DISTANCE_ADDEND]);
    }

    fn export(&mut self, name: &str) {
        self.label(EXPORT, name);
        let start = self.table.len() as u64;
        self.symbol(name, elf::STB_GLOBAL | STT_FUNC, TABLE, start);
        self.table.append(&mut jump_into_program());
    }

    fn label(&mut self, kind: u8, name: &str) {
        self.table.push(kind);
        elf::push_string(&mut self.table, name.as_bytes());
    }

    fn symbol(&mut self, name: &str, info: u64, section: u64, value: u64) {
        let symbol = Symbol {
            name: elf::push_string(&mut self.strings, name.as_bytes()),
            info,
            section,
            value,
            size: 0,
        };
        symbol.write(&mut self.symbols);
    }

    fn section(&mut self, name: &str, kind: u64) -> Section {
        Section::empty(elf::push_string(&mut self.strings, name.as_bytes()), kind)
    }

    /// The sections that have libc call the table's first code, before the rest of `.init_array`.
    fn constructor(&mut self, file: &mut Vec<u8>) -> Vec<Section>
        ensures { length file.old ≤ length file.new }
    {
        let array = Section {
            flags: SHF_WRITE_ALLOC,
            align: 8,
            ..self.section(".init_array.00000", SHT_INIT_ARRAY)
        };
        let relocations = Section {
            link: SYMBOLS,
            info: CONSTRUCTORS,
            entry_size: RELOCATION_BYTES,
            ..self.section(".rela.init_array.00000", elf::SHT_RELA)
        };

        let mut relocation = Vec::new();
        elf::push(&mut relocation, 8, &[0]);
        elf::push(&mut relocation, 4, &[R_X86_64_64, TABLE_SYMBOL]);
        elf::push(&mut relocation, 8, &[0]);
        vec![
            array.with_contents(file, &[0; 8]),
            relocations.with_contents(file, &relocation),
        ]
    }

    fn finish(mut self) -> Vec<u8> {
        let mut file = vec![0; elf::HEADER_BYTES as usize];
        let mut constructor = Vec::new();
        if self.is_library {
            constructor = self.constructor(&mut file);
        }

        let table = Section {
            flags: SHF_ALLOC_EXECINSTR,
            ..self.section(SECTION_NAME, elf::SHT_PROGBITS)
        };
        let relocations = Section {
            link: SYMBOLS,
            info: TABLE,
            entry_size: RELOCATION_BYTES,
            ..self.section(".rela.rattle.imports", elf::SHT_RELA)
        };
        let symbols = Section {
            link: STRINGS,
            info: TABLE_SYMBOL + 1,
            entry_size: elf::SYMBOL_BYTES,
            ..self.section(".symtab", elf::SHT_SYMTAB)
        };
        // Without this, the system's linker makes the stack executable.
        let stack = self.section(".note.GNU-stack", elf::SHT_PROGBITS);
        let strings = self.section(".strtab", elf::SHT_STRTAB);

        let mut sections = vec![
            Section::empty(0, 0),
            table.with_contents(&mut file, &self.table),
            relocations.with_contents(&mut file, &self.relocations),
            symbols.with_contents(&mut file, &self.symbols),
            stack,
            strings.with_contents(&mut file, &self.strings),
        ];
        sections.append(&mut constructor);

        let header = Header {
            kind: elf::ET_REL,
            entry: 0,
            segments: 0,
            sections: elf::align(&mut file),
            segment_count: 0,
            section_count: sections.len() as u64,
            names: STRINGS,
        };
        for section in &sections {
            section.write(&mut file);
        }
        header.write(&mut file);
        file
    }
}
