// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A library's image has to stay loaded.

use assembler::Instruction::{Alu, JumpIndirect};
use assembler::Register::Rax;
use assembler::{Address, AluOp, Assembler, RelativeOp, Source};
use hosted::{Error, Image};

const ET_EXEC: u64 = 2;

const ET_DYN: u64 = 3;

const PT_NULL: u64 = 0;

const PT_INTERP: u64 = 3;

const DT_NULL: u64 = 0;

const DT_FLAGS: u64 = 30;

const DT_FLAGS_1: u64 = 0x6fff_fffb;

const DF_1_NOW: u64 = 0x1;

const DF_1_NODELETE: u64 = 0x8;

const DF_1_PIE: u64 = 0x0800_0000;

// Where the parts of the file start.
const SECTIONS: u64 = 64 + 3 * 56;

const DYNAMIC: u64 = SECTIONS + 2 * 64;

const NAMES: u64 = DYNAMIC + 2 * 16;

const TABLE: u64 = NAMES + 16;

/// The import table of a library, with no entry.
fn table() -> Vec<u8> {
    let mut asm = Assembler::new();
    let word = asm.new_label();
    let at_word = Address {
        base: Rax,
        offset: 0,
    };
    asm.jump(RelativeOp::LoadAddress(Rax), word.label());
    asm.emit(Alu(AluOp::Add, Rax, Source::Mem(at_word)));
    asm.emit(JumpIndirect(Rax));
    asm.bind(word);

    let mut bytes = asm.finish_short().bytes().to_vec();
    bytes.extend_from_slice(&[0; 8]);
    bytes
}

/// Reads an image with a segment of the kind `other`, and these two dynamic entries.
fn read(kind: u64, other: u64, dynamic: [u64; 4]) -> Result<Image, Error> {
    let table = table();
    let header = [
        0x0001_0102_464c_457f,
        0,
        kind | 62 << 16 | 1 << 32,
        0,
        64,
        SECTIONS,
        64 << 32 | 56 << 48,
        3 | 64 << 16 | 2 << 32,
    ];
    let segments = [
        [1, 0, 0, 0, TABLE, TABLE, 4096],
        [2, DYNAMIC, DYNAMIC, DYNAMIC, 32, 32, 8],
        [other, 0, 0, 0, 0, 0, 1],
    ];
    let sections = [
        [15 | 3 << 32, 0, 0, NAMES, 16, 0, 1, 0],
        [1 << 32, 6, TABLE, TABLE, table.len() as u64, 0, 1, 0],
    ];

    let mut file = Vec::new();
    push(&mut file, &header);
    for segment in &segments {
        push(&mut file, segment);
    }
    for section in &sections {
        push(&mut file, section);
    }
    push(&mut file, &dynamic);
    file.extend_from_slice(b".rattle.imports\0");
    file.extend_from_slice(&table);
    Image::new(file)
}

fn push(file: &mut Vec<u8>, words: &[u64]) {
    for word in words {
        file.extend_from_slice(&word.to_le_bytes());
    }
}

fn is_refused(kind: u64, other: u64, dynamic: [u64; 4]) -> bool {
    matches!(read(kind, other, dynamic), Err(Error::MayBeUnloaded))
}

#[test]
fn a_shared_object_needs_the_flag() {
    assert!(is_refused(ET_DYN, PT_NULL, [DT_NULL, 0, DT_NULL, 0]));
    assert!(is_refused(ET_DYN, PT_NULL, [DT_FLAGS_1, DF_1_NOW, DT_NULL, 0]));
    assert!(is_refused(ET_DYN, PT_NULL, [DT_FLAGS, DF_1_NODELETE, DT_NULL, 0]));
    assert!(is_refused(ET_DYN, PT_NULL, [DT_NULL, 0, DT_FLAGS_1, DF_1_NODELETE]));

    let flags = DF_1_NOW | DF_1_NODELETE;
    assert!(read(ET_DYN, PT_NULL, [DT_FLAGS, 0, DT_FLAGS_1, flags]).is_ok());
}

#[test]
fn an_executable_does_not() {
    assert!(read(ET_EXEC, PT_NULL, [DT_NULL, 0, DT_NULL, 0]).is_ok());
    assert!(read(ET_DYN, PT_INTERP, [DT_NULL, 0, DT_NULL, 0]).is_ok());
    assert!(read(ET_DYN, PT_NULL, [DT_FLAGS_1, DF_1_PIE, DT_NULL, 0]).is_ok());
}
