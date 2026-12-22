// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! ELF-64's records and constants, under the names that the System V ABI gives them.

ghost { from Rattle.link.specs.Internal.Elf use encode_segment, segment };
ghost { from RattleLemmas.Digits use to_le_bytes };
ghost { from RattleLemmas.Lists use flat_map };
ghost { from RattleLemmas.Widths use w16, w32, w64 };

pub const HEADER_BYTES: u64 = 64;

pub const SEGMENT_BYTES: u64 = 56;

pub const SECTION_BYTES: u64 = 64;

pub const SYMBOL_BYTES: u64 = 24;

pub const DYNAMIC_ENTRY_BYTES: u64 = 16;

/// The magic number, then: 64-bit, little-endian, version 1, System V.
pub const IDENTIFICATION: [u8; 16] = [0x7f, b'E', b'L', b'F', 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0];

pub const ET_DYN: u16 = 3;

pub const EM_X86_64: u16 = 62;

pub const EV_CURRENT: u32 = 1;

pub const PT_LOAD: u32 = 1;

pub const PT_DYNAMIC: u32 = 2;

pub const PT_NOTE: u32 = 4;

pub const PT_PHDR: u32 = 6;

pub const PT_GNU_STACK: u32 = 0x6474_e551;

pub const PF_X: u32 = 1;

pub const PF_W: u32 = 2;

pub const PF_R: u32 = 4;

pub const SHT_NULL: u32 = 0;

pub const SHT_PROGBITS: u32 = 1;

pub const SHT_SYMTAB: u32 = 2;

pub const SHT_STRTAB: u32 = 3;

pub const SHT_RELA: u32 = 4;

pub const SHT_HASH: u32 = 5;

pub const SHT_DYNAMIC: u32 = 6;

pub const SHT_NOTE: u32 = 7;

pub const SHT_NOBITS: u32 = 8;

pub const SHT_DYNSYM: u32 = 11;

pub const SHF_WRITE: u64 = 1;

pub const SHF_ALLOC: u64 = 2;

pub const SHF_EXECINSTR: u64 = 4;

pub const DT_NULL: u64 = 0;

pub const DT_HASH: u64 = 4;

pub const DT_STRTAB: u64 = 5;

pub const DT_SYMTAB: u64 = 6;

pub const DT_RELA: u64 = 7;

pub const DT_RELASZ: u64 = 8;

pub const DT_RELAENT: u64 = 9;

pub const DT_STRSZ: u64 = 10;

pub const DT_SYMENT: u64 = 11;

pub const DT_FLAGS_1: u64 = 0x6fff_fffb;

pub const DF_1_PIE: u64 = 0x800_0000;

pub const R_X86_64_RELATIVE: u64 = 8;

pub const NT_GNU_BUILD_ID: u32 = 3;

pub const STB_GLOBAL: u8 = 1;

pub const STT_OBJECT: u8 = 1;

pub const STT_FUNC: u8 = 2;

pub fn put_u16s(out: &mut Vec<u8>, values: &[u16])
    ensures { out.new ≡ out.old ++ flat_map (to_le_bytes w16) values.now }
{
    for value in values {
        out.extend_from_slice(&value.to_le_bytes());
    }
}

pub fn put_u32s(out: &mut Vec<u8>, values: &[u32])
    ensures { out.new ≡ out.old ++ flat_map (to_le_bytes w32) values.now }
{
    for value in values {
        out.extend_from_slice(&value.to_le_bytes());
    }
}

pub fn put_u64s(out: &mut Vec<u8>, values: &[u64])
    ensures { out.new ≡ out.old ++ flat_map (to_le_bytes w64) values.now }
{
    for value in values {
        out.extend_from_slice(&value.to_le_bytes());
    }
}

/// A program header, which is for the loader. Its address is also its offset in the file.
#[derive(Clone, Copy)]
pub struct Segment {
    kind: u32,
    flags: u32,
    address: u64,
    file_size: u64,
    memory_size: u64,
    alignment: u64,
}

impl Segment {
    /// A segment that lies from `start` to `end` both in the file and in memory.
    pub fn new(kind: u32, flags: u32, start: u64, end: u64, alignment: u64) -> Self
        requires { start ≤ end }
        ensures { result ≡ segment kind flags start end alignment }
    {
        Segment {
            kind,
            flags,
            address: start,
            file_size: end - start,
            memory_size: end - start,
            alignment,
        }
    }

    /// Extends the segment in memory, but not in the file.
    pub fn with_zeros_until(self, end: u64) -> Self
        requires { self.address ≤ end }
        ensures { result ≡ record self { memory_size = end - self.address } }
    {
        Segment {
            memory_size: end - self.address,
            ..self
        }
    }

    pub fn write(&self, out: &mut Vec<u8>)
        ensures { out.new ≡ out.old ++ encode_segment self.now }
    {
        put_u32s(out, &[self.kind, self.flags]);
        put_u64s(out, &[self.address, self.address, self.address]);
        put_u64s(out, &[self.file_size, self.memory_size, self.alignment]);
    }
}
