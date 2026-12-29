//! Post-link AArch64 binary validation (`M7-validate` pattern).
//!
//! Adapted from [`punnerud/rattle-mpe`](https://github.com/punnerud/rattle-mpe)
//! (`M7-validate/`: `check_relink.py`, `mutations.py`, Apache-2.0).
//!
//! Validates linked AArch64 Mach-O (`__TEXT,__text`) and ELF64 (`.text`)
//! executables after linking:
//! 1. Decodes AArch64 32-bit instruction words for atomic and barrier opcodes
//!    (`LDAR`/`LDAPR`, `STLR`, `LDAXR`/`STLXR`, `LDADDAL`/`SWPAL`/`CASAL`,
//!    `DMB ISH`/`DMB ISHLD`, `DSB`, `ISB`, `SVC`, etc.) and enforces Danger's
//!    verified ordering contract (`proofs/src/Replay.antt`,
//!    `proofs/src/ArmHandovers.antt`, `proofs/src/ArmSpawnOrder.antt`).
//! 2. Verifies deterministic relinking (`verify_deterministic_relink`): checks
//!    that relinking the same inputs produces byte-identical executable text
//!    segments and identical SHA-256 digests after Mach-O `LC_UUID` and
//!    `LC_CODE_SIGNATURE` normalization.

use std::ffi::OsString;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use crate::cli::quoted;
use crate::cli::toolchain::sha256_bytes;

// Mach-O 64-bit constants (little-endian).
const MH_MAGIC_64: u32 = 0xFEED_FACF;
const CPU_TYPE_ARM64: u32 = 0x0100_000C;
const LC_SYMTAB: u32 = 0x02;
const LC_SEGMENT_64: u32 = 0x19;
const LC_UUID: u32 = 0x1B;
const LC_CODE_SIGNATURE: u32 = 0x1D;

// ELF64 constants (little-endian).
const ELF_MAGIC: [u8; 4] = [0x7F, b'E', b'L', b'F'];
const ELFCLASS64: u8 = 2;
const ELFDATA2LSB: u8 = 1;
const EM_AARCH64: u16 = 183;
const SHT_SYMTAB: u32 = 2;
const SHF_EXECINSTR: u64 = 0x4;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinaryFormat {
    MachO64,
    Elf64,
}

impl BinaryFormat {
    pub fn as_str(self) -> &'static str {
        match self {
            BinaryFormat::MachO64 => "macho64-aarch64",
            BinaryFormat::Elf64 => "elf64-aarch64",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BarrierDomain {
    Ish,
    Ishld,
    Ishst,
    Sy,
    Other(u8),
}

impl BarrierDomain {
    fn from_crm(crm: u8) -> Self {
        match crm {
            0x0B => BarrierDomain::Ish,
            0x09 => BarrierDomain::Ishld,
            0x0A => BarrierDomain::Ishst,
            0x0F => BarrierDomain::Sy,
            other => BarrierDomain::Other(other),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LseOp {
    Add,
    Clr,
    Eor,
    Set,
    Smax,
    Smin,
    Umax,
    Umin,
    Swp,
}

impl LseOp {
    pub fn mnemonic(self, acquire: bool, release: bool) -> &'static str {
        match (self, acquire, release) {
            (LseOp::Add, true, true) => "ldaddal",
            (LseOp::Add, true, false) => "ldadda",
            (LseOp::Add, false, true) => "ldaddl",
            (LseOp::Add, false, false) => "ldadd",
            (LseOp::Clr, true, true) => "ldclral",
            (LseOp::Clr, true, false) => "ldclra",
            (LseOp::Clr, false, true) => "ldclrl",
            (LseOp::Clr, false, false) => "ldclr",
            (LseOp::Eor, true, true) => "ldeoral",
            (LseOp::Eor, true, false) => "ldeora",
            (LseOp::Eor, false, true) => "ldeorl",
            (LseOp::Eor, false, false) => "ldeor",
            (LseOp::Set, true, true) => "ldsetal",
            (LseOp::Set, true, false) => "ldseta",
            (LseOp::Set, false, true) => "ldsetl",
            (LseOp::Set, false, false) => "ldset",
            (LseOp::Smax, true, true) => "ldsmaxal",
            (LseOp::Smax, true, false) => "ldsmaxa",
            (LseOp::Smax, false, true) => "ldsmaxl",
            (LseOp::Smax, false, false) => "ldsmax",
            (LseOp::Smin, true, true) => "ldsminal",
            (LseOp::Smin, true, false) => "ldsmina",
            (LseOp::Smin, false, true) => "ldsminl",
            (LseOp::Smin, false, false) => "ldsmin",
            (LseOp::Umax, true, true) => "ldumaxal",
            (LseOp::Umax, true, false) => "ldumaxa",
            (LseOp::Umax, false, true) => "ldumaxl",
            (LseOp::Umax, false, false) => "ldumax",
            (LseOp::Umin, true, true) => "lduminal",
            (LseOp::Umin, true, false) => "ldumina",
            (LseOp::Umin, false, true) => "lduminl",
            (LseOp::Umin, false, false) => "ldumin",
            (LseOp::Swp, true, true) => "swpal",
            (LseOp::Swp, true, false) => "swpa",
            (LseOp::Swp, false, true) => "swpl",
            (LseOp::Swp, false, false) => "swp",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DecodedInsn {
    Ldar,
    Ldapr,
    Stlr,
    Ldaxr,
    Stlxr,
    Ldxr,
    Stxr,
    LseRmw {
        op: LseOp,
        acquire: bool,
        release: bool,
    },
    Cas {
        acquire: bool,
        release: bool,
    },
    Dmb(BarrierDomain),
    Dsb(BarrierDomain),
    Isb,
    Svc(u16),
    PlainLoad,
    PlainStore,
    Nop,
    Other,
}

/// Decodes a single 32-bit little-endian AArch64 instruction word for atomic,
/// barrier, syscall, and plain-access classification.
pub fn decode_word(word: u32) -> DecodedInsn {
    if word == 0xD503_201F {
        return DecodedInsn::Nop;
    }
    // DMB <option>: 1101_0101_0000_0011_0011_CRm[3:0]_1011_1111
    if (word & 0xFFFF_F0FF) == 0xD503_30BF {
        let crm = ((word >> 8) & 0xF) as u8;
        return DecodedInsn::Dmb(BarrierDomain::from_crm(crm));
    }
    // DSB <option>: 1101_0101_0000_0011_0011_CRm[3:0]_1001_1111
    if (word & 0xFFFF_F0FF) == 0xD503_309F {
        let crm = ((word >> 8) & 0xF) as u8;
        return DecodedInsn::Dsb(BarrierDomain::from_crm(crm));
    }
    // ISB: 1101_0101_0000_0011_0011_CRm[3:0]_1101_1111
    if (word & 0xFFFF_F0FF) == 0xD503_30DF {
        return DecodedInsn::Isb;
    }
    // SVC #imm16: 1101_0100_000_imm16_00001
    if (word & 0xFFE0_001F) == 0xD400_0001 {
        let imm16 = ((word >> 5) & 0xFFFF) as u16;
        return DecodedInsn::Svc(imm16);
    }
    // LDAR{,B,H}: size[31:30] 001000 1 1 0 11111 1 11111 Rn Rt
    if (word & 0x3FFF_FC00) == 0x08DF_FC00 {
        return DecodedInsn::Ldar;
    }
    // STLR{,B,H}: size[31:30] 001000 1 0 0 11111 1 11111 Rn Rt
    if (word & 0x3FFF_FC00) == 0x089F_FC00 {
        return DecodedInsn::Stlr;
    }
    // LDAPR{,B,H} (ARMv8.3-RCPC): size[31:30] 111000 10 1 11111 1100 00 Rn Rt
    if (word & 0x3FFF_FC00) == 0x38BF_C000 {
        return DecodedInsn::Ldapr;
    }
    // LDAXR{,B,H} (acquire exclusive load)
    if (word & 0x3FFF_FC00) == 0x085F_FC00 {
        return DecodedInsn::Ldaxr;
    }
    // LDXR{,B,H} (relaxed exclusive load)
    if (word & 0x3FFF_FC00) == 0x085F_7C00 {
        return DecodedInsn::Ldxr;
    }
    // STLXR{,B,H} (release exclusive store)
    if (word & 0x3FE0_FC00) == 0x0800_FC00 {
        return DecodedInsn::Stlxr;
    }
    // STXR{,B,H} (relaxed exclusive store)
    if (word & 0x3FE0_FC00) == 0x0800_7C00 {
        return DecodedInsn::Stxr;
    }
    // CAS{,A,L,AL}{,B,H} (LSE): size 001000 1 L[22] 1 Rs o0[15] 11111 Rn Rt
    if (word & 0x3FA0_7C00) == 0x08A0_7C00 {
        let acquire = ((word >> 22) & 1) != 0;
        let release = ((word >> 15) & 1) != 0;
        return DecodedInsn::Cas { acquire, release };
    }
    // SWP{,A,L,AL}{,B,H} (LSE): size 111000 A[23] R[22] 1 Rs 1 000 00 Rn Rt
    if (word & 0x3F20_FC00) == 0x3820_8000 {
        let acquire = ((word >> 23) & 1) != 0;
        let release = ((word >> 22) & 1) != 0;
        return DecodedInsn::LseRmw {
            op: LseOp::Swp,
            acquire,
            release,
        };
    }
    // LD<op>{,A,L,AL}{,B,H} (LSE): size 111000 A[23] R[22] 1 Rs 0 opc[14:12] 00 Rn Rt
    if (word & 0x3F20_8C00) == 0x3820_0000 {
        let acquire = ((word >> 23) & 1) != 0;
        let release = ((word >> 22) & 1) != 0;
        let op = match (word >> 12) & 7 {
            0 => LseOp::Add,
            1 => LseOp::Clr,
            2 => LseOp::Eor,
            3 => LseOp::Set,
            4 => LseOp::Smax,
            5 => LseOp::Smin,
            6 => LseOp::Umax,
            _ => LseOp::Umin,
        };
        return DecodedInsn::LseRmw {
            op,
            acquire,
            release,
        };
    }
    // Plain unsigned-offset LDR (32/64-bit): 1x 111001 01 imm12 Rn Rt
    if (word & 0xBFC0_0000) == 0xB940_0000 {
        return DecodedInsn::PlainLoad;
    }
    // Plain unsigned-offset STR (32/64-bit): 1x 111001 00 imm12 Rn Rt
    if (word & 0xBFC0_0000) == 0xB900_0000 {
        return DecodedInsn::PlainStore;
    }
    DecodedInsn::Other
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct OpcodeCounts {
    pub ldar: usize,
    pub ldapr: usize,
    pub stlr: usize,
    pub ldaxr: usize,
    pub stlxr: usize,
    pub ldxr: usize,
    pub stxr: usize,
    pub rmw_acq_rel: usize,
    pub rmw_weak: usize,
    pub cas_acq_rel: usize,
    pub cas_weak: usize,
    pub dmb_ish: usize,
    pub dmb_ishld: usize,
    pub dmb_sy: usize,
    pub dsb: usize,
    pub isb: usize,
    pub svc: usize,
    pub nop: usize,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Violation {
    pub vaddr: u64,
    pub word: u32,
    pub symbol: Option<String>,
    pub reason: String,
}

/// Verification contract checked against an AArch64 executable's text sections.
#[derive(Clone, Debug)]
pub struct OrderingContract {
    /// Forbid relaxed/partial-ordering atomic RMW instructions (`LDADD`, `LDADDA`,
    /// `LDADDL`, `SWP`, `CAS`, `LDXR`, `STXR`), matching Danger's `Replay.antt`
    /// requirement that every atomic update is acquire-release.
    pub forbid_relaxed_rmw: bool,
    /// Require at least one `DMB ISH` or `DMB SY` barrier in executable text.
    pub require_dmb_ish: bool,
    /// Require at least one `SVC` instruction in executable text.
    pub require_svc: bool,
    /// Symbol name substrings whose bodies must not contain plain `LDR`/`STR`
    /// or `NOP`-erased barriers (used to catch `stlr -> str`, `ldar -> ldr`,
    /// and `dmb ish -> nop` tampers in verified atomic/barrier symbols).
    pub strict_atomic_symbols: Vec<String>,
    /// Optional expected SHA-256 hex digest of concatenated executable text bytes.
    pub expected_text_sha256: Option<String>,
}

impl OrderingContract {
    /// Default contract enforced on AArch64 `--verdict` executables.
    pub fn verified_default() -> Self {
        Self {
            forbid_relaxed_rmw: true,
            require_dmb_ish: false,
            require_svc: false,
            strict_atomic_symbols: Vec::new(),
            expected_text_sha256: None,
        }
    }
}

#[derive(Clone, Debug)]
pub struct ValidationReport {
    pub format: BinaryFormat,
    pub text_bytes: usize,
    pub instruction_count: usize,
    pub text_sha256: String,
    pub counts: OpcodeCounts,
    pub violations: Vec<Violation>,
}

#[derive(Clone, Debug)]
pub struct RelinkReport {
    pub format: BinaryFormat,
    pub text_bytes: usize,
    pub text_sha256: String,
    pub normalized_sha256: String,
}

#[derive(Clone, Debug)]
struct TextSection {
    vaddr: u64,
    bytes: Vec<u8>,
}

#[derive(Clone, Debug)]
struct SymbolRange {
    name: String,
    start: u64,
    end: u64,
}

#[derive(Clone, Debug)]
struct ParsedBinary {
    format: BinaryFormat,
    sections: Vec<TextSection>,
    symbols: Vec<SymbolRange>,
}

fn read_u16_le(bytes: &[u8], off: usize) -> Result<u16, String> {
    let slice = bytes
        .get(off..off + 2)
        .ok_or_else(|| format!("unexpected EOF reading u16 at offset {off:#x}"))?;
    Ok(u16::from_le_bytes([slice[0], slice[1]]))
}

fn read_u32_le(bytes: &[u8], off: usize) -> Result<u32, String> {
    let slice = bytes
        .get(off..off + 4)
        .ok_or_else(|| format!("unexpected EOF reading u32 at offset {off:#x}"))?;
    Ok(u32::from_le_bytes([slice[0], slice[1], slice[2], slice[3]]))
}

fn read_u64_le(bytes: &[u8], off: usize) -> Result<u64, String> {
    let slice = bytes
        .get(off..off + 8)
        .ok_or_else(|| format!("unexpected EOF reading u64 at offset {off:#x}"))?;
    Ok(u64::from_le_bytes([
        slice[0], slice[1], slice[2], slice[3], slice[4], slice[5], slice[6], slice[7],
    ]))
}

fn read_cstr(bytes: &[u8], off: usize) -> String {
    let Some(tail) = bytes.get(off..) else {
        return String::new();
    };
    let end = tail.iter().position(|&b| b == 0).unwrap_or(tail.len());
    String::from_utf8_lossy(&tail[..end]).into_owned()
}

fn parse_fixed_name(bytes: &[u8]) -> &str {
    let end = bytes.iter().position(|&b| b == 0).unwrap_or(bytes.len());
    std::str::from_utf8(&bytes[..end]).unwrap_or("")
}

fn parse_macho64(bytes: &[u8]) -> Result<ParsedBinary, String> {
    if bytes.len() < 32 {
        return Err("Mach-O binary is truncated (< 32 bytes)".into());
    }
    let cputype = read_u32_le(bytes, 4)?;
    if cputype != CPU_TYPE_ARM64 {
        return Err(format!(
            "Mach-O binary is not AArch64 (cputype={cputype:#x}, expected {CPU_TYPE_ARM64:#x})"
        ));
    }
    let ncmds = read_u32_le(bytes, 16)? as usize;
    let sizeofcmds = read_u32_le(bytes, 20)? as usize;
    if 32usize.saturating_add(sizeofcmds) > bytes.len() {
        return Err("Mach-O load commands extend past end of file".into());
    }
    let mut sections = Vec::new();
    let mut raw_syms: Vec<(u64, String)> = Vec::new();
    let mut cursor = 32usize;
    for _ in 0..ncmds {
        if cursor + 8 > bytes.len() {
            return Err("Mach-O load command header truncated".into());
        }
        let cmd = read_u32_le(bytes, cursor)?;
        let cmdsize = read_u32_le(bytes, cursor + 4)? as usize;
        if cmdsize < 8 || cursor.saturating_add(cmdsize) > bytes.len() {
            return Err(format!("invalid Mach-O load command size {cmdsize} at {cursor:#x}"));
        }
        if cmd == LC_SEGMENT_64 && cmdsize >= 72 {
            let nsects = read_u32_le(bytes, cursor + 64)? as usize;
            let mut sect_off = cursor + 72;
            for _ in 0..nsects {
                if sect_off + 80 > cursor + cmdsize {
                    return Err("Mach-O section_64 extends past LC_SEGMENT_64".into());
                }
                let sectname = parse_fixed_name(&bytes[sect_off..sect_off + 16]);
                let segname = parse_fixed_name(&bytes[sect_off + 16..sect_off + 32]);
                let addr = read_u64_le(bytes, sect_off + 32)?;
                let size = read_u64_le(bytes, sect_off + 40)? as usize;
                let file_off = read_u32_le(bytes, sect_off + 48)? as usize;
                if segname == "__TEXT" && sectname == "__text" {
                    let end = file_off
                        .checked_add(size)
                        .filter(|&e| e <= bytes.len())
                        .ok_or("Mach-O __TEXT,__text extends past end of file")?;
                    sections.push(TextSection {
                        vaddr: addr,
                        bytes: bytes[file_off..end].to_vec(),
                    });
                }
                sect_off += 80;
            }
        } else if cmd == LC_SYMTAB && cmdsize >= 24 {
            let symoff = read_u32_le(bytes, cursor + 8)? as usize;
            let nsyms = read_u32_le(bytes, cursor + 12)? as usize;
            let stroff = read_u32_le(bytes, cursor + 16)? as usize;
            let strsize = read_u32_le(bytes, cursor + 20)? as usize;
            if let (Some(sym_end), Some(str_end)) = (
                symoff.checked_add(nsyms.saturating_mul(16)),
                stroff.checked_add(strsize),
            ) {
                if sym_end <= bytes.len() && str_end <= bytes.len() {
                    let strtab = &bytes[stroff..str_end];
                    for i in 0..nsyms {
                        let off = symoff + i * 16;
                        let n_strx = read_u32_le(bytes, off)? as usize;
                        let n_type = bytes[off + 4];
                        let n_sect = bytes[off + 5];
                        let n_value = read_u64_le(bytes, off + 8)?;
                        // Defined section symbol (N_SECT = 0x0e, not STAB).
                        if (n_type & 0xE0) == 0 && (n_type & 0x0E) == 0x0E && n_sect > 0 {
                            let name = read_cstr(strtab, n_strx);
                            if !name.is_empty() {
                                raw_syms.push((n_value, name));
                            }
                        }
                    }
                }
            }
        }
        cursor += cmdsize;
    }
    if sections.is_empty() {
        return Err("Mach-O binary has no __TEXT,__text section".into());
    }
    raw_syms.sort_by_key(|(addr, _)| *addr);
    let max_text_end = sections
        .iter()
        .map(|s| s.vaddr.saturating_add(s.bytes.len() as u64))
        .max()
        .unwrap_or(0);
    let mut symbols = Vec::with_capacity(raw_syms.len());
    for i in 0..raw_syms.len() {
        let start = raw_syms[i].0;
        let end = raw_syms
            .get(i + 1)
            .map(|(next, _)| *next)
            .unwrap_or(max_text_end)
            .max(start);
        symbols.push(SymbolRange {
            name: raw_syms[i].1.clone(),
            start,
            end,
        });
    }
    Ok(ParsedBinary {
        format: BinaryFormat::MachO64,
        sections,
        symbols,
    })
}

fn parse_elf64(bytes: &[u8]) -> Result<ParsedBinary, String> {
    if bytes.len() < 64 {
        return Err("ELF binary is truncated (< 64 bytes)".into());
    }
    if bytes[4] != ELFCLASS64 || bytes[5] != ELFDATA2LSB {
        return Err("ELF binary must be 64-bit little-endian (ELF64 LSB)".into());
    }
    let e_machine = read_u16_le(bytes, 18)?;
    if e_machine != EM_AARCH64 {
        return Err(format!(
            "ELF binary is not AArch64 (e_machine={e_machine}, expected {EM_AARCH64})"
        ));
    }
    let e_shoff = read_u64_le(bytes, 40)? as usize;
    let e_shentsize = read_u16_le(bytes, 58)? as usize;
    let e_shnum = read_u16_le(bytes, 60)? as usize;
    if e_shoff == 0 || e_shnum == 0 || e_shentsize < 64 {
        return Err("ELF64 binary has no section header table".into());
    }
    let sh_end = e_shoff
        .checked_add(e_shentsize.saturating_mul(e_shnum))
        .filter(|&e| e <= bytes.len())
        .ok_or("ELF64 section header table extends past end of file")?;
    let _ = sh_end;

    let mut sections = Vec::new();
    let mut symbols = Vec::new();
    for i in 0..e_shnum {
        let sh = e_shoff + i * e_shentsize;
        let sh_type = read_u32_le(bytes, sh + 4)?;
        let sh_flags = read_u64_le(bytes, sh + 8)?;
        let sh_addr = read_u64_le(bytes, sh + 16)?;
        let sh_offset = read_u64_le(bytes, sh + 24)? as usize;
        let sh_size = read_u64_le(bytes, sh + 32)? as usize;
        let sh_link = read_u32_le(bytes, sh + 40)? as usize;
        let sh_entsize = read_u64_le(bytes, sh + 56)? as usize;

        if (sh_flags & SHF_EXECINSTR) != 0 && sh_size > 0 {
            let end = sh_offset
                .checked_add(sh_size)
                .filter(|&e| e <= bytes.len())
                .ok_or("ELF64 executable section extends past end of file")?;
            sections.push(TextSection {
                vaddr: sh_addr,
                bytes: bytes[sh_offset..end].to_vec(),
            });
        } else if sh_type == SHT_SYMTAB && sh_entsize >= 24 && sh_link < e_shnum {
            let str_sh = e_shoff + sh_link * e_shentsize;
            let str_off = read_u64_le(bytes, str_sh + 24)? as usize;
            let str_size = read_u64_le(bytes, str_sh + 32)? as usize;
            if let (Some(sym_end), Some(str_end)) = (
                sh_offset.checked_add(sh_size),
                str_off.checked_add(str_size),
            ) {
                if sym_end <= bytes.len() && str_end <= bytes.len() {
                    let strtab = &bytes[str_off..str_end];
                    let count = sh_size / sh_entsize;
                    for s in 0..count {
                        let off = sh_offset + s * sh_entsize;
                        let st_name = read_u32_le(bytes, off)? as usize;
                        let st_value = read_u64_le(bytes, off + 8)?;
                        let st_size = read_u64_le(bytes, off + 16)?;
                        let name = read_cstr(strtab, st_name);
                        if !name.is_empty() && st_size > 0 {
                            symbols.push(SymbolRange {
                                name,
                                start: st_value,
                                end: st_value.saturating_add(st_size),
                            });
                        }
                    }
                }
            }
        }
    }
    if sections.is_empty() {
        return Err("ELF64 binary has no executable (.text) sections".into());
    }
    Ok(ParsedBinary {
        format: BinaryFormat::Elf64,
        sections,
        symbols,
    })
}

fn parse_binary(bytes: &[u8]) -> Result<ParsedBinary, String> {
    if bytes.len() >= 4 && bytes[0..4] == ELF_MAGIC {
        return parse_elf64(bytes);
    }
    if bytes.len() >= 4 && read_u32_le(bytes, 0)? == MH_MAGIC_64 {
        return parse_macho64(bytes);
    }
    Err("unsupported binary format: expected AArch64 Mach-O 64-bit or ELF64".into())
}

fn symbol_at(symbols: &[SymbolRange], vaddr: u64) -> Option<&str> {
    symbols
        .iter()
        .find(|s| vaddr >= s.start && vaddr < s.end)
        .map(|s| s.name.as_str())
}

/// Validates an AArch64 Mach-O or ELF64 binary in memory against `contract`.
pub fn validate_binary_bytes(
    bytes: &[u8],
    contract: &OrderingContract,
) -> Result<ValidationReport, String> {
    let parsed = parse_binary(bytes)?;
    let mut text_concat = Vec::new();
    let mut counts = OpcodeCounts::default();
    let mut violations = Vec::new();

    for section in &parsed.sections {
        if section.bytes.len() % 4 != 0 {
            return Err(format!(
                "executable section at {:#x} has unaligned length {} (not a multiple of 4)",
                section.vaddr,
                section.bytes.len()
            ));
        }
        text_concat.extend_from_slice(&section.bytes);

        for (idx, chunk) in section.bytes.as_chunks::<4>().0.iter().enumerate() {
            let word = u32::from_le_bytes(*chunk);
            let vaddr = section.vaddr + (idx as u64) * 4;
            let sym = symbol_at(&parsed.symbols, vaddr);
            let in_strict_sym = sym.is_some_and(|name| {
                contract
                    .strict_atomic_symbols
                    .iter()
                    .any(|pat| name.contains(pat))
            });
            let decoded = decode_word(word);

            match decoded {
                DecodedInsn::Ldar => counts.ldar += 1,
                DecodedInsn::Ldapr => counts.ldapr += 1,
                DecodedInsn::Stlr => counts.stlr += 1,
                DecodedInsn::Ldaxr => counts.ldaxr += 1,
                DecodedInsn::Stlxr => counts.stlxr += 1,
                DecodedInsn::Ldxr => {
                    counts.ldxr += 1;
                    if contract.forbid_relaxed_rmw {
                        violations.push(Violation {
                            vaddr,
                            word,
                            symbol: sym.map(str::to_owned),
                            reason: "relaxed exclusive load `ldxr` violates acquire-release ordering contract (expected `ldaxr`)".into(),
                        });
                    }
                }
                DecodedInsn::Stxr => {
                    counts.stxr += 1;
                    if contract.forbid_relaxed_rmw {
                        violations.push(Violation {
                            vaddr,
                            word,
                            symbol: sym.map(str::to_owned),
                            reason: "relaxed exclusive store `stxr` violates acquire-release ordering contract (expected `stlxr`)".into(),
                        });
                    }
                }
                DecodedInsn::LseRmw {
                    op,
                    acquire,
                    release,
                } => {
                    if acquire && release {
                        counts.rmw_acq_rel += 1;
                    } else {
                        counts.rmw_weak += 1;
                        if contract.forbid_relaxed_rmw {
                            violations.push(Violation {
                                vaddr,
                                word,
                                symbol: sym.map(str::to_owned),
                                reason: format!(
                                    "weak LSE atomic `{}` lacks acquire-release ordering (expected `{}`)",
                                    op.mnemonic(acquire, release),
                                    op.mnemonic(true, true)
                                ),
                            });
                        }
                    }
                }
                DecodedInsn::Cas { acquire, release } => {
                    if acquire && release {
                        counts.cas_acq_rel += 1;
                    } else {
                        counts.cas_weak += 1;
                        if contract.forbid_relaxed_rmw {
                            let got = match (acquire, release) {
                                (true, false) => "casa",
                                (false, true) => "casl",
                                _ => "cas",
                            };
                            violations.push(Violation {
                                vaddr,
                                word,
                                symbol: sym.map(str::to_owned),
                                reason: format!(
                                    "weak LSE compare-and-swap `{got}` lacks acquire-release ordering (expected `casal`)"
                                ),
                            });
                        }
                    }
                }
                DecodedInsn::Dmb(BarrierDomain::Ish) => counts.dmb_ish += 1,
                DecodedInsn::Dmb(BarrierDomain::Ishld) => counts.dmb_ishld += 1,
                DecodedInsn::Dmb(BarrierDomain::Sy) => counts.dmb_sy += 1,
                DecodedInsn::Dmb(_) => {}
                DecodedInsn::Dsb(_) => counts.dsb += 1,
                DecodedInsn::Isb => counts.isb += 1,
                DecodedInsn::Svc(_) => counts.svc += 1,
                DecodedInsn::PlainLoad => {
                    if in_strict_sym {
                        violations.push(Violation {
                            vaddr,
                            word,
                            symbol: sym.map(str::to_owned),
                            reason: "plain `ldr` inside verified atomic symbol (expected `ldar` or `ldapr`)".into(),
                        });
                    }
                }
                DecodedInsn::PlainStore => {
                    if in_strict_sym {
                        violations.push(Violation {
                            vaddr,
                            word,
                            symbol: sym.map(str::to_owned),
                            reason: "plain `str` inside verified atomic symbol (expected `stlr`)".into(),
                        });
                    }
                }
                DecodedInsn::Nop => {
                    counts.nop += 1;
                    if in_strict_sym {
                        violations.push(Violation {
                            vaddr,
                            word,
                            symbol: sym.map(str::to_owned),
                            reason: "unexpected `nop` inside verified atomic/barrier symbol (possible erased barrier)".into(),
                        });
                    }
                }
                DecodedInsn::Other => {}
            }
        }
    }

    let text_sha256 = sha256_bytes(&text_concat);
    if contract.require_dmb_ish && counts.dmb_ish == 0 && counts.dmb_sy == 0 {
        violations.push(Violation {
            vaddr: 0,
            word: 0,
            symbol: None,
            reason: "required `dmb ish` (or `dmb sy`) barrier not found in executable text".into(),
        });
    }
    if contract.require_svc && counts.svc == 0 {
        violations.push(Violation {
            vaddr: 0,
            word: 0,
            symbol: None,
            reason: "required `svc` syscall instruction not found in executable text".into(),
        });
    }
    if let Some(expected) = &contract.expected_text_sha256 {
        if !expected.eq_ignore_ascii_case(&text_sha256) {
            violations.push(Violation {
                vaddr: 0,
                word: 0,
                symbol: None,
                reason: format!(
                    "executable text SHA-256 mismatch: expected {expected}, got {text_sha256}"
                ),
            });
        }
    }

    let report = ValidationReport {
        format: parsed.format,
        text_bytes: text_concat.len(),
        instruction_count: text_concat.len() / 4,
        text_sha256,
        counts,
        violations,
    };

    if report.violations.is_empty() {
        Ok(report)
    } else {
        let mut msg = format!(
            "AArch64 post-link validation failed ({} violation{}):",
            report.violations.len(),
            if report.violations.len() == 1 { "" } else { "s" }
        );
        for v in &report.violations {
            let loc = match &v.symbol {
                Some(sym) => format!("{sym} @ {:#x} ({:#010x})", v.vaddr, v.word),
                None if v.vaddr != 0 => format!("{:#x} ({:#010x})", v.vaddr, v.word),
                None => "binary".to_string(),
            };
            msg.push_str(&format!("\n  - {loc}: {}", v.reason));
        }
        Err(msg)
    }
}

/// Reads a linked AArch64 binary from disk and validates it against `contract`.
pub fn validate_binary_file(
    path: &Path,
    contract: &OrderingContract,
) -> Result<ValidationReport, String> {
    let bytes = std::fs::read(path)
        .map_err(|e| format!("cannot read AArch64 binary {}: {e}", path.display()))?;
    validate_binary_bytes(&bytes, contract)
}

/// Normalizes volatile Mach-O metadata (`LC_UUID` and `LC_CODE_SIGNATURE`
/// payload) so deterministic relinks with fresh UUIDs or ad-hoc signatures
/// hash identically while any change to executable code or data is detected.
pub fn normalize_binary_for_relink(bytes: &[u8]) -> Result<Vec<u8>, String> {
    let parsed = parse_binary(bytes)?;
    let mut out = bytes.to_vec();
    if parsed.format == BinaryFormat::MachO64 {
        let ncmds = read_u32_le(bytes, 16)? as usize;
        let mut cursor = 32usize;
        for _ in 0..ncmds {
            let cmd = read_u32_le(bytes, cursor)?;
            let cmdsize = read_u32_le(bytes, cursor + 4)? as usize;
            if cmd == LC_UUID && cmdsize >= 24 {
                // Zero the 16-byte UUID payload.
                for b in &mut out[cursor + 8..cursor + 24] {
                    *b = 0;
                }
            } else if cmd == LC_CODE_SIGNATURE && cmdsize >= 16 {
                let dataoff = read_u32_le(bytes, cursor + 8)? as usize;
                let datasize = read_u32_le(bytes, cursor + 12)? as usize;
                if let Some(end) = dataoff.checked_add(datasize) {
                    if end <= out.len() {
                        for b in &mut out[dataoff..end] {
                            *b = 0;
                        }
                    }
                }
            }
            cursor += cmdsize;
        }
    }
    Ok(out)
}

/// Verifies that two linked AArch64 binaries represent a deterministic relink:
/// matching container format, byte-identical executable text segments, and
/// identical SHA-256 after Mach-O UUID/signature normalization.
pub fn verify_deterministic_relink(
    binary_a: &[u8],
    binary_b: &[u8],
) -> Result<RelinkReport, String> {
    let parsed_a = parse_binary(binary_a)?;
    let parsed_b = parse_binary(binary_b)?;
    if parsed_a.format != parsed_b.format {
        return Err(format!(
            "deterministic relink mismatch: format {} vs {}",
            parsed_a.format.as_str(),
            parsed_b.format.as_str()
        ));
    }
    let text_a: Vec<u8> = parsed_a
        .sections
        .iter()
        .flat_map(|s| s.bytes.iter().copied())
        .collect();
    let text_b: Vec<u8> = parsed_b
        .sections
        .iter()
        .flat_map(|s| s.bytes.iter().copied())
        .collect();
    let sha_a = sha256_bytes(&text_a);
    let sha_b = sha256_bytes(&text_b);
    if text_a != text_b {
        let diff_at = text_a
            .iter()
            .zip(text_b.iter())
            .position(|(a, b)| a != b)
            .unwrap_or_else(|| text_a.len().min(text_b.len()));
        return Err(format!(
            "deterministic relink mismatch in executable text at byte offset {diff_at:#x}: {sha_a} vs {sha_b}"
        ));
    }
    let norm_a = normalize_binary_for_relink(binary_a)?;
    let norm_b = normalize_binary_for_relink(binary_b)?;
    let norm_sha_a = sha256_bytes(&norm_a);
    let norm_sha_b = sha256_bytes(&norm_b);
    if norm_sha_a != norm_sha_b {
        return Err(format!(
            "deterministic relink mismatch outside executable text after normalization: {norm_sha_a} vs {norm_sha_b}"
        ));
    }
    Ok(RelinkReport {
        format: parsed_a.format,
        text_bytes: text_a.len(),
        text_sha256: sha_a,
        normalized_sha256: norm_sha_a,
    })
}

/// CLI entrypoint for `danger validate-arm64`.
pub(crate) fn run(options: &[OsString]) -> Result<ExitCode, String> {
    let mut binary: Option<PathBuf> = None;
    let mut relink: Option<PathBuf> = None;
    let mut json = false;
    let mut contract = OrderingContract::verified_default();

    let mut iter = options.iter().map(|s| s.to_string_lossy().into_owned());
    while let Some(arg) = iter.next() {
        match arg.as_str() {
            "--relink" => {
                relink = Some(PathBuf::from(
                    iter.next().ok_or("--relink takes a second binary path")?,
                ));
            }
            "--require-dmb-ish" => contract.require_dmb_ish = true,
            "--require-svc" => contract.require_svc = true,
            "--strict-symbol" => {
                contract.strict_atomic_symbols.push(
                    iter.next()
                        .ok_or("--strict-symbol takes a symbol name substring")?,
                );
            }
            "--expect-text-sha256" => {
                contract.expected_text_sha256 = Some(
                    iter.next()
                        .ok_or("--expect-text-sha256 takes a 64-character hex digest")?,
                );
            }
            "--json" => json = true,
            other if other.starts_with('-') => {
                return Err(format!(
                    "unknown option `{other}` for `danger validate-arm64`\nusage: danger validate-arm64 BINARY [--relink BINARY2] [--require-dmb-ish] [--require-svc] [--strict-symbol SUBSTR] [--expect-text-sha256 HEX] [--json]"
                ));
            }
            path => {
                if binary.replace(PathBuf::from(path)).is_some() {
                    return Err("`danger validate-arm64` takes one primary binary path (use --relink for a second)".into());
                }
            }
        }
    }

    let path = binary.ok_or(
        "usage: danger validate-arm64 BINARY [--relink BINARY2] [--require-dmb-ish] [--require-svc] [--strict-symbol SUBSTR] [--expect-text-sha256 HEX] [--json]",
    )?;
    let (report, relink_report) = if let Some(other_path) = relink {
        let bytes = std::fs::read(&path)
            .map_err(|e| format!("cannot read AArch64 binary {}: {e}", path.display()))?;
        let other_bytes = std::fs::read(&other_path)
            .map_err(|e| format!("cannot read relink binary {}: {e}", other_path.display()))?;
        let report = validate_binary_bytes(&bytes, &contract)?;
        let relink_report = verify_deterministic_relink(&bytes, &other_bytes)?;
        (report, Some(relink_report))
    } else {
        (validate_binary_file(&path, &contract)?, None)
    };

    if json {
        let relink_json = match &relink_report {
            Some(r) => format!(
                ",\"relink\":{{\"deterministic\":true,\"format\":{},\"text_bytes\":{},\"text_sha256\":{},\"normalized_sha256\":{}}}",
                quoted(r.format.as_str()),
                r.text_bytes,
                quoted(&r.text_sha256),
                quoted(&r.normalized_sha256)
            ),
            None => String::new(),
        };
        println!(
            "{{\"status\":\"ok\",\"format\":{},\"text_bytes\":{},\"instructions\":{},\"text_sha256\":{},\"counts\":{{\"ldar\":{},\"ldapr\":{},\"stlr\":{},\"ldaxr\":{},\"stlxr\":{},\"rmw_acq_rel\":{},\"cas_acq_rel\":{},\"dmb_ish\":{},\"dmb_ishld\":{},\"dmb_sy\":{},\"svc\":{}}}{relink_json}}}",
            quoted(report.format.as_str()),
            report.text_bytes,
            report.instruction_count,
            quoted(&report.text_sha256),
            report.counts.ldar,
            report.counts.ldapr,
            report.counts.stlr,
            report.counts.ldaxr,
            report.counts.stlxr,
            report.counts.rmw_acq_rel,
            report.counts.cas_acq_rel,
            report.counts.dmb_ish,
            report.counts.dmb_ishld,
            report.counts.dmb_sy,
            report.counts.svc,
        );
    } else {
        println!(
            "arm64-validate: ok ({}, {} instructions, text sha256 {})",
            report.format.as_str(),
            report.instruction_count,
            report.text_sha256
        );
        if let Some(r) = relink_report {
            println!(
                "arm64-validate: deterministic relink ok (normalized sha256 {})",
                r.normalized_sha256
            );
        }
    }
    Ok(ExitCode::SUCCESS)
}

#[cfg(test)]
mod tests {
    use super::*;

    // Verified AArch64 machine words (checked against `clang -arch arm64 -march=armv8.3-a+lse`).
    const INSN_LDAR: u32 = 0xC8DF_FC20; // ldar x0, [x1]
    const INSN_LDAPR: u32 = 0xF8BF_C020; // ldapr x0, [x1]
    const INSN_STLR: u32 = 0xC89F_FC20; // stlr x0, [x1]
    const INSN_LDAXR: u32 = 0xC85F_FC20; // ldaxr x0, [x1]
    const INSN_LDXR: u32 = 0xC85F_7C20; // ldxr x0, [x1]
    const INSN_STLXR: u32 = 0xC802_FC20; // stlxr w2, x0, [x1]
    const INSN_STXR: u32 = 0xC802_7C20; // stxr w2, x0, [x1]
    const INSN_LDADDAL: u32 = 0xF8E0_0022; // ldaddal x0, x2, [x1]
    const INSN_LDADDA: u32 = 0xF8A0_0022; // ldadda x0, x2, [x1]
    const INSN_LDADDL: u32 = 0xF860_0022; // ldaddl x0, x2, [x1]
    const INSN_LDADD: u32 = 0xF820_0022; // ldadd x0, x2, [x1]
    const INSN_SWPAL: u32 = 0xF8E0_8022; // swpal x0, x2, [x1]
    const INSN_SWP: u32 = 0xF820_8022; // swp x0, x2, [x1]
    const INSN_CASAL: u32 = 0xC8E0_FC22; // casal x0, x2, [x1]
    const INSN_CASA: u32 = 0xC8E0_7C22; // casa x0, x2, [x1]
    const INSN_CAS: u32 = 0xC8A0_7C22; // cas x0, x2, [x1]
    const INSN_DMB_ISH: u32 = 0xD503_3BBF; // dmb ish
    const INSN_DMB_ISHLD: u32 = 0xD503_39BF; // dmb ishld
    const INSN_DMB_SY: u32 = 0xD503_3FBF; // dmb sy
    const INSN_DSB_ISH: u32 = 0xD503_3B9F; // dsb ish
    const INSN_ISB: u32 = 0xD503_3FDF; // isb
    const INSN_SVC_0: u32 = 0xD400_0001; // svc #0
    const INSN_LDR: u32 = 0xF940_0020; // ldr x0, [x1]
    const INSN_STR: u32 = 0xF900_0020; // str x0, [x1]
    const INSN_NOP: u32 = 0xD503_201F; // nop
    const INSN_RET: u32 = 0xD65F_03C0; // ret

    /// Builds a minimal valid AArch64 ELF64 binary with `.text`, `.symtab`, and `.strtab`.
    fn build_synthetic_elf64(words: &[u32], syms: &[(&str, u64, u64)]) -> Vec<u8> {
        let mut text = Vec::with_capacity(words.len() * 4);
        for &w in words {
            text.extend_from_slice(&w.to_le_bytes());
        }
        let mut strtab = vec![0u8];
        let mut symtab = vec![0u8; 24]; // STN_UNDEF
        for &(name, addr, size) in syms {
            let name_off = strtab.len() as u32;
            strtab.extend_from_slice(name.as_bytes());
            strtab.push(0);
            let mut ent = [0u8; 24];
            ent[0..4].copy_from_slice(&name_off.to_le_bytes());
            ent[4] = 0x12; // STB_GLOBAL | STT_FUNC
            ent[6..8].copy_from_slice(&1u16.to_le_bytes()); // st_shndx = 1 (.text)
            ent[8..16].copy_from_slice(&addr.to_le_bytes());
            ent[16..24].copy_from_slice(&size.to_le_bytes());
            symtab.extend_from_slice(&ent);
        }

        let text_off = 64usize;
        let sym_off = text_off + text.len();
        let str_off = sym_off + symtab.len();
        let shoff = str_off + strtab.len();

        let mut buf = vec![0u8; 64];
        buf[0..4].copy_from_slice(&ELF_MAGIC);
        buf[4] = ELFCLASS64;
        buf[5] = ELFDATA2LSB;
        buf[6] = 1; // EV_CURRENT
        buf[16..18].copy_from_slice(&2u16.to_le_bytes()); // ET_EXEC
        buf[18..20].copy_from_slice(&EM_AARCH64.to_le_bytes());
        buf[20..24].copy_from_slice(&1u32.to_le_bytes());
        buf[40..48].copy_from_slice(&(shoff as u64).to_le_bytes());
        buf[52..54].copy_from_slice(&64u16.to_le_bytes()); // e_ehsize
        buf[58..60].copy_from_slice(&64u16.to_le_bytes()); // e_shentsize
        buf[60..62].copy_from_slice(&4u16.to_le_bytes()); // e_shnum (null, .text, .symtab, .strtab)

        buf.extend_from_slice(&text);
        buf.extend_from_slice(&symtab);
        buf.extend_from_slice(&strtab);

        // Section 0: SHT_NULL
        buf.extend_from_slice(&[0u8; 64]);
        // Section 1: .text (SHF_EXECINSTR)
        let mut sh_text = [0u8; 64];
        sh_text[4..8].copy_from_slice(&1u32.to_le_bytes()); // SHT_PROGBITS
        sh_text[8..16].copy_from_slice(&SHF_EXECINSTR.to_le_bytes());
        sh_text[16..24].copy_from_slice(&0x1000u64.to_le_bytes());
        sh_text[24..32].copy_from_slice(&(text_off as u64).to_le_bytes());
        sh_text[32..40].copy_from_slice(&(text.len() as u64).to_le_bytes());
        buf.extend_from_slice(&sh_text);
        // Section 2: .symtab (link = 3)
        let mut sh_sym = [0u8; 64];
        sh_sym[4..8].copy_from_slice(&SHT_SYMTAB.to_le_bytes());
        sh_sym[24..32].copy_from_slice(&(sym_off as u64).to_le_bytes());
        sh_sym[32..40].copy_from_slice(&(symtab.len() as u64).to_le_bytes());
        sh_sym[40..44].copy_from_slice(&3u32.to_le_bytes()); // sh_link -> .strtab
        sh_sym[56..64].copy_from_slice(&24u64.to_le_bytes()); // sh_entsize
        buf.extend_from_slice(&sh_sym);
        // Section 3: .strtab
        let mut sh_str = [0u8; 64];
        sh_str[4..8].copy_from_slice(&3u32.to_le_bytes()); // SHT_STRTAB
        sh_str[24..32].copy_from_slice(&(str_off as u64).to_le_bytes());
        sh_str[32..40].copy_from_slice(&(strtab.len() as u64).to_le_bytes());
        buf.extend_from_slice(&sh_str);
        buf
    }

    /// Builds a minimal valid AArch64 Mach-O 64-bit binary with `__TEXT,__text`,
    /// `LC_UUID`, `LC_CODE_SIGNATURE`, and `LC_SYMTAB`.
    fn build_synthetic_macho64(
        words: &[u32],
        syms: &[(&str, u64)],
        uuid: [u8; 16],
        sig_bytes: &[u8],
    ) -> Vec<u8> {
        let mut text = Vec::with_capacity(words.len() * 4);
        for &w in words {
            text.extend_from_slice(&w.to_le_bytes());
        }
        let mut strtab = vec![0u8];
        let mut symtab = Vec::new();
        for &(name, addr) in syms {
            let n_strx = strtab.len() as u32;
            strtab.extend_from_slice(name.as_bytes());
            strtab.push(0);
            let mut nlist = [0u8; 16];
            nlist[0..4].copy_from_slice(&n_strx.to_le_bytes());
            nlist[4] = 0x0F; // N_SECT | N_EXT
            nlist[5] = 1; // section 1
            nlist[8..16].copy_from_slice(&addr.to_le_bytes());
            symtab.extend_from_slice(&nlist);
        }

        // Load commands: LC_SEGMENT_64 (72 + 80 = 152), LC_UUID (24), LC_SYMTAB (24), LC_CODE_SIGNATURE (16)
        let sizeofcmds: u32 = 152 + 24 + 24 + 16;
        let text_off = 32 + sizeofcmds as usize;
        let sym_off = text_off + text.len();
        let str_off = sym_off + symtab.len();
        let sig_off = str_off + strtab.len();

        let mut buf = Vec::new();
        // mach_header_64 (32 bytes)
        buf.extend_from_slice(&MH_MAGIC_64.to_le_bytes());
        buf.extend_from_slice(&CPU_TYPE_ARM64.to_le_bytes());
        buf.extend_from_slice(&0u32.to_le_bytes()); // cpusubtype
        buf.extend_from_slice(&2u32.to_le_bytes()); // MH_EXECUTE
        buf.extend_from_slice(&4u32.to_le_bytes()); // ncmds
        buf.extend_from_slice(&sizeofcmds.to_le_bytes());
        buf.extend_from_slice(&0u32.to_le_bytes()); // flags
        buf.extend_from_slice(&0u32.to_le_bytes()); // reserved

        // LC_SEGMENT_64 (72 bytes) + 1 section_64 (80 bytes)
        let mut seg = [0u8; 72];
        seg[0..4].copy_from_slice(&LC_SEGMENT_64.to_le_bytes());
        seg[4..8].copy_from_slice(&152u32.to_le_bytes());
        seg[8..14].copy_from_slice(b"__TEXT");
        seg[64..68].copy_from_slice(&1u32.to_le_bytes()); // nsects
        buf.extend_from_slice(&seg);

        let mut sect = [0u8; 80];
        sect[0..6].copy_from_slice(b"__text");
        sect[16..22].copy_from_slice(b"__TEXT");
        sect[32..40].copy_from_slice(&0x1000u64.to_le_bytes()); // addr
        sect[40..48].copy_from_slice(&(text.len() as u64).to_le_bytes()); // size
        sect[48..52].copy_from_slice(&(text_off as u32).to_le_bytes()); // offset
        buf.extend_from_slice(&sect);

        // LC_UUID (24 bytes)
        buf.extend_from_slice(&LC_UUID.to_le_bytes());
        buf.extend_from_slice(&24u32.to_le_bytes());
        buf.extend_from_slice(&uuid);

        // LC_SYMTAB (24 bytes)
        buf.extend_from_slice(&LC_SYMTAB.to_le_bytes());
        buf.extend_from_slice(&24u32.to_le_bytes());
        buf.extend_from_slice(&(sym_off as u32).to_le_bytes());
        buf.extend_from_slice(&(syms.len() as u32).to_le_bytes());
        buf.extend_from_slice(&(str_off as u32).to_le_bytes());
        buf.extend_from_slice(&(strtab.len() as u32).to_le_bytes());

        // LC_CODE_SIGNATURE (16 bytes)
        buf.extend_from_slice(&LC_CODE_SIGNATURE.to_le_bytes());
        buf.extend_from_slice(&16u32.to_le_bytes());
        buf.extend_from_slice(&(sig_off as u32).to_le_bytes());
        buf.extend_from_slice(&(sig_bytes.len() as u32).to_le_bytes());

        buf.extend_from_slice(&text);
        buf.extend_from_slice(&symtab);
        buf.extend_from_slice(&strtab);
        buf.extend_from_slice(sig_bytes);
        buf
    }

    #[test]
    fn decodes_all_verified_aarch64_atomic_and_barrier_opcodes() {
        assert_eq!(decode_word(INSN_LDAR), DecodedInsn::Ldar);
        assert_eq!(decode_word(INSN_LDAPR), DecodedInsn::Ldapr);
        assert_eq!(decode_word(INSN_STLR), DecodedInsn::Stlr);
        assert_eq!(decode_word(INSN_LDAXR), DecodedInsn::Ldaxr);
        assert_eq!(decode_word(INSN_LDXR), DecodedInsn::Ldxr);
        assert_eq!(decode_word(INSN_STLXR), DecodedInsn::Stlxr);
        assert_eq!(decode_word(INSN_STXR), DecodedInsn::Stxr);
        assert_eq!(
            decode_word(INSN_LDADDAL),
            DecodedInsn::LseRmw {
                op: LseOp::Add,
                acquire: true,
                release: true,
            }
        );
        assert_eq!(
            decode_word(INSN_LDADDA),
            DecodedInsn::LseRmw {
                op: LseOp::Add,
                acquire: true,
                release: false,
            }
        );
        assert_eq!(
            decode_word(INSN_LDADDL),
            DecodedInsn::LseRmw {
                op: LseOp::Add,
                acquire: false,
                release: true,
            }
        );
        assert_eq!(
            decode_word(INSN_LDADD),
            DecodedInsn::LseRmw {
                op: LseOp::Add,
                acquire: false,
                release: false,
            }
        );
        assert_eq!(
            decode_word(INSN_SWPAL),
            DecodedInsn::LseRmw {
                op: LseOp::Swp,
                acquire: true,
                release: true,
            }
        );
        assert_eq!(
            decode_word(INSN_CASAL),
            DecodedInsn::Cas {
                acquire: true,
                release: true,
            }
        );
        assert_eq!(
            decode_word(INSN_CASA),
            DecodedInsn::Cas {
                acquire: true,
                release: false,
            }
        );
        assert_eq!(decode_word(INSN_DMB_ISH), DecodedInsn::Dmb(BarrierDomain::Ish));
        assert_eq!(decode_word(INSN_DMB_ISHLD), DecodedInsn::Dmb(BarrierDomain::Ishld));
        assert_eq!(decode_word(INSN_DMB_SY), DecodedInsn::Dmb(BarrierDomain::Sy));
        assert_eq!(decode_word(INSN_DSB_ISH), DecodedInsn::Dsb(BarrierDomain::Ish));
        assert_eq!(decode_word(INSN_ISB), DecodedInsn::Isb);
        assert_eq!(decode_word(INSN_SVC_0), DecodedInsn::Svc(0));
        assert_eq!(decode_word(INSN_LDR), DecodedInsn::PlainLoad);
        assert_eq!(decode_word(INSN_STR), DecodedInsn::PlainStore);
        assert_eq!(decode_word(INSN_NOP), DecodedInsn::Nop);
    }

    #[test]
    fn valid_aarch64_elf_and_macho_binaries_pass_contract() {
        let words = [
            INSN_STLR,
            INSN_LDAR,
            INSN_LDAPR,
            INSN_LDADDAL,
            INSN_SWPAL,
            INSN_CASAL,
            INSN_LDAXR,
            INSN_STLXR,
            INSN_DMB_ISH,
            INSN_DMB_ISHLD,
            INSN_SVC_0,
            INSN_RET,
        ];
        let mut contract = OrderingContract::verified_default();
        contract.require_dmb_ish = true;
        contract.require_svc = true;
        contract.strict_atomic_symbols = vec!["atomic_".to_string()];

        let elf = build_synthetic_elf64(&words, &[("atomic_ops", 0x1000, (words.len() * 4) as u64)]);
        let elf_report = validate_binary_bytes(&elf, &contract).expect("valid ELF64 should pass");
        assert_eq!(elf_report.format, BinaryFormat::Elf64);
        assert_eq!(elf_report.counts.ldar, 1);
        assert_eq!(elf_report.counts.ldapr, 1);
        assert_eq!(elf_report.counts.stlr, 1);
        assert_eq!(elf_report.counts.rmw_acq_rel, 2);
        assert_eq!(elf_report.counts.cas_acq_rel, 1);
        assert_eq!(elf_report.counts.dmb_ish, 1);
        assert_eq!(elf_report.counts.svc, 1);

        let macho = build_synthetic_macho64(
            &words,
            &[("_atomic_ops", 0x1000)],
            [1u8; 16],
            b"adhoc-sig-v1",
        );
        let macho_report =
            validate_binary_bytes(&macho, &contract).expect("valid Mach-O64 should pass");
        assert_eq!(macho_report.format, BinaryFormat::MachO64);
        assert_eq!(macho_report.text_sha256, elf_report.text_sha256);
    }

    #[test]
    fn negative_tamper_mutations_catch_100_percent_of_weakened_opcodes() {
        // Baseline verified sequence:
        // [0] stlr, [1] ldar, [2] ldapr, [3] ldaddal, [4] swpal, [5] casal,
        // [6] ldaxr, [7] stlxr, [8] dmb ish, [9] svc #0, [10] ret
        let baseline = [
            INSN_STLR,
            INSN_LDAR,
            INSN_LDAPR,
            INSN_LDADDAL,
            INSN_SWPAL,
            INSN_CASAL,
            INSN_LDAXR,
            INSN_STLXR,
            INSN_DMB_ISH,
            INSN_SVC_0,
            INSN_RET,
        ];
        let mut contract = OrderingContract::verified_default();
        contract.require_dmb_ish = true;
        contract.require_svc = true;
        contract.strict_atomic_symbols = vec!["verified_atomic".to_string()];

        // Sanity check: baseline passes.
        let base_elf = build_synthetic_elf64(
            &baseline,
            &[("verified_atomic_kernel", 0x1000, (baseline.len() * 4) as u64)],
        );
        assert!(validate_binary_bytes(&base_elf, &contract).is_ok());

        // Every tamper mutation (`mutations.py` pattern) MUST be caught.
        let mutations: &[(&str, usize, u32)] = &[
            ("stlr -> str", 0, INSN_STR),
            ("ldar -> ldr", 1, INSN_LDR),
            ("ldapr -> ldr", 2, INSN_LDR),
            ("ldaddal -> ldadd", 3, INSN_LDADD),
            ("ldaddal -> ldadda (missing release)", 3, INSN_LDADDA),
            ("ldaddal -> ldaddl (missing acquire)", 3, INSN_LDADDL),
            ("swpal -> swp", 4, INSN_SWP),
            ("casal -> cas", 5, INSN_CAS),
            ("casal -> casa (missing release)", 5, INSN_CASA),
            ("ldaxr -> ldxr", 6, INSN_LDXR),
            ("stlxr -> stxr", 7, INSN_STXR),
            ("dmb ish -> nop (erased barrier)", 8, INSN_NOP),
            ("svc #0 -> nop (erased syscall)", 9, INSN_NOP),
        ];

        for &(label, index, tampered_word) in mutations {
            let mut mutated = baseline;
            mutated[index] = tampered_word;

            let elf = build_synthetic_elf64(
                &mutated,
                &[("verified_atomic_kernel", 0x1000, (mutated.len() * 4) as u64)],
            );
            let elf_err = validate_binary_bytes(&elf, &contract)
                .expect_err(&format!("ELF64 tamper `{label}` was not caught"));
            assert!(
                elf_err.contains("verified_atomic_kernel") || elf_err.contains("required"),
                "unexpected error for `{label}`: {elf_err}"
            );

            let macho = build_synthetic_macho64(
                &mutated,
                &[("_verified_atomic_kernel", 0x1000)],
                [7u8; 16],
                b"sig",
            );
            assert!(
                validate_binary_bytes(&macho, &contract).is_err(),
                "Mach-O64 tamper `{label}` was not caught"
            );
        }
    }

    #[test]
    fn deterministic_relink_normalizes_macho_uuid_and_signature_but_catches_text_tamper() {
        let words = [INSN_STLR, INSN_LDAR, INSN_DMB_ISH, INSN_RET];
        let macho_a = build_synthetic_macho64(
            &words,
            &[("_main", 0x1000)],
            [0x11; 16],
            b"signature-run-1!",
        );
        // Same code, different UUID and different ad-hoc signature of same length.
        let macho_b = build_synthetic_macho64(
            &words,
            &[("_main", 0x1000)],
            [0x22; 16],
            b"signature-run-2!",
        );
        let relink = verify_deterministic_relink(&macho_a, &macho_b)
            .expect("legitimate relink with different UUID/signature should pass");
        assert_eq!(relink.format, BinaryFormat::MachO64);
        assert_eq!(relink.text_bytes, 16);

        // Tamper one instruction in macho_b (`dmb ish -> nop`): relink check MUST fail!
        let tampered_words = [INSN_STLR, INSN_LDAR, INSN_NOP, INSN_RET];
        let macho_tampered = build_synthetic_macho64(
            &tampered_words,
            &[("_main", 0x1000)],
            [0x11; 16],
            b"signature-run-1!",
        );
        let err = verify_deterministic_relink(&macho_a, &macho_tampered)
            .expect_err("tampered .text must fail deterministic relink check");
        assert!(
            err.contains("executable text at byte offset 0x8"),
            "unexpected relink error: {err}"
        );
    }
}
