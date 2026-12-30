//! Post-link Windows x86-64 PE32+ binary validation backed by
//! `proofs/src/Win64Model.antt`.
//!
//! Validates linked Windows x86-64 PE32+ executables after linking:
//! 1. Parses PE32+ headers (`MZ`, `PE\0\0`, `IMAGE_FILE_MACHINE_AMD64 = 0x8664`,
//!    PE32+ optional header magic `0x020B`, section table, `.text` section).
//! 2. Enforces container security invariants: W^X (no section both
//!    `IMAGE_SCN_MEM_WRITE` and `IMAGE_SCN_MEM_EXECUTE`) and entry point inside
//!    an executable `.text` section.
//! 3. Decodes x86-64 prologues, calls, epilogues, atomics, and traps:
//!    - Mandatory 32-byte Win64 shadow space (`sub rsp, imm` >= 32) and
//!      16-byte stack alignment before every `call`
//!      (`Win64Model.antt::call_entry_stack_mod16`,
//!      `prologue_restores_alignment_and_shadow_space`,
//!      `shadow_space_home_slots`).
//!    - Balanced `push`/`pop` of Win64 non-volatile GPRs
//!      (`rbx`, `rbp`, `rdi`, `rsi`, `r12`..`r15`;
//!      `Win64Model.antt::is_nonvolatile`, `callee_preserves_nonvolatile_regs`).
//!    - x86-TSO `lock`-prefixed atomics and `mfence`
//!      (`Win64Model.antt::mfence_forbids_store_buffering`).
//!    - Forbidden `ud2` (`0F 0B`) and `int3` (`CC`) traps unless `--allow-traps`.
//! 4. Emits structured `--json` (`danger-win64-validate/v1`) with a deterministic
//!    SHA-256 `verdict_digest`.

use std::ffi::OsString;
use std::path::PathBuf;
use std::process::ExitCode;

use crate::cli::quoted;
use crate::cli::toolchain::sha256_bytes;

/// JSON schema identifier for `danger validate-win64 --json`.
pub const VALIDATION_SCHEMA: &str = "danger-win64-validate/v1";

// PE32+ constants (little-endian).
const DOS_MAGIC: [u8; 2] = *b"MZ";
const PE_SIGNATURE: [u8; 4] = [b'P', b'E', 0, 0];
const IMAGE_FILE_MACHINE_AMD64: u16 = 0x8664;
const PE32_PLUS_MAGIC: u16 = 0x020B;
const IMAGE_SCN_MEM_EXECUTE: u32 = 0x2000_0000;
const IMAGE_SCN_MEM_WRITE: u32 = 0x8000_0000;

/// Win64 x86-64 general-purpose register encoding (0..=15).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Gpr {
    Rax = 0,
    Rcx = 1,
    Rdx = 2,
    Rbx = 3,
    Rsp = 4,
    Rbp = 5,
    Rsi = 6,
    Rdi = 7,
    R8 = 8,
    R9 = 9,
    R10 = 10,
    R11 = 11,
    R12 = 12,
    R13 = 13,
    R14 = 14,
    R15 = 15,
}

impl Gpr {
    pub fn from_code(code: u8) -> Self {
        match code & 0xF {
            0 => Self::Rax,
            1 => Self::Rcx,
            2 => Self::Rdx,
            3 => Self::Rbx,
            4 => Self::Rsp,
            5 => Self::Rbp,
            6 => Self::Rsi,
            7 => Self::Rdi,
            8 => Self::R8,
            9 => Self::R9,
            10 => Self::R10,
            11 => Self::R11,
            12 => Self::R12,
            13 => Self::R13,
            14 => Self::R14,
            _ => Self::R15,
        }
    }

    /// Win64 non-volatile (callee-saved) GPRs per `Win64Model.antt::is_nonvolatile`:
    /// `RBX`, `RBP`, `RSI`, `RDI`, `R12`, `R13`, `R14`, `R15` (plus `RSP`).
    pub fn is_nonvolatile(self) -> bool {
        matches!(
            self,
            Self::Rbx
                | Self::Rbp
                | Self::Rsi
                | Self::Rdi
                | Self::R12
                | Self::R13
                | Self::R14
                | Self::R15
        )
    }

    pub fn name(self) -> &'static str {
        match self {
            Self::Rax => "rax",
            Self::Rcx => "rcx",
            Self::Rdx => "rdx",
            Self::Rbx => "rbx",
            Self::Rsp => "rsp",
            Self::Rbp => "rbp",
            Self::Rsi => "rsi",
            Self::Rdi => "rdi",
            Self::R8 => "r8",
            Self::R9 => "r9",
            Self::R10 => "r10",
            Self::R11 => "r11",
            Self::R12 => "r12",
            Self::R13 => "r13",
            Self::R14 => "r14",
            Self::R15 => "r15",
        }
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Win64Counts {
    pub push_nonvol: usize,
    pub pop_nonvol: usize,
    pub sub_rsp: usize,
    pub add_rsp: usize,
    pub calls: usize,
    pub returns: usize,
    pub lock_atomics: usize,
    pub mfence: usize,
    pub ud2: usize,
    pub int3: usize,
    pub nop: usize,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Win64Violation {
    pub rva: u64,
    pub bytes_hex: String,
    pub reason: String,
}

#[derive(Clone, Debug)]
pub struct Win64Contract {
    /// Enforce W^X on every PE section (never writable + executable).
    pub forbid_wx_sections: bool,
    /// Forbid `ud2` (`0F 0B`) and `int3` (`CC`) traps in executable `.text`.
    pub forbid_traps: bool,
    /// Enforce 32-byte shadow space and 16-byte stack alignment before every `call`.
    pub enforce_shadow_space_and_alignment: bool,
    /// Enforce balanced `push`/`pop` of Win64 non-volatile GPRs across functions.
    pub enforce_nonvolatile_balance: bool,
    /// Require at least one `lock`-prefixed atomic or `mfence` instruction in `.text`.
    pub require_mfence_or_lock: bool,
    /// Optional expected SHA-256 hex digest of concatenated executable `.text` bytes.
    pub expected_text_sha256: Option<String>,
}

impl Win64Contract {
    pub fn verified_default() -> Self {
        Self {
            forbid_wx_sections: true,
            forbid_traps: true,
            enforce_shadow_space_and_alignment: true,
            enforce_nonvolatile_balance: true,
            require_mfence_or_lock: false,
            expected_text_sha256: None,
        }
    }
}

#[derive(Clone, Debug)]
pub struct Win64ValidationReport {
    pub format: &'static str,
    pub image_base: u64,
    pub entry_point_rva: u32,
    pub text_bytes: usize,
    pub instruction_count: usize,
    pub text_sha256: String,
    pub wx_ok: bool,
    pub counts: Win64Counts,
    pub violations: Vec<Win64Violation>,
    pub verdict_digest: String,
}

impl Win64ValidationReport {
    /// Renders a deterministic structured JSON report (`schema: "danger-win64-validate/v1"`).
    pub fn to_json(&self) -> String {
        let status = if self.violations.is_empty() {
            "ok"
        } else {
            "failed"
        };
        let violations_json: Vec<String> = self
            .violations
            .iter()
            .map(|v| {
                format!(
                    "{{\"rva\":{},\"bytes\":{},\"reason\":{}}}",
                    quoted(&format!("{:#x}", v.rva)),
                    quoted(&v.bytes_hex),
                    quoted(&v.reason),
                )
            })
            .collect();
        format!(
            "{{\"schema\":{},\"status\":{},\"verdict_digest\":{},\"format\":{},\"wx_ok\":{},\"image_base\":{},\"entry_point_rva\":{},\"text_bytes\":{},\"instructions\":{},\"text_sha256\":{},\"counts\":{{\"push_nonvol\":{},\"pop_nonvol\":{},\"sub_rsp\":{},\"add_rsp\":{},\"calls\":{},\"returns\":{},\"lock_atomics\":{},\"mfence\":{},\"ud2\":{},\"int3\":{},\"nop\":{}}},\"violations\":[{}]}}",
            quoted(VALIDATION_SCHEMA),
            quoted(status),
            quoted(&self.verdict_digest),
            quoted(self.format),
            self.wx_ok,
            quoted(&format!("{:#x}", self.image_base)),
            quoted(&format!("{:#x}", self.entry_point_rva)),
            self.text_bytes,
            self.instruction_count,
            quoted(&self.text_sha256),
            self.counts.push_nonvol,
            self.counts.pop_nonvol,
            self.counts.sub_rsp,
            self.counts.add_rsp,
            self.counts.calls,
            self.counts.returns,
            self.counts.lock_atomics,
            self.counts.mfence,
            self.counts.ud2,
            self.counts.int3,
            self.counts.nop,
            violations_json.join(","),
        )
    }
}

#[derive(Clone, Debug)]
struct PeSection {
    name: String,
    virtual_size: u32,
    virtual_address: u32,
    size_of_raw_data: u32,
    characteristics: u32,
}

#[derive(Clone, Debug)]
struct ParsedPe64 {
    image_base: u64,
    entry_point_rva: u32,
    sections: Vec<PeSection>,
    exec_sections: Vec<(String, u64, Vec<u8>)>,
}

fn read_u16_le(bytes: &[u8], off: usize) -> Result<u16, String> {
    let slice = bytes
        .get(off..off + 2)
        .ok_or_else(|| format!("PE32+ truncated reading u16 at offset {off:#x}"))?;
    Ok(u16::from_le_bytes([slice[0], slice[1]]))
}

fn read_u32_le(bytes: &[u8], off: usize) -> Result<u32, String> {
    let slice = bytes
        .get(off..off + 4)
        .ok_or_else(|| format!("PE32+ truncated reading u32 at offset {off:#x}"))?;
    Ok(u32::from_le_bytes([slice[0], slice[1], slice[2], slice[3]]))
}

fn read_u64_le(bytes: &[u8], off: usize) -> Result<u64, String> {
    let slice = bytes
        .get(off..off + 8)
        .ok_or_else(|| format!("PE32+ truncated reading u64 at offset {off:#x}"))?;
    Ok(u64::from_le_bytes([
        slice[0], slice[1], slice[2], slice[3], slice[4], slice[5], slice[6], slice[7],
    ]))
}

fn parse_pe64(bytes: &[u8]) -> Result<ParsedPe64, String> {
    if bytes.len() < 0x40 || bytes[0..2] != DOS_MAGIC {
        return Err("not a PE32+ executable (missing `MZ` DOS header)".into());
    }
    let e_lfanew = read_u32_le(bytes, 0x3C)? as usize;
    let sig = bytes
        .get(e_lfanew..e_lfanew + 4)
        .ok_or("PE32+ truncated before PE signature")?;
    if sig != PE_SIGNATURE {
        return Err(format!("invalid PE signature at {e_lfanew:#x} (expected `PE\\0\\0`)"));
    }

    let coff = e_lfanew + 4;
    let machine = read_u16_le(bytes, coff)?;
    if machine != IMAGE_FILE_MACHINE_AMD64 {
        return Err(format!(
            "unsupported PE machine {machine:#06x} (expected IMAGE_FILE_MACHINE_AMD64 = 0x8664)"
        ));
    }
    let num_sections = read_u16_le(bytes, coff + 2)? as usize;
    let opt_size = read_u16_le(bytes, coff + 16)? as usize;
    if opt_size < 112 {
        return Err(format!(
            "PE32+ optional header too small ({opt_size} bytes, expected >= 112)"
        ));
    }

    let opt = coff + 20;
    let opt_magic = read_u16_le(bytes, opt)?;
    if opt_magic != PE32_PLUS_MAGIC {
        return Err(format!(
            "unsupported PE optional header magic {opt_magic:#06x} (expected PE32+ 0x020b)"
        ));
    }
    let entry_point_rva = read_u32_le(bytes, opt + 16)?;
    let image_base = read_u64_le(bytes, opt + 24)?;

    let sec_table = opt + opt_size;
    let mut sections = Vec::with_capacity(num_sections);
    let mut exec_sections = Vec::new();
    for i in 0..num_sections {
        let sh = sec_table + i * 40;
        let name_bytes = bytes
            .get(sh..sh + 8)
            .ok_or_else(|| format!("PE32+ truncated in section header #{i}"))?;
        let name = String::from_utf8_lossy(
            name_bytes
                .split(|&b| b == 0)
                .next()
                .unwrap_or(name_bytes),
        )
        .into_owned();
        let virtual_size = read_u32_le(bytes, sh + 8)?;
        let virtual_address = read_u32_le(bytes, sh + 12)?;
        let size_of_raw_data = read_u32_le(bytes, sh + 16)?;
        let pointer_to_raw_data = read_u32_le(bytes, sh + 20)?;
        let characteristics = read_u32_le(bytes, sh + 36)?;

        let sec = PeSection {
            name: name.clone(),
            virtual_size,
            virtual_address,
            size_of_raw_data,
            characteristics,
        };
        if (characteristics & IMAGE_SCN_MEM_EXECUTE) != 0 {
            let start = pointer_to_raw_data as usize;
            let raw_len = size_of_raw_data as usize;
            let code_len = if virtual_size > 0 && (virtual_size as usize) < raw_len {
                virtual_size as usize
            } else {
                raw_len
            };
            let end = start
                .checked_add(code_len)
                .ok_or("PE32+ executable section offset overflow")?;
            let slice = bytes
                .get(start..end)
                .ok_or_else(|| format!("PE32+ section `{name}` exceeds file bounds"))?;
            exec_sections.push((name, virtual_address as u64, slice.to_vec()));
        }
        sections.push(sec);
    }

    if exec_sections.is_empty() {
        return Err("PE32+ binary contains no executable `.text` section".into());
    }
    Ok(ParsedPe64 {
        image_base,
        entry_point_rva,
        sections,
        exec_sections,
    })
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DecodedX64 {
    PushReg(Gpr),
    PopReg(Gpr),
    SubRsp(i64),
    AddRsp(i64),
    Call,
    Ret,
    LockAtomic,
    Mfence,
    Ud2,
    Int3,
    Nop,
    Other,
}

/// Computes the byte length of a ModRM + optional SIB + displacement operand
/// starting at `code[pos]` (the ModRM byte).
fn modrm_len(code: &[u8], pos: usize) -> usize {
    let Some(&modrm) = code.get(pos) else {
        return 0;
    };
    let mode = modrm >> 6;
    let rm = modrm & 0x7;
    if mode == 3 {
        return 1;
    }
    let mut len = 1;
    if rm == 4 {
        // SIB byte follows.
        len += 1;
        let sib = code.get(pos + 1).copied().unwrap_or(0);
        let base = sib & 0x7;
        if mode == 0 && base == 5 {
            len += 4;
        }
    } else if mode == 0 && rm == 5 {
        // RIP-relative disp32.
        len += 4;
    }
    if mode == 1 {
        len += 1;
    } else if mode == 2 {
        len += 4;
    }
    len
}

/// Decodes a single x86-64 instruction starting at `code[0]`, returning
/// `(DecodedX64, byte_length)`.
pub fn decode_x64(code: &[u8]) -> (DecodedX64, usize) {
    if code.is_empty() {
        return (DecodedX64::Other, 0);
    }

    let mut i = 0usize;
    let mut has_lock = false;
    let mut has_66 = false;
    let mut has_f3 = false;
    let mut rex: Option<u8> = None;

    // Legacy prefixes (`F0` LOCK, `66` operand-size, `F2`/`F3` rep, segment overrides).
    while i < code.len() {
        match code[i] {
            0xF0 => {
                has_lock = true;
                i += 1;
            }
            0x66 => {
                has_66 = true;
                i += 1;
            }
            0xF3 => {
                has_f3 = true;
                i += 1;
            }
            0xF2 | 0x2E | 0x3E | 0x26 | 0x64 | 0x65 | 0x67 => {
                i += 1;
            }
            _ => break,
        }
    }
    // REX prefix: 0x40..=0x4F.
    if let Some(&b) = code.get(i) {
        if (0x40..=0x4F).contains(&b) {
            rex = Some(b);
            i += 1;
        }
    }

    let Some(&op) = code.get(i) else {
        return (DecodedX64::Other, code.len());
    };
    let rex_w = rex.is_some_and(|r| (r & 0x08) != 0);
    let rex_b = rex.is_some_and(|r| (r & 0x01) != 0);

    // Two-byte escape `0x0F`.
    if op == 0x0F {
        let Some(&op2) = code.get(i + 1) else {
            return (DecodedX64::Other, code.len());
        };
        // `UD2`: 0F 0B
        if op2 == 0x0B {
            return (DecodedX64::Ud2, i + 2);
        }
        // `MFENCE` (0F AE F0), `LFENCE` (0F AE E8), `SFENCE` (0F AE F8)
        if op2 == 0xAE && code.get(i + 2) == Some(&0xF0) {
            return (DecodedX64::Mfence, i + 3);
        }
        if op2 == 0xAE && matches!(code.get(i + 2), Some(&0xE8 | &0xF8)) {
            return (DecodedX64::Other, i + 3);
        }
        // `ENDBR64`: F3 0F 1E FA
        if has_f3 && op2 == 0x1E && code.get(i + 2) == Some(&0xFA) {
            return (DecodedX64::Nop, i + 3);
        }
        // Multi-byte NOP: 0F 1F /0
        if op2 == 0x1F {
            let mlen = modrm_len(code, i + 2);
            return (DecodedX64::Nop, (i + 2 + mlen).min(code.len()));
        }
        // Jcc rel32: 0F 80..=8F imm32
        if (0x80..=0x8F).contains(&op2) {
            return (DecodedX64::Other, (i + 6).min(code.len()));
        }
        // `LOCK XADD` (0F C0/C1), `LOCK CMPXCHG` (0F B0/B1), `LOCK BTC/BTR/BTS` (0F AB/B3/BB)
        if matches!(op2, 0xB0 | 0xB1 | 0xC0 | 0xC1 | 0xAB | 0xB3 | 0xBB) {
            let mlen = modrm_len(code, i + 2);
            let kind = if has_lock {
                DecodedX64::LockAtomic
            } else {
                DecodedX64::Other
            };
            return (kind, (i + 2 + mlen).min(code.len()));
        }
        // Generic two-byte ModRM opcodes (e.g. `movzx`, `movsx`, `imul`, `cmovcc`).
        let mlen = modrm_len(code, i + 2);
        return (
            if has_lock {
                DecodedX64::LockAtomic
            } else {
                DecodedX64::Other
            },
            (i + 2 + mlen).min(code.len()),
        );
    }

    // Single-byte opcodes.
    match op {
        // `INT3`
        0xCC => (DecodedX64::Int3, i + 1),
        // `NOP` (0x90, or 66 90; with REX.B=0)
        0x90 if !rex_b => (DecodedX64::Nop, i + 1),
        // `PUSH r64`: 0x50..=0x57
        0x50..=0x57 => {
            let reg = Gpr::from_code((op - 0x50) | if rex_b { 8 } else { 0 });
            (DecodedX64::PushReg(reg), i + 1)
        }
        // `POP r64`: 0x58..=0x5F
        0x58..=0x5F => {
            let reg = Gpr::from_code((op - 0x58) | if rex_b { 8 } else { 0 });
            (DecodedX64::PopReg(reg), i + 1)
        }
        // `RET` (near)
        0xC3 => (DecodedX64::Ret, i + 1),
        // `RET imm16`
        0xC2 => (DecodedX64::Ret, (i + 3).min(code.len())),
        // `CALL rel32`
        0xE8 => (DecodedX64::Call, (i + 5).min(code.len())),
        // `JMP rel32`
        0xE9 => (DecodedX64::Other, (i + 5).min(code.len())),
        // `JMP rel8` / `Jcc rel8`
        0xEB | 0x70..=0x7F => (DecodedX64::Other, (i + 2).min(code.len())),
        // `ADD/SUB r/m64, imm8` (`0x83`): specifically `sub rsp, imm8` (48 83 EC imm8)
        // and `add rsp, imm8` (48 83 C4 imm8).
        0x83 => {
            let modrm = code.get(i + 1).copied().unwrap_or(0);
            let mlen = modrm_len(code, i + 1);
            let total = (i + 1 + mlen + 1).min(code.len());
            if has_lock {
                return (DecodedX64::LockAtomic, total);
            }
            if rex_w && !rex_b {
                let imm = code.get(i + 1 + mlen).copied().unwrap_or(0) as i8 as i64;
                if modrm == 0xEC {
                    return (DecodedX64::SubRsp(imm), total);
                }
                if modrm == 0xC4 {
                    return (DecodedX64::AddRsp(imm), total);
                }
            }
            (DecodedX64::Other, total)
        }
        // `ADD/SUB r/m64, imm32` (`0x81`): specifically `sub rsp, imm32` (48 81 EC imm32)
        // and `add rsp, imm32` (48 81 C4 imm32).
        0x81 => {
            let modrm = code.get(i + 1).copied().unwrap_or(0);
            let mlen = modrm_len(code, i + 1);
            let imm_len = if has_66 && !rex_w { 2 } else { 4 };
            let total = (i + 1 + mlen + imm_len).min(code.len());
            if has_lock {
                return (DecodedX64::LockAtomic, total);
            }
            if rex_w && !rex_b && imm_len == 4 {
                if let Some(imm_bytes) = code.get(i + 1 + mlen..i + 1 + mlen + 4) {
                    let imm = i32::from_le_bytes([
                        imm_bytes[0],
                        imm_bytes[1],
                        imm_bytes[2],
                        imm_bytes[3],
                    ]) as i64;
                    if modrm == 0xEC {
                        return (DecodedX64::SubRsp(imm), total);
                    }
                    if modrm == 0xC4 {
                        return (DecodedX64::AddRsp(imm), total);
                    }
                }
            }
            (DecodedX64::Other, total)
        }
        // `FF /2` indirect `CALL r/m64`, `FF /0` INC, `FF /1` DEC, `FF /4` JMP.
        0xFF => {
            let modrm = code.get(i + 1).copied().unwrap_or(0);
            let reg_op = (modrm >> 3) & 0x7;
            let mlen = modrm_len(code, i + 1);
            let total = (i + 1 + mlen).min(code.len());
            if has_lock {
                return (DecodedX64::LockAtomic, total);
            }
            if reg_op == 2 {
                return (DecodedX64::Call, total);
            }
            (DecodedX64::Other, total)
        }
        // `XCHG r/m, r` (0x86/0x87): implicitly locked when addressing memory (`mod != 3`).
        0x86 | 0x87 => {
            let modrm = code.get(i + 1).copied().unwrap_or(0xC0);
            let mlen = modrm_len(code, i + 1);
            let total = (i + 1 + mlen).min(code.len());
            let is_mem = (modrm >> 6) != 3;
            let kind = if has_lock || is_mem {
                DecodedX64::LockAtomic
            } else {
                DecodedX64::Other
            };
            (kind, total)
        }
        // Common ALU / MOV / LEA with ModRM:
        0x00..=0x03
        | 0x08..=0x0B
        | 0x10..=0x13
        | 0x18..=0x1B
        | 0x20..=0x23
        | 0x28..=0x2B
        | 0x30..=0x33
        | 0x38..=0x3B
        | 0x84
        | 0x85
        | 0x88..=0x8B
        | 0x8D => {
            let mlen = modrm_len(code, i + 1);
            let total = (i + 1 + mlen).min(code.len());
            (
                if has_lock {
                    DecodedX64::LockAtomic
                } else {
                    DecodedX64::Other
                },
                total,
            )
        }
        // `MOV r, imm32/imm64`: 0xB8..=0xBF
        0xB8..=0xBF => {
            let imm_len = if rex_w {
                8
            } else if has_66 {
                2
            } else {
                4
            };
            (DecodedX64::Other, (i + 1 + imm_len).min(code.len()))
        }
        // `MOV r/m, imm32` (0xC7)
        0xC7 => {
            let mlen = modrm_len(code, i + 1);
            let imm_len = if has_66 && !rex_w { 2 } else { 4 };
            (DecodedX64::Other, (i + 1 + mlen + imm_len).min(code.len()))
        }
        // Fallback: advance 1 byte past prefix+opcode.
        _ => (
            if has_lock {
                DecodedX64::LockAtomic
            } else {
                DecodedX64::Other
            },
            i + 1,
        ),
    }
}

fn hex_bytes(slice: &[u8]) -> String {
    let mut s = String::with_capacity(slice.len() * 2);
    for b in slice {
        use std::fmt::Write;
        let _ = write!(&mut s, "{b:02x}");
    }
    s
}

fn compute_verdict_digest(
    format: &str,
    wx_ok: bool,
    entry_point_rva: u32,
    text_sha256: &str,
    counts: &Win64Counts,
    violations: &[Win64Violation],
) -> String {
    let mut payload = format!(
        "{VALIDATION_SCHEMA}|{format}|{wx_ok}|{entry_point_rva:#x}|{text_sha256}|{}|{}|{}|{}|{}|{}|{}|{}|{}|{}",
        counts.push_nonvol,
        counts.pop_nonvol,
        counts.sub_rsp,
        counts.add_rsp,
        counts.calls,
        counts.returns,
        counts.lock_atomics,
        counts.mfence,
        counts.ud2,
        counts.int3,
    );
    for v in violations {
        payload.push('|');
        payload.push_str(&format!("{:#x}:{}:{}", v.rva, v.bytes_hex, v.reason));
    }
    sha256_bytes(payload.as_bytes())
}

/// Evaluates a Windows x86-64 PE32+ executable against `contract`.
pub fn evaluate_pe64(
    bytes: &[u8],
    contract: &Win64Contract,
) -> Result<Win64ValidationReport, String> {
    let parsed = parse_pe64(bytes)?;
    let mut violations = Vec::new();

    // 1. W^X check on every section.
    let mut wx_ok = true;
    for sec in &parsed.sections {
        let is_w = (sec.characteristics & IMAGE_SCN_MEM_WRITE) != 0;
        let is_x = (sec.characteristics & IMAGE_SCN_MEM_EXECUTE) != 0;
        if is_w && is_x {
            wx_ok = false;
            if contract.forbid_wx_sections {
                violations.push(Win64Violation {
                    rva: sec.virtual_address as u64,
                    bytes_hex: format!("{:08x}", sec.characteristics),
                    reason: format!(
                        "W^X violation: PE section `{}` is both IMAGE_SCN_MEM_WRITE and IMAGE_SCN_MEM_EXECUTE",
                        sec.name
                    ),
                });
            }
        }
    }

    // 2. Entry point must lie inside an executable `.text` section.
    let entry_in_exec = parsed.sections.iter().any(|sec| {
        let is_x = (sec.characteristics & IMAGE_SCN_MEM_EXECUTE) != 0;
        let span = sec.virtual_size.max(sec.size_of_raw_data);
        is_x && parsed.entry_point_rva >= sec.virtual_address
            && parsed.entry_point_rva < sec.virtual_address.saturating_add(span)
    });
    if parsed.entry_point_rva == 0 || !entry_in_exec {
        violations.push(Win64Violation {
            rva: parsed.entry_point_rva as u64,
            bytes_hex: format!("{:08x}", parsed.entry_point_rva),
            reason: format!(
                "entry point RVA {:#x} does not lie inside an executable `.text` section",
                parsed.entry_point_rva
            ),
        });
    }

    // 3. Hash executable text bytes and decode instructions.
    let mut all_text = Vec::new();
    for (_, _, slice) in &parsed.exec_sections {
        all_text.extend_from_slice(slice);
    }
    let text_sha256 = sha256_bytes(&all_text);
    if let Some(expected) = &contract.expected_text_sha256 {
        if !text_sha256.eq_ignore_ascii_case(expected) {
            violations.push(Win64Violation {
                rva: 0,
                bytes_hex: String::new(),
                reason: format!(
                    "executable `.text` SHA-256 mismatch: got {text_sha256}, expected {expected}"
                ),
            });
        }
    }

    let mut counts = Win64Counts::default();
    let mut instruction_count = 0usize;

    for (_sec_name, base_rva, code) in &parsed.exec_sections {
        let mut off = 0usize;
        // Per-function ABI tracker (callee entry starts with `rsp % 16 == 8` per
        // `Win64Model.antt::call_entry_stack_mod16`).
        let mut rsp_delta: i64 = 0;
        let mut frame_alloc: i64 = 0;
        let mut saved_nonvol: Vec<Gpr> = Vec::new();

        while off < code.len() {
            let (insn, len) = decode_x64(&code[off..]);
            if len == 0 {
                break;
            }
            let rva = base_rva + off as u64;
            let raw = &code[off..off + len];
            instruction_count += 1;

            match insn {
                DecodedX64::PushReg(reg) => {
                    rsp_delta += 8;
                    if reg.is_nonvolatile() {
                        counts.push_nonvol += 1;
                        saved_nonvol.push(reg);
                    }
                }
                DecodedX64::PopReg(reg) => {
                    rsp_delta -= 8;
                    if reg.is_nonvolatile() {
                        counts.pop_nonvol += 1;
                        if contract.enforce_nonvolatile_balance {
                            match saved_nonvol.pop() {
                                Some(expected) if expected == reg => {}
                                Some(expected) => {
                                    violations.push(Win64Violation {
                                        rva,
                                        bytes_hex: hex_bytes(raw),
                                        reason: format!(
                                            "unbalanced Win64 non-volatile restore: popped `{}` when `{}` was saved (proofs/src/Win64Model.antt::callee_preserves_nonvolatile_regs)",
                                            reg.name(),
                                            expected.name(),
                                        ),
                                    });
                                }
                                None => {
                                    violations.push(Win64Violation {
                                        rva,
                                        bytes_hex: hex_bytes(raw),
                                        reason: format!(
                                            "unbalanced Win64 non-volatile `pop {}` without matching `push` (proofs/src/Win64Model.antt::callee_preserves_nonvolatile_regs)",
                                            reg.name(),
                                        ),
                                    });
                                }
                            }
                        }
                    }
                }
                DecodedX64::SubRsp(imm) => {
                    counts.sub_rsp += 1;
                    rsp_delta += imm;
                    frame_alloc += imm;
                }
                DecodedX64::AddRsp(imm) => {
                    counts.add_rsp += 1;
                    rsp_delta -= imm;
                    frame_alloc -= imm;
                }
                DecodedX64::Call => {
                    counts.calls += 1;
                    if contract.enforce_shadow_space_and_alignment {
                        if frame_alloc < 32 {
                            violations.push(Win64Violation {
                                rva,
                                bytes_hex: hex_bytes(raw),
                                reason: format!(
                                    "Win64 ABI shadow-space violation before `call`: allocated {frame_alloc} bytes (< 32-byte mandatory shadow space; proofs/src/Win64Model.antt::shadow_space_home_slots)"
                                ),
                            });
                        }
                        if (8 + rsp_delta).rem_euclid(16) != 0 {
                            violations.push(Win64Violation {
                                rva,
                                bytes_hex: hex_bytes(raw),
                                reason: format!(
                                    "Win64 ABI stack-alignment violation before `call`: (8 + rsp_delta={rsp_delta}) % 16 != 0 (proofs/src/Win64Model.antt::prologue_restores_alignment_and_shadow_space)"
                                ),
                            });
                        }
                    }
                }
                DecodedX64::Ret => {
                    counts.returns += 1;
                    if contract.enforce_nonvolatile_balance {
                        if !saved_nonvol.is_empty() {
                            let leaked: Vec<&str> = saved_nonvol.iter().map(|r| r.name()).collect();
                            violations.push(Win64Violation {
                                rva,
                                bytes_hex: hex_bytes(raw),
                                reason: format!(
                                    "unbalanced Win64 non-volatile registers at `ret`: {:?} saved but not restored (proofs/src/Win64Model.antt::callee_preserves_nonvolatile_regs)",
                                    leaked
                                ),
                            });
                        }
                        if rsp_delta != 0 {
                            violations.push(Win64Violation {
                                rva,
                                bytes_hex: hex_bytes(raw),
                                reason: format!(
                                    "unbalanced stack pointer at `ret`: rsp_delta={rsp_delta} (expected 0; proofs/src/Win64Model.antt::callee_preserves_nonvolatile_regs)"
                                ),
                            });
                        }
                    }
                    // Reset per-function ABI state for the next function in `.text`.
                    rsp_delta = 0;
                    frame_alloc = 0;
                    saved_nonvol.clear();
                }
                DecodedX64::LockAtomic => {
                    counts.lock_atomics += 1;
                }
                DecodedX64::Mfence => {
                    counts.mfence += 1;
                }
                DecodedX64::Ud2 => {
                    counts.ud2 += 1;
                    if contract.forbid_traps {
                        violations.push(Win64Violation {
                            rva,
                            bytes_hex: hex_bytes(raw),
                            reason: "forbidden `ud2` trap instruction in executable `.text`".into(),
                        });
                    }
                }
                DecodedX64::Int3 => {
                    counts.int3 += 1;
                    if contract.forbid_traps {
                        violations.push(Win64Violation {
                            rva,
                            bytes_hex: hex_bytes(raw),
                            reason: "forbidden `int3` trap instruction in executable `.text`".into(),
                        });
                    }
                }
                DecodedX64::Nop => {
                    counts.nop += 1;
                }
                DecodedX64::Other => {}
            }

            off += len;
        }

        // Catch unterminated non-volatile saves at end of section.
        if contract.enforce_nonvolatile_balance && !saved_nonvol.is_empty() {
            let leaked: Vec<&str> = saved_nonvol.iter().map(|r| r.name()).collect();
            violations.push(Win64Violation {
                rva: base_rva + code.len() as u64,
                bytes_hex: String::new(),
                reason: format!(
                    "unbalanced Win64 non-volatile registers at end of `.text`: {:?} never restored (proofs/src/Win64Model.antt::callee_preserves_nonvolatile_regs)",
                    leaked
                ),
            });
        }
    }

    if contract.require_mfence_or_lock && counts.mfence == 0 && counts.lock_atomics == 0 {
        violations.push(Win64Violation {
            rva: 0,
            bytes_hex: String::new(),
            reason: "expected at least one `lock`-prefixed atomic or `mfence` instruction in `.text` (proofs/src/Win64Model.antt::mfence_forbids_store_buffering)".into(),
        });
    }

    let format = "pe32+-x86_64";
    let verdict_digest = compute_verdict_digest(
        format,
        wx_ok,
        parsed.entry_point_rva,
        &text_sha256,
        &counts,
        &violations,
    );

    Ok(Win64ValidationReport {
        format,
        image_base: parsed.image_base,
        entry_point_rva: parsed.entry_point_rva,
        text_bytes: all_text.len(),
        instruction_count,
        text_sha256,
        wx_ok,
        counts,
        violations,
        verdict_digest,
    })
}

const USAGE: &str = "usage: danger validate-win64 BINARY.exe [--allow-traps] [--require-mfence-or-lock] [--expect-text-sha256 HEX] [--json]";

/// CLI entrypoint for `danger validate-win64`.
pub(crate) fn run(options: &[OsString]) -> Result<ExitCode, String> {
    let mut binary: Option<PathBuf> = None;
    let mut json = false;
    let mut contract = Win64Contract::verified_default();

    let mut iter = options.iter().map(|s| s.to_string_lossy().into_owned());
    while let Some(arg) = iter.next() {
        match arg.as_str() {
            "--allow-traps" => contract.forbid_traps = false,
            "--require-mfence-or-lock" => contract.require_mfence_or_lock = true,
            "--expect-text-sha256" => {
                contract.expected_text_sha256 = Some(
                    iter.next()
                        .ok_or("--expect-text-sha256 takes a 64-character hex digest")?,
                );
            }
            "--json" => json = true,
            other if other.starts_with('-') => {
                return Err(format!(
                    "unknown option `{other}` for `danger validate-win64`\n{USAGE}"
                ));
            }
            path => {
                if binary.replace(PathBuf::from(path)).is_some() {
                    return Err("`danger validate-win64` takes one PE32+ binary path".into());
                }
            }
        }
    }

    let path = binary.ok_or(USAGE)?;
    let bytes = std::fs::read(&path)
        .map_err(|e| format!("cannot read PE32+ binary {}: {e}", path.display()))?;
    let report = evaluate_pe64(&bytes, &contract)?;

    if !report.violations.is_empty() {
        if json {
            println!("{}", report.to_json());
            return Ok(ExitCode::from(1));
        }
        let mut msg = format!(
            "win64-validate: {} violation(s) in {} ({}, verdict {}):",
            report.violations.len(),
            path.display(),
            report.format,
            &report.verdict_digest[..16],
        );
        for v in &report.violations {
            msg.push_str(&format!("\n  rva {:#x} [{}]: {}", v.rva, v.bytes_hex, v.reason));
        }
        return Err(msg);
    }

    if json {
        println!("{}", report.to_json());
    } else {
        println!(
            "win64-validate: ok ({}, {} instructions, W^X {}, text sha256 {}, verdict {})",
            report.format,
            report.instruction_count,
            if report.wx_ok { "ok" } else { "failed" },
            report.text_sha256,
            &report.verdict_digest[..16],
        );
    }
    Ok(ExitCode::SUCCESS)
}

#[cfg(test)]
mod tests {
    use super::*;

    const IMAGE_SCN_CNT_CODE: u32 = 0x0000_0020;
    const IMAGE_SCN_MEM_READ: u32 = 0x4000_0000;

    /// Builds a minimal valid PE32+ x86-64 executable image containing `.text`
    /// with customizable section characteristics and entry point RVA.
    fn build_synthetic_pe64(
        text_code: &[u8],
        text_characteristics: u32,
        entry_point_rva: u32,
    ) -> Vec<u8> {
        let e_lfanew: usize = 0x80;
        let opt_size: usize = 240; // Standard PE32+ optional header size
        let sec_table_off = e_lfanew + 4 + 20 + opt_size;
        let raw_text_off: usize = 0x200;
        let text_rva: u32 = 0x1000;
        let total_len = raw_text_off + text_code.len();
        let mut buf = vec![0u8; total_len];

        // DOS header: "MZ" + e_lfanew at 0x3C
        buf[0..2].copy_from_slice(&DOS_MAGIC);
        buf[0x3C..0x40].copy_from_slice(&(e_lfanew as u32).to_le_bytes());

        // PE signature
        buf[e_lfanew..e_lfanew + 4].copy_from_slice(&PE_SIGNATURE);

        // COFF File Header
        let coff = e_lfanew + 4;
        buf[coff..coff + 2].copy_from_slice(&IMAGE_FILE_MACHINE_AMD64.to_le_bytes());
        buf[coff + 2..coff + 4].copy_from_slice(&1u16.to_le_bytes()); // NumberOfSections = 1
        buf[coff + 16..coff + 18].copy_from_slice(&(opt_size as u16).to_le_bytes());

        // PE32+ Optional Header
        let opt = coff + 20;
        buf[opt..opt + 2].copy_from_slice(&PE32_PLUS_MAGIC.to_le_bytes());
        buf[opt + 16..opt + 20].copy_from_slice(&entry_point_rva.to_le_bytes());
        buf[opt + 24..opt + 32].copy_from_slice(&0x0000_0001_4000_0000u64.to_le_bytes());

        // `.text` Section Header (40 bytes)
        buf[sec_table_off..sec_table_off + 5].copy_from_slice(b".text");
        buf[sec_table_off + 8..sec_table_off + 12]
            .copy_from_slice(&(text_code.len() as u32).to_le_bytes()); // VirtualSize
        buf[sec_table_off + 12..sec_table_off + 16].copy_from_slice(&text_rva.to_le_bytes());
        buf[sec_table_off + 16..sec_table_off + 20]
            .copy_from_slice(&(text_code.len() as u32).to_le_bytes()); // SizeOfRawData
        buf[sec_table_off + 20..sec_table_off + 24]
            .copy_from_slice(&(raw_text_off as u32).to_le_bytes());
        buf[sec_table_off + 36..sec_table_off + 40]
            .copy_from_slice(&text_characteristics.to_le_bytes());

        // `.text` raw code
        buf[raw_text_off..raw_text_off + text_code.len()].copy_from_slice(text_code);
        buf
    }

    /// Valid Win64 function:
    /// - 3 non-volatile pushes (`rbx`, `rdi`, `rsi`) = 24 bytes
    /// - `sub rsp, 32` -> total `8 + 24 + 32 = 64` (16-byte aligned, >= 32-byte shadow space)
    /// - `call rel32`
    /// - `lock xadd [rcx], rax` (`F0 48 0F C1 01`)
    /// - `mfence` (`0F AE F0`)
    /// - `add rsp, 32`
    /// - `pop rsi; pop rdi; pop rbx; ret`
    fn valid_win64_code() -> Vec<u8> {
        vec![
            0x53, // push rbx
            0x57, // push rdi
            0x56, // push rsi
            0x48, 0x83, 0xEC, 0x20, // sub rsp, 32
            0xE8, 0x00, 0x00, 0x00, 0x00, // call +0
            0xF0, 0x48, 0x0F, 0xC1, 0x01, // lock xadd [rcx], rax
            0x0F, 0xAE, 0xF0, // mfence
            0x48, 0x83, 0xC4, 0x20, // add rsp, 32
            0x5E, // pop rsi
            0x5F, // pop rdi
            0x5B, // pop rbx
            0xC3, // ret
            // Second function (0 pushes, `sub rsp, 40` -> 8 + 40 = 48 % 16 == 0, >= 32)
            0x48, 0x83, 0xEC, 0x28, // sub rsp, 40
            0xE8, 0x00, 0x00, 0x00, 0x00, // call +0
            0x48, 0x83, 0xC4, 0x28, // add rsp, 40
            0xC3, // ret
        ]
    }

    #[test]
    fn valid_pe64_passes_and_emits_schema_and_verdict_digest() {
        let pe = build_synthetic_pe64(
            &valid_win64_code(),
            IMAGE_SCN_CNT_CODE | IMAGE_SCN_MEM_READ | IMAGE_SCN_MEM_EXECUTE,
            0x1000,
        );
        let mut contract = Win64Contract::verified_default();
        contract.require_mfence_or_lock = true;
        let report = evaluate_pe64(&pe, &contract).expect("valid PE32+ should parse");
        assert!(report.violations.is_empty(), "unexpected violations: {:?}", report.violations);
        assert!(report.wx_ok);
        assert_eq!(report.counts.push_nonvol, 3);
        assert_eq!(report.counts.pop_nonvol, 3);
        assert_eq!(report.counts.calls, 2);
        assert_eq!(report.counts.returns, 2);
        assert_eq!(report.counts.lock_atomics, 1);
        assert_eq!(report.counts.mfence, 1);
        assert_eq!(report.verdict_digest.len(), 64);

        let json = report.to_json();
        assert!(json.contains("\"schema\":\"danger-win64-validate/v1\""));
        assert!(json.contains("\"status\":\"ok\""));
        assert!(json.contains(&format!("\"verdict_digest\":\"{}\"", report.verdict_digest)));
    }

    #[test]
    fn detects_wx_violation_and_bad_entry_point() {
        let wx_pe = build_synthetic_pe64(
            &valid_win64_code(),
            IMAGE_SCN_CNT_CODE | IMAGE_SCN_MEM_READ | IMAGE_SCN_MEM_WRITE | IMAGE_SCN_MEM_EXECUTE,
            0x1000,
        );
        let report = evaluate_pe64(&wx_pe, &Win64Contract::verified_default()).unwrap();
        assert!(!report.wx_ok);
        assert!(
            report.violations.iter().any(|v| v.reason.contains("W^X violation")),
            "{:?}",
            report.violations
        );

        let bad_entry_pe = build_synthetic_pe64(
            &valid_win64_code(),
            IMAGE_SCN_CNT_CODE | IMAGE_SCN_MEM_READ | IMAGE_SCN_MEM_EXECUTE,
            0x9000, // outside .text
        );
        let report2 = evaluate_pe64(&bad_entry_pe, &Win64Contract::verified_default()).unwrap();
        assert!(
            report2.violations.iter().any(|v| v.reason.contains("entry point RVA")),
            "{:?}",
            report2.violations
        );
    }

    #[test]
    fn detects_missing_shadow_space_and_misaligned_stack_before_call() {
        // Missing 32-byte shadow space: `sub rsp, 24; call +0; add rsp, 24; ret`
        // (8 + 24 = 32 is 16-byte aligned, but < 32-byte shadow space!)
        let no_shadow = vec![
            0x48, 0x83, 0xEC, 0x18, // sub rsp, 24
            0xE8, 0x00, 0x00, 0x00, 0x00, // call +0
            0x48, 0x83, 0xC4, 0x18, // add rsp, 24
            0xC3, // ret
        ];
        let pe = build_synthetic_pe64(
            &no_shadow,
            IMAGE_SCN_CNT_CODE | IMAGE_SCN_MEM_READ | IMAGE_SCN_MEM_EXECUTE,
            0x1000,
        );
        let report = evaluate_pe64(&pe, &Win64Contract::verified_default()).unwrap();
        assert!(
            report.violations.iter().any(|v| v.reason.contains("shadow-space violation")),
            "{:?}",
            report.violations
        );

        // Misaligned stack: `sub rsp, 32; call +0; add rsp, 32; ret`
        // (32-byte shadow space present, but 8 + 32 = 40 is NOT 16-byte aligned!)
        let misaligned = vec![
            0x48, 0x83, 0xEC, 0x20, // sub rsp, 32
            0xE8, 0x00, 0x00, 0x00, 0x00, // call +0
            0x48, 0x83, 0xC4, 0x20, // add rsp, 32
            0xC3, // ret
        ];
        let pe2 = build_synthetic_pe64(
            &misaligned,
            IMAGE_SCN_CNT_CODE | IMAGE_SCN_MEM_READ | IMAGE_SCN_MEM_EXECUTE,
            0x1000,
        );
        let report2 = evaluate_pe64(&pe2, &Win64Contract::verified_default()).unwrap();
        assert!(
            report2.violations.iter().any(|v| v.reason.contains("stack-alignment violation")),
            "{:?}",
            report2.violations
        );
    }

    #[test]
    fn detects_unbalanced_nonvolatile_register_save_restore() {
        // Saves `rdi` and `r12` (REX.B `41 54`), restores only `r12` (`41 5C`), leaks `rdi`.
        let leaked_rdi = vec![
            0x57, // push rdi
            0x41, 0x54, // push r12
            0x41, 0x5C, // pop r12
            0xC3, // ret (rdi leaked!)
        ];
        let pe = build_synthetic_pe64(
            &leaked_rdi,
            IMAGE_SCN_CNT_CODE | IMAGE_SCN_MEM_READ | IMAGE_SCN_MEM_EXECUTE,
            0x1000,
        );
        let report = evaluate_pe64(&pe, &Win64Contract::verified_default()).unwrap();
        assert!(
            report.violations.iter().any(|v| v.reason.contains("unbalanced Win64 non-volatile")),
            "{:?}",
            report.violations
        );

        // Wrong register popped (`push r12; pop r13; ret`).
        let mismatched = vec![
            0x41, 0x54, // push r12
            0x41, 0x5D, // pop r13
            0xC3, // ret
        ];
        let pe2 = build_synthetic_pe64(
            &mismatched,
            IMAGE_SCN_CNT_CODE | IMAGE_SCN_MEM_READ | IMAGE_SCN_MEM_EXECUTE,
            0x1000,
        );
        let report2 = evaluate_pe64(&pe2, &Win64Contract::verified_default()).unwrap();
        assert!(
            report2.violations.iter().any(|v| v.reason.contains("popped `r13` when `r12` was saved")),
            "{:?}",
            report2.violations
        );
    }

    #[test]
    fn detects_ud2_and_int3_traps_unless_allowed() {
        let with_traps = vec![
            0x0F, 0x0B, // ud2
            0xCC, // int3
            0xC3, // ret
        ];
        let pe = build_synthetic_pe64(
            &with_traps,
            IMAGE_SCN_CNT_CODE | IMAGE_SCN_MEM_READ | IMAGE_SCN_MEM_EXECUTE,
            0x1000,
        );
        let report = evaluate_pe64(&pe, &Win64Contract::verified_default()).unwrap();
        assert_eq!(report.counts.ud2, 1);
        assert_eq!(report.counts.int3, 1);
        assert!(report.violations.iter().any(|v| v.reason.contains("ud2")));
        assert!(report.violations.iter().any(|v| v.reason.contains("int3")));

        let mut allow = Win64Contract::verified_default();
        allow.forbid_traps = false;
        let report_ok = evaluate_pe64(&pe, &allow).unwrap();
        assert!(report_ok.violations.is_empty(), "{:?}", report_ok.violations);
    }

    #[test]
    fn rejects_non_pe32_plus_headers() {
        assert!(evaluate_pe64(b"not a pe", &Win64Contract::verified_default()).is_err());
        let mut bad_machine = build_synthetic_pe64(
            &valid_win64_code(),
            IMAGE_SCN_CNT_CODE | IMAGE_SCN_MEM_READ | IMAGE_SCN_MEM_EXECUTE,
            0x1000,
        );
        // Overwrite machine with IMAGE_FILE_MACHINE_I386 (0x014C).
        bad_machine[0x84..0x86].copy_from_slice(&0x014Cu16.to_le_bytes());
        assert!(evaluate_pe64(&bad_machine, &Win64Contract::verified_default()).is_err());
    }
}
