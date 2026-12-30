//! Post-link AArch64 binary validation (`M7-validate` parity).
//!
//! Adapted from [`punnerud/rattle-mpe`](https://github.com/punnerud/rattle-mpe)
//! (`M7-validate/`: `check_relink.py`, `mutations.py`, `Bridge.antt`,
//! `Final.antt`, `Rebased.antt`, Apache-2.0).
//!
//! Validates linked AArch64 Mach-O (`__TEXT,__text`) and ELF64 (`.text`)
//! executables after linking:
//! 1. Decodes AArch64 32-bit instruction words across atomics & barriers
//!    (`LDAR`/`LDAPR`, `STLR`, `LDAXR`/`STLXR`, `LDADDAL`/`SWPAL`/`CASAL`,
//!    `DMB ISH`/`DMB ISHLD`, `DSB`, `ISB`, `SVC`), control flow (`B`, `BL`,
//!    `BLR`, `BR`, `RET`, `CBZ`/`CBNZ`, `TBZ`/`TBNZ`, `B.cond`), stack frames
//!    (`STP`/`LDP` with `SP`/`X29`/`X30`), address/arithmetic (`ADR`/`ADRP`,
//!    `ADD`/`SUB`), and forbidden traps/privileged system registers (`BRK`,
//!    `HLT`, `MRS`/`MSR` outside `TPIDR_EL0`, unverified indirect `BR`).
//! 2. Enforces container security invariants: W^X (`LC_SEGMENT_64` `__TEXT`
//!    and ELF64 `SHF_EXECINSTR`/`PT_LOAD` never writable+executable) and valid
//!    entry points (`LC_MAIN` / `e_entry` inside executable text).
//! 3. Performs per-symbol MIR-to-binary structural cross-checks
//!    (`MirSymbolExpectation` + `validate_mir_against_binary`), verifying
//!    atomic/barrier counts, direct `BL` call targets, stack-frame/return
//!    structure, and absence of relaxed ops, backed by `proofs/src/ArmPostLink.antt`,
//!    `proofs/src/Replay.antt`, `proofs/src/ArmHandovers.antt`, and
//!    `proofs/src/ArmSpawnOrder.antt`.
//! 4. Verifies deterministic relinking (`verify_deterministic_relink`): checks
//!    that relinking the same inputs produces byte-identical executable text
//!    segments and identical SHA-256 digests after Mach-O `LC_UUID` and
//!    `LC_CODE_SIGNATURE` normalization.

use std::ffi::OsString;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use crate::cli::quoted;
use crate::cli::toolchain::sha256_bytes;

/// JSON schema identifier for `danger validate-arm64 --json` and `--receipt`.
pub const VALIDATION_SCHEMA: &str = "danger-arm64-validate/v1";

/// Encoded system register ID for `TPIDR_EL0` (`op0=3, op1=3, CRn=13, CRm=0, op2=2`).
pub const SYSREG_TPIDR_EL0: u16 = 0xDE82;

// Mach-O 64-bit constants (little-endian).
const MH_MAGIC_64: u32 = 0xFEED_FACF;
const CPU_TYPE_ARM64: u32 = 0x0100_000C;
const LC_SYMTAB: u32 = 0x02;
const LC_SEGMENT_64: u32 = 0x19;
const LC_UUID: u32 = 0x1B;
const LC_CODE_SIGNATURE: u32 = 0x1D;
const LC_MAIN: u32 = 0x8000_0028;
const VM_PROT_WRITE: u32 = 0x2;
const VM_PROT_EXECUTE: u32 = 0x4;

// ELF64 constants (little-endian).
const ELF_MAGIC: [u8; 4] = [0x7F, b'E', b'L', b'F'];
const ELFCLASS64: u8 = 2;
const ELFDATA2LSB: u8 = 1;
const EM_AARCH64: u16 = 183;
const SHT_SYMTAB: u32 = 2;
const SHF_WRITE: u64 = 0x1;
const SHF_EXECINSTR: u64 = 0x4;
const PT_LOAD: u32 = 1;
const PF_X: u32 = 0x1;
const PF_W: u32 = 0x2;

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
    // Atomics & barriers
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
    // Control flow
    B {
        offset: i32,
    },
    Bl {
        offset: i32,
    },
    Blr {
        rn: u8,
    },
    Br {
        rn: u8,
    },
    Ret {
        rn: u8,
    },
    Cbz {
        rt: u8,
        offset: i32,
        non_zero: bool,
    },
    Tbz {
        rt: u8,
        bit: u8,
        offset: i32,
        non_zero: bool,
    },
    BCond {
        cond: u8,
        offset: i32,
    },
    // Stack frame / pair load-store
    Stp {
        rt: u8,
        rt2: u8,
        rn: u8,
        is_frame: bool,
    },
    Ldp {
        rt: u8,
        rt2: u8,
        rn: u8,
        is_frame: bool,
    },
    // Address & integer arithmetic
    Adr {
        rd: u8,
        is_page: bool,
    },
    AddSubImm {
        rd: u8,
        rn: u8,
        is_sub: bool,
        set_flags: bool,
        is_64: bool,
    },
    AddSubReg {
        rd: u8,
        rn: u8,
        rm: u8,
        is_sub: bool,
        set_flags: bool,
        is_64: bool,
    },
    // Traps & system register accesses
    Brk(u16),
    Hlt(u16),
    Mrs {
        sysreg: u16,
        rt: u8,
    },
    Msr {
        sysreg: u16,
        rt: u8,
    },
    // Plain memory & misc
    PlainLoad,
    PlainStore,
    Nop,
    Other,
}

/// Decodes a single 32-bit little-endian AArch64 instruction word for atomic,
/// barrier, control-flow, stack-frame, address/arithmetic, trap, system
/// register, and plain-access classification.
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
    // MRS Xt, <sysreg>: 1101_0101_0011_...
    if (word & 0xFFF0_0000) == 0xD530_0000 {
        let sysreg = ((word >> 5) & 0xFFFF) as u16;
        let rt = (word & 0x1F) as u8;
        return DecodedInsn::Mrs { sysreg, rt };
    }
    // MSR <sysreg>, Xt: 1101_0101_0001_...
    if (word & 0xFFF0_0000) == 0xD510_0000 {
        let sysreg = ((word >> 5) & 0xFFFF) as u16;
        let rt = (word & 0x1F) as u8;
        return DecodedInsn::Msr { sysreg, rt };
    }
    // SVC #imm16: 1101_0100_000_imm16_00001
    if (word & 0xFFE0_001F) == 0xD400_0001 {
        let imm16 = ((word >> 5) & 0xFFFF) as u16;
        return DecodedInsn::Svc(imm16);
    }
    // BRK #imm16: 1101_0100_001_imm16_00000
    if (word & 0xFFE0_001F) == 0xD420_0000 {
        let imm16 = ((word >> 5) & 0xFFFF) as u16;
        return DecodedInsn::Brk(imm16);
    }
    // HLT #imm16: 1101_0100_010_imm16_00000
    if (word & 0xFFE0_001F) == 0xD440_0000 {
        let imm16 = ((word >> 5) & 0xFFFF) as u16;
        return DecodedInsn::Hlt(imm16);
    }
    // BR Xn: 1101_0110_0001_1111_0000_00_Rn_00000
    if (word & 0xFFFF_FC1F) == 0xD61F_0000 {
        let rn = ((word >> 5) & 0x1F) as u8;
        return DecodedInsn::Br { rn };
    }
    // BLR Xn: 1101_0110_0011_1111_0000_00_Rn_00000
    if (word & 0xFFFF_FC1F) == 0xD63F_0000 {
        let rn = ((word >> 5) & 0x1F) as u8;
        return DecodedInsn::Blr { rn };
    }
    // RET {Xn}: 1101_0110_0101_1111_0000_00_Rn_00000
    if (word & 0xFFFF_FC1F) == 0xD65F_0000 {
        let rn = ((word >> 5) & 0x1F) as u8;
        return DecodedInsn::Ret { rn };
    }
    // B imm26: 0001_01_imm26
    if (word & 0xFC00_0000) == 0x1400_0000 {
        let offset = ((word as i32) << 6) >> 4;
        return DecodedInsn::B { offset };
    }
    // BL imm26: 1001_01_imm26
    if (word & 0xFC00_0000) == 0x9400_0000 {
        let offset = ((word as i32) << 6) >> 4;
        return DecodedInsn::Bl { offset };
    }
    // B.cond imm19: 0101_0100_imm19_0_cond
    if (word & 0xFF00_0010) == 0x5400_0000 {
        let cond = (word & 0xF) as u8;
        let offset = (((word >> 5) & 0x7_FFFF) as i32) << 13 >> 11;
        return DecodedInsn::BCond { cond, offset };
    }
    // CBZ / CBNZ: sf 011010 op imm19 Rt
    if (word & 0x7E00_0000) == 0x3400_0000 {
        let non_zero = ((word >> 24) & 1) != 0;
        let rt = (word & 0x1F) as u8;
        let offset = (((word >> 5) & 0x7_FFFF) as i32) << 13 >> 11;
        return DecodedInsn::Cbz {
            rt,
            offset,
            non_zero,
        };
    }
    // TBZ / TBNZ: b5 011011 op b40 imm14 Rt
    if (word & 0x7E00_0000) == 0x3600_0000 {
        let non_zero = ((word >> 24) & 1) != 0;
        let bit = ((((word >> 31) & 1) << 5) | ((word >> 19) & 0x1F)) as u8;
        let rt = (word & 0x1F) as u8;
        let offset = (((word >> 5) & 0x3FFF) as i32) << 18 >> 16;
        return DecodedInsn::Tbz {
            rt,
            bit,
            offset,
            non_zero,
        };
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
    // STP / LDP (general-purpose, post-index / signed-offset / pre-index):
    // opc[31:30] 101 0 mode[25:23] L[22] imm7[21:15] Rt2[14:10] Rn[9:5] Rt[4:0]
    if ((word >> 26) & 0xF) == 0xA {
        let opc = (word >> 30) & 0x3;
        let mode = (word >> 23) & 0x7;
        if opc != 0x3 && (1..=3).contains(&mode) {
            let is_load = ((word >> 22) & 1) != 0;
            let rt = (word & 0x1F) as u8;
            let rn = ((word >> 5) & 0x1F) as u8;
            let rt2 = ((word >> 10) & 0x1F) as u8;
            let is_frame = rn == 31 && ((rt == 29 && rt2 == 30) || (rt == 30 && rt2 == 29));
            return if is_load {
                DecodedInsn::Ldp {
                    rt,
                    rt2,
                    rn,
                    is_frame,
                }
            } else {
                DecodedInsn::Stp {
                    rt,
                    rt2,
                    rn,
                    is_frame,
                }
            };
        }
    }
    // Plain unsigned-offset LDR (32/64-bit): 1x 111001 01 imm12 Rn Rt
    if (word & 0xBFC0_0000) == 0xB940_0000 {
        return DecodedInsn::PlainLoad;
    }
    // Plain unsigned-offset STR (32/64-bit): 1x 111001 00 imm12 Rn Rt
    if (word & 0xBFC0_0000) == 0xB900_0000 {
        return DecodedInsn::PlainStore;
    }
    // ADR / ADRP: op[31] immlo[30:29] 10000 immhi[23:5] Rd[4:0]
    if (word & 0x1F00_0000) == 0x1000_0000 {
        let is_page = (word >> 31) != 0;
        let rd = (word & 0x1F) as u8;
        return DecodedInsn::Adr { rd, is_page };
    }
    // ADD / ADDS / SUB / SUBS (immediate): sf op S 100010 sh imm12 Rn Rd
    if (word & 0x1F80_0000) == 0x1100_0000 {
        let is_64 = (word >> 31) != 0;
        let is_sub = ((word >> 30) & 1) != 0;
        let set_flags = ((word >> 29) & 1) != 0;
        let rn = ((word >> 5) & 0x1F) as u8;
        let rd = (word & 0x1F) as u8;
        return DecodedInsn::AddSubImm {
            rd,
            rn,
            is_sub,
            set_flags,
            is_64,
        };
    }
    // ADD / ADDS / SUB / SUBS (shifted or extended register)
    if ((word & 0x1F20_0000) == 0x0B00_0000 && ((word >> 22) & 0x3) != 0x3)
        || (word & 0x1FE0_0000) == 0x0B20_0000
    {
        let is_64 = (word >> 31) != 0;
        let is_sub = ((word >> 30) & 1) != 0;
        let set_flags = ((word >> 29) & 1) != 0;
        let rm = ((word >> 16) & 0x1F) as u8;
        let rn = ((word >> 5) & 0x1F) as u8;
        let rd = (word & 0x1F) as u8;
        return DecodedInsn::AddSubReg {
            rd,
            rn,
            rm,
            is_sub,
            set_flags,
            is_64,
        };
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
    pub branch: usize,
    pub call: usize,
    pub indirect_call: usize,
    pub indirect_branch: usize,
    pub ret: usize,
    pub cond_branch: usize,
    pub frame_stp: usize,
    pub frame_ldp: usize,
    pub adr: usize,
    pub add_sub: usize,
    pub brk: usize,
    pub hlt: usize,
    pub sysreg_tpidr_el0: usize,
    pub sysreg_other: usize,
    pub nop: usize,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Violation {
    pub vaddr: u64,
    pub word: u32,
    pub symbol: Option<String>,
    pub reason: String,
}

/// Expected stack-frame and return structure for a lowered MIR function symbol.
#[allow(dead_code)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum FrameExpectation {
    /// No specific prologue/epilogue requirement.
    #[default]
    Any,
    /// Must contain at least one `RET` instruction.
    MustReturn,
    /// Must contain balanced `STP`/`LDP` frame pair (`x29, x30, [sp, ...]`) and `RET`.
    BalancedFrameAndReturn,
}

/// Per-symbol MIR-to-binary structural expectation (`M7-validate` parity).
#[allow(dead_code)]
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct MirSymbolExpectation {
    /// Symbol name (matches exact ELF name or Mach-O leading-underscore `_name`).
    pub symbol: String,
    /// Minimum expected acquire loads (`LDAR` / `LDAPR` / `LDAXR`).
    pub min_acquire_loads: usize,
    /// Minimum expected release stores (`STLR` / `STLXR`).
    pub min_release_stores: usize,
    /// Minimum expected acquire-release RMW / CAS (`LDADDAL` / `SWPAL` / `CASAL`).
    pub min_rmw_acq_rel: usize,
    /// Minimum expected `DMB ISH` / `DMB SY` barriers.
    pub min_dmb_ish: usize,
    /// Expected direct `BL` call target symbol names (resolved via `pc + offset`).
    pub expected_call_targets: Vec<String>,
    /// Expected return / stack-frame structure.
    pub frame: FrameExpectation,
    /// Forbid relaxed/plain memory ops (`LDXR`, `STXR`, weak LSE/CAS, plain `LDR`/`STR`, `NOP`).
    pub forbid_relaxed_ops: bool,
}

/// Per-symbol summary emitted in `ValidationReport`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SymbolValidationSummary {
    pub symbol: String,
    pub start: u64,
    pub end: u64,
    pub instructions: usize,
    pub acquire_loads: usize,
    pub release_stores: usize,
    pub rmw_acq_rel: usize,
    pub dmb_ish: usize,
    pub frame_stp: usize,
    pub frame_ldp: usize,
    pub returns: usize,
    pub call_targets: Vec<String>,
    pub ok: bool,
}

/// Verification contract checked against an AArch64 executable's text sections.
#[derive(Clone, Debug)]
pub struct OrderingContract {
    /// Forbid relaxed/partial-ordering atomic RMW instructions (`LDADD`, `LDADDA`,
    /// `LDADDL`, `SWP`, `CAS`, `LDXR`, `STXR`), matching Danger's `Replay.antt`
    /// requirement that every atomic update is acquire-release.
    pub forbid_relaxed_rmw: bool,
    /// Enforce W^X on executable segments/sections (`LC_SEGMENT_64` `__TEXT` and
    /// ELF64 `SHF_EXECINSTR` / `PT_LOAD` must never be writable+executable).
    pub forbid_wx_segments: bool,
    /// Forbid trap opcodes (`BRK`, `HLT`) in executable text.
    pub forbid_traps: bool,
    /// Forbid `MRS`/`MSR` system register accesses outside `TPIDR_EL0`.
    pub forbid_privileged_sysregs: bool,
    /// Forbid indirect `BR` jumps that do not match a local `ADR`/`ADRP` switch table.
    pub forbid_unverified_indirect_br: bool,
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
            forbid_wx_segments: true,
            forbid_traps: true,
            forbid_privileged_sysregs: true,
            forbid_unverified_indirect_br: true,
            require_dmb_ish: false,
            require_svc: false,
            strict_atomic_symbols: Vec::new(),
            expected_text_sha256: None,
        }
    }

    /// Contract enforced on AArch64 `--verdict --machine weak` executables:
    /// relaxed stores lower to plain `str` and relaxed RMWs lower to acquire-only
    /// forms (`ldadda`/`swpa`/`casa`), while W^X, trap, sysreg and indirect-branch
    /// invariants remain enforced.
    pub fn verified_weak() -> Self {
        Self {
            forbid_relaxed_rmw: false,
            ..Self::verified_default()
        }
    }

    /// Contract enforced on native AArch64 `--verdict --backend rattle` executables:
    /// enforces W^X, atomic ordering (no relaxed RMW), no privileged sysregs, and no
    /// unverified indirect `BR`, while permitting Rattle runtime `BRK` panic-trap stubs.
    pub fn verified_rattle_arm64() -> Self {
        Self {
            forbid_traps: false,
            ..Self::verified_default()
        }
    }
}

#[derive(Clone, Debug)]
pub struct ValidationReport {
    pub format: BinaryFormat,
    pub text_bytes: usize,
    pub instruction_count: usize,
    pub text_sha256: String,
    pub wx_ok: bool,
    pub entry_point: Option<u64>,
    pub counts: OpcodeCounts,
    pub symbol_checks: Vec<SymbolValidationSummary>,
    pub violations: Vec<Violation>,
    pub verdict_digest: String,
}

impl ValidationReport {
    /// Renders a deterministic structured JSON report suitable for CI and
    /// `--receipt` embedding (`schema: "danger-arm64-validate/v1"`).
    pub fn to_json(&self, relink: Option<&RelinkReport>) -> String {
        let status = if self.violations.is_empty() {
            "ok"
        } else {
            "failed"
        };
        let entry_json = match self.entry_point {
            Some(addr) => quoted(&format!("{addr:#x}")),
            None => "null".to_string(),
        };
        let symbols_json: Vec<String> = self
            .symbol_checks
            .iter()
            .map(|s| {
                let targets: Vec<String> = s.call_targets.iter().map(|t| quoted(t)).collect();
                format!(
                    "{{\"symbol\":{},\"start\":{},\"end\":{},\"instructions\":{},\"acquire_loads\":{},\"release_stores\":{},\"rmw_acq_rel\":{},\"dmb_ish\":{},\"frame_stp\":{},\"frame_ldp\":{},\"returns\":{},\"call_targets\":[{}],\"ok\":{}}}",
                    quoted(&s.symbol),
                    quoted(&format!("{:#x}", s.start)),
                    quoted(&format!("{:#x}", s.end)),
                    s.instructions,
                    s.acquire_loads,
                    s.release_stores,
                    s.rmw_acq_rel,
                    s.dmb_ish,
                    s.frame_stp,
                    s.frame_ldp,
                    s.returns,
                    targets.join(","),
                    s.ok,
                )
            })
            .collect();
        let violations_json: Vec<String> = self
            .violations
            .iter()
            .map(|v| {
                let sym = v.symbol.as_deref().map_or_else(|| "null".to_string(), quoted);
                format!(
                    "{{\"vaddr\":{},\"word\":{},\"symbol\":{},\"reason\":{}}}",
                    quoted(&format!("{:#x}", v.vaddr)),
                    quoted(&format!("{:#010x}", v.word)),
                    sym,
                    quoted(&v.reason),
                )
            })
            .collect();
        let relink_json = match relink {
            Some(r) => format!(
                ",\"relink\":{{\"deterministic\":true,\"format\":{},\"text_bytes\":{},\"text_sha256\":{},\"normalized_sha256\":{}}}",
                quoted(r.format.as_str()),
                r.text_bytes,
                quoted(&r.text_sha256),
                quoted(&r.normalized_sha256),
            ),
            None => String::new(),
        };
        format!(
            "{{\"schema\":{},\"status\":{},\"verdict_digest\":{},\"format\":{},\"wx_ok\":{},\"entry_point\":{},\"text_bytes\":{},\"instructions\":{},\"text_sha256\":{},\"counts\":{{\"ldar\":{},\"ldapr\":{},\"stlr\":{},\"ldaxr\":{},\"stlxr\":{},\"rmw_acq_rel\":{},\"cas_acq_rel\":{},\"dmb_ish\":{},\"dmb_ishld\":{},\"dmb_sy\":{},\"svc\":{},\"branch\":{},\"call\":{},\"indirect_call\":{},\"indirect_branch\":{},\"ret\":{},\"cond_branch\":{},\"frame_stp\":{},\"frame_ldp\":{},\"adr\":{},\"add_sub\":{},\"brk\":{},\"hlt\":{},\"sysreg_tpidr_el0\":{},\"sysreg_other\":{}}},\"symbols\":[{}],\"violations\":[{}]{relink_json}}}",
            quoted(VALIDATION_SCHEMA),
            quoted(status),
            quoted(&self.verdict_digest),
            quoted(self.format.as_str()),
            self.wx_ok,
            entry_json,
            self.text_bytes,
            self.instruction_count,
            quoted(&self.text_sha256),
            self.counts.ldar,
            self.counts.ldapr,
            self.counts.stlr,
            self.counts.ldaxr,
            self.counts.stlxr,
            self.counts.rmw_acq_rel,
            self.counts.cas_acq_rel,
            self.counts.dmb_ish,
            self.counts.dmb_ishld,
            self.counts.dmb_sy,
            self.counts.svc,
            self.counts.branch,
            self.counts.call,
            self.counts.indirect_call,
            self.counts.indirect_branch,
            self.counts.ret,
            self.counts.cond_branch,
            self.counts.frame_stp,
            self.counts.frame_ldp,
            self.counts.adr,
            self.counts.add_sub,
            self.counts.brk,
            self.counts.hlt,
            self.counts.sysreg_tpidr_el0,
            self.counts.sysreg_other,
            symbols_json.join(","),
            violations_json.join(","),
        )
    }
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
    wx_violations: Vec<String>,
    entry_point: Option<u64>,
    entry_violation: Option<String>,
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

fn addr_in_sections(sections: &[TextSection], vaddr: u64) -> bool {
    sections
        .iter()
        .any(|s| vaddr >= s.vaddr && vaddr < s.vaddr.saturating_add(s.bytes.len() as u64))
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
    let mut wx_violations = Vec::new();
    let mut text_seg_base: Option<(u64, u64)> = None;
    let mut main_entryoff: Option<u64> = None;

    let mut cursor = 32usize;
    for _ in 0..ncmds {
        if cursor + 8 > bytes.len() {
            return Err("Mach-O load command header truncated".into());
        }
        let cmd = read_u32_le(bytes, cursor)?;
        let cmdsize = read_u32_le(bytes, cursor + 4)? as usize;
        if cmdsize < 8 || cursor.saturating_add(cmdsize) > bytes.len() {
            return Err(format!(
                "invalid Mach-O load command size {cmdsize} at {cursor:#x}"
            ));
        }
        if cmd == LC_SEGMENT_64 && cmdsize >= 72 {
            let segname_hdr = parse_fixed_name(&bytes[cursor + 8..cursor + 24]);
            let vmaddr = read_u64_le(bytes, cursor + 24)?;
            let fileoff = read_u64_le(bytes, cursor + 40)?;
            let maxprot = read_u32_le(bytes, cursor + 56)?;
            let initprot = read_u32_le(bytes, cursor + 60)?;
            let nsects = read_u32_le(bytes, cursor + 64)? as usize;

            if segname_hdr == "__TEXT" {
                text_seg_base = Some((vmaddr, fileoff));
            }
            let wx_mask = VM_PROT_WRITE | VM_PROT_EXECUTE;
            if (initprot & wx_mask) == wx_mask || (maxprot & wx_mask) == wx_mask {
                wx_violations.push(format!(
                    "Mach-O W^X violation on segment `{segname_hdr}` (initprot={initprot:#x}, maxprot={maxprot:#x})"
                ));
            }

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
        } else if cmd == LC_MAIN && cmdsize >= 24 {
            main_entryoff = Some(read_u64_le(bytes, cursor + 8)?);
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

    let mut entry_point = None;
    let mut entry_violation = None;
    if let Some(entryoff) = main_entryoff {
        if let Some((text_vmaddr, text_fileoff)) = text_seg_base {
            let entry_vaddr = text_vmaddr.wrapping_add(entryoff.wrapping_sub(text_fileoff));
            entry_point = Some(entry_vaddr);
            if entry_vaddr % 4 != 0 || !addr_in_sections(&sections, entry_vaddr) {
                entry_violation = Some(format!(
                    "Mach-O LC_MAIN entry point {entry_vaddr:#x} (entryoff={entryoff:#x}) is outside aligned __TEXT,__text"
                ));
            }
        } else {
            entry_violation = Some(
                "Mach-O LC_MAIN present without a __TEXT LC_SEGMENT_64 base".to_string(),
            );
        }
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
        wx_violations,
        entry_point,
        entry_violation,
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
    let e_entry = read_u64_le(bytes, 24)?;
    let e_phoff = read_u64_le(bytes, 32)? as usize;
    let e_shoff = read_u64_le(bytes, 40)? as usize;
    let e_phentsize = read_u16_le(bytes, 54)? as usize;
    let e_phnum = read_u16_le(bytes, 56)? as usize;
    let e_shentsize = read_u16_le(bytes, 58)? as usize;
    let e_shnum = read_u16_le(bytes, 60)? as usize;
    if e_shoff == 0 || e_shnum == 0 || e_shentsize < 64 {
        return Err("ELF64 binary has no section header table".into());
    }
    let _sh_end = e_shoff
        .checked_add(e_shentsize.saturating_mul(e_shnum))
        .filter(|&e| e <= bytes.len())
        .ok_or("ELF64 section header table extends past end of file")?;

    let mut wx_violations = Vec::new();
    if e_phoff != 0 && e_phnum > 0 && e_phentsize >= 56 {
        if let Some(ph_end) = e_phoff.checked_add(e_phentsize.saturating_mul(e_phnum)) {
            if ph_end <= bytes.len() {
                for p in 0..e_phnum {
                    let ph = e_phoff + p * e_phentsize;
                    let p_type = read_u32_le(bytes, ph)?;
                    let p_flags = read_u32_le(bytes, ph + 4)?;
                    if p_type == PT_LOAD && (p_flags & (PF_W | PF_X)) == (PF_W | PF_X) {
                        wx_violations.push(format!(
                            "ELF64 W^X violation on PT_LOAD[{p}] (p_flags={p_flags:#x})"
                        ));
                    }
                }
            }
        }
    }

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

        if (sh_flags & (SHF_WRITE | SHF_EXECINSTR)) == (SHF_WRITE | SHF_EXECINSTR) {
            wx_violations.push(format!(
                "ELF64 W^X violation on section #{i} at {sh_addr:#x} (SHF_WRITE | SHF_EXECINSTR)"
            ));
        }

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

    let (entry_point, entry_violation) = if e_entry != 0 {
        let viol = if e_entry % 4 != 0 || !addr_in_sections(&sections, e_entry) {
            Some(format!(
                "ELF64 e_entry {e_entry:#x} is outside aligned executable text"
            ))
        } else {
            None
        };
        (Some(e_entry), viol)
    } else {
        (None, None)
    };

    Ok(ParsedBinary {
        format: BinaryFormat::Elf64,
        sections,
        symbols,
        wx_violations,
        entry_point,
        entry_violation,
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

fn symbol_matches_name(binary_sym: &str, expected: &str) -> bool {
    binary_sym == expected || binary_sym.strip_prefix('_') == Some(expected)
}

/// Checks whether an indirect `BR rn` instruction at `idx` matches a local
/// switch-table jump pattern (`ADR`/`ADRP` within the preceding 6 instructions
/// in the same symbol, optionally followed by `ADD`/`SUB`/`LDR` targeting `rn`).
fn br_matches_switch_table(
    section: &TextSection,
    idx: usize,
    rn: u8,
    symbols: &[SymbolRange],
) -> bool {
    let cur_vaddr = section.vaddr + (idx as u64) * 4;
    let cur_sym = symbol_at(symbols, cur_vaddr);
    let lookback_start = idx.saturating_sub(6);
    let mut saw_adr = false;
    let mut writes_rn = false;
    for prev_idx in lookback_start..idx {
        let prev_vaddr = section.vaddr + (prev_idx as u64) * 4;
        if symbol_at(symbols, prev_vaddr) != cur_sym {
            continue;
        }
        let off = prev_idx * 4;
        let prev_word = u32::from_le_bytes([
            section.bytes[off],
            section.bytes[off + 1],
            section.bytes[off + 2],
            section.bytes[off + 3],
        ]);
        match decode_word(prev_word) {
            DecodedInsn::Adr { rd, .. } => {
                saw_adr = true;
                if rd == rn {
                    writes_rn = true;
                }
            }
            DecodedInsn::AddSubImm { rd, .. } | DecodedInsn::AddSubReg { rd, .. } => {
                if rd == rn {
                    writes_rn = true;
                }
            }
            DecodedInsn::PlainLoad if (prev_word & 0x1F) as u8 == rn => {
                writes_rn = true;
            }
            _ => {}
        }
    }
    saw_adr && writes_rn
}

fn compute_verdict_digest(
    format: BinaryFormat,
    text_sha256: &str,
    wx_ok: bool,
    entry_point: Option<u64>,
    counts: &OpcodeCounts,
    symbol_checks: &[SymbolValidationSummary],
    violations: &[Violation],
) -> String {
    let mut payload = format!(
        "v1|{}|{}|wx={}|entry={:?}|ldar={}|ldapr={}|stlr={}|rmw={}|cas={}|dmb={}|br={}|bl={}|ret={}|stp={}|ldp={}|brk={}|hlt={}|sys={}",
        format.as_str(),
        text_sha256,
        wx_ok,
        entry_point,
        counts.ldar,
        counts.ldapr,
        counts.stlr,
        counts.rmw_acq_rel,
        counts.cas_acq_rel,
        counts.dmb_ish,
        counts.branch,
        counts.call,
        counts.ret,
        counts.frame_stp,
        counts.frame_ldp,
        counts.brk,
        counts.hlt,
        counts.sysreg_other,
    );
    for s in symbol_checks {
        payload.push_str(&format!(
            "|sym:{}@{:#x}..{:#x}:ok={}",
            s.symbol, s.start, s.end, s.ok
        ));
    }
    for v in violations {
        payload.push_str(&format!("|viol:{:#x}:{:#x}:{}", v.vaddr, v.word, v.reason));
    }
    sha256_bytes(payload.as_bytes())
}

fn format_violations_error(report: &ValidationReport) -> String {
    let mut msg = format!(
        "AArch64 post-link validation failed ({} violation{}):",
        report.violations.len(),
        if report.violations.len() == 1 {
            ""
        } else {
            "s"
        }
    );
    for v in &report.violations {
        let loc = match &v.symbol {
            Some(sym) => format!("{sym} @ {:#x} ({:#010x})", v.vaddr, v.word),
            None if v.vaddr != 0 => format!("{:#x} ({:#010x})", v.vaddr, v.word),
            None => "binary".to_string(),
        };
        msg.push_str(&format!("\n  - {loc}: {}", v.reason));
    }
    msg
}

fn evaluate_binary(
    bytes: &[u8],
    contract: &OrderingContract,
    expectations: &[MirSymbolExpectation],
) -> Result<ValidationReport, String> {
    let parsed = parse_binary(bytes)?;
    let mut text_concat = Vec::new();
    let mut counts = OpcodeCounts::default();
    let mut violations = Vec::new();

    let wx_ok = parsed.wx_violations.is_empty();
    if contract.forbid_wx_segments {
        for reason in &parsed.wx_violations {
            violations.push(Violation {
                vaddr: 0,
                word: 0,
                symbol: None,
                reason: reason.clone(),
            });
        }
    }
    if let Some(reason) = &parsed.entry_violation {
        violations.push(Violation {
            vaddr: parsed.entry_point.unwrap_or(0),
            word: 0,
            symbol: None,
            reason: reason.clone(),
        });
    }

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
                DecodedInsn::B { .. } => counts.branch += 1,
                DecodedInsn::Bl { .. } => counts.call += 1,
                DecodedInsn::Blr { .. } => counts.indirect_call += 1,
                DecodedInsn::Br { rn } => {
                    counts.indirect_branch += 1;
                    if contract.forbid_unverified_indirect_br
                        && !br_matches_switch_table(section, idx, rn, &parsed.symbols)
                    {
                        violations.push(Violation {
                            vaddr,
                            word,
                            symbol: sym.map(str::to_owned),
                            reason: format!(
                                "unverified indirect branch `br x{rn}` does not match a local ADR/ADRP switch table"
                            ),
                        });
                    }
                }
                DecodedInsn::Ret { .. } => counts.ret += 1,
                DecodedInsn::Cbz { .. } | DecodedInsn::Tbz { .. } | DecodedInsn::BCond { .. } => {
                    counts.cond_branch += 1;
                }
                DecodedInsn::Stp { is_frame, .. } => {
                    if is_frame {
                        counts.frame_stp += 1;
                    }
                }
                DecodedInsn::Ldp { is_frame, .. } => {
                    if is_frame {
                        counts.frame_ldp += 1;
                    }
                }
                DecodedInsn::Adr { .. } => counts.adr += 1,
                DecodedInsn::AddSubImm { .. } | DecodedInsn::AddSubReg { .. } => {
                    counts.add_sub += 1;
                }
                DecodedInsn::Brk(imm) => {
                    counts.brk += 1;
                    if contract.forbid_traps {
                        violations.push(Violation {
                            vaddr,
                            word,
                            symbol: sym.map(str::to_owned),
                            reason: format!(
                                "forbidden trap instruction `brk #{imm:#x}` in verified executable text"
                            ),
                        });
                    }
                }
                DecodedInsn::Hlt(imm) => {
                    counts.hlt += 1;
                    if contract.forbid_traps {
                        violations.push(Violation {
                            vaddr,
                            word,
                            symbol: sym.map(str::to_owned),
                            reason: format!(
                                "forbidden halt trap `hlt #{imm:#x}` in verified executable text"
                            ),
                        });
                    }
                }
                DecodedInsn::Mrs { sysreg, .. } => {
                    if sysreg == SYSREG_TPIDR_EL0 {
                        counts.sysreg_tpidr_el0 += 1;
                    } else {
                        counts.sysreg_other += 1;
                        if contract.forbid_privileged_sysregs {
                            violations.push(Violation {
                                vaddr,
                                word,
                                symbol: sym.map(str::to_owned),
                                reason: format!(
                                    "unexpected system register read `mrs` (sysreg={sysreg:#06x}, only TPIDR_EL0 is permitted)"
                                ),
                            });
                        }
                    }
                }
                DecodedInsn::Msr { sysreg, .. } => {
                    if sysreg == SYSREG_TPIDR_EL0 {
                        counts.sysreg_tpidr_el0 += 1;
                    } else {
                        counts.sysreg_other += 1;
                        if contract.forbid_privileged_sysregs {
                            violations.push(Violation {
                                vaddr,
                                word,
                                symbol: sym.map(str::to_owned),
                                reason: format!(
                                    "forbidden system register write `msr` (sysreg={sysreg:#06x}, only TPIDR_EL0 is permitted)"
                                ),
                            });
                        }
                    }
                }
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

    // Per-symbol MIR-to-binary structural cross-checks.
    let mut symbol_checks = Vec::with_capacity(expectations.len());
    for exp in expectations {
        let Some(sym_range) = parsed
            .symbols
            .iter()
            .find(|s| symbol_matches_name(&s.name, &exp.symbol))
        else {
            violations.push(Violation {
                vaddr: 0,
                word: 0,
                symbol: Some(exp.symbol.clone()),
                reason: format!(
                    "expected MIR symbol `{}` not found in linked binary",
                    exp.symbol
                ),
            });
            symbol_checks.push(SymbolValidationSummary {
                symbol: exp.symbol.clone(),
                start: 0,
                end: 0,
                instructions: 0,
                acquire_loads: 0,
                release_stores: 0,
                rmw_acq_rel: 0,
                dmb_ish: 0,
                frame_stp: 0,
                frame_ldp: 0,
                returns: 0,
                call_targets: Vec::new(),
                ok: false,
            });
            continue;
        };

        let mut sym_insns = 0usize;
        let mut sym_acq = 0usize;
        let mut sym_rel = 0usize;
        let mut sym_rmw = 0usize;
        let mut sym_dmb = 0usize;
        let mut sym_stp = 0usize;
        let mut sym_ldp = 0usize;
        let mut sym_ret = 0usize;
        let mut sym_calls: Vec<String> = Vec::new();
        let before_viols = violations.len();

        for section in &parsed.sections {
            for (idx, chunk) in section.bytes.as_chunks::<4>().0.iter().enumerate() {
                let vaddr = section.vaddr + (idx as u64) * 4;
                if vaddr < sym_range.start || vaddr >= sym_range.end {
                    continue;
                }
                let word = u32::from_le_bytes(*chunk);
                sym_insns += 1;
                match decode_word(word) {
                    DecodedInsn::Ldar | DecodedInsn::Ldapr | DecodedInsn::Ldaxr => sym_acq += 1,
                    DecodedInsn::Stlr | DecodedInsn::Stlxr => sym_rel += 1,
                    DecodedInsn::LseRmw {
                        acquire: true,
                        release: true,
                        ..
                    }
                    | DecodedInsn::Cas {
                        acquire: true,
                        release: true,
                    } => sym_rmw += 1,
                    DecodedInsn::Dmb(BarrierDomain::Ish | BarrierDomain::Sy) => sym_dmb += 1,
                    DecodedInsn::Stp { is_frame: true, .. } => sym_stp += 1,
                    DecodedInsn::Ldp { is_frame: true, .. } => sym_ldp += 1,
                    DecodedInsn::Ret { .. } => sym_ret += 1,
                    DecodedInsn::Bl { offset } => {
                        let target_vaddr = (vaddr as i64).wrapping_add(offset as i64) as u64;
                        if let Some(target_sym) = symbol_at(&parsed.symbols, target_vaddr) {
                            sym_calls.push(target_sym.to_string());
                        }
                    }
                    DecodedInsn::PlainLoad | DecodedInsn::PlainStore | DecodedInsn::Nop
                        if exp.forbid_relaxed_ops =>
                    {
                        violations.push(Violation {
                            vaddr,
                            word,
                            symbol: Some(sym_range.name.clone()),
                            reason: format!(
                                "MIR symbol `{}` forbids relaxed/plain/nop instruction",
                                exp.symbol
                            ),
                        });
                    }
                    _ => {}
                }
            }
        }

        if sym_acq < exp.min_acquire_loads {
            violations.push(Violation {
                vaddr: sym_range.start,
                word: 0,
                symbol: Some(sym_range.name.clone()),
                reason: format!(
                    "MIR symbol `{}` has {} acquire loads, expected at least {}",
                    exp.symbol, sym_acq, exp.min_acquire_loads
                ),
            });
        }
        if sym_rel < exp.min_release_stores {
            violations.push(Violation {
                vaddr: sym_range.start,
                word: 0,
                symbol: Some(sym_range.name.clone()),
                reason: format!(
                    "MIR symbol `{}` has {} release stores, expected at least {}",
                    exp.symbol, sym_rel, exp.min_release_stores
                ),
            });
        }
        if sym_rmw < exp.min_rmw_acq_rel {
            violations.push(Violation {
                vaddr: sym_range.start,
                word: 0,
                symbol: Some(sym_range.name.clone()),
                reason: format!(
                    "MIR symbol `{}` has {} acquire-release RMW/CAS ops, expected at least {}",
                    exp.symbol, sym_rmw, exp.min_rmw_acq_rel
                ),
            });
        }
        if sym_dmb < exp.min_dmb_ish {
            violations.push(Violation {
                vaddr: sym_range.start,
                word: 0,
                symbol: Some(sym_range.name.clone()),
                reason: format!(
                    "MIR symbol `{}` has {} DMB ISH/SY barriers, expected at least {}",
                    exp.symbol, sym_dmb, exp.min_dmb_ish
                ),
            });
        }
        match exp.frame {
            FrameExpectation::Any => {}
            FrameExpectation::MustReturn => {
                if sym_ret == 0 {
                    violations.push(Violation {
                        vaddr: sym_range.start,
                        word: 0,
                        symbol: Some(sym_range.name.clone()),
                        reason: format!(
                            "MIR symbol `{}` is missing required `ret` instruction",
                            exp.symbol
                        ),
                    });
                }
            }
            FrameExpectation::BalancedFrameAndReturn => {
                if sym_ret == 0 {
                    violations.push(Violation {
                        vaddr: sym_range.start,
                        word: 0,
                        symbol: Some(sym_range.name.clone()),
                        reason: format!(
                            "MIR symbol `{}` is missing required `ret` instruction",
                            exp.symbol
                        ),
                    });
                }
                if sym_stp == 0 || sym_ldp == 0 || sym_stp != sym_ldp {
                    violations.push(Violation {
                        vaddr: sym_range.start,
                        word: 0,
                        symbol: Some(sym_range.name.clone()),
                        reason: format!(
                            "MIR symbol `{}` has corrupted/unbalanced stack frame (frame stp={sym_stp}, ldp={sym_ldp})",
                            exp.symbol
                        ),
                    });
                }
            }
        }
        for expected_callee in &exp.expected_call_targets {
            if !sym_calls
                .iter()
                .any(|c| symbol_matches_name(c, expected_callee))
            {
                violations.push(Violation {
                    vaddr: sym_range.start,
                    word: 0,
                    symbol: Some(sym_range.name.clone()),
                    reason: format!(
                        "MIR symbol `{}` is missing expected `bl` call target `{expected_callee}`",
                        exp.symbol
                    ),
                });
            }
        }

        let sym_ok = violations.len() == before_viols;
        symbol_checks.push(SymbolValidationSummary {
            symbol: sym_range.name.clone(),
            start: sym_range.start,
            end: sym_range.end,
            instructions: sym_insns,
            acquire_loads: sym_acq,
            release_stores: sym_rel,
            rmw_acq_rel: sym_rmw,
            dmb_ish: sym_dmb,
            frame_stp: sym_stp,
            frame_ldp: sym_ldp,
            returns: sym_ret,
            call_targets: sym_calls,
            ok: sym_ok,
        });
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

    let verdict_digest = compute_verdict_digest(
        parsed.format,
        &text_sha256,
        wx_ok,
        parsed.entry_point,
        &counts,
        &symbol_checks,
        &violations,
    );

    Ok(ValidationReport {
        format: parsed.format,
        text_bytes: text_concat.len(),
        instruction_count: text_concat.len() / 4,
        text_sha256,
        wx_ok,
        entry_point: parsed.entry_point,
        counts,
        symbol_checks,
        violations,
        verdict_digest,
    })
}

/// Validates an AArch64 Mach-O or ELF64 binary in memory against `contract`.
pub fn validate_binary_bytes(
    bytes: &[u8],
    contract: &OrderingContract,
) -> Result<ValidationReport, String> {
    let report = evaluate_binary(bytes, contract, &[])?;
    if report.violations.is_empty() {
        Ok(report)
    } else {
        Err(format_violations_error(&report))
    }
}

/// Validates a linked AArch64 Mach-O or ELF64 binary against both the global
/// `OrderingContract` (including W^X, `LC_MAIN`/`e_entry`, traps, and
/// privileged sysregs) and per-symbol `MirSymbolExpectation`s.
#[allow(dead_code)]
pub fn validate_mir_against_binary(
    bytes: &[u8],
    contract: &OrderingContract,
    expectations: &[MirSymbolExpectation],
) -> Result<ValidationReport, String> {
    let report = evaluate_binary(bytes, contract, expectations)?;
    if report.violations.is_empty() {
        Ok(report)
    } else {
        Err(format_violations_error(&report))
    }
}

/// Reads a linked AArch64 binary from disk and validates it against `contract`.
#[allow(dead_code)]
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

/// Returns the normalized SHA-256 digest of two deterministically relinked
/// AArch64 binaries (Mach-O `LC_UUID` and `LC_CODE_SIGNATURE` normalized),
/// failing if executable text or normalized container bytes differ.
#[allow(dead_code)]
pub fn deterministic_relink_digest(binary_a: &[u8], binary_b: &[u8]) -> Result<String, String> {
    Ok(verify_deterministic_relink(binary_a, binary_b)?.normalized_sha256)
}

/// Extracts an LLVM `@symbol` or `@"symbol"` identifier starting at `at_idx`.
fn parse_llvm_symbol_at(line: &str, at_idx: usize) -> Option<String> {
    let rest = line.get(at_idx + 1..)?;
    if let Some(quoted_rest) = rest.strip_prefix('"') {
        let end = quoted_rest.find('"')?;
        let name = &quoted_rest[..end];
        (!name.is_empty()).then(|| name.to_string())
    } else {
        let end = rest
            .find(|c: char| !c.is_ascii_alphanumeric() && !matches!(c, '_' | '.' | '$' | '-'))
            .unwrap_or(rest.len());
        let name = &rest[..end];
        (!name.is_empty()).then(|| name.to_string())
    }
}

fn has_llvm_ordering_token(line: &str, tokens: &[&str]) -> bool {
    line.split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
        .any(|tok| tokens.contains(&tok))
}

/// Automatically extracts per-symbol `MirSymbolExpectation`s from an LLVM IR
/// (`.ll`) dump emitted by `mir-llvm` during an AArch64 `--verdict` build.
///
/// Non-`internal`, non-`private` `define` blocks are inspected for:
/// - acquire atomic loads (`load atomic ... acquire|acq_rel|seq_cst`),
/// - release atomic stores (`store atomic ... release|acq_rel|seq_cst`),
/// - acquire-release RMW / CAS (`atomicrmw|cmpxchg ... acq_rel|seq_cst`),
/// - full memory barriers (`fence seq_cst|acq_rel` or inline `dmb ish`/`dmb sy`),
/// - direct non-intrinsic calls (`call ... @callee(`),
/// - return structure (`ret `).
pub fn extract_mir_expectations_from_ir(ir: &str) -> Vec<MirSymbolExpectation> {
    let mut expectations = Vec::new();
    let mut current: Option<(MirSymbolExpectation, bool)> = None;

    for raw_line in ir.lines() {
        let line = raw_line.split(';').next().unwrap_or("").trim();
        if line.is_empty() {
            continue;
        }
        if current.is_none() {
            if let Some(rest) = line.strip_prefix("define ") {
                let header_before_at = rest.split('@').next().unwrap_or("");
                let is_local_linkage = header_before_at
                    .split_whitespace()
                    .any(|tok| matches!(tok, "internal" | "private"));
                if is_local_linkage {
                    continue;
                }
                if let Some(at_idx) = line.find('@') {
                    if let Some(symbol) = parse_llvm_symbol_at(line, at_idx) {
                        current = Some((
                            MirSymbolExpectation {
                                symbol,
                                ..Default::default()
                            },
                            false,
                        ));
                    }
                }
            }
            continue;
        }

        if line == "}" {
            if let Some((mut exp, has_ret)) = current.take() {
                if has_ret {
                    exp.frame = FrameExpectation::MustReturn;
                }
                expectations.push(exp);
            }
            continue;
        }

        let Some((exp, has_ret)) = current.as_mut() else {
            continue;
        };

        if line.contains("load atomic ")
            && has_llvm_ordering_token(line, &["acquire", "acq_rel", "seq_cst"])
        {
            exp.min_acquire_loads += 1;
        } else if line.contains("store atomic ")
            && has_llvm_ordering_token(line, &["release", "acq_rel", "seq_cst"])
        {
            exp.min_release_stores += 1;
        } else if (line.contains("atomicrmw ") || line.contains("cmpxchg "))
            && has_llvm_ordering_token(line, &["acq_rel", "seq_cst"])
        {
            exp.min_rmw_acq_rel += 1;
        } else if (line.starts_with("fence ")
            && has_llvm_ordering_token(line, &["acq_rel", "seq_cst"]))
            || line.contains("dmb ish")
            || line.contains("dmb sy")
        {
            exp.min_dmb_ish += 1;
        }

        if (line.contains("call ") || line.contains("invoke ")) && !line.contains(" asm ") {
            if let Some(at_idx) = line.find('@') {
                if let Some(callee) = parse_llvm_symbol_at(line, at_idx) {
                    if !callee.starts_with("llvm.")
                        && !exp.expected_call_targets.iter().any(|c| c == &callee)
                    {
                        exp.expected_call_targets.push(callee);
                    }
                }
            }
        }

        if line == "ret void" || line.starts_with("ret ") {
            *has_ret = true;
        }
    }

    expectations
}

/// Parses structured JSON `MirSymbolExpectation`s (either a JSON array of
/// symbol objects or `{"symbols": [...]}`).
pub fn extract_mir_expectations_from_json(text: &str) -> Result<Vec<MirSymbolExpectation>, String> {
    use crate::cargo::json::Json;

    let root = Json::parse(text).map_err(|e| format!("invalid MIR expectations JSON: {e}"))?;
    let items = match &root {
        Json::Array(arr) => arr.as_slice(),
        Json::Object(_) => root.get("symbols").array(),
        _ => {
            return Err(
                "MIR expectations JSON must be an array or an object with a `symbols` array".into(),
            )
        }
    };

    let opt_usize = |v: &Json| -> usize {
        match v {
            Json::Number(n) if n.is_finite() && *n >= 0.0 => *n as usize,
            _ => 0,
        }
    };

    let mut out = Vec::with_capacity(items.len());
    for item in items {
        let symbol = item
            .get("symbol")
            .str()
            .ok_or("MIR expectation entry missing string `symbol`")?
            .to_string();
        let frame = match item.get("frame").str().unwrap_or("any") {
            "any" => FrameExpectation::Any,
            "must_return" => FrameExpectation::MustReturn,
            "balanced_frame_and_return" => FrameExpectation::BalancedFrameAndReturn,
            other => {
                return Err(format!(
                    "unknown MIR expectation frame `{other}` for symbol `{symbol}`"
                ))
            }
        };
        let forbid_relaxed_ops = matches!(item.get("forbid_relaxed_ops"), Json::Bool(true));
        out.push(MirSymbolExpectation {
            symbol,
            min_acquire_loads: opt_usize(item.get("min_acquire_loads")),
            min_release_stores: opt_usize(item.get("min_release_stores")),
            min_rmw_acq_rel: opt_usize(item.get("min_rmw_acq_rel")),
            min_dmb_ish: opt_usize(item.get("min_dmb_ish")),
            expected_call_targets: item.get("expected_call_targets").strings(),
            frame,
            forbid_relaxed_ops,
        });
    }
    Ok(out)
}

/// Loads `MirSymbolExpectation`s from a file containing either LLVM IR (`.ll`)
/// or structured JSON.
pub fn extract_mir_expectations_from_file(path: &Path) -> Result<Vec<MirSymbolExpectation>, String> {
    let text = std::fs::read_to_string(path)
        .map_err(|e| format!("cannot read MIR expectations {}: {e}", path.display()))?;
    let trimmed = text.trim_start();
    if trimmed.starts_with('[') || trimmed.starts_with('{') {
        extract_mir_expectations_from_json(&text)
    } else {
        Ok(extract_mir_expectations_from_ir(&text))
    }
}

/// Combined result of AArch64 post-link validation and optional deterministic
/// relink verification.
#[derive(Clone, Debug)]
pub struct VerdictValidation {
    pub report: ValidationReport,
    pub relink: Option<RelinkReport>,
}

impl VerdictValidation {
    pub fn relink_deterministic(&self) -> Option<bool> {
        self.relink.as_ref().map(|_| true)
    }
}

/// Validates a linked AArch64 `--verdict` binary against `contract` and
/// `expectations`, and optionally verifies deterministic relinking against a
/// second linked binary (`relink_binary`).
pub fn validate_verdict_binary_with_relink(
    binary: &[u8],
    relink_binary: Option<&[u8]>,
    contract: &OrderingContract,
    expectations: &[MirSymbolExpectation],
) -> Result<VerdictValidation, String> {
    let report = validate_mir_against_binary(binary, contract, expectations)?;
    let relink = match relink_binary {
        Some(other) => Some(verify_deterministic_relink(binary, other)?),
        None => None,
    };
    Ok(VerdictValidation { report, relink })
}

/// Validates an AArch64 `--verdict` binary using optional LLVM IR expectations
/// and an optional second relink binary.
#[allow(dead_code)]
pub fn validate_verdict_with_ir(
    binary: &[u8],
    relink_binary: Option<&[u8]>,
    llvm_ir: Option<&str>,
    contract: &OrderingContract,
) -> Result<VerdictValidation, String> {
    let expectations = llvm_ir
        .map(extract_mir_expectations_from_ir)
        .unwrap_or_default();
    validate_verdict_binary_with_relink(binary, relink_binary, contract, &expectations)
}

/// Automatic post-link validator called by standalone and Cargo AArch64
/// `--verdict` builds. Picks up companion `<output>.ll` (LLVM IR expectations)
/// and `<output>.relink` (deterministic relink binary) artifacts when present.
pub fn validate_verdict_output(
    bytes: &[u8],
    output: &Path,
    weak_machine: bool,
) -> Result<VerdictValidation, String> {
    let contract = if weak_machine {
        OrderingContract::verified_weak()
    } else {
        OrderingContract::verified_default()
    };
    let mut ir_path = output.as_os_str().to_os_string();
    ir_path.push(".ll");
    let ir_path = PathBuf::from(ir_path);
    let expectations = if ir_path.is_file() {
        extract_mir_expectations_from_file(&ir_path)?
    } else {
        Vec::new()
    };

    let mut relink_path = output.as_os_str().to_os_string();
    relink_path.push(".relink");
    let relink_path = PathBuf::from(relink_path);
    let relink_bytes = if relink_path.is_file() {
        Some(
            std::fs::read(&relink_path)
                .map_err(|e| format!("cannot read relink binary {}: {e}", relink_path.display()))?,
        )
    } else {
        None
    };

    validate_verdict_binary_with_relink(bytes, relink_bytes.as_deref(), &contract, &expectations)
}

/// Validates a native AArch64 Rattle `--verdict` binary and writes a sibling
/// `<output>.arm64-verdict.json` receipt.
pub fn validate_rattle_arm64_verdict(
    bytes: &[u8],
    output: &Path,
) -> Result<VerdictValidation, String> {
    let contract = OrderingContract::verified_rattle_arm64();
    let validation = validate_verdict_binary_with_relink(bytes, None, &contract, &[])?;
    let mut receipt_path = output.as_os_str().to_os_string();
    receipt_path.push(".arm64-verdict.json");
    let receipt_path = PathBuf::from(receipt_path);
    let receipt_json = format!(
        "{{\n  \"schema\": \"{VALIDATION_SCHEMA}\",\n  \"format\": \"{}\",\n  \"instruction_count\": {},\n  \"text_sha256\": \"{}\",\n  \"verdict_digest\": \"{}\",\n  \"wx_ok\": true\n}}\n",
        validation.report.format.as_str(),
        validation.report.instruction_count,
        validation.report.text_sha256,
        validation.report.verdict_digest,
    );
    std::fs::write(&receipt_path, receipt_json)
        .map_err(|e| format!("cannot write {}: {e}", receipt_path.display()))?;
    Ok(validation)
}

const USAGE: &str = "usage: danger validate-arm64 BINARY [--relink|--relink-check BINARY2] [--mir-expectations FILE] [--weak] [--require-dmb-ish] [--require-svc] [--strict-symbol SUBSTR] [--expect-text-sha256 HEX] [--allow-traps] [--allow-indirect-br] [--receipt FILE] [--json]";

/// CLI entrypoint for `danger validate-arm64`.
pub(crate) fn run(options: &[OsString]) -> Result<ExitCode, String> {
    let mut binary: Option<PathBuf> = None;
    let mut relink: Option<PathBuf> = None;
    let mut mir_expectations_path: Option<PathBuf> = None;
    let mut receipt_path: Option<PathBuf> = None;
    let mut json = false;
    let mut contract = OrderingContract::verified_default();

    let mut iter = options.iter().map(|s| s.to_string_lossy().into_owned());
    while let Some(arg) = iter.next() {
        match arg.as_str() {
            "--relink" | "--relink-check" => {
                relink = Some(PathBuf::from(
                    iter.next()
                        .ok_or("--relink-check takes a second binary path")?,
                ));
            }
            "--mir-expectations" => {
                mir_expectations_path = Some(PathBuf::from(
                    iter.next()
                        .ok_or("--mir-expectations takes an LLVM IR (.ll) or JSON file path")?,
                ));
            }
            "--receipt" => {
                receipt_path = Some(PathBuf::from(
                    iter.next().ok_or("--receipt takes a file path")?,
                ));
            }
            "--weak" => contract.forbid_relaxed_rmw = false,
            "--require-dmb-ish" => contract.require_dmb_ish = true,
            "--require-svc" => contract.require_svc = true,
            "--allow-traps" => contract.forbid_traps = false,
            "--allow-indirect-br" => contract.forbid_unverified_indirect_br = false,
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
                    "unknown option `{other}` for `danger validate-arm64`\n{USAGE}"
                ));
            }
            path => {
                if binary.replace(PathBuf::from(path)).is_some() {
                    return Err("`danger validate-arm64` takes one primary binary path (use --relink-check for a second)".into());
                }
            }
        }
    }

    let path = binary.ok_or(USAGE)?;
    let bytes = std::fs::read(&path)
        .map_err(|e| format!("cannot read AArch64 binary {}: {e}", path.display()))?;
    let expectations = match &mir_expectations_path {
        Some(exp_path) => extract_mir_expectations_from_file(exp_path)?,
        None => Vec::new(),
    };
    let report = evaluate_binary(&bytes, &contract, &expectations)?;

    if !report.violations.is_empty() {
        if let Some(rp) = &receipt_path {
            let r_input = crate::cli::receipt::ReceiptInput {
                command: "validate-arm64".into(),
                input_path: path.clone(),
                second_solver: None,
                antt_audit: crate::cli::receipt::AnttAudit::default(),
                claims: Vec::new(),
                settled: 0,
                open: 0,
                broken: report.violations.len(),
                scope: VALIDATION_SCHEMA.into(),
                exit_code: 1,
                arm64_validate_digest: Some(report.verdict_digest.clone()),
                relink_deterministic: None,
            };
            crate::cli::receipt::write(rp, &r_input)?;
        }
        if json {
            println!("{}", report.to_json(None));
            return Ok(ExitCode::from(1));
        }
        return Err(format_violations_error(&report));
    }

    let relink_report = if let Some(other_path) = relink {
        let other_bytes = std::fs::read(&other_path)
            .map_err(|e| format!("cannot read relink binary {}: {e}", other_path.display()))?;
        Some(verify_deterministic_relink(&bytes, &other_bytes)?)
    } else {
        None
    };

    if let Some(rp) = &receipt_path {
        let r_input = crate::cli::receipt::ReceiptInput {
            command: "validate-arm64".into(),
            input_path: path.clone(),
            second_solver: None,
            antt_audit: crate::cli::receipt::AnttAudit::default(),
            claims: report
                .symbol_checks
                .iter()
                .map(|s| crate::cli::receipt::ClaimSummary {
                    id: s.symbol.clone(),
                    kind: "arm64-symbol".into(),
                    status: if s.ok { "proved" } else { "violated" }.into(),
                    scope: VALIDATION_SCHEMA.into(),
                })
                .collect(),
            settled: report.symbol_checks.iter().filter(|s| s.ok).count().max(1),
            open: 0,
            broken: 0,
            scope: VALIDATION_SCHEMA.into(),
            exit_code: 0,
            arm64_validate_digest: Some(report.verdict_digest.clone()),
            relink_deterministic: relink_report.as_ref().map(|_| true),
        };
        crate::cli::receipt::write(rp, &r_input)?;
    }

    if json {
        println!("{}", report.to_json(relink_report.as_ref()));
    } else {
        println!(
            "arm64-validate: ok ({}, {} instructions, W^X {}, text sha256 {}, verdict {})",
            report.format.as_str(),
            report.instruction_count,
            if report.wx_ok { "ok" } else { "failed" },
            report.text_sha256,
            &report.verdict_digest[..16],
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

    // Control flow, frame, address/arithmetic, traps, and system registers.
    const INSN_STP_FRAME: u32 = 0xA9BF_7BFD; // stp x29, x30, [sp, #-16]!
    const INSN_LDP_FRAME: u32 = 0xA8C1_7BFD; // ldp x29, x30, [sp], #16
    const INSN_MOV_FP_SP: u32 = 0x9100_03FD; // add x29, sp, #0
    const INSN_ADD_IMM: u32 = 0x9100_4020; // add x0, x1, #16
    const INSN_SUB_SP: u32 = 0xD100_83FF; // sub sp, sp, #32
    const INSN_ADD_REG: u32 = 0x8B02_0020; // add x0, x1, x2
    const INSN_SUB_REG: u32 = 0xCB02_0020; // sub x0, x1, x2
    const INSN_ADR_X16: u32 = 0x1000_0250; // adr x16, #72
    const INSN_ADRP_X16: u32 = 0x9000_0010; // adrp x16, 0
    const INSN_CBZ: u32 = 0xB400_0200; // cbz x0, +64
    const INSN_CBNZ: u32 = 0xB500_01E0; // cbnz x0, +60
    const INSN_TBZ: u32 = 0x3618_01C0; // tbz w0, #3, +56
    const INSN_TBNZ: u32 = 0xB718_01A0; // tbnz x0, #35, +52
    const INSN_B_EQ: u32 = 0x5400_0180; // b.eq +48
    const INSN_B_44: u32 = 0x1400_000B; // b +44
    const INSN_BL_40: u32 = 0x9400_000A; // bl +40
    const INSN_BLR_X8: u32 = 0xD63F_0100; // blr x8
    const INSN_BR_X16: u32 = 0xD61F_0200; // br x16
    const INSN_BR_X0: u32 = 0xD61F_0000; // br x0
    const INSN_MRS_TPIDR_EL0: u32 = 0xD53B_D040; // mrs x0, tpidr_el0
    const INSN_MRS_DAIF: u32 = 0xD53B_4220; // mrs x0, daif
    const INSN_MSR_DAIF: u32 = 0xD51B_4220; // msr daif, x0
    const INSN_BRK_0: u32 = 0xD420_0000; // brk #0
    const INSN_HLT_0: u32 = 0xD440_0000; // hlt #0

    fn encode_bl(byte_offset: i32) -> u32 {
        assert_eq!(byte_offset % 4, 0);
        let imm26 = ((byte_offset >> 2) as u32) & 0x03FF_FFFF;
        0x9400_0000 | imm26
    }

    /// Builds a minimal valid AArch64 ELF64 binary with `.text`, `.symtab`,
    /// `.strtab`, and optional `PT_LOAD` program header / W^X / entry overrides.
    fn build_synthetic_elf64_ex(
        words: &[u32],
        syms: &[(&str, u64, u64)],
        sh_flags: u64,
        pt_load_flags: u32,
        e_entry: u64,
    ) -> Vec<u8> {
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

        let phoff = 64usize;
        let text_off = phoff + 56;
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
        buf[24..32].copy_from_slice(&e_entry.to_le_bytes());
        buf[32..40].copy_from_slice(&(phoff as u64).to_le_bytes());
        buf[40..48].copy_from_slice(&(shoff as u64).to_le_bytes());
        buf[52..54].copy_from_slice(&64u16.to_le_bytes()); // e_ehsize
        buf[54..56].copy_from_slice(&56u16.to_le_bytes()); // e_phentsize
        buf[56..58].copy_from_slice(&1u16.to_le_bytes()); // e_phnum
        buf[58..60].copy_from_slice(&64u16.to_le_bytes()); // e_shentsize
        buf[60..62].copy_from_slice(&4u16.to_le_bytes()); // e_shnum

        // Program header 0: PT_LOAD
        let mut ph = [0u8; 56];
        ph[0..4].copy_from_slice(&PT_LOAD.to_le_bytes());
        ph[4..8].copy_from_slice(&pt_load_flags.to_le_bytes());
        ph[8..16].copy_from_slice(&(text_off as u64).to_le_bytes());
        ph[16..24].copy_from_slice(&0x1000u64.to_le_bytes());
        ph[32..40].copy_from_slice(&(text.len() as u64).to_le_bytes());
        ph[40..48].copy_from_slice(&(text.len() as u64).to_le_bytes());
        buf.extend_from_slice(&ph);

        buf.extend_from_slice(&text);
        buf.extend_from_slice(&symtab);
        buf.extend_from_slice(&strtab);

        // Section 0: SHT_NULL
        buf.extend_from_slice(&[0u8; 64]);
        // Section 1: .text
        let mut sh_text = [0u8; 64];
        sh_text[4..8].copy_from_slice(&1u32.to_le_bytes()); // SHT_PROGBITS
        sh_text[8..16].copy_from_slice(&sh_flags.to_le_bytes());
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

    fn build_synthetic_elf64(words: &[u32], syms: &[(&str, u64, u64)]) -> Vec<u8> {
        build_synthetic_elf64_ex(words, syms, SHF_EXECINSTR, PF_X | 0x4, 0x1000)
    }

    /// Builds a minimal valid AArch64 Mach-O 64-bit binary with `__TEXT,__text`,
    /// `LC_MAIN`, `LC_UUID`, `LC_CODE_SIGNATURE`, and `LC_SYMTAB`.
    fn build_synthetic_macho64_ex(
        words: &[u32],
        syms: &[(&str, u64)],
        uuid: [u8; 16],
        sig_bytes: &[u8],
        text_initprot: u32,
        text_maxprot: u32,
        entryoff_override: Option<u64>,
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

        // Load commands: LC_SEGMENT_64 (152), LC_MAIN (24), LC_UUID (24), LC_SYMTAB (24), LC_CODE_SIGNATURE (16)
        let sizeofcmds: u32 = 152 + 24 + 24 + 24 + 16;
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
        buf.extend_from_slice(&5u32.to_le_bytes()); // ncmds
        buf.extend_from_slice(&sizeofcmds.to_le_bytes());
        buf.extend_from_slice(&0u32.to_le_bytes()); // flags
        buf.extend_from_slice(&0u32.to_le_bytes()); // reserved

        // LC_SEGMENT_64 (72 bytes) + 1 section_64 (80 bytes)
        // __TEXT vmaddr = 0x1000 - text_off (or vmaddr = 0x1000, fileoff = text_off)
        let mut seg = [0u8; 72];
        seg[0..4].copy_from_slice(&LC_SEGMENT_64.to_le_bytes());
        seg[4..8].copy_from_slice(&152u32.to_le_bytes());
        seg[8..14].copy_from_slice(b"__TEXT");
        seg[24..32].copy_from_slice(&0x1000u64.to_le_bytes()); // vmaddr
        seg[32..40].copy_from_slice(&(text.len() as u64).to_le_bytes()); // vmsize
        seg[40..48].copy_from_slice(&(text_off as u64).to_le_bytes()); // fileoff
        seg[48..56].copy_from_slice(&(text.len() as u64).to_le_bytes()); // filesize
        seg[56..60].copy_from_slice(&text_maxprot.to_le_bytes());
        seg[60..64].copy_from_slice(&text_initprot.to_le_bytes());
        seg[64..68].copy_from_slice(&1u32.to_le_bytes()); // nsects
        buf.extend_from_slice(&seg);

        let mut sect = [0u8; 80];
        sect[0..6].copy_from_slice(b"__text");
        sect[16..22].copy_from_slice(b"__TEXT");
        sect[32..40].copy_from_slice(&0x1000u64.to_le_bytes()); // addr
        sect[40..48].copy_from_slice(&(text.len() as u64).to_le_bytes()); // size
        sect[48..52].copy_from_slice(&(text_off as u32).to_le_bytes()); // offset
        buf.extend_from_slice(&sect);

        // LC_MAIN (24 bytes)
        let entryoff = entryoff_override.unwrap_or(text_off as u64);
        buf.extend_from_slice(&LC_MAIN.to_le_bytes());
        buf.extend_from_slice(&24u32.to_le_bytes());
        buf.extend_from_slice(&entryoff.to_le_bytes());
        buf.extend_from_slice(&0u64.to_le_bytes()); // stacksize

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

    fn build_synthetic_macho64(
        words: &[u32],
        syms: &[(&str, u64)],
        uuid: [u8; 16],
        sig_bytes: &[u8],
    ) -> Vec<u8> {
        // VM_PROT_READ (1) | VM_PROT_EXECUTE (4) = 5 (W^X compliant).
        build_synthetic_macho64_ex(words, syms, uuid, sig_bytes, 0x5, 0x5, None)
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
        assert_eq!(
            decode_word(INSN_DMB_ISHLD),
            DecodedInsn::Dmb(BarrierDomain::Ishld)
        );
        assert_eq!(decode_word(INSN_DMB_SY), DecodedInsn::Dmb(BarrierDomain::Sy));
        assert_eq!(decode_word(INSN_DSB_ISH), DecodedInsn::Dsb(BarrierDomain::Ish));
        assert_eq!(decode_word(INSN_ISB), DecodedInsn::Isb);
        assert_eq!(decode_word(INSN_SVC_0), DecodedInsn::Svc(0));
        assert_eq!(decode_word(INSN_LDR), DecodedInsn::PlainLoad);
        assert_eq!(decode_word(INSN_STR), DecodedInsn::PlainStore);
        assert_eq!(decode_word(INSN_NOP), DecodedInsn::Nop);
    }

    #[test]
    fn decodes_control_flow_frames_arithmetic_traps_and_sysregs() {
        assert_eq!(decode_word(INSN_B_44), DecodedInsn::B { offset: 44 });
        assert_eq!(decode_word(INSN_BL_40), DecodedInsn::Bl { offset: 40 });
        assert_eq!(decode_word(INSN_BLR_X8), DecodedInsn::Blr { rn: 8 });
        assert_eq!(decode_word(INSN_BR_X16), DecodedInsn::Br { rn: 16 });
        assert_eq!(decode_word(INSN_RET), DecodedInsn::Ret { rn: 30 });
        assert_eq!(
            decode_word(INSN_CBZ),
            DecodedInsn::Cbz {
                rt: 0,
                offset: 64,
                non_zero: false,
            }
        );
        assert_eq!(
            decode_word(INSN_CBNZ),
            DecodedInsn::Cbz {
                rt: 0,
                offset: 60,
                non_zero: true,
            }
        );
        assert_eq!(
            decode_word(INSN_TBZ),
            DecodedInsn::Tbz {
                rt: 0,
                bit: 3,
                offset: 56,
                non_zero: false,
            }
        );
        assert_eq!(
            decode_word(INSN_TBNZ),
            DecodedInsn::Tbz {
                rt: 0,
                bit: 35,
                offset: 52,
                non_zero: true,
            }
        );
        assert_eq!(
            decode_word(INSN_B_EQ),
            DecodedInsn::BCond {
                cond: 0,
                offset: 48,
            }
        );
        assert_eq!(
            decode_word(INSN_STP_FRAME),
            DecodedInsn::Stp {
                rt: 29,
                rt2: 30,
                rn: 31,
                is_frame: true,
            }
        );
        assert_eq!(
            decode_word(INSN_LDP_FRAME),
            DecodedInsn::Ldp {
                rt: 29,
                rt2: 30,
                rn: 31,
                is_frame: true,
            }
        );
        assert_eq!(
            decode_word(INSN_ADR_X16),
            DecodedInsn::Adr {
                rd: 16,
                is_page: false,
            }
        );
        assert_eq!(
            decode_word(INSN_ADRP_X16),
            DecodedInsn::Adr {
                rd: 16,
                is_page: true,
            }
        );
        assert_eq!(
            decode_word(INSN_MOV_FP_SP),
            DecodedInsn::AddSubImm {
                rd: 29,
                rn: 31,
                is_sub: false,
                set_flags: false,
                is_64: true,
            }
        );
        assert_eq!(
            decode_word(INSN_ADD_IMM),
            DecodedInsn::AddSubImm {
                rd: 0,
                rn: 1,
                is_sub: false,
                set_flags: false,
                is_64: true,
            }
        );
        assert_eq!(
            decode_word(INSN_SUB_SP),
            DecodedInsn::AddSubImm {
                rd: 31,
                rn: 31,
                is_sub: true,
                set_flags: false,
                is_64: true,
            }
        );
        assert_eq!(
            decode_word(INSN_ADD_REG),
            DecodedInsn::AddSubReg {
                rd: 0,
                rn: 1,
                rm: 2,
                is_sub: false,
                set_flags: false,
                is_64: true,
            }
        );
        assert_eq!(
            decode_word(INSN_SUB_REG),
            DecodedInsn::AddSubReg {
                rd: 0,
                rn: 1,
                rm: 2,
                is_sub: true,
                set_flags: false,
                is_64: true,
            }
        );
        assert_eq!(decode_word(INSN_BRK_0), DecodedInsn::Brk(0));
        assert_eq!(decode_word(INSN_HLT_0), DecodedInsn::Hlt(0));
        assert_eq!(
            decode_word(INSN_MRS_TPIDR_EL0),
            DecodedInsn::Mrs {
                sysreg: SYSREG_TPIDR_EL0,
                rt: 0,
            }
        );
        assert_eq!(
            decode_word(INSN_MRS_DAIF),
            DecodedInsn::Mrs {
                sysreg: 0xDA11,
                rt: 0,
            }
        );
        assert_eq!(
            decode_word(INSN_MSR_DAIF),
            DecodedInsn::Msr {
                sysreg: 0xDA11,
                rt: 0,
            }
        );
    }

    #[test]
    fn valid_aarch64_elf_and_macho_binaries_pass_contract() {
        let words = [
            INSN_STP_FRAME,
            INSN_MOV_FP_SP,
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
            INSN_MRS_TPIDR_EL0,
            INSN_SVC_0,
            INSN_LDP_FRAME,
            INSN_RET,
        ];
        let mut contract = OrderingContract::verified_default();
        contract.require_dmb_ish = true;
        contract.require_svc = true;
        contract.strict_atomic_symbols = vec!["atomic_".to_string()];

        let elf = build_synthetic_elf64(&words, &[("atomic_ops", 0x1000, (words.len() * 4) as u64)]);
        let elf_report = validate_binary_bytes(&elf, &contract).expect("valid ELF64 should pass");
        assert_eq!(elf_report.format, BinaryFormat::Elf64);
        assert!(elf_report.wx_ok);
        assert_eq!(elf_report.entry_point, Some(0x1000));
        assert_eq!(elf_report.counts.ldar, 1);
        assert_eq!(elf_report.counts.ldapr, 1);
        assert_eq!(elf_report.counts.stlr, 1);
        assert_eq!(elf_report.counts.rmw_acq_rel, 2);
        assert_eq!(elf_report.counts.cas_acq_rel, 1);
        assert_eq!(elf_report.counts.dmb_ish, 1);
        assert_eq!(elf_report.counts.svc, 1);
        assert_eq!(elf_report.counts.frame_stp, 1);
        assert_eq!(elf_report.counts.frame_ldp, 1);
        assert_eq!(elf_report.counts.ret, 1);
        assert_eq!(elf_report.counts.sysreg_tpidr_el0, 1);

        let macho = build_synthetic_macho64(
            &words,
            &[("_atomic_ops", 0x1000)],
            [1u8; 16],
            b"adhoc-sig-v1",
        );
        let macho_report =
            validate_binary_bytes(&macho, &contract).expect("valid Mach-O64 should pass");
        assert_eq!(macho_report.format, BinaryFormat::MachO64);
        assert!(macho_report.wx_ok);
        assert_eq!(macho_report.entry_point, Some(0x1000));
        assert_eq!(macho_report.text_sha256, elf_report.text_sha256);

        let json = macho_report.to_json(None);
        assert!(json.contains("\"schema\":\"danger-arm64-validate/v1\""));
        assert!(json.contains("\"status\":\"ok\""));
        assert!(json.contains("\"wx_ok\":true"));
        assert!(json.contains("\"verdict_digest\":\""));
    }

    #[test]
    fn mir_symbol_expectations_validate_frames_calls_and_atomics_and_catch_tampers() {
        // Two functions laid out consecutively in .text:
        // `worker_entry` @ 0x1000 (7 words = 28 bytes):
        //   0x1000: stp x29, x30, [sp, #-16]!
        //   0x1004: mov x29, sp
        //   0x1008: ldar x0, [x1]
        //   0x100c: bl +16 -> 0x101c (`helper_publish`)
        //   0x1010: dmb ish
        //   0x1014: ldp x29, x30, [sp], #16
        //   0x1018: ret
        // `helper_publish` @ 0x101c (3 words = 12 bytes):
        //   0x101c: stlr x0, [x1]
        //   0x1020: ldaddal x0, x2, [x1]
        //   0x1024: ret
        let bl_to_helper = encode_bl(0x101c - 0x100c);
        let words = [
            INSN_STP_FRAME,
            INSN_MOV_FP_SP,
            INSN_LDAR,
            bl_to_helper,
            INSN_DMB_ISH,
            INSN_LDP_FRAME,
            INSN_RET,
            INSN_STLR,
            INSN_LDADDAL,
            INSN_RET,
        ];
        let expectations = vec![
            MirSymbolExpectation {
                symbol: "worker_entry".into(),
                min_acquire_loads: 1,
                min_dmb_ish: 1,
                expected_call_targets: vec!["helper_publish".into()],
                frame: FrameExpectation::BalancedFrameAndReturn,
                forbid_relaxed_ops: true,
                ..Default::default()
            },
            MirSymbolExpectation {
                symbol: "helper_publish".into(),
                min_release_stores: 1,
                min_rmw_acq_rel: 1,
                frame: FrameExpectation::MustReturn,
                forbid_relaxed_ops: true,
                ..Default::default()
            },
        ];
        let contract = OrderingContract::verified_default();

        let elf = build_synthetic_elf64(
            &words,
            &[("worker_entry", 0x1000, 28), ("helper_publish", 0x101c, 12)],
        );
        let elf_report = validate_mir_against_binary(&elf, &contract, &expectations)
            .expect("valid ELF64 MIR expectations should pass");
        assert_eq!(elf_report.symbol_checks.len(), 2);
        assert!(elf_report.symbol_checks.iter().all(|s| s.ok));

        let macho = build_synthetic_macho64(
            &words,
            &[("_worker_entry", 0x1000), ("_helper_publish", 0x101c)],
            [3u8; 16],
            b"sig",
        );
        let macho_report = validate_mir_against_binary(&macho, &contract, &expectations)
            .expect("valid Mach-O64 MIR expectations should pass");
        assert_eq!(macho_report.symbol_checks.len(), 2);
        assert!(macho_report.symbol_checks[0]
            .call_targets
            .iter()
            .any(|t| t == "_helper_publish"));

        // Tamper 1: strip `ret` from `worker_entry` (replace with `add x0, x1, #16`).
        let mut stripped_ret = words;
        stripped_ret[6] = INSN_ADD_IMM;
        for bin in [
            build_synthetic_elf64(
                &stripped_ret,
                &[("worker_entry", 0x1000, 28), ("helper_publish", 0x101c, 12)],
            ),
            build_synthetic_macho64(
                &stripped_ret,
                &[("_worker_entry", 0x1000), ("_helper_publish", 0x101c)],
                [3u8; 16],
                b"sig",
            ),
        ] {
            let err = validate_mir_against_binary(&bin, &contract, &expectations)
                .expect_err("stripped RET must fail MIR cross-check");
            assert!(err.contains("missing required `ret`"), "err: {err}");
        }

        // Tamper 2: corrupt stack frame (remove `ldp x29, x30, [sp], #16`).
        let mut broken_frame = words;
        broken_frame[5] = INSN_ADD_IMM;
        for bin in [
            build_synthetic_elf64(
                &broken_frame,
                &[("worker_entry", 0x1000, 28), ("helper_publish", 0x101c, 12)],
            ),
            build_synthetic_macho64(
                &broken_frame,
                &[("_worker_entry", 0x1000), ("_helper_publish", 0x101c)],
                [3u8; 16],
                b"sig",
            ),
        ] {
            let err = validate_mir_against_binary(&bin, &contract, &expectations)
                .expect_err("corrupted frame must fail MIR cross-check");
            assert!(err.contains("corrupted/unbalanced stack frame"), "err: {err}");
        }

        // Tamper 3: remove `bl helper_publish` call target.
        let mut missing_call = words;
        missing_call[3] = INSN_ADD_IMM;
        for bin in [
            build_synthetic_elf64(
                &missing_call,
                &[("worker_entry", 0x1000, 28), ("helper_publish", 0x101c, 12)],
            ),
            build_synthetic_macho64(
                &missing_call,
                &[("_worker_entry", 0x1000), ("_helper_publish", 0x101c)],
                [3u8; 16],
                b"sig",
            ),
        ] {
            let err = validate_mir_against_binary(&bin, &contract, &expectations)
                .expect_err("missing BL call target must fail MIR cross-check");
            assert!(
                err.contains("missing expected `bl` call target `helper_publish`"),
                "err: {err}"
            );
        }
    }

    #[test]
    fn switch_table_indirect_br_passes_while_unverified_br_fails() {
        let contract = OrderingContract::verified_default();

        // Valid jump-table sequence: adrp x16 + br x16
        let valid_switch = [INSN_ADRP_X16, INSN_BR_X16, INSN_RET];
        let elf_ok = build_synthetic_elf64(&valid_switch, &[("switch_fn", 0x1000, 12)]);
        assert!(validate_binary_bytes(&elf_ok, &contract).is_ok());

        // Unverified bare `br x0` with no preceding ADR/ADRP table computation
        let bad_br = [INSN_ADD_IMM, INSN_BR_X0, INSN_RET];
        let elf_bad = build_synthetic_elf64(&bad_br, &[("rogue_fn", 0x1000, 12)]);
        let err = validate_binary_bytes(&elf_bad, &contract)
            .expect_err("unverified indirect BR must fail");
        assert!(err.contains("unverified indirect branch `br x0`"), "err: {err}");
    }

    #[test]
    fn security_tamper_mutations_catch_wx_entry_traps_and_privileged_sysregs() {
        let contract = OrderingContract::verified_default();
        let clean = [INSN_STLR, INSN_LDAR, INSN_RET];

        // 1. W^X violation on Mach-O64 (`__TEXT` marked RWX = 0x7).
        let macho_wx = build_synthetic_macho64_ex(
            &clean,
            &[("_main", 0x1000)],
            [1u8; 16],
            b"sig",
            0x7, // RWX!
            0x7,
            None,
        );
        let err = validate_binary_bytes(&macho_wx, &contract)
            .expect_err("Mach-O W^X violation must fail");
        assert!(err.contains("Mach-O W^X violation"), "err: {err}");

        // 2. W^X violation on ELF64 (SHF_WRITE | SHF_EXECINSTR and PT_LOAD PF_W | PF_X).
        let elf_wx = build_synthetic_elf64_ex(
            &clean,
            &[("main", 0x1000, 12)],
            SHF_WRITE | SHF_EXECINSTR,
            PF_W | PF_X,
            0x1000,
        );
        let err =
            validate_binary_bytes(&elf_wx, &contract).expect_err("ELF64 W^X violation must fail");
        assert!(err.contains("ELF64 W^X violation"), "err: {err}");

        // 3. Corrupted Mach-O LC_MAIN entry point outside __TEXT,__text.
        let macho_bad_entry = build_synthetic_macho64_ex(
            &clean,
            &[("_main", 0x1000)],
            [1u8; 16],
            b"sig",
            0x5,
            0x5,
            Some(0xDEAD_0000),
        );
        let err = validate_binary_bytes(&macho_bad_entry, &contract)
            .expect_err("Mach-O out-of-bounds LC_MAIN must fail");
        assert!(err.contains("LC_MAIN entry point"), "err: {err}");

        // 4. Corrupted ELF64 e_entry outside .text.
        let elf_bad_entry = build_synthetic_elf64_ex(
            &clean,
            &[("main", 0x1000, 12)],
            SHF_EXECINSTR,
            PF_X | 0x4,
            0xDEAD_0000,
        );
        let err = validate_binary_bytes(&elf_bad_entry, &contract)
            .expect_err("ELF64 out-of-bounds e_entry must fail");
        assert!(err.contains("ELF64 e_entry"), "err: {err}");

        // 5. Injected forbidden opcodes: BRK, HLT, MRS/MSR outside TPIDR_EL0.
        let forbidden: &[(&str, u32, &str)] = &[
            ("injected brk #0", INSN_BRK_0, "forbidden trap instruction `brk"),
            ("injected hlt #0", INSN_HLT_0, "forbidden halt trap `hlt"),
            ("privileged mrs daif", INSN_MRS_DAIF, "unexpected system register read `mrs`"),
            ("privileged msr daif", INSN_MSR_DAIF, "forbidden system register write `msr`"),
        ];
        for &(label, word, expected_substr) in forbidden {
            let words = [INSN_STLR, word, INSN_RET];
            let elf = build_synthetic_elf64(&words, &[("main", 0x1000, 12)]);
            let elf_err = validate_binary_bytes(&elf, &contract)
                .expect_err(&format!("ELF64 `{label}` was not caught"));
            assert!(
                elf_err.contains(expected_substr),
                "unexpected ELF64 error for `{label}`: {elf_err}"
            );

            let macho = build_synthetic_macho64(&words, &[("_main", 0x1000)], [2u8; 16], b"sig");
            let macho_err = validate_binary_bytes(&macho, &contract)
                .expect_err(&format!("Mach-O64 `{label}` was not caught"));
            assert!(
                macho_err.contains(expected_substr),
                "unexpected Mach-O64 error for `{label}`: {macho_err}"
            );
        }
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

    #[test]
    fn automatic_ir_expectation_extraction_validates_and_catches_atomic_frame_branch_tampers() {
        let ir = r#"
; ModuleID = 'verdict'
define internal void @inlined_private_helper() {
entry:
  ret void
}

define dso_local void @worker_entry(ptr %p) {
entry:
  %v = load atomic i64, ptr %p acquire, align 8
  call void @helper_publish(ptr %p, i64 %v)
  call void @llvm.lifetime.end.p0(i64 8, ptr %p)
  fence seq_cst
  ret void
}

define void @"helper_publish"(ptr %p, i64 %v) {
entry:
  store atomic i64 %v, ptr %p release, align 8
  %old = atomicrmw add ptr %p, i64 1 acq_rel, align 8
  ret void
}
"#;

        let expectations = extract_mir_expectations_from_ir(ir);
        assert_eq!(expectations.len(), 2, "internal helper should be skipped");
        assert_eq!(expectations[0].symbol, "worker_entry");
        assert_eq!(expectations[0].min_acquire_loads, 1);
        assert_eq!(expectations[0].min_dmb_ish, 1);
        assert_eq!(expectations[0].expected_call_targets, vec!["helper_publish"]);
        assert_eq!(expectations[0].frame, FrameExpectation::MustReturn);

        assert_eq!(expectations[1].symbol, "helper_publish");
        assert_eq!(expectations[1].min_release_stores, 1);
        assert_eq!(expectations[1].min_rmw_acq_rel, 1);
        assert_eq!(expectations[1].frame, FrameExpectation::MustReturn);

        let bl_to_helper = encode_bl(0x101c - 0x100c);
        let words = [
            INSN_STP_FRAME,
            INSN_MOV_FP_SP,
            INSN_LDAR,
            bl_to_helper,
            INSN_DMB_ISH,
            INSN_LDP_FRAME,
            INSN_RET,
            INSN_STLR,
            INSN_LDADDAL,
            INSN_RET,
        ];
        let contract = OrderingContract::verified_default();

        let elf = build_synthetic_elf64(
            &words,
            &[("worker_entry", 0x1000, 28), ("helper_publish", 0x101c, 12)],
        );
        let macho = build_synthetic_macho64(
            &words,
            &[("_worker_entry", 0x1000), ("_helper_publish", 0x101c)],
            [0xAA; 16],
            b"sig-v1",
        );

        let elf_res = validate_verdict_with_ir(&elf, Some(&elf), Some(ir), &contract)
            .expect("valid ELF64 binary with auto-extracted IR expectations must pass");
        assert_eq!(elf_res.report.symbol_checks.len(), 2);
        assert!(elf_res.report.symbol_checks.iter().all(|s| s.ok));
        assert_eq!(elf_res.relink_deterministic(), Some(true));

        let macho_relink = build_synthetic_macho64(
            &words,
            &[("_worker_entry", 0x1000), ("_helper_publish", 0x101c)],
            [0xBB; 16],
            b"sig-v2",
        );
        let macho_res =
            validate_verdict_with_ir(&macho, Some(&macho_relink), Some(ir), &contract)
                .expect("valid Mach-O64 binary with relink must pass");
        assert_eq!(macho_res.relink_deterministic(), Some(true));
        assert_eq!(
            macho_res.relink.as_ref().unwrap().normalized_sha256,
            deterministic_relink_digest(&macho, &macho_relink).unwrap()
        );

        // Tamper 1 (atomic): downgrade `ldar` -> `ldr` in worker_entry.
        let mut tamper_atomic = words;
        tamper_atomic[2] = INSN_LDR;
        let bin = build_synthetic_elf64(
            &tamper_atomic,
            &[("worker_entry", 0x1000, 28), ("helper_publish", 0x101c, 12)],
        );
        let err = validate_mir_against_binary(&bin, &contract, &expectations)
            .expect_err("downgraded ldar must fail");
        assert!(err.contains("acquire loads"), "err: {err}");

        // Tamper 2 (frame/return): erase `ret` in helper_publish.
        let mut tamper_ret = words;
        tamper_ret[9] = INSN_ADD_IMM;
        let bin = build_synthetic_elf64(
            &tamper_ret,
            &[("worker_entry", 0x1000, 28), ("helper_publish", 0x101c, 12)],
        );
        let err = validate_mir_against_binary(&bin, &contract, &expectations)
            .expect_err("missing ret must fail");
        assert!(err.contains("missing required `ret`"), "err: {err}");

        // Tamper 3 (branch/call): replace `bl helper_publish` with `nop`.
        let mut tamper_branch = words;
        tamper_branch[3] = INSN_NOP;
        let bin = build_synthetic_elf64(
            &tamper_branch,
            &[("worker_entry", 0x1000, 28), ("helper_publish", 0x101c, 12)],
        );
        let err = validate_mir_against_binary(&bin, &contract, &expectations)
            .expect_err("erased bl call must fail");
        assert!(
            err.contains("missing expected `bl` call target `helper_publish`"),
            "err: {err}"
        );
    }

    #[test]
    fn deterministic_relink_digest_handles_elf_and_macho_and_rejects_single_word_mutation() {
        let words = [INSN_STP_FRAME, INSN_STLR, INSN_LDAR, INSN_LDP_FRAME, INSN_RET];
        let elf_a = build_synthetic_elf64(&words, &[("main", 0x1000, 20)]);
        let elf_b = build_synthetic_elf64(&words, &[("main", 0x1000, 20)]);
        let elf_digest =
            deterministic_relink_digest(&elf_a, &elf_b).expect("identical ELF64 must pass");
        assert_eq!(elf_digest.len(), 64);

        let mut mutated_words = words;
        mutated_words[1] = INSN_NOP;
        let elf_mut = build_synthetic_elf64(&mutated_words, &[("main", 0x1000, 20)]);
        let err = deterministic_relink_digest(&elf_a, &elf_mut)
            .expect_err("single mutated word in ELF64 must fail relink check");
        assert!(err.contains("byte offset 0x4"), "err: {err}");

        let macho_a =
            build_synthetic_macho64(&words, &[("_main", 0x1000)], [0x12; 16], b"adhoc-01");
        let macho_b =
            build_synthetic_macho64(&words, &[("_main", 0x1000)], [0x34; 16], b"adhoc-02");
        let macho_digest = deterministic_relink_digest(&macho_a, &macho_b)
            .expect("Mach-O64 differing only in UUID/signature must pass");
        assert_eq!(macho_digest.len(), 64);

        let macho_mut = build_synthetic_macho64(
            &mutated_words,
            &[("_main", 0x1000)],
            [0x12; 16],
            b"adhoc-01",
        );
        let err = deterministic_relink_digest(&macho_a, &macho_mut)
            .expect_err("single mutated word in Mach-O64 must fail relink check");
        assert!(err.contains("byte offset 0x4"), "err: {err}");
    }

    #[test]
    fn cli_validate_arm64_with_mir_expectations_relink_and_receipt() {
        let dir = std::env::temp_dir().join(format!(
            "danger-arm64-cli-test-{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();

        let words = [INSN_STP_FRAME, INSN_STLR, INSN_LDAR, INSN_DMB_ISH, INSN_LDP_FRAME, INSN_RET];
        let bin_a = build_synthetic_macho64(&words, &[("_kernel", 0x1000)], [0x01; 16], b"sigA");
        let bin_b = build_synthetic_macho64(&words, &[("_kernel", 0x1000)], [0x02; 16], b"sigB");
        let json_exp = r#"{"symbols":[{"symbol":"kernel","min_acquire_loads":1,"min_release_stores":1,"min_dmb_ish":1,"frame":"balanced_frame_and_return","forbid_relaxed_ops":true}]}"#;

        let path_a = dir.join("kernel");
        let path_b = dir.join("kernel.relink");
        let path_exp = dir.join("kernel.exp.json");
        let path_receipt = dir.join("kernel.receipt.json");
        std::fs::write(&path_a, &bin_a).unwrap();
        std::fs::write(&path_b, &bin_b).unwrap();
        std::fs::write(&path_exp, json_exp).unwrap();

        let code = run(&[
            path_a.as_os_str().to_os_string(),
            OsString::from("--relink-check"),
            path_b.as_os_str().to_os_string(),
            OsString::from("--mir-expectations"),
            path_exp.as_os_str().to_os_string(),
            OsString::from("--receipt"),
            path_receipt.as_os_str().to_os_string(),
            OsString::from("--json"),
        ])
        .expect("validate-arm64 CLI should succeed");
        assert_eq!(code, ExitCode::SUCCESS);

        // Receipt must verify cleanly and embed arm64_validate_digest + relink_deterministic.
        crate::cli::receipt::verify_receipt(&path_receipt, None)
            .expect("emitted arm64-validate receipt must verify");
        let raw = std::fs::read_to_string(&path_receipt).unwrap();
        let parsed = crate::cargo::json::Json::parse(&raw).unwrap();
        assert_eq!(parsed.get("arm64_validate_digest").text().len(), 64);
        assert_eq!(
            parsed.get("relink_deterministic"),
            &crate::cargo::json::Json::Bool(true)
        );

        // Companion .ll / .relink auto-discovery via validate_verdict_output.
        let ir_path = dir.join("kernel.ll");
        std::fs::write(
            &ir_path,
            "define void @kernel(ptr %p) {\n  store atomic i64 1, ptr %p release, align 8\n  %v = load atomic i64, ptr %p acquire, align 8\n  fence seq_cst\n  ret void\n}\n",
        )
        .unwrap();
        let auto = validate_verdict_output(&bin_a, &path_a, false)
            .expect("validate_verdict_output should auto-load .ll and .relink");
        assert_eq!(auto.report.symbol_checks.len(), 1);
        assert_eq!(auto.relink_deterministic(), Some(true));

        let _ = std::fs::remove_dir_all(&dir);
    }
}
