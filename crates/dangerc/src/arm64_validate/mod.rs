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


mod binary;
mod decode;
mod expectations;
#[cfg(test)]
mod tests;

pub use self::binary::{normalize_binary_for_relink, BinaryFormat};
pub use self::decode::{decode_word, BarrierDomain, DecodedInsn, SYSREG_TPIDR_EL0};
use self::decode::SYSREG_FPCR;
#[cfg(test)]
use self::decode::LseOp;
pub use self::expectations::{
    extract_mir_expectations_from_file, extract_mir_expectations_from_ir, FrameExpectation,
    MirSymbolExpectation, OrderingContract, RuntimeAllowedInsn, RuntimeInsnJustification,
    SymbolValidationSummary,
};

use self::binary::{
    addr_in_sections, page_size, parse_binary, ranges_overlap_pages, read_u32_le, symbol_at,
    symbol_matches_name, symbols_at, ParsedBinary, TextSection,
};
#[cfg(test)]
use self::binary::{
    CPU_TYPE_ARM64, ELFCLASS64, ELFDATA2LSB, ELF_MAGIC, EM_AARCH64, LC_CODE_SIGNATURE,
    LC_DYLD_CHAINED_FIXUPS, LC_MAIN, LC_SEGMENT_64, LC_SYMTAB, LC_UNIXTHREAD, LC_UUID, MH_MAGIC_64,
    PF_W, PF_X, PT_GNU_STACK, PT_LOAD, SHF_EXECINSTR, SHF_WRITE, SHT_SYMTAB,
    S_ATTR_PURE_INSTRUCTIONS,
};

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


#[derive(Clone, Debug, PartialEq, Eq)]
pub struct JustifiedRuntimeSite {
    pub vaddr: u64,
    pub word: u32,
    pub symbol: String,
    pub instruction: String,
    pub reason: String,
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
    pub justified_runtime: Vec<JustifiedRuntimeSite>,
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
        let justified_json: Vec<String> = self
            .justified_runtime
            .iter()
            .map(|j| {
                format!(
                    "{{\"vaddr\":{},\"word\":{},\"symbol\":{},\"instruction\":{},\"reason\":{}}}",
                    quoted(&format!("{:#x}", j.vaddr)),
                    quoted(&format!("{:#010x}", j.word)),
                    quoted(&j.symbol),
                    quoted(&j.instruction),
                    quoted(&j.reason),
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
            "{{\"schema\":{},\"status\":{},\"verdict_digest\":{},\"format\":{},\"wx_ok\":{},\"entry_point\":{},\"text_bytes\":{},\"instructions\":{},\"text_sha256\":{},\"counts\":{{\"ldar\":{},\"ldapr\":{},\"stlr\":{},\"ldaxr\":{},\"stlxr\":{},\"ldxr\":{},\"stxr\":{},\"rmw_acq_rel\":{},\"rmw_weak\":{},\"cas_acq_rel\":{},\"cas_weak\":{},\"dmb_ish\":{},\"dmb_ishld\":{},\"dmb_sy\":{},\"dsb\":{},\"isb\":{},\"svc\":{},\"branch\":{},\"call\":{},\"indirect_call\":{},\"indirect_branch\":{},\"ret\":{},\"cond_branch\":{},\"frame_stp\":{},\"frame_ldp\":{},\"adr\":{},\"add_sub\":{},\"brk\":{},\"hlt\":{},\"sysreg_tpidr_el0\":{},\"sysreg_other\":{},\"nop\":{}}},\"symbols\":[{}],\"justified_runtime\":[{}],\"violations\":[{}]{relink_json}}}",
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
            self.counts.ldxr,
            self.counts.stxr,
            self.counts.rmw_acq_rel,
            self.counts.rmw_weak,
            self.counts.cas_acq_rel,
            self.counts.cas_weak,
            self.counts.dmb_ish,
            self.counts.dmb_ishld,
            self.counts.dmb_sy,
            self.counts.dsb,
            self.counts.isb,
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
            self.counts.nop,
            symbols_json.join(","),
            justified_json.join(","),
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

const BARRIER_MSG: &[u8] =
    b"fatal runtime error: the panic reached a function that it can't unwind through, aborting\n";

fn overlaps_ro_or_text(parsed: &ParsedBinary, addr: u64, span: u64) -> bool {
    let in_text = parsed.sections.iter().any(|sec| {
        binary::ranges_overlap(addr, span, sec.vaddr, sec.bytes.len() as u64)
    });
    let in_ro = parsed.ro_segments.iter().any(|seg| {
        binary::ranges_overlap(addr, span, seg.vaddr, seg.bytes.len() as u64)
    });
    in_text || in_ro
}

fn ro_or_text_bytes_at(parsed: &ParsedBinary, vaddr: u64, len: usize) -> Option<&[u8]> {
    let page = page_size(parsed.format);
    if parsed
        .writable_ranges
        .iter()
        .any(|&(ws, wl)| ranges_overlap_pages(vaddr, len as u64, ws, wl, page))
    {
        return None;
    }
    for seg in &parsed.ro_segments {
        let end = seg.vaddr.checked_add(seg.bytes.len() as u64)?;
        if vaddr >= seg.vaddr && vaddr < end {
            let off = (vaddr - seg.vaddr) as usize;
            let avail = seg.bytes.len().checked_sub(off)?;
            if avail >= len {
                return Some(&seg.bytes[off..off + len]);
            }
        }
    }
    for sec in &parsed.sections {
        let end = sec.vaddr.checked_add(sec.bytes.len() as u64)?;
        if vaddr >= sec.vaddr && vaddr < end {
            let off = (vaddr - sec.vaddr) as usize;
            let avail = sec.bytes.len().checked_sub(off)?;
            if avail >= len {
                return Some(&sec.bytes[off..off + len]);
            }
        }
    }
    None
}

fn insn_writes_gpr(word: u32, reg: u8) -> bool {
    if reg >= 31 {
        return false;
    }
    let r = reg as u32;
    let rd = word & 0x1F;
    let rn = (word >> 5) & 0x1F;
    let rt2 = (word >> 10) & 0x1F;
    let rs = (word >> 16) & 0x1F;
    match decode_word(word) {
        DecodedInsn::AddSubImm { rd: d, .. }
        | DecodedInsn::AddSubReg { rd: d, .. }
        | DecodedInsn::Adr { rd: d, .. }
        | DecodedInsn::Mrs { rt: d, .. } => d == reg,
        DecodedInsn::Ldp { rt, rt2, rn, .. } => {
            let writeback = matches!((word >> 23) & 0x7, 1 | 3);
            rt == reg || rt2 == reg || (writeback && rn < 31 && rn == reg)
        }
        DecodedInsn::Stp { rn, .. } => {
            let writeback = matches!((word >> 23) & 0x7, 1 | 3);
            writeback && rn < 31 && rn == reg
        }
        DecodedInsn::PlainLoad => {
            let is_ldnp = ((word >> 26) & 0xF) == 0xA;
            let writeback = (word & 0x3F20_0400) == 0x3800_0400;
            rd == r || (is_ldnp && rt2 == r) || (writeback && rn == r)
        }
        DecodedInsn::PlainStore => {
            let writeback = (word & 0x3F20_0400) == 0x3800_0400;
            writeback && rn == r
        }
        DecodedInsn::FpLoad | DecodedInsn::FpStore => {
            let pair_wb = ((word >> 26) & 0xF) == 0xB && matches!((word >> 23) & 0x7, 1 | 3);
            let single_wb = (word & 0x3F20_0400) == 0x3C00_0400;
            let neon_wb = (word & 0xBF80_0000) == 0x0C80_0000 || (word & 0xBF80_0000) == 0x0D80_0000;
            (pair_wb || single_wb || neon_wb) && rn == r
        }
        DecodedInsn::Ldar | DecodedInsn::Ldlar | DecodedInsn::Ldapr | DecodedInsn::LseRmw { .. } => {
            rd == r
        }
        DecodedInsn::Ldaxr | DecodedInsn::Ldxr => {
            let is_pair = (word & 0xBFFF_0000) == 0x887F_0000;
            rd == r || (is_pair && rt2 == r)
        }
        DecodedInsn::Cas { .. } => {
            let is_pair = (word & 0xBFA0_7C00) == 0x0820_7C00;
            rs == r || (is_pair && rs < 30 && rs + 1 == r)
        }
        DecodedInsn::Stxr | DecodedInsn::Stlxr => rs == r,
        DecodedInsn::Bl { .. } | DecodedInsn::Blr { .. } => reg == 30,
        DecodedInsn::B { .. }
        | DecodedInsn::Br { .. }
        | DecodedInsn::Ret { .. }
        | DecodedInsn::Cbz { .. }
        | DecodedInsn::Tbz { .. }
        | DecodedInsn::BCond { .. }
        | DecodedInsn::BcCond { .. }
        | DecodedInsn::Dmb(_)
        | DecodedInsn::Dsb(_)
        | DecodedInsn::Isb
        | DecodedInsn::Svc(_)
        | DecodedInsn::Brk(_)
        | DecodedInsn::Hlt(_)
        | DecodedInsn::Msr { .. }
        | DecodedInsn::Stlr
        | DecodedInsn::Stllr
        | DecodedInsn::Nop => false,
        DecodedInsn::Privileged(_) => true,
        DecodedInsn::Other => {
            if (word & 0xFFFF_0000) == 0x0000_0000 {
                return false;
            }
            if (word & 0xFFFF_F01F) == 0xD503_201F {
                let crm_op2 = (word >> 5) & 0x7F;
                return if matches!(crm_op2, 0x08 | 0x0A | 0x0C | 0x0E) {
                    reg == 17
                } else if matches!(crm_op2, 0x07 | 0x18..=0x1F) {
                    reg == 30
                } else {
                    false
                };
            }
            if (word & 0xFFFF_F0FF) == 0xD503_305F {
                return false;
            }
            if (word & 0xFF00_0000) == 0xD800_0000
                || (word & 0xFFC0_0000) == 0xF980_0000
                || (word & 0xFFE0_0C00) == 0xF8A0_0800
                || (word & 0xFFE0_0C00) == 0xF880_0000
            {
                return false;
            }
            if (word & 0x1C00_0000) == 0x1000_0000 {
                return rd == r;
            }
            if (word & 0x0E00_0000) == 0x0A00_0000 {
                if (word & 0x1FE0_0400) == 0x1A40_0000 {
                    return false;
                }
                return rd == r;
            }
            if (word & 0x0E00_0000) == 0x0E00_0000 {
                if ((word & 0x7F20_0000) == 0x1E00_0000 && ((word >> 16) & 0x7) <= 1)
                    || ((word & 0x7F20_FC00) == 0x1E20_0000
                        && !matches!((word >> 16) & 0x7, 2 | 3 | 7))
                    || (word & 0xBFE0_FC00) == 0x0E00_3C00
                    || (word & 0xBFE0_FC00) == 0x0E00_2C00
                {
                    return rd == r;
                }
                return false;
            }
            true
        }
    }
}

fn decode_load_scalar_value(size: u32, opc: u32, slice: &[u8]) -> Option<i64> {
    match (size, opc) {
        (3, 1) => Some(u64::from_le_bytes(slice.get(0..8)?.try_into().ok()?) as i64),
        (2, 1) => Some(u32::from_le_bytes(slice.get(0..4)?.try_into().ok()?) as i64),
        (2, 2) => Some(i32::from_le_bytes(slice.get(0..4)?.try_into().ok()?) as i64),
        (1, 1) => Some(u16::from_le_bytes(slice.get(0..2)?.try_into().ok()?) as i64),
        (1, 2 | 3) => Some(i16::from_le_bytes(slice.get(0..2)?.try_into().ok()?) as i64),
        (0, 1) => Some(*slice.first()? as i64),
        (0, 2 | 3) => Some(*slice.first()? as i8 as i64),
        _ => None,
    }
}

fn apply_add_sub_reg_transform(word: u32, val: i64) -> Option<i64> {
    let is_extended = (word & 0x1FE0_0000) == 0x0B20_0000;
    if is_extended {
        let option = (word >> 13) & 0x7;
        let shift = (word >> 10) & 0x7;
        if shift > 4 {
            return None;
        }
        let ext = match option {
            0 => (val as u8) as u64 as i128,
            1 => (val as u16) as u64 as i128,
            2 => (val as u32) as u64 as i128,
            3 => val as u64 as i128,
            4 => (val as i8) as i128,
            5 => (val as i16) as i128,
            6 => (val as i32) as i128,
            _ => val as i128,
        };
        let shifted = ext.checked_shl(shift)?;
        i64::try_from(shifted).ok()
    } else {
        let shift_type = (word >> 22) & 0x3;
        let imm6 = (word >> 10) & 0x3F;
        let uval = val as u64;
        let res = match shift_type {
            0 => uval.wrapping_shl(imm6) as i64,
            1 => uval.wrapping_shr(imm6) as i64,
            2 => val.wrapping_shr(imm6),
            _ => return None,
        };
        Some(res)
    }
}

/// Matches a local ADR/ADRP-derived switch-table jump with exact offset/bounds dataflow.
fn br_matches_switch_table(
    parsed: &ParsedBinary,
    section: &TextSection,
    idx: usize,
    rn: u8,
) -> Option<Vec<u64>> {
    if rn >= 31 {
        return None;
    }
    let cur_vaddr = section.vaddr + (idx as u64) * 4;
    let cur_sym = symbol_at(&parsed.symbols, cur_vaddr);
    let lookback_start = idx.saturating_sub(16);
    let mut base_addrs: [Option<(u64, u64)>; 31] = [None; 31];
    let mut loaded_off: [Option<Vec<i64>>; 31] = std::array::from_fn(|_| None);
    let mut target_sets: [Option<Vec<u64>>; 31] = std::array::from_fn(|_| None);
    let mut bounded_idx: [Option<(u64, bool)>; 31] = [None; 31];
    let mut zero_ext_32: u32 = 0;
    let mut pending_cmp: Option<(u8, u64, bool)> = None;
    let reset = |ba: &mut [Option<(u64, u64)>; 31],
                 lo: &mut [Option<Vec<i64>>; 31],
                 ts: &mut [Option<Vec<u64>>; 31],
                 bi: &mut [Option<(u64, bool)>; 31],
                 ze: &mut u32,
                 pc: &mut Option<(u8, u64, bool)>| {
        *ba = [None; 31];
        for slot in lo.iter_mut() {
            *slot = None;
        }
        for slot in ts.iter_mut() {
            *slot = None;
        }
        *bi = [None; 31];
        *ze = 0;
        *pc = None;
    };
    let clear_reg = |r: usize,
                     ba: &mut [Option<(u64, u64)>; 31],
                     lo: &mut [Option<Vec<i64>>; 31],
                     ts: &mut [Option<Vec<u64>>; 31],
                     bi: &mut [Option<(u64, bool)>; 31],
                     ze: &mut u32| {
        if r < 31 {
            ba[r] = None;
            lo[r] = None;
            ts[r] = None;
            bi[r] = None;
            *ze &= !(1u32 << r);
        }
    };
    for prev_idx in lookback_start..idx {
        let prev_vaddr = section.vaddr + (prev_idx as u64) * 4;
        if symbol_at(&parsed.symbols, prev_vaddr) != cur_sym {
            reset(
                &mut base_addrs,
                &mut loaded_off,
                &mut target_sets,
                &mut bounded_idx,
                &mut zero_ext_32,
                &mut pending_cmp,
            );
            continue;
        }
        let Some(prev_word) = read_text_word(section, prev_idx) else {
            reset(
                &mut base_addrs,
                &mut loaded_off,
                &mut target_sets,
                &mut bounded_idx,
                &mut zero_ext_32,
                &mut pending_cmp,
            );
            continue;
        };
        match decode_word(prev_word) {
            DecodedInsn::Adr { rd, is_page, offset } => {
                pending_cmp = None;
                if rd < 31 {
                    clear_reg(
                        rd as usize,
                        &mut base_addrs,
                        &mut loaded_off,
                        &mut target_sets,
                        &mut bounded_idx,
                        &mut zero_ext_32,
                    );
                    let origin = if is_page { prev_vaddr & !0xFFF } else { prev_vaddr };
                    let target = u64::try_from((origin as i128).saturating_add(offset as i128)).ok();
                    let span = if is_page { 0x1000u64 } else { 1u64 };
                    base_addrs[rd as usize] = target.and_then(|addr| {
                        overlaps_ro_or_text(parsed, addr, span).then_some((addr, span))
                    });
                }
            }
            DecodedInsn::AddSubImm {
                rd: 31,
                rn: src,
                is_sub: true,
                set_flags: true,
                is_64,
            } => {
                let sh = ((prev_word >> 22) & 1) != 0;
                let imm12 = ((prev_word >> 10) & 0xFFF) as u64;
                let delta = if sh { imm12 << 12 } else { imm12 };
                let is_64_bounded = is_64 || (src < 31 && (zero_ext_32 & (1u32 << src)) != 0);
                pending_cmp = (src < 31).then_some((src, delta, is_64_bounded));
            }
            DecodedInsn::BCond { cond, offset } => {
                let exits_past_br =
                    branch_target_vaddr(prev_vaddr, offset).is_some_and(|t| t > cur_vaddr);
                if let Some((src, imm, is_64_bounded)) = pending_cmp.take() {
                    if exits_past_br && cond == 8 {
                        if let Some(m) = imm.checked_add(1) {
                            bounded_idx[src as usize] = Some((m, is_64_bounded));
                        }
                    } else if exits_past_br && cond == 2 {
                        bounded_idx[src as usize] = Some((imm, is_64_bounded));
                    } else {
                        reset(
                            &mut base_addrs,
                            &mut loaded_off,
                            &mut target_sets,
                            &mut bounded_idx,
                            &mut zero_ext_32,
                            &mut pending_cmp,
                        );
                    }
                } else {
                    reset(
                        &mut base_addrs,
                        &mut loaded_off,
                        &mut target_sets,
                        &mut bounded_idx,
                        &mut zero_ext_32,
                        &mut pending_cmp,
                    );
                }
            }
            DecodedInsn::AddSubImm {
                rd,
                rn: src,
                is_sub: false,
                set_flags: false,
                is_64: true,
            } => {
                pending_cmp = None;
                if rd < 31 {
                    let sh = ((prev_word >> 22) & 1) != 0;
                    let imm12 = ((prev_word >> 10) & 0xFFF) as u64;
                    let delta = if sh { imm12 << 12 } else { imm12 };
                    let next_base = if src < 31 {
                        base_addrs[src as usize]
                            .and_then(|(b, _)| b.checked_add(delta))
                            .filter(|&addr| overlaps_ro_or_text(parsed, addr, 1))
                            .map(|addr| (addr, 1))
                    } else {
                        None
                    };
                    clear_reg(
                        rd as usize,
                        &mut base_addrs,
                        &mut loaded_off,
                        &mut target_sets,
                        &mut bounded_idx,
                        &mut zero_ext_32,
                    );
                    base_addrs[rd as usize] = next_base;
                }
            }
            DecodedInsn::PlainLoad => {
                pending_cmp = None;
                let rt = (prev_word & 0x1F) as usize;
                let base = ((prev_word >> 5) & 0x1F) as usize;
                let writeback = (prev_word & 0x3F20_0400) == 0x3800_0400;
                let base_addr = (base < 31)
                    .then_some(base_addrs[base])
                    .flatten()
                    .map(|(b, _)| b);
                if writeback && base < 31 {
                    clear_reg(
                        base,
                        &mut base_addrs,
                        &mut loaded_off,
                        &mut target_sets,
                        &mut bounded_idx,
                        &mut zero_ext_32,
                    );
                }
                if rt < 31 {
                    clear_reg(
                        rt,
                        &mut base_addrs,
                        &mut loaded_off,
                        &mut target_sets,
                        &mut bounded_idx,
                        &mut zero_ext_32,
                    );
                    if let Some(baddr) = base_addr {
                        if (prev_word & 0x3F00_0000) == 0x3900_0000 {
                            let size = (prev_word >> 30) & 0x3;
                            let opc = (prev_word >> 22) & 0x3;
                            let imm12 = ((prev_word >> 10) & 0xFFF) as u64;
                            let uimm = imm12 << size;
                            let load_bytes = 1usize << size;
                            if (size == 2 && opc == 1)
                                || (size == 1 && opc == 1)
                                || (size == 0 && opc == 1)
                            {
                                zero_ext_32 |= 1u32 << rt;
                            }
                            if let Some(eff_addr) = baddr.checked_add(uimm) {
                                if let Some(slot) = ro_or_text_bytes_at(parsed, eff_addr, load_bytes)
                                {
                                    if size == 3 && opc == 1 {
                                        let tgt = u64::from_le_bytes(slot.try_into().unwrap());
                                        if tgt % 4 == 0 && addr_in_sections(&parsed.sections, tgt) {
                                            target_sets[rt] = Some(vec![tgt]);
                                        }
                                    } else if let Some(val) =
                                        decode_load_scalar_value(size, opc, slot)
                                    {
                                        loaded_off[rt] = Some(vec![val]);
                                    }
                                }
                            }
                        } else if (prev_word & 0x3F20_0C00) == 0x3820_0800 {
                            let size = (prev_word >> 30) & 0x3;
                            let opc = (prev_word >> 22) & 0x3;
                            let idx_reg = ((prev_word >> 16) & 0x1F) as usize;
                            let option = (prev_word >> 13) & 0x7;
                            let s_bit = ((prev_word >> 12) & 1) != 0;
                            if (size == 2 && opc == 1)
                                || (size == 1 && opc == 1)
                                || (size == 0 && opc == 1)
                            {
                                zero_ext_32 |= 1u32 << rt;
                            }
                            if idx_reg < 31 && (option == 2 || option == 3) {
                                if let Some((max_entries, is_64_bounded)) =
                                    bounded_idx[idx_reg].filter(|&(m, _)| (1..=4096).contains(&m))
                                {
                                    let idx_ok = option == 2 || is_64_bounded;
                                    if idx_ok {
                                        let elem_bytes = 1u64 << size;
                                        let stride = if s_bit { elem_bytes } else { 1 };
                                        if let Some(table_bytes) = max_entries
                                            .checked_sub(1)
                                            .and_then(|m| m.checked_mul(stride))
                                            .and_then(|d| d.checked_add(elem_bytes))
                                        {
                                            if let Some(tbl) = ro_or_text_bytes_at(
                                                parsed,
                                                baddr,
                                                table_bytes as usize,
                                            ) {
                                                if size == 3 && opc == 1 {
                                                    let mut targets =
                                                        Vec::with_capacity(max_entries as usize);
                                                    let mut all_valid = true;
                                                    for k in 0..max_entries {
                                                        let off = (k * stride) as usize;
                                                        let Some(sl) = tbl.get(off..off + 8) else {
                                                            all_valid = false;
                                                            break;
                                                        };
                                                        let tgt = u64::from_le_bytes(
                                                            sl.try_into().unwrap(),
                                                        );
                                                        if tgt % 4 != 0
                                                            || !addr_in_sections(
                                                                &parsed.sections,
                                                                tgt,
                                                            )
                                                        {
                                                            all_valid = false;
                                                            break;
                                                        }
                                                        targets.push(tgt);
                                                    }
                                                    if all_valid && !targets.is_empty() {
                                                        target_sets[rt] = Some(targets);
                                                    }
                                                } else {
                                                    let mut offs =
                                                        Vec::with_capacity(max_entries as usize);
                                                    let mut all_ok = true;
                                                    for k in 0..max_entries {
                                                        let off = (k * stride) as usize;
                                                        let Some(sl) = tbl
                                                            .get(off..off + elem_bytes as usize)
                                                        else {
                                                            all_ok = false;
                                                            break;
                                                        };
                                                        if let Some(v) =
                                                            decode_load_scalar_value(size, opc, sl)
                                                        {
                                                            offs.push(v);
                                                        } else {
                                                            all_ok = false;
                                                            break;
                                                        }
                                                    }
                                                    if all_ok && !offs.is_empty() {
                                                        loaded_off[rt] = Some(offs);
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
            DecodedInsn::AddSubReg {
                rd,
                rn: a,
                rm: b,
                is_sub: false,
                set_flags: false,
                is_64: true,
            } => {
                pending_cmp = None;
                if rd < 31 {
                    let a_base = (a < 31).then_some(base_addrs[a as usize]).flatten();
                    let b_base = (b < 31).then_some(base_addrs[b as usize]).flatten();
                    let a_offs = (a < 31).then_some(&loaded_off[a as usize]).and_then(|o| o.as_ref()).cloned();
                    let b_offs = (b < 31).then_some(&loaded_off[b as usize]).and_then(|o| o.as_ref()).cloned();
                    let is_identity_rm = {
                        let is_ext = (prev_word & 0x1FE0_0000) == 0x0B20_0000;
                        if is_ext {
                            ((prev_word >> 13) & 0x7) == 3 && ((prev_word >> 10) & 0x7) == 0
                        } else {
                            ((prev_word >> 22) & 0x3) == 0 && ((prev_word >> 10) & 0x3F) == 0
                        }
                    };
                    let computed = if let (Some((baddr, _)), Some(offs)) = (a_base, b_offs) {
                        let mut tgts = Vec::with_capacity(offs.len());
                        let mut ok = !offs.is_empty();
                        for v in offs {
                            let Some(delta) = apply_add_sub_reg_transform(prev_word, v) else {
                                ok = false;
                                break;
                            };
                            let Ok(tgt) = u64::try_from((baddr as i128).saturating_add(delta as i128)) else {
                                ok = false;
                                break;
                            };
                            if tgt % 4 != 0 || !addr_in_sections(&parsed.sections, tgt) {
                                ok = false;
                                break;
                            }
                            tgts.push(tgt);
                        }
                        ok.then_some(tgts)
                    } else if let (Some((baddr, _)), Some(offs)) = (b_base, a_offs) {
                        if !is_identity_rm {
                            None
                        } else {
                            let mut tgts = Vec::with_capacity(offs.len());
                            let mut ok = !offs.is_empty();
                            for v in offs {
                                let Ok(tgt) = u64::try_from((baddr as i128).saturating_add(v as i128)) else {
                                    ok = false;
                                    break;
                                };
                                if tgt % 4 != 0 || !addr_in_sections(&parsed.sections, tgt) {
                                    ok = false;
                                    break;
                                }
                                tgts.push(tgt);
                            }
                            ok.then_some(tgts)
                        }
                    } else {
                        None
                    };
                    clear_reg(
                        rd as usize,
                        &mut base_addrs,
                        &mut loaded_off,
                        &mut target_sets,
                        &mut bounded_idx,
                        &mut zero_ext_32,
                    );
                    target_sets[rd as usize] = computed;
                }
            }
            DecodedInsn::Nop => {}
            DecodedInsn::B { .. }
            | DecodedInsn::Bl { .. }
            | DecodedInsn::Blr { .. }
            | DecodedInsn::Br { .. }
            | DecodedInsn::Ret { .. }
            | DecodedInsn::Cbz { .. }
            | DecodedInsn::Tbz { .. }
            | DecodedInsn::BcCond { .. }
            | DecodedInsn::Svc(_)
            | DecodedInsn::Brk(_)
            | DecodedInsn::Hlt(_)
            | DecodedInsn::Privileged(_) => {
                reset(
                    &mut base_addrs,
                    &mut loaded_off,
                    &mut target_sets,
                    &mut bounded_idx,
                    &mut zero_ext_32,
                    &mut pending_cmp,
                );
            }
            _ => {
                pending_cmp = None;
                let rd = (prev_word & 0x1F) as usize;
                let rm = ((prev_word >> 16) & 0x1F) as usize;
                let rn_reg = ((prev_word >> 5) & 0x1F) as usize;
                let is_mov_w = (prev_word & 0xFFE0_FFE0) == 0x2A00_03E0;
                let is_mov_x = (prev_word & 0xFFE0_FFE0) == 0xAA00_03E0;
                let is_uxtw = (prev_word & 0xFFFF_FC00) == 0xD340_7C00;
                if is_mov_w || is_uxtw {
                    let src = if is_mov_w { rm } else { rn_reg };
                    let prev_bound = (src < 31).then_some(bounded_idx[src]).flatten().map(|(m, _)| (m, true));
                    let is_32_write = (prev_word >> 31) == 0 || is_uxtw;
                    clear_reg(
                        rd,
                        &mut base_addrs,
                        &mut loaded_off,
                        &mut target_sets,
                        &mut bounded_idx,
                        &mut zero_ext_32,
                    );
                    if rd < 31 {
                        if is_32_write {
                            zero_ext_32 |= 1u32 << rd;
                        }
                        if prev_bound.is_some() {
                            bounded_idx[rd] = prev_bound;
                        }
                    }
                } else if is_mov_x {
                    let prev_base = (rm < 31).then_some(base_addrs[rm]).flatten();
                    let prev_off = (rm < 31).then_some(&loaded_off[rm]).and_then(|o| o.as_ref()).cloned();
                    let prev_tgt = (rm < 31).then_some(&target_sets[rm]).and_then(|o| o.as_ref()).cloned();
                    let prev_bound = (rm < 31).then_some(bounded_idx[rm]).flatten();
                    let prev_ze = rm < 31 && (zero_ext_32 & (1u32 << rm)) != 0;
                    clear_reg(
                        rd,
                        &mut base_addrs,
                        &mut loaded_off,
                        &mut target_sets,
                        &mut bounded_idx,
                        &mut zero_ext_32,
                    );
                    if rd < 31 {
                        base_addrs[rd] = prev_base;
                        loaded_off[rd] = prev_off;
                        target_sets[rd] = prev_tgt;
                        bounded_idx[rd] = prev_bound;
                        if prev_ze {
                            zero_ext_32 |= 1u32 << rd;
                        }
                    }
                } else {
                    for r in 0..31u8 {
                        if insn_writes_gpr(prev_word, r) {
                            clear_reg(
                                r as usize,
                                &mut base_addrs,
                                &mut loaded_off,
                                &mut target_sets,
                                &mut bounded_idx,
                                &mut zero_ext_32,
                            );
                        }
                    }
                    let is_32_add_sub = matches!(
                        decode_word(prev_word),
                        DecodedInsn::AddSubImm { is_64: false, rd: d, .. }
                        | DecodedInsn::AddSubReg { is_64: false, rd: d, .. } if d < 31
                    );
                    let is_32_dp = matches!(prev_word & 0x9F80_0000, 0x1280_0000 | 0x1200_0000 | 0x1300_0000 | 0x1380_0000)
                        || (prev_word & 0x8E00_0000) == 0x0A00_0000;
                    if rd < 31 && (is_32_add_sub || is_32_dp) {
                        zero_ext_32 |= 1u32 << rd;
                    }
                }
            }
        }
    }
    target_sets[rn as usize].clone()
}

fn is_rattle_pie_base_init(
    parsed: &ParsedBinary,
    section: &TextSection,
    idx: usize,
) -> bool {
    let starts = [idx, idx.wrapping_sub(3)];
    for start in starts {
        if start > idx || start + 3 >= section.bytes.len() / 4 {
            continue;
        }
        let (Some(w0), Some(w1), Some(w2), Some(w3)) = (
            read_text_word(section, start),
            read_text_word(section, start + 1),
            read_text_word(section, start + 2),
            read_text_word(section, start + 3),
        ) else {
            continue;
        };
        if let DecodedInsn::Adr {
            rd: 27,
            is_page: false,
            offset,
        } = decode_word(w0)
        {
            if (w1 & 0xFFE0_001F) == 0xD280_0009
                && (w2 & 0xFFE0_001F) == 0xF2A0_0009
                && w3 == 0xCB09_037B
            {
                let lo = ((w1 >> 5) & 0xFFFF) as u64;
                let hi = ((w2 >> 5) & 0xFFFF) as u64;
                let marker_off = (hi << 16) | lo;
                let vaddr_w0 = section.vaddr.saturating_add((start as u64) * 4);
                let computed = (vaddr_w0 as i128)
                    .saturating_add(offset as i128)
                    .saturating_sub(marker_off as i128);
                if computed == parsed.image_base as i128 {
                    return true;
                }
            }
        }
    }
    false
}

fn is_rattle_epilogue_ldp_x27(
    parsed: &ParsedBinary,
    section: &TextSection,
    idx: usize,
    word: u32,
) -> bool {
    let DecodedInsn::Ldp { rt, rt2, rn, .. } = decode_word(word) else {
        return false;
    };
    if !((rt == 27 || rt2 == 27) && (rn == 31 || rn == 29)) {
        return false;
    }
    let nwords = section.bytes.len() / 4;
    let cur_sym = symbol_at(&parsed.symbols, section.vaddr + (idx as u64) * 4);
    let mut ended_in_ret = false;
    let max_end = nwords.min(idx + 11);
    for wi in (idx + 1)..max_end {
        if symbol_at(&parsed.symbols, section.vaddr + (wi as u64) * 4) != cur_sym {
            return false;
        }
        let Some(w) = read_text_word(section, wi) else {
            return false;
        };
        match decode_word(w) {
            DecodedInsn::Ret { rn: 30 } => {
                ended_in_ret = true;
                break;
            }
            DecodedInsn::Ldp { .. }
            | DecodedInsn::PlainLoad
            | DecodedInsn::AddSubImm { .. } => {}
            _ => return false,
        }
    }
    if !ended_in_ret {
        return false;
    }
    let matching_stp = word ^ 0x0040_0000;
    let scan_start = idx.saturating_sub(512);
    for wi in (scan_start..idx).rev() {
        if symbol_at(&parsed.symbols, section.vaddr + (wi as u64) * 4) != cur_sym {
            break;
        }
        if read_text_word(section, wi) == Some(matching_stp) {
            return true;
        }
    }
    false
}

fn is_rattle_trampoline_x27_load(section: &TextSection, idx: usize, word: u32) -> bool {
    let matches_window = |before: &[u32], after: &[u32]| -> bool {
        if idx < before.len() {
            return false;
        }
        for (i, &exp) in before.iter().enumerate() {
            if read_text_word(section, idx - before.len() + i) != Some(exp) {
                return false;
            }
        }
        for (i, &exp) in after.iter().enumerate() {
            if read_text_word(section, idx + 1 + i) != Some(exp) {
                return false;
            }
        }
        true
    };
    match word {
        // macOS runtime.rt:496: ldr x27, [x19, #16]
        0xF940_0A7B => matches_window(
            &[0xAA00_03F3],
            &[0xF940_0E7A, 0xF940_1274, 0xF940_1675],
        ),
        // Linux static linux_runtime.rt:521: ldr x27, [sp, #16]
        0xF940_0BFB => matches_window(
            &[0xF940_03F3, 0xF940_07E0],
            &[
                0xF940_0FFA,
                0xF940_13F4,
                0xF940_17F5,
                0xF940_1BF6,
                0xF940_1FF7,
                0x9101_03FF,
                0xD280_001D,
                0xD280_001E,
            ],
        ),
        // Linux dynamic linux_runtime.rt:1628: ldr x27, [x0, #16]
        0xF940_081B => matches_window(
            &[0xF940_0013, 0xF940_0414],
            &[0xF940_0C1A, 0xF940_1015, 0xF940_1416, 0xF940_1817],
        ),
        _ => false,
    }
}

fn bytes_to_padded_le_words(bytes: &[u8]) -> Vec<u32> {
    let mut out = Vec::with_capacity(bytes.len().div_ceil(4));
    for chunk in bytes.chunks(4) {
        let mut buf = [0u8; 4];
        buf[..chunk.len()].copy_from_slice(chunk);
        out.push(u32::from_le_bytes(buf));
    }
    out
}

fn collect_rattle_embedded_msg_ranges(parsed: &ParsedBinary) -> Vec<(usize, u64, u64)> {
    const OUT_OF_STACK: &[u8] = b"the program ran out of stack. Look for recursion that does not end, or do the work in a thread with a larger `stack_size`\n";
    const OUT_OF_MEMORY: &[u8] = b"the program ran out of memory, or used a type that is too large\n";
    const INDEX_OUT_OF_BOUNDS: &[u8] = b"index out of bounds\n";
    const OVERFLOW_HEAD: [u32; 12] = [
        0xEB1C_013F,
        0x5400_0102,
        0x9100_03EA,
        0xCB09_014A,
        0xD360_FD4A,
        0xB500_008A,
        0x1000_0121,
        0xD280_0F42,
        0x1400_0003,
        0x1000_04A1,
        0xD280_0802,
        0xD280_0040,
    ];
    const OVERFLOW_TAIL_LINUX: [u32; 3] = [0xD280_0808, 0xD400_0001, 0xD420_0040];
    const OVERFLOW_TAIL_MACOS: [u32; 3] = [0xD280_0090, 0xD400_1001, 0xD420_0040];
    const OOB_HEAD: [u32; 3] = [0x1000_00C1, 0xD280_0282, 0xD280_0040];
    const OOB_TAIL_LINUX: [u32; 3] = [0xD280_0808, 0xD400_0001, 0x0000_0000];
    const OOB_TAIL_MACOS: [u32; 3] = [0xD280_0090, 0xD400_1001, 0x0000_0000];

    let mut overflow_payload = bytes_to_padded_le_words(OUT_OF_STACK);
    overflow_payload.extend(bytes_to_padded_le_words(OUT_OF_MEMORY));
    let oob_payload = bytes_to_padded_le_words(INDEX_OUT_OF_BOUNDS);

    let matches_stub = |section: &TextSection,
                        start: usize,
                        head: &[u32],
                        tails: &[&[u32]],
                        payload: &[u32]|
     -> bool {
        let total = head.len() + tails[0].len() + payload.len();
        let nwords = section.bytes.len() / 4;
        if start + total > nwords {
            return false;
        }
        let cur_sym = symbol_at(&parsed.symbols, section.vaddr + (start as u64) * 4);
        for (i, &exp) in head.iter().enumerate() {
            if read_text_word(section, start + i) != Some(exp) {
                return false;
            }
        }
        let tail_start = start + head.len();
        let tail_ok = tails.iter().any(|tail| {
            tail.iter()
                .enumerate()
                .all(|(i, &exp)| read_text_word(section, tail_start + i) == Some(exp))
        });
        if !tail_ok {
            return false;
        }
        let payload_start = tail_start + tails[0].len();
        for (i, &exp) in payload.iter().enumerate() {
            if read_text_word(section, payload_start + i) != Some(exp) {
                return false;
            }
        }
        for wi in start..(start + total) {
            if symbol_at(&parsed.symbols, section.vaddr + (wi as u64) * 4) != cur_sym {
                return false;
            }
        }
        true
    };

    let mut ranges = Vec::new();
    for (sec_idx, section) in parsed.sections.iter().enumerate() {
        let nwords = section.bytes.len() / 4;
        let mut idx = 0usize;
        while idx < nwords {
            if matches_stub(
                section,
                idx,
                &OVERFLOW_HEAD,
                &[&OVERFLOW_TAIL_LINUX, &OVERFLOW_TAIL_MACOS],
                &overflow_payload,
            ) {
                let data_start =
                    section.vaddr + ((idx + OVERFLOW_HEAD.len() + OVERFLOW_TAIL_LINUX.len()) as u64) * 4;
                let data_end = data_start + (overflow_payload.len() as u64) * 4;
                ranges.push((sec_idx, data_start, data_end));
                idx += OVERFLOW_HEAD.len() + OVERFLOW_TAIL_LINUX.len() + overflow_payload.len();
                continue;
            }
            if matches_stub(
                section,
                idx,
                &OOB_HEAD,
                &[&OOB_TAIL_LINUX, &OOB_TAIL_MACOS],
                &oob_payload,
            ) {
                let data_start =
                    section.vaddr + ((idx + OOB_HEAD.len() + OOB_TAIL_LINUX.len()) as u64) * 4;
                let data_end = data_start + (oob_payload.len() as u64) * 4;
                ranges.push((sec_idx, data_start, data_end));
                idx += OOB_HEAD.len() + OOB_TAIL_LINUX.len() + oob_payload.len();
                continue;
            }
            idx += 1;
        }
    }
    ranges
}

fn in_embedded_msg_range(ranges: &[(usize, u64, u64)], sec_idx: usize, vaddr: u64) -> bool {
    ranges
        .iter()
        .any(|&(s, start, end)| s == sec_idx && vaddr >= start && vaddr < end)
}

fn verify_rattle_x27_invariant(
    parsed: &ParsedBinary,
    embedded_msg_ranges: &[(usize, u64, u64)],
) -> Option<Violation> {
    for (sec_idx, section) in parsed.sections.iter().enumerate() {
        let nwords = section.bytes.len() / 4;
        for idx in 0..nwords {
            let vaddr = section.vaddr + (idx as u64) * 4;
            if in_embedded_msg_range(embedded_msg_ranges, sec_idx, vaddr) {
                continue;
            }
            let Some(word) = read_text_word(section, idx) else {
                continue;
            };
            if !insn_writes_gpr(word, 27) {
                continue;
            }
            if is_rattle_pie_base_init(parsed, section, idx)
                || is_rattle_epilogue_ldp_x27(parsed, section, idx, word)
                || is_rattle_trampoline_x27_load(section, idx, word)
            {
                continue;
            }
            return Some(Violation {
                vaddr,
                word,
                symbol: symbol_at(&parsed.symbols, vaddr).map(str::to_owned),
                reason: "instruction writes Rattle base register `x27` outside verified PIE-init/epilogue/trampoline patterns".into(),
            });
        }
    }
    None
}

fn br_matches_rattle_long_jump(
    parsed: &ParsedBinary,
    section: &TextSection,
    idx: usize,
    rn: u8,
) -> Option<u64> {
    if rn != 16 || idx < 3 || !parsed.image_base.is_multiple_of(4) || !section.vaddr.is_multiple_of(4) {
        return None;
    }
    let cur_sym = symbol_at(&parsed.symbols, section.vaddr + (idx as u64) * 4);
    for wi in (idx - 3)..=idx {
        if symbol_at(&parsed.symbols, section.vaddr + (wi as u64) * 4) != cur_sym {
            return None;
        }
    }
    let (Some(w0), Some(w1), Some(w2)) = (
        read_text_word(section, idx - 3),
        read_text_word(section, idx - 2),
        read_text_word(section, idx - 1),
    ) else {
        return None;
    };
    if (w0 & 0xFFE0_001F) != 0xD280_0010
        || (w1 & 0xFFE0_001F) != 0xF2A0_0010
        || w2 != 0x8B10_0370
    {
        return None;
    }
    let lo = ((w0 >> 5) & 0xFFFF) as u64;
    let hi = ((w1 >> 5) & 0xFFFF) as u64;
    let off = (hi << 16) | lo;
    if !off.is_multiple_of(4) {
        return None;
    }
    let target = parsed.image_base.checked_add(off)?;
    addr_in_sections(&parsed.sections, target).then_some(target)
}

const RATTLE_LINUX_SET_FTZ_WORDS: [u32; 9] = [
    0xD53B_4409, // mrs x9, fpcr
    0xD2A0_200B, // movz x11, #0x100, lsl #16
    0xB400_0060, // cbz x0, +12
    0xAA0B_012A, // orr x10, x9, x11
    0x1400_0002, // b +8
    0x8A2B_012A, // bic x10, x9, x11
    0xD51B_440A, // msr fpcr, x10
    0xAA09_03E0, // mov x0, x9
    0xD65F_03C0, // ret
];

fn matches_rattle_linux_set_ftz(section: &TextSection, start_idx: usize) -> bool {
    RATTLE_LINUX_SET_FTZ_WORDS
        .iter()
        .enumerate()
        .all(|(i, &expected)| read_text_word(section, start_idx + i) == Some(expected))
}

const LOOKUP_TAIL: [u32; 19] = [
    0xD280_000B, // movz x11, #0
    0xEB0A_017F, // cmp x11, x10
    0x5400_01E2, // b.hs miss (+60)
    0x8B0A_016C, // add x12, x11, x10
    0xD341_FD8C, // lsr x12, x12, #1
    0xD37C_ED8D, // lsl x13, x12, #4
    0x8B0D_012D, // add x13, x9, x13
    0xB940_01AE, // ldr w14, [x13]
    0xEB00_01DF, // cmp x14, x0
    0x5400_0083, // b.lo go_right (+16)
    0x5400_00A8, // b.hi go_left (+20)
    0xAA0D_03E0, // mov x0, x13
    0xD65F_03C0, // ret
    0x9100_058B, // add x11, x12, #1
    0x17FF_FFF3, // b loop_top (-52)
    0xAA0C_03EA, // mov x10, x12
    0x17FF_FFF1, // b loop_top (-60)
    0xD280_0000, // movz x0, #0
    0xD65F_03C0, // ret
];

const PHASE2_STEP_WORDS: [u32; 44] = [
    0xF940_0809, 0xB400_0529, 0xB940_082A, 0xD340_1D4B, 0xD348_3D4C, 0xB400_006B, 0xA97E_B92D, 0xA901_B80D,
    0xF100_097F, 0x5400_0069, 0xA97D_B92D, 0xA902_B80D, 0xF100_117F, 0x5400_0069, 0xA97C_B92D, 0xA903_B80D,
    0xF100_1D7F, 0x5400_0061, 0xF85C_012D, 0xF900_240D, 0xB400_006C, 0xA97B_392D, 0xA905_380D, 0xF100_099F,
    0x5400_0069, 0xA97A_392D, 0xA906_380D, 0xF100_119F, 0x5400_0069, 0xA979_392D, 0xA907_380D, 0xF100_199F,
    0x5400_0069, 0xA978_392D, 0xA908_380D, 0xA940_392D, 0x9100_412F, 0xF900_000E, 0xF900_040F, 0xF900_080D,
    0xD280_0020, 0xD65F_03C0, 0xD280_0000, 0xD65F_03C0,
];

fn verify_barrier_abort_at(parsed: &ParsedBinary, abort_vaddr: u64) -> Option<u64> {
    let w0 = read_vaddr_word(&parsed.sections, abort_vaddr)?;
    let target = if let DecodedInsn::B { offset } = decode_word(w0) {
        branch_target_vaddr(abort_vaddr, offset)?
    } else if (w0 & 0xFFE0_001F) == 0xD280_0010 {
        let w1 = read_vaddr_word(&parsed.sections, abort_vaddr.checked_add(4)?)?;
        let w2 = read_vaddr_word(&parsed.sections, abort_vaddr.checked_add(8)?)?;
        let w3 = read_vaddr_word(&parsed.sections, abort_vaddr.checked_add(12)?)?;
        if (w1 & 0xFFE0_001F) != 0xF2A0_0010 || w2 != 0x8B10_0370 || w3 != 0xD61F_0200 {
            return None;
        }
        let lo = ((w0 >> 5) & 0xFFFF) as u64;
        let hi = ((w1 >> 5) & 0xFFFF) as u64;
        let off = (hi << 16) | lo;
        if !off.is_multiple_of(4) {
            return None;
        }
        parsed.image_base.checked_add(off)?
    } else {
        abort_vaddr
    };
    if target % 4 != 0 {
        return None;
    }
    let tw0 = read_vaddr_word(&parsed.sections, target)?;
    if tw0 == 0x0000_0000 {
        return Some(target);
    }
    let (tw1, tw2, tw3, tw4, tw5, tw6, tw7) = (
        read_vaddr_word(&parsed.sections, target.checked_add(4)?)?,
        read_vaddr_word(&parsed.sections, target.checked_add(8)?)?,
        read_vaddr_word(&parsed.sections, target.checked_add(12)?)?,
        read_vaddr_word(&parsed.sections, target.checked_add(16)?)?,
        read_vaddr_word(&parsed.sections, target.checked_add(20)?)?,
        read_vaddr_word(&parsed.sections, target.checked_add(24)?)?,
        read_vaddr_word(&parsed.sections, target.checked_add(28)?)?,
    );
    let linux_svc = tw5 == 0xD280_0808 && tw6 == 0xD400_0001;
    let macos_svc = tw5 == 0xD280_0090 && tw6 == 0xD400_1001;
    if tw0 != 0xD280_0040
        || (tw1 & 0xFFE0_001F) != 0xD280_0001
        || (tw2 & 0xFFE0_001F) != 0xF2A0_0001
        || tw3 != 0x8B01_0361
        || tw4 != 0xD280_0B22
        || !(linux_svc || macos_svc)
        || tw7 != 0x0000_0000
    {
        return None;
    }
    let msg_off = ((((tw2 >> 5) & 0xFFFF) as u64) << 16) | (((tw1 >> 5) & 0xFFFF) as u64);
    let msg_vaddr = parsed.image_base.checked_add(msg_off)?;
    let msg = ro_slice_at(parsed, msg_vaddr, BARRIER_MSG.len())?;
    if &msg[..BARRIER_MSG.len()] != BARRIER_MSG {
        return None;
    }
    Some(target)
}

const PHASE2_TAKE_PAD: [u32; 16] = [
    0xB940_068A, // ldr w10, [x20, #4]
    0xB400_01EA, // cbz x10, +60
    0x8B0A_0370, // add x16, x27, x10
    0xAA13_03F1, // mov x17, x19
    0x6D45_2628, // ldp d8, d9, [x17, #80]
    0x6D46_2E2A, // ldp d10, d11, [x17, #96]
    0x6D47_362C, // ldp d12, d13, [x17, #112]
    0x6D48_3E2E, // ldp d14, d15, [x17, #128]
    0xA941_D233, // ldp x19, x20, [x17, #24]
    0xA942_DA35, // ldp x21, x22, [x17, #40]
    0xA943_E237, // ldp x23, x24, [x17, #56]
    0xF940_2639, // ldr x25, [x17, #72]
    0xF940_0A3D, // ldr x29, [x17, #16]
    0xF940_0629, // ldr x9, [x17, #8]
    0x9100_013F, // mov sp, x9
    0xD61F_0200, // br x16
];

fn branch_target_vaddr(vaddr: u64, offset: i32) -> Option<u64> {
    u64::try_from((vaddr as i128).checked_add(offset as i128)?).ok()
}

fn decode_rattle_call_before(
    parsed: &ParsedBinary,
    section: &TextSection,
    end_idx: usize,
) -> Option<(usize, u64)> {
    if end_idx >= 4 {
        let s = end_idx - 4;
        if let (Some(w0), Some(w1), Some(w2), Some(w3)) = (
            read_text_word(section, s),
            read_text_word(section, s + 1),
            read_text_word(section, s + 2),
            read_text_word(section, s + 3),
        ) {
            if (w0 & 0xFFE0_001F) == 0xD280_0010
                && (w1 & 0xFFE0_001F) == 0xF2A0_0010
                && w2 == 0x8B10_0370
                && w3 == 0xD63F_0200
            {
                let lo = ((w0 >> 5) & 0xFFFF) as u64;
                let hi = ((w1 >> 5) & 0xFFFF) as u64;
                let off = (hi << 16) | lo;
                if off.is_multiple_of(4) {
                    let target = parsed.image_base.checked_add(off)?;
                    if addr_in_sections(&parsed.sections, target) {
                        return Some((s, target));
                    }
                }
            }
        }
    }
    if end_idx >= 1 {
        let s = end_idx - 1;
        let call_word = read_text_word(section, s)?;
        if let DecodedInsn::Bl { offset } = decode_word(call_word) {
            let call_vaddr = section.vaddr.checked_add((s as u64).checked_mul(4)?)?;
            let target = branch_target_vaddr(call_vaddr, offset)?;
            if target % 4 == 0 && addr_in_sections(&parsed.sections, target) {
                return Some((s, target));
            }
        }
    }
    None
}

fn read_text_word(section: &TextSection, idx: usize) -> Option<u32> {
    let off = idx.checked_mul(4)?;
    read_u32_le(&section.bytes, off).ok()
}

fn read_vaddr_word(sections: &[TextSection], vaddr: u64) -> Option<u32> {
    for section in sections {
        let end = section.vaddr.checked_add(section.bytes.len() as u64)?;
        if vaddr >= section.vaddr && vaddr.checked_add(4)? <= end {
            let off = (vaddr - section.vaddr) as usize;
            return read_u32_le(&section.bytes, off).ok();
        }
    }
    None
}

fn ro_slice_at(parsed: &ParsedBinary, vaddr: u64, min_len: usize) -> Option<&[u8]> {
    let page = page_size(parsed.format);
    for seg in &parsed.ro_segments {
        let end = seg.vaddr.checked_add(seg.bytes.len() as u64)?;
        if vaddr >= seg.vaddr && vaddr < end {
            let off = (vaddr - seg.vaddr) as usize;
            let avail = seg.bytes.len().checked_sub(off)?;
            if avail < min_len {
                return None;
            }
            if parsed
                .writable_ranges
                .iter()
                .any(|&(ws, wl)| ranges_overlap_pages(vaddr, min_len as u64, ws, wl, page))
            {
                return None;
            }
            return Some(&seg.bytes[off..]);
        }
    }
    None
}

fn verify_rattle_unwind_phase2(
    parsed: &ParsedBinary,
    section: &TextSection,
    idx: usize,
    rn: u8,
) -> Result<Option<Vec<u64>>, String> {
    if rn != 16 || idx < 15 || !parsed.image_base.is_multiple_of(4) || !section.vaddr.is_multiple_of(4) {
        return Ok(None);
    }
    let cur_sym = symbol_at(&parsed.symbols, section.vaddr + (idx as u64) * 4);
    let seq_start = idx - 15;
    for (offset, &expected) in PHASE2_TAKE_PAD.iter().enumerate() {
        let wi = seq_start + offset;
        if symbol_at(&parsed.symbols, section.vaddr + (wi as u64) * 4) != cur_sym {
            return Ok(None);
        }
        if read_text_word(section, wi) != Some(expected) {
            return Ok(None);
        }
    }
    let Some(take_pad_vaddr) = section.vaddr.checked_add((seq_start as u64) * 4) else {
        return Err("Rattle unwind phase-2 landing-pad address overflow".into());
    };
    let Some(abort_vaddr) = section.vaddr.checked_add(((seq_start + 16) as u64) * 4) else {
        return Err("Rattle unwind phase-2 abort label address overflow".into());
    };
    if seq_start < 18 {
        return Err("Rattle unwind phase-2 landing-pad transfer is missing its verified loop preamble".into());
    }
    let b_loop_idx = seq_start - 1;
    let cbz_step_idx = seq_start - 2;
    let (Some(b_loop_word), Some(cbz_step_word)) = (
        read_text_word(section, b_loop_idx),
        read_text_word(section, cbz_step_idx),
    ) else {
        return Err("Rattle unwind phase-2 loop branch is truncated".into());
    };
    let cbz_step_vaddr = section.vaddr.checked_add((cbz_step_idx as u64) * 4).ok_or("overflow")?;
    if !matches!(
        decode_word(cbz_step_word),
        DecodedInsn::Cbz {
            rt: 0,
            non_zero: false,
            offset
        } if branch_target_vaddr(cbz_step_vaddr, offset) == Some(abort_vaddr)
    ) {
        return Err("Rattle unwind phase-2 step cbz does not target abort label".into());
    }
    let Some((step_call_start, step_target)) = decode_rattle_call_before(parsed, section, cbz_step_idx) else {
        return Err("Rattle unwind phase-2 is missing a verified call to RT_UNWIND_STEP".into());
    };
    for (si, &expected) in PHASE2_STEP_WORDS.iter().enumerate() {
        let addr = step_target
            .checked_add((si as u64) * 4)
            .ok_or("Rattle unwind step address overflow")?;
        if read_vaddr_word(&parsed.sections, addr) != Some(expected) {
            return Err(format!(
                "Rattle unwind step routine at {step_target:#x} diverges from expected RT_UNWIND_STEP at word {si}"
            ));
        }
    }
    let Some(abort_stub_vaddr) = verify_barrier_abort_at(parsed, abort_vaddr) else {
        return Err(format!(
            "Rattle unwind phase-2 abort target at {abort_vaddr:#x} does not match emit_barrier_abort or UDF"
        ));
    };
    if step_call_start < 14 {
        return Err("Rattle unwind phase-2 dispatch sequence is truncated".into());
    }
    let d_start = step_call_start - 12;
    let d_cbz_vaddr = section.vaddr.checked_add((d_start as u64) * 4).ok_or("overflow")?;
    let d_eq1_vaddr = section.vaddr.checked_add(((d_start + 5) as u64) * 4).ok_or("overflow")?;
    let d_eq2_vaddr = section.vaddr.checked_add(((d_start + 7) as u64) * 4).ok_or("overflow")?;
    let d_eq3_vaddr = section.vaddr.checked_add(((d_start + 9) as u64) * 4).ok_or("overflow")?;
    let dispatch_ok = matches!(
        read_text_word(section, d_start).map(decode_word),
        Some(DecodedInsn::Cbz { rt: 0, non_zero: false, offset })
            if branch_target_vaddr(d_cbz_vaddr, offset) == Some(abort_vaddr)
    ) && read_text_word(section, d_start + 1) == Some(0xAA00_03F4)
        && read_text_word(section, d_start + 2) == Some(0xB940_0A89)
        && read_text_word(section, d_start + 3) == Some(0xD350_5D29)
        && read_text_word(section, d_start + 4) == Some(0xF100_053F)
        && matches!(
            read_text_word(section, d_start + 5).map(decode_word),
            Some(DecodedInsn::BCond { cond: 0, offset })
                if branch_target_vaddr(d_eq1_vaddr, offset) == Some(take_pad_vaddr)
        )
        && read_text_word(section, d_start + 6) == Some(0xF100_093F)
        && matches!(
            read_text_word(section, d_start + 7).map(decode_word),
            Some(DecodedInsn::BCond { cond: 0, offset })
                if branch_target_vaddr(d_eq2_vaddr, offset) == Some(take_pad_vaddr)
        )
        && read_text_word(section, d_start + 8) == Some(0xF100_0D3F)
        && matches!(
            read_text_word(section, d_start + 9).map(decode_word),
            Some(DecodedInsn::BCond { cond: 0, offset })
                if branch_target_vaddr(d_eq3_vaddr, offset) == Some(take_pad_vaddr)
        )
        && read_text_word(section, d_start + 10) == Some(0xAA13_03E0)
        && read_text_word(section, d_start + 11) == Some(0xAA14_03E1);
    if !dispatch_ok {
        return Err("Rattle unwind phase-2 action dispatch does not match expected sequence".into());
    }
    let Some((lookup_call_start, lookup_addr)) = decode_rattle_call_before(parsed, section, d_start) else {
        return Err("Rattle unwind phase-2 landing-pad transfer is missing its verified lookup call".into());
    };
    if lookup_call_start < 2 {
        return Err("Rattle unwind phase-2 loop preamble is truncated".into());
    }
    let loop_top_idx = lookup_call_start - 2;
    if read_text_word(section, loop_top_idx) != Some(0xF940_0260)
        || read_text_word(section, loop_top_idx + 1) != Some(0xCB1B_0000)
    {
        return Err("Rattle unwind phase-2 loop top does not match expected cursor PC load".into());
    }
    let loop_top_vaddr = section.vaddr.checked_add((loop_top_idx as u64) * 4).ok_or("overflow")?;
    let b_loop_vaddr = section.vaddr.checked_add((b_loop_idx as u64) * 4).ok_or("overflow")?;
    if !matches!(
        decode_word(b_loop_word),
        DecodedInsn::B { offset } if branch_target_vaddr(b_loop_vaddr, offset) == Some(loop_top_vaddr)
    ) {
        return Err("Rattle unwind phase-2 loop back-edge does not target loop top".into());
    }
    for wi in loop_top_idx..=idx {
        if symbol_at(&parsed.symbols, section.vaddr + (wi as u64) * 4) != cur_sym {
            return Err("Rattle unwind phase-2 spans across symbol boundaries".into());
        }
    }

    let (Some(l0), Some(l1), Some(l2), Some(l3), Some(l4), Some(l5)) = (
        read_vaddr_word(&parsed.sections, lookup_addr),
        read_vaddr_word(&parsed.sections, lookup_addr.wrapping_add(4)),
        read_vaddr_word(&parsed.sections, lookup_addr.wrapping_add(8)),
        read_vaddr_word(&parsed.sections, lookup_addr.wrapping_add(12)),
        read_vaddr_word(&parsed.sections, lookup_addr.wrapping_add(16)),
        read_vaddr_word(&parsed.sections, lookup_addr.wrapping_add(20)),
    ) else {
        return Err(format!(
            "Rattle unwind lookup routine at {lookup_addr:#x} is outside executable text"
        ));
    };
    if l0 != 0xD340_7C00
        || (l1 & 0xFFE0_001F) != 0xD280_0009
        || (l2 & 0xFFE0_001F) != 0xF2A0_0009
        || l3 != 0x8B09_0369
        || l4 != 0xB940_012A
        || l5 != 0x9100_4129
    {
        return Err(format!(
            "Rattle unwind lookup routine at {lookup_addr:#x} does not match expected RT_UNWIND_TABLES loader"
        ));
    }
    for (ti, &expected) in LOOKUP_TAIL.iter().enumerate() {
        let addr = lookup_addr
            .checked_add(((6 + ti) as u64) * 4)
            .ok_or("Rattle unwind lookup address overflow")?;
        if read_vaddr_word(&parsed.sections, addr) != Some(expected) {
            return Err(format!(
                "Rattle unwind lookup routine at {lookup_addr:#x} diverges from expected binary search at word {}",
                6 + ti
            ));
        }
    }
    let table_off = (((l2 >> 5) & 0xFFFF) as u64) << 16 | (((l1 >> 5) & 0xFFFF) as u64);
    let table_vaddr = parsed
        .image_base
        .checked_add(table_off)
        .ok_or("Rattle unwind table address overflow")?;
    let Some(header) = ro_slice_at(parsed, table_vaddr, 16) else {
        return Err("Rattle unwind table is missing or resides in a writable segment".into());
    };
    let count = read_u32_le(header, 0)? as usize;
    let h1 = read_u32_le(header, 4)?;
    let h2 = read_u32_le(header, 8)?;
    let h3 = read_u32_le(header, 12)?;
    if h1 != 0 || h2 != 0 || h3 != 0 {
        return Err("Rattle unwind table header has non-zero reserved fields".into());
    }
    let total_bytes = count
        .checked_mul(16)
        .and_then(|n| n.checked_add(16))
        .ok_or("Rattle unwind table entry count overflows")?;
    let Some(table) = ro_slice_at(parsed, table_vaddr, total_bytes) else {
        return Err(format!(
            "Rattle unwind table ({count} entries, {total_bytes} bytes) extends past read-only segment or overlaps writable memory"
        ));
    };
    let mut prev_ret = 0u32;
    let mut pad_targets = Vec::new();
    for i in 0..count {
        let base = 16 + i * 16;
        let call_ret_off = read_u32_le(table, base)?;
        let pad_off = read_u32_le(table, base + 4)?;
        let frame_meta = read_u32_le(table, base + 8)?;
        let reserved = read_u32_le(table, base + 12)?;
        if reserved != 0 {
            return Err(format!("Rattle unwind table entry {i} has non-zero reserved word"));
        }
        let call_ret_vaddr = parsed
            .image_base
            .checked_add(call_ret_off as u64)
            .ok_or("Rattle unwind table call_ret_off overflows")?;
        if call_ret_off % 4 != 0 || !addr_in_sections(&parsed.sections, call_ret_vaddr) {
            return Err(format!(
                "Rattle unwind table entry {i} has misaligned or out-of-bounds call_ret_off {call_ret_off:#x}"
            ));
        }
        let prev_call = call_ret_vaddr
            .checked_sub(4)
            .and_then(|a| read_vaddr_word(&parsed.sections, a))
            .map(decode_word);
        if !matches!(prev_call, Some(DecodedInsn::Bl { .. } | DecodedInsn::Blr { .. })) {
            return Err(format!(
                "Rattle unwind table entry {i} call_ret_off {call_ret_off:#x} does not follow a BL/BLR instruction"
            ));
        }
        if i > 0 && call_ret_off <= prev_ret {
            return Err(format!(
                "Rattle unwind table is not strictly sorted at entry {i} ({call_ret_off:#x} <= {prev_ret:#x})"
            ));
        }
        prev_ret = call_ret_off;
        let gpr_saved = frame_meta & 0xFF;
        let fp_saved = (frame_meta >> 8) & 0xFF;
        let action = (frame_meta >> 16) & 0xFF;
        if gpr_saved > 7 || fp_saved > 8 || action > 4 || (frame_meta >> 24) != 0 {
            return Err(format!(
                "Rattle unwind table entry {i} has invalid frame_meta {frame_meta:#010x}"
            ));
        }
        if matches!(action, 0 | 4) && pad_off != 0 {
            return Err(format!(
                "Rattle unwind table entry {i} with action {action} must have pad_off == 0 (got {pad_off:#x})"
            ));
        }
        if pad_off != 0 {
            let pad_vaddr = parsed
                .image_base
                .checked_add(pad_off as u64)
                .ok_or("Rattle unwind table pad_off overflows")?;
            if pad_off % 4 != 0 || !addr_in_sections(&parsed.sections, pad_vaddr) {
                return Err(format!(
                    "Rattle unwind table entry {i} has misaligned or out-of-bounds pad_off {pad_off:#x}"
                ));
            }
            let in_phase2 = pad_vaddr >= loop_top_vaddr.saturating_sub(4)
                && pad_vaddr < abort_vaddr.saturating_add(32);
            let in_abort_stub = pad_vaddr >= abort_stub_vaddr
                && pad_vaddr < abort_stub_vaddr.saturating_add(32);
            let in_lookup = pad_vaddr >= lookup_addr
                && pad_vaddr < lookup_addr.saturating_add(25 * 4);
            let in_step = pad_vaddr >= step_target
                && pad_vaddr < step_target.saturating_add((PHASE2_STEP_WORDS.len() as u64) * 4);
            if in_phase2 || in_abort_stub || in_lookup || in_step {
                return Err(format!(
                    "Rattle unwind table entry {i} targets inside emit_phase2 ({pad_vaddr:#x})"
                ));
            }
            pad_targets.push(pad_vaddr);
        } else if matches!(action, 1..=3) {
            return Err(format!(
                "Rattle unwind table entry {i} with action {action} is missing a landing pad"
            ));
        }
    }
    Ok(Some(pad_targets))
}

#[allow(clippy::too_many_arguments)]
fn compute_verdict_digest(
    format: BinaryFormat,
    text_sha256: &str,
    wx_ok: bool,
    entry_point: Option<u64>,
    counts: &OpcodeCounts,
    symbol_checks: &[SymbolValidationSummary],
    justified_runtime: &[JustifiedRuntimeSite],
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
    for j in justified_runtime {
        payload.push_str(&format!(
            "|rt:{:#x}:{:#x}:{}:{}",
            j.vaddr, j.word, j.symbol, j.instruction
        ));
    }
    for v in violations {
        payload.push_str(&format!("|viol:{:#x}:{:#x}:{}", v.vaddr, v.word, v.reason));
    }
    sha256_bytes(payload.as_bytes())
}

#[allow(clippy::too_many_arguments)]
fn check_runtime_justification(
    vaddr: u64,
    word: u32,
    covering_syms: &[&str],
    insn: RuntimeAllowedInsn,
    justifications: &[RuntimeInsnJustification],
    used_counts: &mut [usize],
    justified_runtime: &mut Vec<JustifiedRuntimeSite>,
    violations: &mut Vec<Violation>,
    default_reason: String,
) {
    let primary_sym = covering_syms.first().copied();
    if covering_syms.len() == 1 {
        let sym_name = covering_syms[0];
        if let Some((idx, entry)) = justifications
            .iter()
            .enumerate()
            .find(|(_, j)| j.insn == insn && symbol_matches_name(sym_name, &j.symbol))
        {
            used_counts[idx] += 1;
            if used_counts[idx] <= entry.max_count {
                justified_runtime.push(JustifiedRuntimeSite {
                    vaddr,
                    word,
                    symbol: sym_name.to_owned(),
                    instruction: insn.describe(),
                    reason: entry.reason.clone(),
                });
                return;
            }
            violations.push(Violation {
                vaddr,
                word,
                symbol: Some(sym_name.to_owned()),
                reason: format!(
                    "runtime justification exceeded in `{sym_name}`: observed {} occurrences of `{}`, max allowed is {}",
                    used_counts[idx],
                    insn.describe(),
                    entry.max_count,
                ),
            });
            return;
        }
    }
    violations.push(Violation {
        vaddr,
        word,
        symbol: primary_sym.map(str::to_owned),
        reason: default_reason,
    });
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
    let mut justified_runtime = Vec::new();
    let mut runtime_used = vec![0usize; contract.runtime_justifications.len()];
    let mut violations = Vec::new();
    let mut used_rattle_x27 = false;
    let mut set_ftz_mrs_used = 0usize;
    let mut set_ftz_msr_used = 0usize;
    let mut control_targets: Vec<u64> = Vec::new();
    if let Some(ep) = parsed.entry_point {
        control_targets.push(ep);
    }

    if !contract.runtime_justifications.is_empty() {
        for (i, sym) in parsed.symbols.iter().enumerate() {
            let is_rt = contract
                .runtime_justifications
                .iter()
                .any(|j| symbol_matches_name(&sym.name, &j.symbol));
            if !is_rt {
                continue;
            }
            for (j, other) in parsed.symbols.iter().enumerate() {
                if i == j {
                    continue;
                }
                if symbol_matches_name(&other.name, sym.name.strip_prefix('_').unwrap_or(&sym.name))
                {
                    if i < j {
                        violations.push(Violation {
                            vaddr: sym.start,
                            word: 0,
                            symbol: Some(sym.name.clone()),
                            reason: format!(
                                "duplicate runtime-justified symbol `{}` is forbidden",
                                sym.name
                            ),
                        });
                    }
                } else if sym.start < other.end && other.start < sym.end {
                    violations.push(Violation {
                        vaddr: sym.start,
                        word: 0,
                        symbol: Some(sym.name.clone()),
                        reason: format!(
                            "runtime-justified symbol `{}` overlaps symbol `{}`",
                            sym.name, other.name
                        ),
                    });
                }
            }
        }
    }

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

    let embedded_msg_ranges = if contract.allow_rattle_long_jump {
        collect_rattle_embedded_msg_ranges(&parsed)
    } else {
        Vec::new()
    };

    for (sec_idx, section) in parsed.sections.iter().enumerate() {
        if section.vaddr % 4 != 0 {
            return Err(format!(
                "executable section has unaligned virtual address {:#x} (not a multiple of 4)",
                section.vaddr
            ));
        }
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
            if in_embedded_msg_range(&embedded_msg_ranges, sec_idx, vaddr) {
                continue;
            }
            let covering_syms: Vec<&str> = symbols_at(&parsed.symbols, vaddr).collect();
            let sym = covering_syms.first().copied();
            let in_strict_sym = covering_syms.iter().any(|name| {
                contract
                    .strict_atomic_symbols
                    .iter()
                    .any(|pat| name.contains(pat))
            });
            let decoded = decode_word(word);

            match decoded {
                DecodedInsn::Ldar => counts.ldar += 1,
                DecodedInsn::Ldlar => {
                    counts.ldxr += 1;
                    if contract.forbid_relaxed_rmw || in_strict_sym {
                        violations.push(Violation {
                            vaddr,
                            word,
                            symbol: sym.map(str::to_owned),
                            reason: "limited-ordering-region load `ldlar` violates acquire-release ordering contract (expected `ldar`)".into(),
                        });
                    }
                }
                DecodedInsn::Ldapr => counts.ldapr += 1,
                DecodedInsn::Stlr => counts.stlr += 1,
                DecodedInsn::Stllr => {
                    counts.stxr += 1;
                    if contract.forbid_relaxed_rmw || in_strict_sym {
                        violations.push(Violation {
                            vaddr,
                            word,
                            symbol: sym.map(str::to_owned),
                            reason: "limited-ordering-region store `stllr` violates acquire-release ordering contract (expected `stlr`)".into(),
                        });
                    }
                }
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
                DecodedInsn::B { offset } => {
                    counts.branch += 1;
                    if let Some(t) = branch_target_vaddr(vaddr, offset) {
                        if t % 4 == 0 && addr_in_sections(&parsed.sections, t) {
                            control_targets.push(t);
                        } else {
                            violations.push(Violation {
                                vaddr,
                                word,
                                symbol: sym.map(str::to_owned),
                                reason: "direct branch `b` target escapes aligned executable sections".into(),
                            });
                        }
                    } else {
                        violations.push(Violation {
                            vaddr,
                            word,
                            symbol: sym.map(str::to_owned),
                            reason: "direct branch `b` target escapes aligned executable sections".into(),
                        });
                    }
                }
                DecodedInsn::Bl { offset } => {
                    counts.call += 1;
                    if let Some(t) = branch_target_vaddr(vaddr, offset) {
                        if t % 4 == 0 && addr_in_sections(&parsed.sections, t) {
                            control_targets.push(t);
                        } else {
                            violations.push(Violation {
                                vaddr,
                                word,
                                symbol: sym.map(str::to_owned),
                                reason: "direct call `bl` target escapes aligned executable sections".into(),
                            });
                        }
                    } else {
                        violations.push(Violation {
                            vaddr,
                            word,
                            symbol: sym.map(str::to_owned),
                            reason: "direct call `bl` target escapes aligned executable sections".into(),
                        });
                    }
                }
                DecodedInsn::Blr { .. } => counts.indirect_call += 1,
                DecodedInsn::Br { rn } => {
                    counts.indirect_branch += 1;
                    if contract.forbid_unverified_indirect_br {
                        match verify_rattle_unwind_phase2(&parsed, section, idx, rn) {
                            Ok(Some(pads)) => {
                                used_rattle_x27 = true;
                                control_targets.extend(pads);
                            }
                            Err(reason) => violations.push(Violation {
                                vaddr,
                                word,
                                symbol: sym.map(str::to_owned),
                                reason,
                            }),
                            Ok(None) => {
                                if contract.allow_rattle_long_jump {
                                    if let Some(target) =
                                        br_matches_rattle_long_jump(&parsed, section, idx, rn)
                                    {
                                        used_rattle_x27 = true;
                                        control_targets.push(target);
                                        continue;
                                    }
                                }
                                if let Some(targets) =
                                    br_matches_switch_table(&parsed, section, idx, rn)
                                {
                                    control_targets.extend(targets);
                                } else {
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
                        }
                    }
                }
                DecodedInsn::Ret { .. } => counts.ret += 1,
                DecodedInsn::Cbz { offset, .. }
                | DecodedInsn::Tbz { offset, .. }
                | DecodedInsn::BCond { offset, .. }
                | DecodedInsn::BcCond { offset, .. } => {
                    counts.cond_branch += 1;
                    if let Some(t) = branch_target_vaddr(vaddr, offset) {
                        if t % 4 == 0 && addr_in_sections(&parsed.sections, t) {
                            control_targets.push(t);
                        } else {
                            violations.push(Violation {
                                vaddr,
                                word,
                                symbol: sym.map(str::to_owned),
                                reason: "conditional branch target escapes aligned executable sections".into(),
                            });
                        }
                    } else {
                        violations.push(Violation {
                            vaddr,
                            word,
                            symbol: sym.map(str::to_owned),
                            reason: "conditional branch target escapes aligned executable sections".into(),
                        });
                    }
                }
                DecodedInsn::Stp { is_frame, .. } => {
                    if is_frame {
                        counts.frame_stp += 1;
                    } else if in_strict_sym {
                        violations.push(Violation {
                            vaddr,
                            word,
                            symbol: sym.map(str::to_owned),
                            reason: "plain non-frame `stp` inside verified atomic symbol (expected `stlr`)".into(),
                        });
                    }
                }
                DecodedInsn::Ldp { is_frame, .. } => {
                    if is_frame {
                        counts.frame_ldp += 1;
                    } else if in_strict_sym {
                        violations.push(Violation {
                            vaddr,
                            word,
                            symbol: sym.map(str::to_owned),
                            reason: "plain non-frame `ldp` inside verified atomic symbol (expected `ldar` or `ldapr`)".into(),
                        });
                    }
                }
                DecodedInsn::Adr { .. } => counts.adr += 1,
                DecodedInsn::AddSubImm { .. } | DecodedInsn::AddSubReg { .. } => {
                    counts.add_sub += 1;
                }
                DecodedInsn::Brk(imm) => {
                    counts.brk += 1;
                    if contract.forbid_traps {
                        check_runtime_justification(
                            vaddr,
                            word,
                            &covering_syms,
                            RuntimeAllowedInsn::Brk(imm),
                            &contract.runtime_justifications,
                            &mut runtime_used,
                            &mut justified_runtime,
                            &mut violations,
                            format!(
                                "forbidden trap instruction `brk #{imm:#x}` in verified executable text"
                            ),
                        );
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
                DecodedInsn::Mrs { sysreg, rt } => {
                    if sysreg == SYSREG_TPIDR_EL0 {
                        counts.sysreg_tpidr_el0 += 1;
                    } else {
                        counts.sysreg_other += 1;
                        if contract.forbid_privileged_sysregs {
                            if contract.allow_rattle_long_jump
                                && sysreg == SYSREG_FPCR
                                && rt == 9
                                && set_ftz_mrs_used == 0
                                && matches_rattle_linux_set_ftz(section, idx)
                            {
                                set_ftz_mrs_used = 1;
                                justified_runtime.push(JustifiedRuntimeSite {
                                    vaddr,
                                    word,
                                    symbol: "rattle_linux_set_flush_to_zero".into(),
                                    instruction: RuntimeAllowedInsn::MrsSysreg(SYSREG_FPCR)
                                        .describe(),
                                    reason: "exact 9-word Rattle Linux runtime set_flush_to_zero FPCR read".into(),
                                });
                            } else {
                                check_runtime_justification(
                                    vaddr,
                                    word,
                                    &covering_syms,
                                    RuntimeAllowedInsn::MrsSysreg(sysreg),
                                    &contract.runtime_justifications,
                                    &mut runtime_used,
                                    &mut justified_runtime,
                                    &mut violations,
                                    format!(
                                        "unexpected system register read `mrs` (sysreg={sysreg:#06x}, only TPIDR_EL0 is permitted)"
                                    ),
                                );
                            }
                        }
                    }
                }
                DecodedInsn::Msr { sysreg, rt } => {
                    counts.sysreg_other += 1;
                    if contract.forbid_privileged_sysregs {
                        if contract.allow_rattle_long_jump
                            && sysreg == SYSREG_FPCR
                            && rt == 10
                            && idx >= 6
                            && set_ftz_msr_used == 0
                            && matches_rattle_linux_set_ftz(section, idx - 6)
                        {
                            set_ftz_msr_used = 1;
                            justified_runtime.push(JustifiedRuntimeSite {
                                vaddr,
                                word,
                                symbol: "rattle_linux_set_flush_to_zero".into(),
                                instruction: RuntimeAllowedInsn::MsrSysreg(SYSREG_FPCR)
                                    .describe(),
                                reason: "exact 9-word Rattle Linux runtime set_flush_to_zero FPCR write".into(),
                            });
                        } else {
                            check_runtime_justification(
                                vaddr,
                                word,
                                &covering_syms,
                                RuntimeAllowedInsn::MsrSysreg(sysreg),
                                &contract.runtime_justifications,
                                &mut runtime_used,
                                &mut justified_runtime,
                                &mut violations,
                                format!(
                                    "forbidden system register write `msr` (sysreg={sysreg:#06x})"
                                ),
                            );
                        }
                    }
                }
                DecodedInsn::Privileged(mnemonic) => {
                    counts.sysreg_other += 1;
                    if contract.forbid_privileged_sysregs {
                        violations.push(Violation {
                            vaddr,
                            word,
                            symbol: sym.map(str::to_owned),
                            reason: format!(
                                "forbidden privileged instruction `{mnemonic}` in verified executable text"
                            ),
                        });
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
                DecodedInsn::FpLoad => {
                    if in_strict_sym {
                        violations.push(Violation {
                            vaddr,
                            word,
                            symbol: sym.map(str::to_owned),
                            reason: "plain FP/SIMD load inside verified atomic symbol (expected `ldar` or `ldapr`)".into(),
                        });
                    }
                }
                DecodedInsn::FpStore => {
                    if in_strict_sym {
                        violations.push(Violation {
                            vaddr,
                            word,
                            symbol: sym.map(str::to_owned),
                            reason: "plain FP/SIMD store inside verified atomic symbol (expected `stlr`)".into(),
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

    for &t in &control_targets {
        if embedded_msg_ranges
            .iter()
            .any(|&(_, start, end)| t >= start && t < end)
        {
            violations.push(Violation {
                vaddr: t,
                word: 0,
                symbol: symbol_at(&parsed.symbols, t).map(str::to_owned),
                reason: "control-flow target enters embedded Rattle runtime message bytes".into(),
            });
        }
    }

    if used_rattle_x27 {
        if let Some(viol) = verify_rattle_x27_invariant(&parsed, &embedded_msg_ranges) {
            violations.push(viol);
        }
    }

    for (sec_idx, section) in parsed.sections.iter().enumerate() {
        let nwords = section.bytes.len() / 4;
        if nwords == 0 {
            continue;
        }
        let mut last = nwords;
        while last > 0 {
            let end_vaddr = section.vaddr + (last as u64) * 4;
            if let Some(&(_, data_start, _)) = embedded_msg_ranges
                .iter()
                .find(|&&(s, _, data_end)| s == sec_idx && data_end == end_vaddr)
            {
                last = ((data_start - section.vaddr) / 4) as usize;
            } else {
                break;
            }
        }
        if last == 0 {
            continue;
        }
        let mut nop_start = last;
        while nop_start > 0 && read_text_word(section, nop_start - 1) == Some(0xD503_201F) {
            nop_start -= 1;
        }
        let term_idx = nop_start.checked_sub(1);
        let term_ok = term_idx.and_then(|ti| read_text_word(section, ti)).is_some_and(|w| {
            w == 0x0000_0000
                || matches!(
                    decode_word(w),
                    DecodedInsn::Ret { .. }
                        | DecodedInsn::B { .. }
                        | DecodedInsn::Br { .. }
                        | DecodedInsn::Brk(_)
                        | DecodedInsn::Hlt(_)
                )
        });
        let nop_targeted = if nop_start < last {
            let nop_lo = section.vaddr + (nop_start as u64) * 4;
            let nop_hi = section.vaddr + (last as u64) * 4;
            control_targets.iter().any(|&t| t >= nop_lo && t < nop_hi)
        } else {
            false
        };
        if !term_ok || nop_targeted {
            let bad_idx = if nop_targeted { nop_start } else { last - 1 };
            let bad_vaddr = section.vaddr + (bad_idx as u64) * 4;
            let bad_word = read_text_word(section, bad_idx).unwrap_or(0);
            violations.push(Violation {
                vaddr: bad_vaddr,
                word: bad_word,
                symbol: symbol_at(&parsed.symbols, bad_vaddr).map(str::to_owned),
                reason: format!(
                    "executable section at {:#x} can fall through past its end into unvalidated memory",
                    section.vaddr
                ),
            });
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
                    DecodedInsn::PlainLoad
                    | DecodedInsn::PlainStore
                    | DecodedInsn::FpLoad
                    | DecodedInsn::FpStore
                    | DecodedInsn::Ldp { is_frame: false, .. }
                    | DecodedInsn::Stp { is_frame: false, .. }
                    | DecodedInsn::Ldxr
                    | DecodedInsn::Stxr
                    | DecodedInsn::Ldlar
                    | DecodedInsn::Stllr
                    | DecodedInsn::LseRmw { acquire: false, .. }
                    | DecodedInsn::LseRmw { release: false, .. }
                    | DecodedInsn::Cas { acquire: false, .. }
                    | DecodedInsn::Cas { release: false, .. }
                    | DecodedInsn::Nop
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
        &justified_runtime,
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
        justified_runtime,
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
    }
    .with_rattle_runtime_justifications();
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

const USAGE: &str = "usage: danger validate-arm64 BINARY [--relink|--relink-check BINARY2] [--mir-expectations FILE] [--weak] [--require-dmb-ish] [--require-svc] [--strict-symbol SUBSTR] [--expect-text-sha256 HEX] [--allow-rattle-runtime] [--allow-rattle-long-jump] [--allow-traps] [--allow-indirect-br] [--receipt FILE] [--json]";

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
            "--allow-rattle-runtime" => {
                contract = contract.with_rattle_runtime_justifications();
            }
            "--allow-rattle-long-jump" => {
                contract.allow_rattle_long_jump = true;
            }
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
                limits: Vec::new(),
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
        match verify_deterministic_relink(&bytes, &other_bytes) {
            Ok(ok) => Some(ok),
            Err(err) => {
                let mut failed = report.clone();
                failed.violations.push(Violation {
                    vaddr: 0,
                    word: 0,
                    symbol: None,
                    reason: err.clone(),
                });
                failed.verdict_digest = compute_verdict_digest(
                    failed.format,
                    &failed.text_sha256,
                    failed.wx_ok,
                    failed.entry_point,
                    &failed.counts,
                    &failed.symbol_checks,
                    &failed.justified_runtime,
                    &failed.violations,
                );
                if let Some(rp) = &receipt_path {
                    let r_input = crate::cli::receipt::ReceiptInput {
                        command: "validate-arm64".into(),
                        input_path: path.clone(),
                        second_solver: None,
                        antt_audit: crate::cli::receipt::AnttAudit::default(),
                        claims: Vec::new(),
                        settled: 0,
                        open: 0,
                        broken: failed.violations.len(),
                        scope: VALIDATION_SCHEMA.into(),
                        exit_code: 1,
                        arm64_validate_digest: Some(failed.verdict_digest.clone()),
                        relink_deterministic: Some(false),
                        limits: Vec::new(),
                    };
                    crate::cli::receipt::write(rp, &r_input)?;
                }
                if json {
                    println!("{}", failed.to_json(None));
                    return Ok(ExitCode::from(1));
                }
                return Err(err);
            }
        }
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
            limits: Vec::new(),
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
