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
#[cfg(test)]
use self::decode::{LseOp, SYSREG_FPCR};
pub use self::expectations::{
    extract_mir_expectations_from_file, extract_mir_expectations_from_ir, FrameExpectation,
    MirSymbolExpectation, OrderingContract, RuntimeAllowedInsn, RuntimeInsnJustification,
    SymbolValidationSummary,
};

use self::binary::{
    addr_in_sections, page_size, parse_binary, ranges_overlap_pages, read_u32_le, symbol_at,
    symbol_matches_name, ParsedBinary, TextSection,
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

fn is_ro_or_text(parsed: &ParsedBinary, addr: u64, span: u64) -> bool {
    let page = page_size(parsed.format);
    let in_text = parsed
        .sections
        .iter()
        .any(|sec| {
            let end = sec.vaddr.saturating_add(sec.bytes.len() as u64);
            addr >= sec.vaddr && addr.checked_add(span).is_some_and(|e| e <= end)
        });
    let in_ro = parsed
        .ro_segments
        .iter()
        .any(|seg| {
            let end = seg.vaddr.saturating_add(seg.bytes.len() as u64);
            addr >= seg.vaddr && addr.checked_add(span).is_some_and(|e| e <= end)
        });
    let writable = parsed
        .writable_ranges
        .iter()
        .any(|&(ws, wl)| ranges_overlap_pages(addr, span, ws, wl, page));
    (in_text || in_ro) && !writable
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
    let r = reg as u32;
    let rd = word & 0x1F;
    match decode_word(word) {
        DecodedInsn::AddSubImm { rd: d, .. }
        | DecodedInsn::AddSubReg { rd: d, .. }
        | DecodedInsn::Adr { rd: d, .. }
        | DecodedInsn::Mrs { rt: d, .. } => d == reg,
        DecodedInsn::Ldp { rt, rt2, .. } => rt == reg || rt2 == reg,
        DecodedInsn::PlainLoad
        | DecodedInsn::Ldar
        | DecodedInsn::Ldapr
        | DecodedInsn::Ldaxr
        | DecodedInsn::Ldxr
        | DecodedInsn::LseRmw { .. } => rd == r,
        DecodedInsn::Cas { .. } => ((word >> 16) & 0x1F) == r,
        DecodedInsn::Stxr | DecodedInsn::Stlxr => ((word >> 16) & 0x1F) == r,
        DecodedInsn::Other => {
            let top = word & 0x1F00_0000;
            let top_sub = word & 0x1F80_0000;
            (matches!(top_sub, 0x1280_0000 | 0x1200_0000 | 0x1300_0000 | 0x1380_0000)
                || matches!(top, 0x0A00_0000 | 0x1A00_0000 | 0x1B00_0000)
                || matches!(word & 0x5F3E_0000, 0x1E20_0000 | 0x1E60_0000))
                && rd == r
        }
        _ => false,
    }
}

/// Matches a local ADR/ADRP-derived switch-table jump with exact address/bounds dataflow.
fn br_matches_switch_table(
    parsed: &ParsedBinary,
    section: &TextSection,
    idx: usize,
    rn: u8,
) -> bool {
    if rn >= 31 {
        return false;
    }
    let cur_vaddr = section.vaddr + (idx as u64) * 4;
    let cur_sym = symbol_at(&parsed.symbols, cur_vaddr);
    let lookback_start = idx.saturating_sub(12);
    let mut base_addrs: [Option<(u64, u64)>; 31] = [None; 31];
    let mut loaded_off: u32 = 0;
    let mut target_regs: u32 = 0;
    let mut bounded_idx: [Option<u64>; 31] = [None; 31];
    let mut pending_cmp: Option<(u8, u64)> = None;
    let reset = |ba: &mut [Option<(u64, u64)>; 31],
                 lo: &mut u32,
                 tr: &mut u32,
                 bi: &mut [Option<u64>; 31],
                 pc: &mut Option<(u8, u64)>| {
        *ba = [None; 31];
        *lo = 0;
        *tr = 0;
        *bi = [None; 31];
        *pc = None;
    };
    for prev_idx in lookback_start..idx {
        let prev_vaddr = section.vaddr + (prev_idx as u64) * 4;
        if symbol_at(&parsed.symbols, prev_vaddr) != cur_sym {
            reset(&mut base_addrs, &mut loaded_off, &mut target_regs, &mut bounded_idx, &mut pending_cmp);
            continue;
        }
        let Some(prev_word) = read_text_word(section, prev_idx) else {
            reset(&mut base_addrs, &mut loaded_off, &mut target_regs, &mut bounded_idx, &mut pending_cmp);
            continue;
        };
        match decode_word(prev_word) {
            DecodedInsn::Adr { rd, is_page, offset } => {
                pending_cmp = None;
                if rd < 31 {
                    let bit = 1u32 << rd;
                    loaded_off &= !bit;
                    target_regs &= !bit;
                    bounded_idx[rd as usize] = None;
                    let origin = if is_page { prev_vaddr & !0xFFF } else { prev_vaddr };
                    let target = u64::try_from((origin as i128).saturating_add(offset as i128)).ok();
                    let span = if is_page { 0x1000u64 } else { 1u64 };
                    base_addrs[rd as usize] = target.and_then(|addr| {
                        is_ro_or_text(parsed, addr, span).then_some((addr, span))
                    });
                }
            }
            DecodedInsn::AddSubImm {
                rd: 31,
                rn: src,
                is_sub: true,
                set_flags: true,
                ..
            } => {
                let sh = ((prev_word >> 22) & 1) != 0;
                let imm12 = ((prev_word >> 10) & 0xFFF) as u64;
                let delta = if sh { imm12 << 12 } else { imm12 };
                pending_cmp = (src < 31).then_some((src, delta));
            }
            DecodedInsn::BCond { cond, .. } => {
                if let Some((src, imm)) = pending_cmp.take() {
                    if cond == 8 {
                        bounded_idx[src as usize] = imm.checked_add(1);
                    } else if cond == 2 {
                        bounded_idx[src as usize] = Some(imm);
                    } else {
                        reset(&mut base_addrs, &mut loaded_off, &mut target_regs, &mut bounded_idx, &mut pending_cmp);
                    }
                } else {
                    reset(&mut base_addrs, &mut loaded_off, &mut target_regs, &mut bounded_idx, &mut pending_cmp);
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
                    let bit = 1u32 << rd;
                    let sh = ((prev_word >> 22) & 1) != 0;
                    let imm12 = ((prev_word >> 10) & 0xFFF) as u64;
                    let delta = if sh { imm12 << 12 } else { imm12 };
                    let next_base = if src < 31 {
                        base_addrs[src as usize]
                            .and_then(|(b, _)| b.checked_add(delta))
                            .filter(|&addr| is_ro_or_text(parsed, addr, 1))
                            .map(|addr| (addr, 1))
                    } else {
                        None
                    };
                    loaded_off &= !bit;
                    target_regs &= !bit;
                    bounded_idx[rd as usize] = None;
                    base_addrs[rd as usize] = next_base;
                }
            }
            DecodedInsn::PlainLoad => {
                pending_cmp = None;
                let rt = (prev_word & 0x1F) as u8;
                let base = ((prev_word >> 5) & 0x1F) as u8;
                if rt < 31 {
                    let bit = 1u32 << rt;
                    let base_addr = (base < 31).then_some(base_addrs[base as usize]).flatten().map(|(b, _)| b);
                    base_addrs[rt as usize] = None;
                    loaded_off &= !bit;
                    target_regs &= !bit;
                    bounded_idx[rt as usize] = None;
                    if let Some(baddr) = base_addr {
                        if (prev_word & 0x3F00_0000) == 0x3900_0000 {
                            let size = (prev_word >> 30) & 0x3;
                            let imm12 = ((prev_word >> 10) & 0xFFF) as u64;
                            let uimm = imm12 << size;
                            let load_bytes = 1u64 << size;
                            if let Some(eff_addr) = baddr.checked_add(uimm) {
                                if is_ro_or_text(parsed, eff_addr, load_bytes) {
                                    if (prev_word & 0xFFC0_0000) == 0xF940_0000 {
                                        if let Some(slot) = ro_or_text_bytes_at(parsed, eff_addr, 8) {
                                            let tgt = u64::from_le_bytes(slot.try_into().unwrap());
                                            if tgt % 4 == 0 && addr_in_sections(&parsed.sections, tgt) {
                                                target_regs |= bit;
                                            }
                                        }
                                    } else {
                                        loaded_off |= bit;
                                    }
                                }
                            }
                        } else if (prev_word & 0x3F20_0C00) == 0x3820_0800 {
                            let size = (prev_word >> 30) & 0x3;
                            let opc = (prev_word >> 22) & 0x3;
                            let idx_reg = ((prev_word >> 16) & 0x1F) as usize;
                            let option = (prev_word >> 13) & 0x7;
                            let s_bit = ((prev_word >> 12) & 1) != 0;
                            if idx_reg < 31 && (option == 2 || option == 3) {
                                if let Some(max_entries) =
                                    bounded_idx[idx_reg].filter(|&m| (1..=4096).contains(&m))
                                {
                                    let elem_bytes = 1u64 << size;
                                    let stride = if s_bit { elem_bytes } else { 1 };
                                    if let Some(table_bytes) = max_entries
                                        .checked_sub(1)
                                        .and_then(|m| m.checked_mul(stride))
                                        .and_then(|d| d.checked_add(elem_bytes))
                                    {
                                        if let Some(tbl) =
                                            ro_or_text_bytes_at(parsed, baddr, table_bytes as usize)
                                        {
                                            if size == 3 && opc == 1 {
                                                let all_valid = (0..max_entries).all(|k| {
                                                    let off = (k * stride) as usize;
                                                    tbl.get(off..off + 8).is_some_and(|sl| {
                                                        let tgt =
                                                            u64::from_le_bytes(sl.try_into().unwrap());
                                                        tgt % 4 == 0
                                                            && addr_in_sections(&parsed.sections, tgt)
                                                    })
                                                });
                                                if all_valid {
                                                    target_regs |= bit;
                                                }
                                            } else {
                                                loaded_off |= bit;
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
                    let bit = 1u32 << rd;
                    let a_base = a < 31 && base_addrs[a as usize].is_some();
                    let b_base = b < 31 && base_addrs[b as usize].is_some();
                    let a_off = a < 31 && (loaded_off & (1u32 << a)) != 0;
                    let b_off = b < 31 && (loaded_off & (1u32 << b)) != 0;
                    base_addrs[rd as usize] = None;
                    loaded_off &= !bit;
                    bounded_idx[rd as usize] = None;
                    if (a_base && b_off) || (b_base && a_off) {
                        target_regs |= bit;
                    } else {
                        target_regs &= !bit;
                    }
                }
            }
            DecodedInsn::Nop => {}
            _ => {
                reset(&mut base_addrs, &mut loaded_off, &mut target_regs, &mut bounded_idx, &mut pending_cmp);
            }
        }
    }
    (target_regs & (1u32 << rn)) != 0
}

fn br_matches_rattle_long_jump(
    parsed: &ParsedBinary,
    section: &TextSection,
    idx: usize,
    rn: u8,
) -> bool {
    if rn != 16 || idx < 3 || !parsed.image_base.is_multiple_of(4) || !section.vaddr.is_multiple_of(4) {
        return false;
    }
    let cur_sym = symbol_at(&parsed.symbols, section.vaddr + (idx as u64) * 4);
    for wi in (idx - 3)..=idx {
        if symbol_at(&parsed.symbols, section.vaddr + (wi as u64) * 4) != cur_sym {
            return false;
        }
    }
    let scan_start = if let Some(sym_name) = cur_sym {
        parsed
            .symbols
            .iter()
            .find(|s| s.name == sym_name)
            .map(|s| s.start.saturating_sub(section.vaddr) / 4)
            .map_or(idx.saturating_sub(32), |s| s as usize)
    } else {
        idx.saturating_sub(32)
    };
    for wi in scan_start..(idx - 3) {
        if symbol_at(&parsed.symbols, section.vaddr + (wi as u64) * 4) != cur_sym {
            continue;
        }
        if let Some(w) = read_text_word(section, wi) {
            if insn_writes_gpr(w, 27) {
                return false;
            }
        }
    }
    let (Some(w0), Some(w1), Some(w2)) = (
        read_text_word(section, idx - 3),
        read_text_word(section, idx - 2),
        read_text_word(section, idx - 1),
    ) else {
        return false;
    };
    if (w0 & 0xFFE0_001F) != 0xD280_0010
        || (w1 & 0xFFE0_001F) != 0xF2A0_0010
        || w2 != 0x8B10_0370
    {
        return false;
    }
    let lo = ((w0 >> 5) & 0xFFFF) as u64;
    let hi = ((w1 >> 5) & 0xFFFF) as u64;
    let off = (hi << 16) | lo;
    if !off.is_multiple_of(4) {
        return false;
    }
    let Some(target) = parsed.image_base.checked_add(off) else {
        return false;
    };
    addr_in_sections(&parsed.sections, target)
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
) -> Result<bool, String> {
    if rn != 16 || idx < 15 || !parsed.image_base.is_multiple_of(4) || !section.vaddr.is_multiple_of(4) {
        return Ok(false);
    }
    let cur_sym = symbol_at(&parsed.symbols, section.vaddr + (idx as u64) * 4);
    let seq_start = idx - 15;
    for (offset, &expected) in PHASE2_TAKE_PAD.iter().enumerate() {
        let wi = seq_start + offset;
        if symbol_at(&parsed.symbols, section.vaddr + (wi as u64) * 4) != cur_sym {
            return Ok(false);
        }
        if read_text_word(section, wi) != Some(expected) {
            return Ok(false);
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
        } else if matches!(action, 1..=3) {
            return Err(format!(
                "Rattle unwind table entry {i} with action {action} is missing a landing pad"
            ));
        }
    }
    Ok(true)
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
    sym: Option<&str>,
    insn: RuntimeAllowedInsn,
    justifications: &[RuntimeInsnJustification],
    used_counts: &mut [usize],
    justified_runtime: &mut Vec<JustifiedRuntimeSite>,
    violations: &mut Vec<Violation>,
    default_reason: String,
) {
    if let Some(sym_name) = sym {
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
        symbol: sym.map(str::to_owned),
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
                DecodedInsn::B { offset } => {
                    counts.branch += 1;
                    let valid = branch_target_vaddr(vaddr, offset)
                        .is_some_and(|t| t % 4 == 0 && addr_in_sections(&parsed.sections, t));
                    if !valid {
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
                    let valid = branch_target_vaddr(vaddr, offset)
                        .is_some_and(|t| t % 4 == 0 && addr_in_sections(&parsed.sections, t));
                    if !valid {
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
                            Ok(true) => {}
                            Err(reason) => violations.push(Violation {
                                vaddr,
                                word,
                                symbol: sym.map(str::to_owned),
                                reason,
                            }),
                            Ok(false) => {
                                let rattle_long_ok = contract.allow_rattle_long_jump
                                    && br_matches_rattle_long_jump(&parsed, section, idx, rn);
                                if !rattle_long_ok
                                    && !br_matches_switch_table(&parsed, section, idx, rn)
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
                        }
                    }
                }
                DecodedInsn::Ret { .. } => counts.ret += 1,
                DecodedInsn::Cbz { offset, .. }
                | DecodedInsn::Tbz { offset, .. }
                | DecodedInsn::BCond { offset, .. } => {
                    counts.cond_branch += 1;
                    let valid = branch_target_vaddr(vaddr, offset)
                        .is_some_and(|t| t % 4 == 0 && addr_in_sections(&parsed.sections, t));
                    if !valid {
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
                            sym,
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
                DecodedInsn::Mrs { sysreg, .. } => {
                    if sysreg == SYSREG_TPIDR_EL0 {
                        counts.sysreg_tpidr_el0 += 1;
                    } else {
                        counts.sysreg_other += 1;
                        if contract.forbid_privileged_sysregs {
                            check_runtime_justification(
                                vaddr,
                                word,
                                sym,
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
                DecodedInsn::Msr { sysreg, .. } => {
                    counts.sysreg_other += 1;
                    if contract.forbid_privileged_sysregs {
                        check_runtime_justification(
                            vaddr,
                            word,
                            sym,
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
