//! Parse LLVM's disassembler output. Keep instruction boundaries and relocations.
//! The numeric destination of a relocated branch in a .o is *not* its real target.
use super::{Result, Target};
use std::collections::BTreeMap;

#[derive(Debug)]
pub(super) struct Insn {
    pub pc: u64,
    pub next: u64,
    pub op: String,
    pub args: Vec<String>,
    pub relocated: bool,
    pub vector: Option<u128>,
}

impl Insn {
    pub fn operands(&self) -> Vec<&str> {
        self.args.iter().map(String::as_str).collect()
    }
}

pub(super) struct Code {
    pub start: u64,
    pub insns: BTreeMap<u64, Insn>,
}

fn hex(s: &str) -> Result<u64> {
    u64::from_str_radix(s, 16).map_err(|_| format!("invalid address {s}"))
}

pub(super) fn branch(s: &str) -> Result<u64> {
    let addr = s
        .split_whitespace()
        .next()
        .and_then(|n| n.strip_prefix("0x"))
        .ok_or_else(|| format!("indirect/invalid branch to {s}"))?;
    hex(addr)
}

pub(super) fn number(s: &str) -> Result<u64> {
    let s = s.strip_prefix('#').unwrap_or(s);
    let n = s.strip_prefix('-').unwrap_or(s);
    let n = match n.strip_prefix("0x") {
        Some(hex_digits) => hex(hex_digits)?,
        None => n
            .parse::<u64>()
            .map_err(|_| format!("invalid immediate {s}"))?,
    };
    Ok(if s.starts_with('-') {
        n.wrapping_neg()
    } else {
        n
    })
}

fn operands(s: &str) -> Result<Vec<String>> {
    let mut in_address = false;
    let mut start = 0;
    let mut out = vec![];
    for (p, c) in s.char_indices() {
        match c {
            '[' if !in_address => in_address = true,
            ']' if in_address => in_address = false,
            '[' | ']' => return Err(format!("invalid address in {s}")),
            ',' if !in_address => {
                out.push(s[start..p].trim().to_string());
                start = p + 1;
            }
            _ => (),
        }
    }
    if in_address {
        return Err(format!("incomplete address in {s}"));
    }
    if !s.is_empty() {
        out.push(s[start..].trim().to_string());
    }
    Ok(out)
}

pub(super) struct Listing {
    pub raw: Vec<u8>,
    pub labels: BTreeMap<String, u64>,
    pub relocations: BTreeMap<u64, String>,
    pub reloc_details: BTreeMap<u64, String>,
    insns: BTreeMap<u64, Insn>,
}

// Input: llvm-objdump -dr --show-all-symbols --no-print-imm-hex
//                     --x86-asm-syntax=intel --disassemble-zeroes
pub(super) fn listing(text: &str, target: Target, darwin: bool) -> Result<Listing> {
    let format = match (target, darwin) {
        (Target::Aarch64, true) => "mach-o arm64",
        (Target::X86_64, true) => "mach-o 64-bit x86-64",
        (Target::Aarch64, false) => "elf64-littleaarch64",
        (Target::X86_64, false) => "elf64-x86-64",
        _ => return Err("unsupported object architecture".into()),
    };
    let section = if darwin { "__TEXT,__text:" } else { ".text:" };
    let mut saw_format = false;
    let mut saw_text = false;
    let mut active = false;
    let mut raw_bytes = vec![];
    let mut labels = BTreeMap::new();
    let mut insns = BTreeMap::<u64, Insn>::new();
    let mut relocations = BTreeMap::new();
    let mut reloc_details = BTreeMap::new();
    for line in text.lines().map(str::trim).filter(|l| !l.is_empty()) {
        if let Some((_, f)) = line.rsplit_once("file format ") {
            if saw_format || f != format {
                return Err(format!("expected single {format} object, found {f}"));
            }
            saw_format = true;
            continue;
        }
        if let Some(s) = line.strip_prefix("Disassembly of section ") {
            active = s == section;
            if active && saw_text {
                return Err("duplicate text section".into());
            }
            saw_text |= active;
            continue;
        }
        if !active {
            continue;
        }
        if let Some((pc, sym)) = line.strip_suffix(">:").and_then(|l| l.split_once(" <")) {
            let pc = hex(pc)?;
            if labels.insert(sym.into(), pc).is_some() {
                return Err(format!("ambiguous symbol {sym}"));
            }
            continue;
        }
        let (pc, raw) = line
            .split_once(':')
            .ok_or_else(|| format!("incomplete disassembly: {line}"))?;
        let pc = hex(pc)?;
        let raw = raw.trim_start();
        if raw.starts_with("R_")
            || raw.starts_with("ARM64_RELOC_")
            || raw.starts_with("X86_64_RELOC_")
        {
            let kind = raw
                .split_whitespace()
                .next()
                .ok_or("missing relocation type")?;
            if relocations.insert(pc, kind.into()).is_some() {
                return Err("duplicate relocation".into());
            }
            reloc_details.insert(pc, raw.to_owned());
            continue;
        }
        let (bytes, asm) = raw
            .split_once('\t')
            .ok_or_else(|| format!("missing instruction bytes: {line}"))?;
        let count = bytes.split_whitespace().count();
        let len = bytes.split_whitespace().map(str::len).sum::<usize>();
        if !bytes
            .split_whitespace()
            .all(|s| s.bytes().all(|b| b.is_ascii_hexdigit()))
            || !(1..=15).contains(&count)
            || len % 2 != 0
            || (target == Target::Aarch64 && (len != 8 || pc % 4 != 0))
            || (target == Target::X86_64 && len != count * 2)
        {
            return Err(format!("invalid encoding at {pc:#x}"));
        }
        if pc != raw_bytes.len() as u64 {
            return Err(format!("disassembly gap at {pc:#x}"));
        }
        if target == Target::Aarch64 && count == 1 {
            raw_bytes.extend_from_slice(&(hex(bytes.trim())? as u32).to_le_bytes());
        } else {
            for b in bytes.split_whitespace() {
                if b.len() != 2 {
                    return Err("invalid byte encoding".into());
                }
                raw_bytes.push(hex(b)? as u8);
            }
        }
        let next = pc.checked_add((len / 2) as u64).ok_or("address overflow")?;
        let comment = if target == Target::Aarch64 { ';' } else { '#' };
        let asm = asm
            .split("//")
            .next()
            .unwrap_or("")
            .split(comment)
            .next()
            .unwrap_or("")
            .trim();
        let (op, args) = asm.split_once(char::is_whitespace).unwrap_or((asm, ""));
        let insn = Insn {
            pc,
            next,
            op: op.to_owned(),
            args: operands(args.trim())?,
            relocated: false,
            vector: None,
        };
        insns.insert(pc, insn);
    }
    if !saw_format {
        return Err("no object format".into());
    }
    Ok(Listing {
        raw: raw_bytes,
        labels,
        relocations,
        reloc_details,
        insns,
    })
}

fn canonicalize_arg(arg: &str, start: u64, end: u64) -> String {
    let first = arg.split_whitespace().next().unwrap_or("");
    if let Some(hex_digits) = first.strip_prefix("0x")
        && let Ok(addr) = hex(hex_digits)
        && addr >= start
        && addr <= end
    {
        return format!("rel:{:#x}", addr - start);
    }
    arg.to_owned()
}

/// Extract a canonical, position-independent byte fingerprint of one exported
/// function's emitted machine instructions, exact raw `.text` bytes, export
/// bounds, internal alias labels, and all relocations (with target details and
/// resolved constant-pool values) inside the function.
pub(in super::super) fn function_fingerprint(
    text: &str,
    name: &str,
    target: Target,
    darwin: bool,
) -> Result<Vec<u8>> {
    let symbol = if darwin {
        format!("_{name}")
    } else {
        name.to_owned()
    };
    let (body, frame) = super::object::split(text)?;
    let Listing {
        raw,
        labels,
        relocations,
        reloc_details,
        insns,
    } = listing(body, target, darwin)?;
    let start = *labels
        .get(&symbol)
        .ok_or_else(|| format!("missing text symbol {symbol}"))?;
    if !insns.contains_key(&start) {
        return Err(format!("missing instruction at {symbol}"));
    }
    let &(pc, size) = frame
        .exports
        .get(&symbol)
        .ok_or_else(|| format!("not an exported function: {symbol}"))?;
    if pc != start {
        return Err("symbol binding changed".into());
    }
    let mut end = labels
        .values()
        .filter(|pc| **pc > start)
        .copied()
        .min()
        .unwrap_or(raw.len() as u64);
    if let Some(size) = size {
        let limit = start.checked_add(size).ok_or("symbol overflow")?;
        if limit > end {
            return Err("function overlaps another symbol".into());
        }
        end = limit;
    }
    let start_idx = usize::try_from(start).map_err(|_| "symbol offset overflow")?;
    let end_idx = usize::try_from(end).map_err(|_| "symbol end overflow")?;
    let func_bytes = raw
        .get(start_idx..end_idx)
        .ok_or("function bytes out of .text range")?;

    let mut out = Vec::new();
    let push_bytes = |buf: &mut Vec<u8>, tag: &[u8], data: &[u8]| {
        buf.extend_from_slice(&(tag.len() as u64).to_le_bytes());
        buf.extend_from_slice(tag);
        buf.extend_from_slice(&(data.len() as u64).to_le_bytes());
        buf.extend_from_slice(data);
    };
    push_bytes(&mut out, b"sym", symbol.as_bytes());
    push_bytes(&mut out, b"len", &(end - start).to_le_bytes());
    match size {
        Some(s) => push_bytes(&mut out, b"export_size", &s.to_le_bytes()),
        None => push_bytes(&mut out, b"export_size", b""),
    }
    push_bytes(&mut out, b"raw_text", func_bytes);

    for (label_name, &label_pc) in &labels {
        if label_pc >= start && label_pc < end {
            push_bytes(&mut out, b"alias_pc", &(label_pc - start).to_le_bytes());
            push_bytes(&mut out, b"alias_name", label_name.as_bytes());
        }
    }

    for (&insn_pc, insn) in insns.range(start..end) {
        if insn.next > end {
            continue;
        }
        let rel_pc = insn_pc - start;
        let ib = &raw[insn_pc as usize..insn.next as usize];
        push_bytes(&mut out, b"insn_pc", &rel_pc.to_le_bytes());
        push_bytes(&mut out, b"insn_bytes", ib);
        push_bytes(&mut out, b"insn_op", insn.op.as_bytes());
        for arg in &insn.args {
            let canon = canonicalize_arg(arg, start, end);
            push_bytes(&mut out, b"insn_arg", canon.as_bytes());
        }
    }

    for (&reloc_pc, kind) in relocations.range(start..end) {
        let rel_pc = reloc_pc - start;
        push_bytes(&mut out, b"reloc_pc", &rel_pc.to_le_bytes());
        push_bytes(&mut out, b"reloc_kind", kind.as_bytes());
        if let Some(detail) = reloc_details.get(&reloc_pc) {
            push_bytes(&mut out, b"reloc_detail", detail.as_bytes());
        }
        if let Some(&constant) = frame.constants.get(&reloc_pc) {
            push_bytes(&mut out, b"reloc_const", &constant.to_le_bytes());
        }
    }
    Ok(out)
}

pub(super) fn parse(text: &str, name: &str, target: Target, darwin: bool) -> Result<Code> {
    let symbol = if darwin {
        format!("_{name}")
    } else {
        name.to_owned()
    };
    let (text, frame) = super::object::split(text)?;
    let Listing {
        labels,
        relocations,
        mut insns,
        raw,
        ..
    } = listing(text, target, darwin)?;
    let start = *labels
        .get(&symbol)
        .ok_or_else(|| format!("missing text symbol {symbol}"))?;
    if !insns.contains_key(&start) {
        return Err(format!("missing instruction at {symbol}"));
    }
    for (pc, kind) in relocations {
        let (_, insn) = insns
            .range_mut(..=pc)
            .next_back()
            .filter(|(_, i)| pc < i.next)
            .ok_or_else(|| format!("orphan relocation at {pc:#x}"))?;
        if insn.next - pc < 4 || insn.relocated || insn.vector.is_some() {
            return Err(
                "overlapping relocation or relocation crossing instruction boundary".into(),
            );
        }
        if target == Target::X86_64
            && !darwin
            && kind == "R_X86_64_PC32"
            && insn.next - pc == 4
            && insn.op == "movdqa"
            && matches!(insn.operands().as_slice(), [_, "xmmword ptr [rip]"])
            && let Some(&value) = frame.constants.get(&pc)
        {
            insn.vector = Some(value);
        } else {
            insn.relocated = true;
        }
    }
    // Keep aliases at entry, never follow a branch into a different symbol.
    let mut end = labels
        .values()
        .filter(|pc| **pc > start)
        .copied()
        .min()
        .unwrap_or(u64::MAX);
    let &(pc, size) = frame
        .exports
        .get(&symbol)
        .ok_or_else(|| format!("not an exported function: {symbol}"))?;
    if pc != start {
        return Err("symbol binding changed".into());
    }
    if let Some(size) = size {
        let limit = start.checked_add(size).ok_or("symbol overflow")?;
        if limit > end {
            return Err("function overlaps another symbol".into());
        }
        end = limit;
    }
    insns.retain(|pc, i| *pc >= start && i.next <= end);
    for i in insns.values_mut() {
        super::encoding::check(i, &raw[i.pc as usize..i.next as usize], target)?;
    }
    Ok(Code { start, insns })
}
