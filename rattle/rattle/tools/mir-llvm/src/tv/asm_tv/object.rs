//! Bind objdump's decoding to the LLVM object before symbolic execution.
//! Compare the complete text section, symbol addresses and relocation sites.
//! The instruction decoder separately checks the printed operands against
//! those bytes. A PC-relative immediate in a .o is a placeholder.
//! Recover the target from its symbol/section and
//! explicit addend. Accept only local, aligned 16-byte read-only records,
//! and only where the linker cannot change the bytes of a record.
use super::{Result, Target, decode};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

fn bytes<const N: usize>(data: &[u8], at: usize) -> Result<[u8; N]> {
    data.get(at..)
        .and_then(|x| x.first_chunk())
        .copied()
        .ok_or("truncated object".into())
}
fn half(data: &[u8], at: usize) -> Result<usize> {
    Ok(u16::from_le_bytes(bytes(data, at)?) as usize)
}
fn word(data: &[u8], at: usize) -> Result<usize> {
    Ok(u32::from_le_bytes(bytes(data, at)?) as usize)
}
fn long(data: &[u8], at: usize) -> Result<usize> {
    usize::try_from(u64::from_le_bytes(bytes(data, at)?)).map_err(|_| "ELF offset overflow".into())
}
fn data<'a>(obj: &'a [u8], header: &[u8]) -> Result<&'a [u8]> {
    let (start, len) = (long(header, 24)?, long(header, 32)?);
    obj.get(start..)
        .and_then(|b| b.get(..len))
        .ok_or("truncated ELF section".into())
}
fn table<'a>(obj: &'a [u8], header: &[u8]) -> Result<&'a [u8]> {
    let t = data(obj, header)?;
    if long(header, 56)? != 24 || !t.len().is_multiple_of(24) {
        return Err("invalid ELF table".into());
    }
    Ok(t)
}

#[derive(Default)]
pub(super) struct Frame {
    pub exports: BTreeMap<String, (u64, Option<u64>)>,
    pub constants: BTreeMap<u64, u128>,
}

#[derive(Default)]
struct Layout<'a> {
    text: &'a [u8],
    labels: BTreeMap<String, u64>,
    relocations: BTreeMap<u64, String>,
    frame: Frame,
}

fn name(table: &[u8], offset: usize) -> Result<&str> {
    let s = table.get(offset..).ok_or("invalid symbol offset")?;
    let len = s
        .iter()
        .position(|b| *b == 0)
        .ok_or("unterminated symbol")?;
    let s = std::str::from_utf8(&s[..len]).map_err(|_| "invalid symbol")?;
    if s.is_empty() || s.chars().any(char::is_control) {
        return Err("invalid symbol name".into());
    }
    Ok(s)
}

impl Layout<'_> {
    fn label(&mut self, name: &str, pc: u64, exported: bool, size: Option<u64>) -> Result<()> {
        if pc >= self.text.len() as u64 || self.labels.insert(name.into(), pc).is_some() {
            return Err(format!("invalid or duplicate label {name}"));
        }
        if exported {
            if let Some(size) = size
                && (size == 0 || size > self.text.len() as u64 - pc)
            {
                return Err(format!("invalid function length {name}"));
            }
            self.frame.exports.insert(name.to_owned(), (pc, size));
        }
        Ok(())
    }

    fn relocation(&mut self, pc: u64, kind: &str) -> Result<()> {
        if self.relocations.insert(pc, kind.into()).is_some() {
            return Err("duplicate relocation".into());
        }
        Ok(())
    }
}

fn elf(obj: &[u8], target: Target) -> Result<Layout<'_>> {
    let machine = match target {
        Target::Aarch64 => 183,
        Target::X86_64 => 62,
        _ => return Err("unsupported ELF target".into()),
    };
    if bytes::<7>(obj, 0)? != *b"\x7fELF\x02\x01\x01"
        || !matches!(bytes::<2>(obj, 7)?, [0 | 3, 0]) // System V or Linux
        || half(obj, 16)? != 1
        || half(obj, 18)? != machine
        || word(obj, 20)? != 1
        || word(obj, 48)? != 0
        || half(obj, 52)? != 64
        || half(obj, 58)? != 64
    {
        return Err("expected matching little-endian relocatable ELF".into());
    }
    let count = half(obj, 60)?;
    let entries = obj
        .get(long(obj, 40)?..)
        .and_then(|s| s.get(..count * 64))
        .ok_or("truncated section table")?;
    let headers = entries.as_chunks::<64>().0;
    let header = |index: usize| headers.get(index).ok_or("bad ELF section number");
    let names = data(obj, header(half(obj, 62)?)?)?;
    let mut text = None;
    let mut modified = BTreeSet::new();
    for (idx, h) in headers.iter().enumerate() {
        let name = names.get(word(h, 0)?..).ok_or("invalid ELF name")?;
        if name.starts_with(b".text\0") && text.replace(idx).is_some() {
            return Err("multiple text sections".into());
        }
        if matches!(word(h, 4)?, 4 | 9) {
            modified.insert(word(h, 44)?);
        }
    }
    let text = text.ok_or("missing ELF .text")?;
    let text_hdr = header(text)?;
    if word(text_hdr, 4)? != 1 || long(text_hdr, 8)? != 6 || long(text_hdr, 16)? != 0 {
        return Err("unexpected ELF text flags/address".into());
    }
    // Four-byte offsets from the start of an ARM section only give
    // aligned instruction addresses if the section itself is aligned.
    let alignment = long(text_hdr, 48)?;
    if (alignment > 1 && !alignment.is_power_of_two())
        || (target == Target::Aarch64 && alignment < 4)
    {
        return Err("invalid ELF instruction alignment".into());
    }
    let mut layout = Layout {
        text: data(obj, text_hdr)?,
        ..Layout::default()
    };
    for h in headers {
        if word(h, 4)? == 9 && word(h, 44)? == text {
            return Err("unsupported text relocations".into());
        }
        if word(h, 4)? != 2 {
            continue;
        }
        let strings = data(obj, header(word(h, 40)?)?)?;
        for sym in table(obj, h)?.as_chunks::<24>().0 {
            if half(sym, 6)? != text || sym[4] == 3 {
                continue;
            } // STT_SECTION
            let symbol = name(strings, word(sym, 0)?)?;
            let exported = sym[4] == 0x12 && matches!(sym[5], 0 | 2);
            layout.label(
                symbol,
                long(sym, 8)? as u64,
                exported,
                Some(long(sym, 16)? as u64),
            )?;
        }
    }
    for h in headers {
        if word(h, 4)? != 4 || word(h, 44)? != text {
            continue;
        }
        let symbols = header(word(h, 40)?)?;
        if word(symbols, 4)? != 2 {
            return Err("unexpected ELF symbol table".into());
        }
        let symbols = table(obj, symbols)?;
        for rela in table(obj, h)?.as_chunks::<24>().0 {
            let pc = long(rela, 0)? as u64;
            let kind = match (target, word(rela, 8)?) {
                (Target::Aarch64, 275) => "R_AARCH64_ADR_PREL_PG_HI21",
                (Target::Aarch64, 277) => "R_AARCH64_ADD_ABS_LO12_NC",
                (Target::Aarch64, 282) => "R_AARCH64_JUMP26",
                (Target::Aarch64, 283) => "R_AARCH64_CALL26",
                (Target::Aarch64, 299) => "R_AARCH64_LDST128_ABS_LO12_NC",
                (Target::X86_64, 2) => "R_X86_64_PC32",
                (Target::X86_64, 4) => "R_X86_64_PLT32",
                (Target::X86_64, 10) => "R_X86_64_32",
                (Target::X86_64, 11) => "R_X86_64_32S",
                _ => return Err(format!("unsupported relocation at {pc:#x}")),
            };
            layout.relocation(pc, kind)?;
            // R_X86_64_PC32 applied to the last four bytes of a RIP-relative
            // MOVDQA. S + (-4) - P + RIP = S when RIP = P + 4.
            if word(rela, 8)? != 2 || i64::from_le_bytes(bytes(rela, 16)?) != -4 {
                continue;
            }
            let index = word(rela, 12)?
                .checked_mul(24)
                .ok_or("symbol offset overflow")?;
            let sym = symbols
                .get(index..)
                .and_then(|s| s.get(..24))
                .ok_or("bad relocation symbol")?;
            if !matches!(sym[4], 0 | 1) {
                continue;
            } // STB_LOCAL, NOTYPE/OBJECT
            let section = half(sym, 6)?;
            if section == 0 || section >= count || modified.contains(&section) {
                continue;
            }
            let h = header(section)?;
            let offset = long(sym, 8)?;
            if word(h, 4)? != 1
                || long(h, 16)? != 0
                || !matches!(long(h, 8)?, 2 | 0x12)
                || (long(h, 8)? == 0x12 && long(h, 56)? != 16)
                || long(h, 48)? < 16
                || !long(h, 48)?.is_power_of_two()
                || offset % 16 != 0
            {
                continue;
            }
            layout
                .frame
                .constants
                .insert(pc, u128::from_le_bytes(bytes(data(obj, h)?, offset)?));
        }
    }
    Ok(layout)
}

fn region(obj: &[u8], at: usize, len: usize) -> Result<&[u8]> {
    obj.get(at..)
        .and_then(|x| x.get(..len))
        .ok_or("truncated Mach-O region".into())
}

fn macho(obj: &[u8]) -> Result<Layout<'_>> {
    // Only the ordinary arm64 ABI is modeled. arm64e uses the same
    // CPU type with a different CPU subtype and pointer authentication.
    if word(obj, 0)? != 0xfeedfacf
        || word(obj, 4)? != 0x0100000c
        || word(obj, 8)? != 0
        || word(obj, 12)? != 1
    {
        return Err("expected plain arm64 Mach-O object".into());
    }
    let mut cmds = region(obj, 32, word(obj, 20)?)?;
    let mut layout = Layout::default();
    let mut index = 0;
    let mut text = None;
    let mut table = None;
    let mut macos = false;
    for _ in 0..word(obj, 16)? {
        let size = word(cmds, 4)?;
        if size < 8 || !size.is_multiple_of(8) {
            return Err("invalid load command".into());
        }
        let cmd = region(cmds, 0, size)?;
        match word(cmd, 0)? {
            0x32 => {
                // LC_BUILD_VERSION must identify a single macOS target.
                if macos || word(cmd, 8)? != 1 || size != 24 + word(cmd, 20)? * 8 {
                    return Err("unexpected Mach-O build platform".into());
                }
                macos = true;
            }
            0x24 | 0x25 | 0x2f | 0x30 => {
                return Err("unsupported legacy Mach-O platform".into());
            }
            0x19 => {
                // LC_SEGMENT_64
                let count = word(cmd, 64)?;
                let sections = region(cmd, 72, count.checked_mul(80).ok_or("section overflow")?)?;
                for section in sections.as_chunks::<80>().0 {
                    index += 1;
                    if !section.starts_with(b"__text\0") || !section[16..].starts_with(b"__TEXT\0")
                    {
                        continue;
                    }
                    if text.replace(index).is_some()
                        || long(section, 32)? != 0
                        || word(section, 52)? < 2
                        || word(section, 64)? & 0xff != 0
                    {
                        return Err("unexpected Mach-O text section".into());
                    }
                    layout.text = region(obj, word(section, 48)?, long(section, 40)?)?;
                    let relocs = region(
                        obj,
                        word(section, 56)?,
                        word(section, 60)?
                            .checked_mul(8)
                            .ok_or("relocation overflow")?,
                    )?;
                    for r in relocs.as_chunks::<8>().0 {
                        let flags = word(r, 4)?;
                        if (flags >> 25) & 3 != 2 {
                            return Err("unsupported Mach-O relocation width".into());
                        }
                        let kind = match flags >> 28 {
                            2 => "ARM64_RELOC_BRANCH26",
                            3 => "ARM64_RELOC_PAGE21",
                            4 => "ARM64_RELOC_PAGEOFF12",
                            _ => return Err("unsupported Mach-O relocation kind".into()),
                        };
                        layout.relocation(word(r, 0)? as u64, kind)?;
                    }
                }
            }
            2 => {
                if table.is_some() {
                    return Err("duplicate Mach-O symbol table".into());
                }
                table = Some(cmd);
            }
            _ => (),
        }
        cmds = &cmds[size..];
    }
    if !macos || !cmds.is_empty() {
        return Err("missing macOS platform or inconsistent Mach-O commands".into());
    }
    let section = text.ok_or("missing Mach-O text section")?;
    let table = table.ok_or("missing Mach-O symbols")?;
    let symbols = region(
        obj,
        word(table, 8)?,
        word(table, 12)?.checked_mul(16).ok_or("symbol overflow")?,
    )?;
    let strings = region(obj, word(table, 16)?, word(table, 20)?)?;
    for sym in symbols.as_chunks::<16>().0 {
        if sym[5] as usize != section || sym[4] & 0xee != 0x0e {
            continue;
        }
        let symbol = name(strings, word(sym, 0)?)?;
        let exported = sym[4] == 0x0f && half(sym, 6)? & 0x80 == 0;
        layout.label(symbol, long(sym, 8)? as u64, exported, None)?;
    }
    Ok(layout)
}

// Keep bytes, labels and relocations a single unit of validation. The
// NUL-delimited header carries the verified export bounds and constants to
// the per-function decoder; it cannot come from objdump's C strings.
pub(in super::super) fn bind_object(
    text: &str,
    object: &[u8],
    target: Target,
    darwin: bool,
) -> Result<String> {
    if text.contains('\0') {
        return Err("invalid disassembler output".into());
    }
    let listing = decode::listing(text, target, darwin)?;
    let layout = if darwin && target == Target::Aarch64 {
        macho(object)?
    } else if !darwin {
        elf(object, target)?
    } else {
        return Err("unsupported Mach-O target".into());
    };
    if layout.text != listing.raw {
        return Err("text bytes do not match disassembly".into());
    }
    if layout.labels != listing.labels {
        return Err("object symbols do not match disassembly".into());
    }
    if layout.relocations != listing.relocations {
        return Err("text relocations do not match disassembly".into());
    }
    let mut frame = String::from("\0");
    for (pc, value) in layout.frame.constants {
        writeln!(frame, "C {pc:x} {value:x}").unwrap();
    }
    for (name, (pc, size)) in layout.frame.exports {
        writeln!(frame, "E {pc:x} {:x} {name}", size.unwrap_or(0)).unwrap();
    }
    frame.push('\0');
    frame.push_str(text);
    Ok(frame)
}

pub(super) fn split(text: &str) -> Result<(&str, Frame)> {
    let Some(frame) = text.strip_prefix('\0') else {
        return Err("assembly must be bound to the object".into());
    };
    let (frame, body) = frame.split_once('\0').ok_or("incomplete object binding")?;
    let mut records = Frame::default();
    for line in frame.lines() {
        let mut fields = line.splitn(4, ' ');
        let kind = fields.next();
        let pc = u64::from_str_radix(fields.next().ok_or("missing address")?, 16)
            .map_err(|_| "bad address")?;
        let n = fields.next().ok_or("missing binding data")?;
        match (kind, fields.next()) {
            (Some("C"), None) => {
                records.constants.insert(
                    pc,
                    u128::from_str_radix(n, 16).map_err(|_| "bad SIMD constant")?,
                );
            }
            (Some("E"), Some(name)) => {
                let size = u64::from_str_radix(n, 16).map_err(|_| "bad size")?;
                records
                    .exports
                    .insert(name.into(), (pc, (size != 0).then_some(size)));
            }
            _ => return Err("invalid object binding".into()),
        }
    }
    Ok((body, records))
}
