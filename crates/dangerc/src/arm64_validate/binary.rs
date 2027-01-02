//! Mach-O 64-bit and ELF64 AArch64 executable parser and relink normalizer.

// Mach-O 64-bit constants (little-endian).
pub(super) const MH_MAGIC_64: u32 = 0xFEED_FACF;
pub(super) const CPU_TYPE_ARM64: u32 = 0x0100_000C;
pub(super) const LC_UNIXTHREAD: u32 = 0x05;
pub(super) const LC_SYMTAB: u32 = 0x02;
pub(super) const LC_DYSYMTAB: u32 = 0x0B;
pub(super) const LC_SEGMENT_64: u32 = 0x19;
pub(super) const LC_UUID: u32 = 0x1B;
pub(super) const LC_CODE_SIGNATURE: u32 = 0x1D;
pub(super) const LC_DYLD_INFO: u32 = 0x22;
pub(super) const LC_FUNCTION_STARTS: u32 = 0x26;
pub(super) const LC_DATA_IN_CODE: u32 = 0x29;
pub(super) const LC_DYLD_INFO_ONLY: u32 = 0x8000_0022;
pub(super) const LC_MAIN: u32 = 0x8000_0028;
pub(super) const LC_DYLD_EXPORTS_TRIE: u32 = 0x8000_0033;
pub(super) const LC_DYLD_CHAINED_FIXUPS: u32 = 0x8000_0034;
pub(super) const S_ATTR_PURE_INSTRUCTIONS: u32 = 0x8000_0000;
pub(super) const S_ATTR_SOME_INSTRUCTIONS: u32 = 0x0000_0400;
pub(super) const VM_PROT_WRITE: u32 = 0x2;
pub(super) const VM_PROT_EXECUTE: u32 = 0x4;

// ELF64 constants (little-endian).
pub(super) const ELF_MAGIC: [u8; 4] = [0x7F, b'E', b'L', b'F'];
pub(super) const ELFCLASS64: u8 = 2;
pub(super) const ELFDATA2LSB: u8 = 1;
pub(super) const EM_AARCH64: u16 = 183;
pub(super) const SHT_SYMTAB: u32 = 2;
pub(super) const SHF_WRITE: u64 = 0x1;
pub(super) const SHF_EXECINSTR: u64 = 0x4;
pub(super) const PT_LOAD: u32 = 1;
pub(super) const PT_GNU_STACK: u32 = 0x6474_E551;
pub(super) const PF_X: u32 = 0x1;
pub(super) const PF_W: u32 = 0x2;

pub(super) fn page_size(format: BinaryFormat) -> u64 {
    match format {
        BinaryFormat::MachO64 => 16384,
        BinaryFormat::Elf64 => 4096,
    }
}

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


#[derive(Clone, Debug)]
pub(super) struct TextSection {
    pub(super) vaddr: u64,
    pub(super) bytes: Vec<u8>,
}

#[derive(Clone, Debug)]
pub(super) struct ReadOnlySegment {
    pub(super) vaddr: u64,
    pub(super) bytes: Vec<u8>,
}

#[derive(Clone, Debug)]
pub(super) struct SymbolRange {
    pub(super) name: String,
    pub(super) start: u64,
    pub(super) end: u64,
}

#[derive(Clone, Debug)]
pub(super) struct ParsedBinary {
    pub(super) format: BinaryFormat,
    pub(super) image_base: u64,
    pub(super) sections: Vec<TextSection>,
    pub(super) ro_segments: Vec<ReadOnlySegment>,
    pub(super) writable_ranges: Vec<(u64, u64)>,
    pub(super) symbols: Vec<SymbolRange>,
    pub(super) wx_violations: Vec<String>,
    pub(super) entry_point: Option<u64>,
    pub(super) entry_violation: Option<String>,
}

pub(super) fn ranges_overlap(a_start: u64, a_len: u64, b_start: u64, b_len: u64) -> bool {
    if a_len == 0 || b_len == 0 {
        return false;
    }
    let (Some(a_end), Some(b_end)) = (a_start.checked_add(a_len), b_start.checked_add(b_len)) else {
        return true;
    };
    a_start < b_end && b_start < a_end
}

pub(super) fn ranges_overlap_pages(a_start: u64, a_len: u64, b_start: u64, b_len: u64, page: u64) -> bool {
    if a_len == 0 || b_len == 0 || page == 0 {
        return false;
    }
    let mask = page - 1;
    let (Some(a_end), Some(b_end)) = (a_start.checked_add(a_len), b_start.checked_add(b_len)) else {
        return true;
    };
    let a_lo = a_start & !mask;
    let b_lo = b_start & !mask;
    let a_hi = a_end.checked_add(mask).map_or(u64::MAX, |v| v & !mask);
    let b_hi = b_end.checked_add(mask).map_or(u64::MAX, |v| v & !mask);
    a_lo < b_hi && b_lo < a_hi
}

fn read_u16_le(bytes: &[u8], off: usize) -> Result<u16, String> {
    let slice = bytes
        .get(off..off + 2)
        .ok_or_else(|| format!("unexpected EOF reading u16 at offset {off:#x}"))?;
    Ok(u16::from_le_bytes([slice[0], slice[1]]))
}

pub(super) fn read_u32_le(bytes: &[u8], off: usize) -> Result<u32, String> {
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

pub(super) fn addr_in_sections(sections: &[TextSection], vaddr: u64) -> bool {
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
    let cmds_end = 32usize
        .checked_add(sizeofcmds)
        .filter(|&e| e <= bytes.len())
        .ok_or("Mach-O load commands extend past end of file")?;
    let mut sections = Vec::new();
    let mut ro_segments = Vec::new();
    let mut writable_ranges = Vec::new();
    let mut exec_ranges = Vec::new();
    let mut seg_ranges: Vec<(String, u32, u64, u64)> = Vec::new();
    let mut raw_syms: Vec<(u64, u8, String)> = Vec::new();
    let mut text_sect_indices: Vec<u8> = Vec::new();
    let mut global_sect_idx: usize = 0;
    let mut wx_violations = Vec::new();
    let mut text_seg_base: Option<(u64, u64, u64, u64, u32)> = None;
    let mut main_entryoff: Option<u64> = None;
    let mut saw_uuid = false;

    let mut cursor = 32usize;
    for _ in 0..ncmds {
        if cursor.saturating_add(8) > cmds_end {
            return Err("Mach-O load command header extends past sizeofcmds".into());
        }
        let cmd = read_u32_le(bytes, cursor)?;
        let cmdsize = read_u32_le(bytes, cursor + 4)? as usize;
        if cmdsize < 8 || cursor.saturating_add(cmdsize) > cmds_end {
            return Err(format!(
                "invalid Mach-O load command size {cmdsize} at {cursor:#x}"
            ));
        }
        if cmd == LC_UNIXTHREAD {
            return Err("Mach-O binary contains unsupported LC_UNIXTHREAD entry command".into());
        } else if cmd == LC_SEGMENT_64 {
            if cmdsize < 72 {
                return Err("Mach-O LC_SEGMENT_64 load command is truncated".into());
            }
            let segname_hdr = parse_fixed_name(&bytes[cursor + 8..cursor + 24]);
            let vmaddr = read_u64_le(bytes, cursor + 24)?;
            let vmsize = read_u64_le(bytes, cursor + 32)?;
            let fileoff = read_u64_le(bytes, cursor + 40)?;
            let filesize = read_u64_le(bytes, cursor + 48)?;
            let maxprot = read_u32_le(bytes, cursor + 56)?;
            let initprot = read_u32_le(bytes, cursor + 60)?;
            let nsects = read_u32_le(bytes, cursor + 64)? as usize;

            if filesize > vmsize {
                return Err(format!(
                    "Mach-O segment `{segname_hdr}` has filesize {filesize:#x} > vmsize {vmsize:#x}"
                ));
            }
            if vmsize > 0 && vmaddr.checked_add(vmsize).is_none() {
                return Err(format!(
                    "Mach-O segment `{segname_hdr}` virtual range overflows u64"
                ));
            }
            if vmsize > 0 {
                seg_ranges.push((segname_hdr.to_string(), initprot | maxprot, vmaddr, vmsize));
            }
            if ((initprot | maxprot) & VM_PROT_EXECUTE) != 0 {
                if segname_hdr != "__TEXT" {
                    return Err(format!(
                        "Mach-O executable segment `{segname_hdr}` is forbidden outside __TEXT"
                    ));
                }
                if vmsize != filesize {
                    return Err(format!(
                        "Mach-O executable segment `{segname_hdr}` has vmsize {vmsize:#x} != filesize {filesize:#x}"
                    ));
                }
            }
            if filesize > 0 {
                let foff = usize::try_from(fileoff)
                    .map_err(|_| format!("Mach-O segment `{segname_hdr}` fileoff overflows usize"))?;
                let fsize = usize::try_from(filesize)
                    .map_err(|_| format!("Mach-O segment `{segname_hdr}` filesize overflows usize"))?;
                let end = foff
                    .checked_add(fsize)
                    .filter(|&e| e <= bytes.len())
                    .ok_or_else(|| format!("Mach-O segment `{segname_hdr}` extends past end of file"))?;
                if (initprot & VM_PROT_WRITE) == 0 && (maxprot & VM_PROT_WRITE) == 0 {
                    ro_segments.push(ReadOnlySegment {
                        vaddr: vmaddr,
                        bytes: bytes[foff..end].to_vec(),
                    });
                }
            }
            if vmsize > 0 && ((initprot | maxprot) & VM_PROT_WRITE) != 0 {
                writable_ranges.push((vmaddr, vmsize));
            }
            if vmsize > 0 && ((initprot | maxprot) & VM_PROT_EXECUTE) != 0 {
                exec_ranges.push((segname_hdr.to_string(), vmaddr, vmsize));
            }

            if segname_hdr == "__TEXT" {
                if text_seg_base.is_some() {
                    return Err("Mach-O binary contains duplicate __TEXT LC_SEGMENT_64 commands".into());
                }
                text_seg_base = Some((vmaddr, vmsize, fileoff, filesize, initprot));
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
                global_sect_idx = global_sect_idx.saturating_add(1);
                let sectname = parse_fixed_name(&bytes[sect_off..sect_off + 16]);
                let segname = parse_fixed_name(&bytes[sect_off + 16..sect_off + 32]);
                let addr = read_u64_le(bytes, sect_off + 32)?;
                let size_u64 = read_u64_le(bytes, sect_off + 40)?;
                let size = usize::try_from(size_u64)
                    .map_err(|_| "Mach-O executable section size overflows usize")?;
                let file_off = read_u32_le(bytes, sect_off + 48)? as usize;
                let sect_flags = read_u32_le(bytes, sect_off + 64)?;
                let has_exec_attr =
                    (sect_flags & (S_ATTR_PURE_INSTRUCTIONS | S_ATTR_SOME_INSTRUCTIONS)) != 0;
                if has_exec_attr && segname_hdr != "__TEXT" {
                    return Err(format!(
                        "Mach-O executable section `{segname},{sectname}` resides outside __TEXT segment"
                    ));
                }
                let is_exec_section =
                    (segname == "__TEXT" && sectname == "__text") || (segname_hdr == "__TEXT" && has_exec_attr);
                if is_exec_section {
                    if segname_hdr != "__TEXT" {
                        return Err("Mach-O __TEXT,__text section resides outside __TEXT segment".into());
                    }
                    if (initprot & VM_PROT_EXECUTE) == 0 {
                        return Err("Mach-O __TEXT segment holding __text lacks VM_PROT_EXECUTE".into());
                    }
                    if addr % 4 != 0 {
                        return Err(format!(
                            "Mach-O executable section `{segname},{sectname}` has unaligned addr {addr:#x} (not a multiple of 4)"
                        ));
                    }
                    let addr_end = addr
                        .checked_add(size_u64)
                        .ok_or("Mach-O __TEXT,__text virtual range overflows u64")?;
                    let seg_vend = vmaddr
                        .checked_add(vmsize)
                        .ok_or("Mach-O __TEXT virtual range overflows u64")?;
                    if addr < vmaddr || addr_end > seg_vend {
                        return Err("Mach-O __TEXT,__text virtual range escapes __TEXT segment".into());
                    }
                    let file_off_u64 = file_off as u64;
                    let file_end_u64 = file_off_u64
                        .checked_add(size_u64)
                        .ok_or("Mach-O __TEXT,__text file range overflows u64")?;
                    let seg_fend = fileoff
                        .checked_add(filesize)
                        .ok_or("Mach-O __TEXT file range overflows u64")?;
                    if file_off_u64 < fileoff || file_end_u64 > seg_fend {
                        return Err("Mach-O __TEXT,__text file range escapes __TEXT segment".into());
                    }
                    if addr.checked_sub(vmaddr) != file_off_u64.checked_sub(fileoff) {
                        return Err(format!(
                            "Mach-O section `{segname},{sectname}` file offset {file_off_u64:#x} aliases __TEXT mapping (addr={addr:#x}, vmaddr={vmaddr:#x}, fileoff={fileoff:#x})"
                        ));
                    }
                    let end = file_off
                        .checked_add(size)
                        .filter(|&e| e <= bytes.len())
                        .ok_or("Mach-O __TEXT,__text extends past end of file")?;
                    if let Ok(sidx) = u8::try_from(global_sect_idx) {
                        text_sect_indices.push(sidx);
                    }
                    sections.push(TextSection {
                        vaddr: addr,
                        bytes: bytes[file_off..end].to_vec(),
                    });
                }
                sect_off += 80;
            }
        } else if cmd == LC_MAIN {
            if cmdsize < 24 {
                return Err("Mach-O LC_MAIN load command is truncated".into());
            }
            if main_entryoff.is_some() {
                return Err("Mach-O binary contains duplicate LC_MAIN commands".into());
            }
            main_entryoff = Some(read_u64_le(bytes, cursor + 8)?);
        } else if cmd == LC_UUID {
            if cmdsize != 24 {
                return Err("Mach-O LC_UUID load command has invalid size (expected 24)".into());
            }
            if saw_uuid {
                return Err("Mach-O binary contains duplicate LC_UUID commands".into());
            }
            saw_uuid = true;
        } else if cmd == LC_CODE_SIGNATURE {
            if cmdsize < 16 {
                return Err("Mach-O LC_CODE_SIGNATURE load command is truncated".into());
            }
        } else if cmd == LC_SYMTAB {
            if cmdsize < 24 {
                return Err("Mach-O LC_SYMTAB load command is truncated".into());
            }
            let symoff = read_u32_le(bytes, cursor + 8)? as usize;
            let nsyms = read_u32_le(bytes, cursor + 12)? as usize;
            let stroff = read_u32_le(bytes, cursor + 16)? as usize;
            let strsize = read_u32_le(bytes, cursor + 20)? as usize;
            let sym_bytes = nsyms
                .checked_mul(16)
                .ok_or("Mach-O LC_SYMTAB size overflows")?;
            let sym_end = symoff
                .checked_add(sym_bytes)
                .filter(|&e| e <= bytes.len())
                .ok_or("Mach-O LC_SYMTAB symbol table extends past end of file")?;
            let str_end = stroff
                .checked_add(strsize)
                .filter(|&e| e <= bytes.len())
                .ok_or("Mach-O LC_SYMTAB string table extends past end of file")?;
            let _ = sym_end;
            let strtab = &bytes[stroff..str_end];
            for i in 0..nsyms {
                let off = symoff + i * 16;
                let n_strx = read_u32_le(bytes, off)? as usize;
                let n_type = bytes[off + 4];
                let n_sect = bytes[off + 5];
                let n_value = read_u64_le(bytes, off + 8)?;
                if (n_type & 0xE0) == 0 && (n_type & 0x0E) == 0x0E && n_sect > 0 {
                    let name = read_cstr(strtab, n_strx);
                    if !name.is_empty() {
                        raw_syms.push((n_value, n_sect, name));
                    }
                }
            }
        }
        cursor += cmdsize;
    }
    raw_syms.retain(|(_, n_sect, _)| text_sect_indices.contains(n_sect));
    if sections.is_empty() {
        return Err("Mach-O binary has no __TEXT,__text section".into());
    }
    for i in 0..seg_ranges.len() {
        let (ref name_a, prot_a, va, ma) = seg_ranges[i];
        for (name_b, prot_b, vb, mb) in &seg_ranges[i + 1..] {
            if ranges_overlap_pages(va, ma, *vb, *mb, 16384) {
                let wtag = if ((prot_a | prot_b) & VM_PROT_WRITE) != 0 {
                    " (includes writable segment)"
                } else {
                    ""
                };
                return Err(format!(
                    "Mach-O segments `{name_a}` and `{name_b}` overlap on a 16 KiB page{wtag}"
                ));
            }
        }
    }
    for (segname, es, el) in &exec_ranges {
        for &(ws, wl) in &writable_ranges {
            if ranges_overlap_pages(*es, *el, ws, wl, 16384) {
                wx_violations.push(format!(
                    "Mach-O W^X overlap: executable segment `{segname}` shares a 16 KiB page with writable range {ws:#x}..{:#x}",
                    ws.saturating_add(wl)
                ));
            }
        }
    }
    for sect in &sections {
        for &(ws, wl) in &writable_ranges {
            if ranges_overlap_pages(sect.vaddr, sect.bytes.len() as u64, ws, wl, 16384) {
                wx_violations.push(format!(
                    "Mach-O W^X overlap: __TEXT,__text at {:#x} shares a 16 KiB page with writable range {ws:#x}..{:#x}",
                    sect.vaddr,
                    ws.saturating_add(wl)
                ));
            }
        }
    }

    let mut entry_point = None;
    let mut entry_violation = None;
    if let Some(entryoff) = main_entryoff {
        if let Some((text_vmaddr, _, text_fileoff, _, _)) = text_seg_base {
            match entryoff
                .checked_sub(text_fileoff)
                .and_then(|delta| text_vmaddr.checked_add(delta))
            {
                Some(entry_vaddr) => {
                    entry_point = Some(entry_vaddr);
                    if entry_vaddr % 4 != 0 || !addr_in_sections(&sections, entry_vaddr) {
                        entry_violation = Some(format!(
                            "Mach-O LC_MAIN entry point {entry_vaddr:#x} (entryoff={entryoff:#x}) is outside aligned __TEXT,__text"
                        ));
                    }
                }
                None => {
                    entry_violation = Some(format!(
                        "Mach-O LC_MAIN entryoff {entryoff:#x} overflows or precedes __TEXT fileoff {text_fileoff:#x}"
                    ));
                }
            }
        } else {
            entry_violation = Some(
                "Mach-O LC_MAIN present without a __TEXT LC_SEGMENT_64 base".to_string(),
            );
        }
    }

    raw_syms.sort_by_key(|(addr, _, _)| *addr);
    let max_text_end = sections
        .iter()
        .map(|s| s.vaddr.saturating_add(s.bytes.len() as u64))
        .max()
        .unwrap_or(0);
    let mut symbols = Vec::with_capacity(raw_syms.len());
    for i in 0..raw_syms.len() {
        let start = raw_syms[i].0;
        let end = raw_syms[i + 1..]
            .iter()
            .find(|(next, _, _)| *next > start)
            .map(|(next, _, _)| *next)
            .unwrap_or(max_text_end)
            .max(start);
        symbols.push(SymbolRange {
            name: raw_syms[i].2.clone(),
            start,
            end,
        });
    }
    let image_base = text_seg_base
        .map(|(vmaddr, _, _, _, _)| vmaddr)
        .unwrap_or(sections[0].vaddr);
    Ok(ParsedBinary {
        format: BinaryFormat::MachO64,
        image_base,
        sections,
        ro_segments,
        writable_ranges,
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

    let mut wx_violations = Vec::new();
    let mut ro_segments = Vec::new();
    let mut writable_ranges = Vec::new();
    let mut exec_ranges = Vec::new();
    let mut load_ranges: Vec<(usize, u32, u64, u64)> = Vec::new();
    let mut pt_exec_sections = Vec::new();
    let mut min_load_vaddr: Option<u64> = None;
    if e_phnum > 0 {
        if e_phoff == 0 || e_phentsize < 56 {
            return Err("ELF64 binary has invalid program header table metadata".into());
        }
        let ph_bytes = e_phentsize
            .checked_mul(e_phnum)
            .ok_or("ELF64 program header table size overflows")?;
        let ph_end = e_phoff
            .checked_add(ph_bytes)
            .filter(|&e| e <= bytes.len())
            .ok_or("ELF64 program header table extends past end of file")?;
        let _ = ph_end;
        for p in 0..e_phnum {
            let ph = e_phoff + p * e_phentsize;
            let p_type = read_u32_le(bytes, ph)?;
            let p_flags = read_u32_le(bytes, ph + 4)?;
            if p_type == PT_GNU_STACK && (p_flags & PF_X) != 0 {
                wx_violations.push(format!(
                    "ELF64 W^X violation on PT_GNU_STACK[{p}] (p_flags={p_flags:#x} requests executable stack)"
                ));
            }
            if p_type == PT_LOAD {
                let p_offset = read_u64_le(bytes, ph + 8)?;
                let p_vaddr = read_u64_le(bytes, ph + 16)?;
                let p_filesz = read_u64_le(bytes, ph + 32)?;
                let p_memsz = read_u64_le(bytes, ph + 40)?;
                if p_filesz > p_memsz {
                    return Err(format!(
                        "ELF64 PT_LOAD[{p}] has p_filesz {p_filesz:#x} > p_memsz {p_memsz:#x}"
                    ));
                }
                if (p_offset & 0xFFF) != (p_vaddr & 0xFFF) {
                    return Err(format!(
                        "ELF64 PT_LOAD[{p}] violates 4 KiB page congruence (p_offset={p_offset:#x}, p_vaddr={p_vaddr:#x})"
                    ));
                }
                if p_memsz > 0 && p_vaddr.checked_add(p_memsz).is_none() {
                    return Err(format!("ELF64 PT_LOAD[{p}] virtual range overflows u64"));
                }
                if (p_flags & PF_X) != 0 && p_memsz > p_filesz {
                    return Err(format!(
                        "ELF64 executable PT_LOAD[{p}] has unbacked BSS (p_memsz {p_memsz:#x} > p_filesz {p_filesz:#x})"
                    ));
                }
                if (p_flags & PF_X) != 0 && p_filesz > 0 && p_vaddr % 4 != 0 {
                    return Err(format!(
                        "ELF64 executable PT_LOAD[{p}] has unaligned p_vaddr {p_vaddr:#x} (not a multiple of 4)"
                    ));
                }
                if p_memsz > 0 {
                    load_ranges.push((p, p_flags, p_vaddr, p_memsz));
                    min_load_vaddr = Some(
                        min_load_vaddr.map_or(p_vaddr, |cur| cur.min(p_vaddr)),
                    );
                }
                if (p_flags & (PF_W | PF_X)) == (PF_W | PF_X) {
                    wx_violations.push(format!(
                        "ELF64 W^X violation on PT_LOAD[{p}] (p_flags={p_flags:#x})"
                    ));
                }
                if p_memsz > 0 && (p_flags & PF_W) != 0 {
                    writable_ranges.push((p_vaddr, p_memsz));
                }
                if p_memsz > 0 && (p_flags & PF_X) != 0 {
                    exec_ranges.push((p, p_vaddr, p_memsz));
                }
                if p_filesz > 0 {
                    let off = usize::try_from(p_offset)
                        .map_err(|_| format!("ELF64 PT_LOAD[{p}] p_offset overflows usize"))?;
                    let fsize = usize::try_from(p_filesz)
                        .map_err(|_| format!("ELF64 PT_LOAD[{p}] p_filesz overflows usize"))?;
                    let end = off
                        .checked_add(fsize)
                        .filter(|&e| e <= bytes.len())
                        .ok_or_else(|| format!("ELF64 PT_LOAD[{p}] extends past end of file"))?;
                    if (p_flags & PF_W) == 0 {
                        ro_segments.push(ReadOnlySegment {
                            vaddr: p_vaddr,
                            bytes: bytes[off..end].to_vec(),
                        });
                    }
                    if (p_flags & PF_X) != 0 {
                        pt_exec_sections.push(TextSection {
                            vaddr: p_vaddr,
                            bytes: bytes[off..end].to_vec(),
                        });
                    }
                }
            }
        }
        for i in 0..load_ranges.len() {
            let (pa, flags_a, va, ma) = load_ranges[i];
            for &(pb, flags_b, vb, mb) in &load_ranges[i + 1..] {
                if ranges_overlap_pages(va, ma, vb, mb, 4096) {
                    let wtag = if ((flags_a | flags_b) & PF_W) != 0 {
                        " (includes writable segment)"
                    } else {
                        ""
                    };
                    return Err(format!(
                        "ELF64 PT_LOAD[{pa}] and PT_LOAD[{pb}] overlap on a 4 KiB page{wtag}"
                    ));
                }
            }
        }
        for (p, es, el) in &exec_ranges {
            for &(ws, wl) in &writable_ranges {
                if ranges_overlap_pages(*es, *el, ws, wl, 4096) {
                    wx_violations.push(format!(
                        "ELF64 W^X overlap: executable PT_LOAD[{p}] shares a 4 KiB page with writable range {ws:#x}..{:#x}",
                        ws.saturating_add(wl)
                    ));
                }
            }
        }
    }

    let mut sh_exec_sections = Vec::new();
    let mut symbols = Vec::new();
    if e_shoff != 0 && e_shnum > 0 {
        if e_shentsize < 64 {
            return Err("ELF64 binary has invalid section header entry size".into());
        }
        let sh_bytes = e_shentsize
            .checked_mul(e_shnum)
            .ok_or("ELF64 section header table size overflows")?;
        let _sh_end = e_shoff
            .checked_add(sh_bytes)
            .filter(|&e| e <= bytes.len())
            .ok_or("ELF64 section header table extends past end of file")?;

        let mut exec_shndxs: Vec<u16> = Vec::new();
        let mut symtabs: Vec<(usize, usize, usize, usize)> = Vec::new();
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

            if (sh_flags & SHF_WRITE) != 0 && sh_size > 0 {
                let sh_size_u64 = sh_size as u64;
                if sh_addr.checked_add(sh_size_u64).is_none() {
                    return Err(format!("ELF64 writable section #{i} virtual range overflows u64"));
                }
                if e_phnum == 0 {
                    writable_ranges.push((sh_addr, sh_size_u64));
                }
            }
            if (sh_flags & SHF_EXECINSTR) != 0 && sh_size > 0 {
                let sh_size_u64 = sh_size as u64;
                if sh_addr % 4 != 0 {
                    return Err(format!(
                        "ELF64 executable section #{i} has unaligned sh_addr {sh_addr:#x} (not a multiple of 4)"
                    ));
                }
                if sh_addr.checked_add(sh_size_u64).is_none() {
                    return Err(format!("ELF64 executable section #{i} virtual range overflows u64"));
                }
                let end = sh_offset
                    .checked_add(sh_size)
                    .filter(|&e| e <= bytes.len())
                    .ok_or("ELF64 executable section extends past end of file")?;
                if let Ok(idx) = u16::try_from(i) {
                    exec_shndxs.push(idx);
                }
                sh_exec_sections.push(TextSection {
                    vaddr: sh_addr,
                    bytes: bytes[sh_offset..end].to_vec(),
                });
            } else if sh_type == SHT_SYMTAB {
                if sh_link >= e_shnum {
                    return Err(format!(
                        "ELF64 SHT_SYMTAB section #{i} has out-of-range sh_link {sh_link} (e_shnum={e_shnum})"
                    ));
                }
                if sh_size > 0 && sh_entsize < 24 {
                    return Err(format!(
                        "ELF64 SHT_SYMTAB section #{i} has invalid sh_entsize {sh_entsize}"
                    ));
                }
                if sh_entsize >= 24 {
                    symtabs.push((sh_offset, sh_size, sh_link, sh_entsize));
                }
            }
        }
        if e_phnum == 0 {
            for sect in &sh_exec_sections {
                for &(ws, wl) in &writable_ranges {
                    if ranges_overlap_pages(sect.vaddr, sect.bytes.len() as u64, ws, wl, 4096) {
                        wx_violations.push(format!(
                            "ELF64 W^X overlap: executable section at {:#x} shares a 4 KiB page with writable range {ws:#x}..{:#x}",
                            sect.vaddr,
                            ws.saturating_add(wl)
                        ));
                    }
                }
            }
        }

        for (sh_offset, sh_size, sh_link, sh_entsize) in symtabs {
            let str_sh = e_shoff + sh_link * e_shentsize;
            let str_off = read_u64_le(bytes, str_sh + 24)? as usize;
            let str_size = read_u64_le(bytes, str_sh + 32)? as usize;
            let sym_end = sh_offset
                .checked_add(sh_size)
                .filter(|&e| e <= bytes.len())
                .ok_or("ELF64 SHT_SYMTAB extends past end of file")?;
            let str_end = str_off
                .checked_add(str_size)
                .filter(|&e| e <= bytes.len())
                .ok_or("ELF64 symbol string table extends past end of file")?;
            let _ = sym_end;
            let strtab = &bytes[str_off..str_end];
            let count = sh_size / sh_entsize;
            for s in 0..count {
                let off = sh_offset + s * sh_entsize;
                let st_name = read_u32_le(bytes, off)? as usize;
                let st_info = bytes[off + 4];
                let st_shndx = read_u16_le(bytes, off + 6)?;
                let st_value = read_u64_le(bytes, off + 8)?;
                let st_size = read_u64_le(bytes, off + 16)?;
                if (st_info & 0xF) != 2 || !exec_shndxs.contains(&st_shndx) {
                    continue;
                }
                let name = read_cstr(strtab, st_name);
                if !name.is_empty() && st_size > 0 {
                    let end = st_value
                        .checked_add(st_size)
                        .ok_or_else(|| format!("ELF64 symbol `{name}` range overflows u64"))?;
                    symbols.push(SymbolRange {
                        name,
                        start: st_value,
                        end,
                    });
                }
            }
        }
        symbols.sort_by(|a, b| (a.start, a.end, &a.name).cmp(&(b.start, b.end, &b.name)));
    }
    let sections = if e_phnum > 0 {
        if pt_exec_sections.is_empty() {
            return Err("ELF64 binary has no executable PT_LOAD segments".into());
        }
        pt_exec_sections
    } else if !sh_exec_sections.is_empty() {
        sh_exec_sections
    } else {
        return Err("ELF64 binary has no section header table or executable PT_LOAD segments".into());
    };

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

    let image_base = min_load_vaddr.unwrap_or(sections[0].vaddr);
    Ok(ParsedBinary {
        format: BinaryFormat::Elf64,
        image_base,
        sections,
        ro_segments,
        writable_ranges,
        symbols,
        wx_violations,
        entry_point,
        entry_violation,
    })
}

pub(super) fn parse_binary(bytes: &[u8]) -> Result<ParsedBinary, String> {
    if bytes.len() >= 4 && bytes[0..4] == ELF_MAGIC {
        return parse_elf64(bytes);
    }
    if bytes.len() >= 4 && read_u32_le(bytes, 0)? == MH_MAGIC_64 {
        return parse_macho64(bytes);
    }
    Err("unsupported binary format: expected AArch64 Mach-O 64-bit or ELF64".into())
}

pub(super) fn symbol_at(symbols: &[SymbolRange], vaddr: u64) -> Option<&str> {
    symbols
        .iter()
        .find(|s| vaddr >= s.start && vaddr < s.end)
        .map(|s| s.name.as_str())
}

pub(super) fn symbols_at(symbols: &[SymbolRange], vaddr: u64) -> impl Iterator<Item = &str> {
    symbols
        .iter()
        .filter(move |s| vaddr >= s.start && vaddr < s.end)
        .map(|s| s.name.as_str())
}

pub(super) fn symbol_matches_name(binary_sym: &str, expected: &str) -> bool {
    binary_sym == expected || binary_sym.strip_prefix('_') == Some(expected)
}

/// Normalizes volatile Mach-O metadata (`LC_UUID` and `LC_CODE_SIGNATURE`
/// payload) so deterministic relinks with fresh UUIDs or ad-hoc signatures
/// hash identically while any change to executable code or data is detected.
pub fn normalize_binary_for_relink(bytes: &[u8]) -> Result<Vec<u8>, String> {
    let parsed = parse_binary(bytes)?;
    let mut out = bytes.to_vec();
    if parsed.format == BinaryFormat::MachO64 {
        let ncmds = read_u32_le(bytes, 16)? as usize;
        let sizeofcmds = read_u32_le(bytes, 20)? as usize;
        let cmds_end = 32usize
            .checked_add(sizeofcmds)
            .filter(|&e| e <= out.len())
            .ok_or("Mach-O load commands extend past end of file")?;
        let mut non_linkedit_ranges: Vec<(u64, u64)> = Vec::new();
        let mut protected_ranges: Vec<(&'static str, u64, u64)> = Vec::new();
        let mut sig_range: Option<(usize, usize)> = None;
        let mut saw_uuid = false;
        let mut cursor = 32usize;
        for _ in 0..ncmds {
            if cursor.saturating_add(8) > cmds_end {
                return Err("Mach-O load command header extends past sizeofcmds".into());
            }
            let cmd = read_u32_le(bytes, cursor)?;
            let cmdsize = read_u32_le(bytes, cursor + 4)? as usize;
            if cmdsize < 8 || cursor.saturating_add(cmdsize) > cmds_end {
                return Err("invalid Mach-O load command size during relink normalization".into());
            }
            if cmd == LC_SEGMENT_64 && cmdsize >= 72 {
                let segname = parse_fixed_name(&bytes[cursor + 8..cursor + 24]);
                let fileoff = read_u64_le(bytes, cursor + 40)?;
                let filesize = read_u64_le(bytes, cursor + 48)?;
                if segname != "__LINKEDIT" && filesize > 0 {
                    non_linkedit_ranges.push((fileoff, filesize));
                }
            } else if cmd == LC_UUID {
                if cmdsize != 24 {
                    return Err("Mach-O LC_UUID load command has invalid size (expected 24)".into());
                }
                if saw_uuid {
                    return Err("Mach-O binary contains duplicate LC_UUID commands".into());
                }
                saw_uuid = true;
                for b in &mut out[cursor + 8..cursor + 24] {
                    *b = 0;
                }
            } else if cmd == LC_SYMTAB {
                if cmdsize < 24 {
                    return Err("Mach-O LC_SYMTAB load command is truncated".into());
                }
                let symoff = read_u32_le(bytes, cursor + 8)? as u64;
                let nsyms = read_u32_le(bytes, cursor + 12)? as u64;
                let stroff = read_u32_le(bytes, cursor + 16)? as u64;
                let strsize = read_u32_le(bytes, cursor + 20)? as u64;
                if nsyms > 0 {
                    let sym_bytes = nsyms
                        .checked_mul(16)
                        .ok_or("Mach-O LC_SYMTAB size overflows")?;
                    protected_ranges.push(("LC_SYMTAB symbols", symoff, sym_bytes));
                }
                if strsize > 0 {
                    protected_ranges.push(("LC_SYMTAB strings", stroff, strsize));
                }
            } else if cmd == LC_DYSYMTAB {
                if cmdsize < 80 {
                    return Err("Mach-O LC_DYSYMTAB load command is truncated".into());
                }
                for (label, off_idx, elem_size) in [
                    ("LC_DYSYMTAB toc", 32usize, 8u64),
                    ("LC_DYSYMTAB modtab", 40usize, 56u64),
                    ("LC_DYSYMTAB extrefsyms", 48usize, 4u64),
                    ("LC_DYSYMTAB indirectsyms", 56usize, 4u64),
                    ("LC_DYSYMTAB extrel", 64usize, 8u64),
                    ("LC_DYSYMTAB locrel", 72usize, 8u64),
                ] {
                    let dataoff = read_u32_le(bytes, cursor + off_idx)? as u64;
                    let count = read_u32_le(bytes, cursor + off_idx + 4)? as u64;
                    if count > 0 {
                        let table_bytes = count
                            .checked_mul(elem_size)
                            .ok_or_else(|| format!("Mach-O {label} size overflows"))?;
                        protected_ranges.push((label, dataoff, table_bytes));
                    }
                }
            } else if matches!(
                cmd,
                LC_DYLD_CHAINED_FIXUPS | LC_DYLD_EXPORTS_TRIE | LC_FUNCTION_STARTS | LC_DATA_IN_CODE
            ) {
                if cmdsize < 16 {
                    return Err("Mach-O linkedit data load command is truncated".into());
                }
                let dataoff = read_u32_le(bytes, cursor + 8)? as u64;
                let datasize = read_u32_le(bytes, cursor + 12)? as u64;
                if datasize > 0 {
                    let label = match cmd {
                        LC_DYLD_CHAINED_FIXUPS => "LC_DYLD_CHAINED_FIXUPS",
                        LC_DYLD_EXPORTS_TRIE => "LC_DYLD_EXPORTS_TRIE",
                        LC_FUNCTION_STARTS => "LC_FUNCTION_STARTS",
                        _ => "LC_DATA_IN_CODE",
                    };
                    protected_ranges.push((label, dataoff, datasize));
                }
            } else if matches!(cmd, LC_DYLD_INFO | LC_DYLD_INFO_ONLY) {
                if cmdsize < 48 {
                    return Err("Mach-O LC_DYLD_INFO load command is truncated".into());
                }
                for off_idx in [8usize, 16, 24, 32, 40] {
                    let dataoff = read_u32_le(bytes, cursor + off_idx)? as u64;
                    let datasize = read_u32_le(bytes, cursor + off_idx + 4)? as u64;
                    if datasize > 0 {
                        protected_ranges.push(("LC_DYLD_INFO", dataoff, datasize));
                    }
                }
            } else if cmd == LC_CODE_SIGNATURE {
                if cmdsize < 16 {
                    return Err("Mach-O LC_CODE_SIGNATURE load command is truncated".into());
                }
                if sig_range.is_some() {
                    return Err("Mach-O binary contains duplicate LC_CODE_SIGNATURE commands".into());
                }
                let dataoff = read_u32_le(bytes, cursor + 8)? as usize;
                let datasize = read_u32_le(bytes, cursor + 12)? as usize;
                let end = dataoff
                    .checked_add(datasize)
                    .filter(|&e| e <= out.len())
                    .ok_or("Mach-O LC_CODE_SIGNATURE payload extends past end of file")?;
                let _ = end;
                sig_range = Some((dataoff, datasize));
            }
            cursor += cmdsize;
        }
        if let Some((dataoff, datasize)) = sig_range {
            if ranges_overlap(dataoff as u64, datasize as u64, 0, cmds_end as u64) {
                return Err("Mach-O LC_CODE_SIGNATURE overlaps header or load commands".into());
            }
            for &(foff, fsize) in &non_linkedit_ranges {
                if ranges_overlap(dataoff as u64, datasize as u64, foff, fsize) {
                    return Err("Mach-O LC_CODE_SIGNATURE overlaps a non-__LINKEDIT segment".into());
                }
            }
            for &(label, poff, psize) in &protected_ranges {
                if ranges_overlap(dataoff as u64, datasize as u64, poff, psize) {
                    return Err(format!("Mach-O LC_CODE_SIGNATURE overlaps {label}"));
                }
            }
            for b in &mut out[dataoff..dataoff + datasize] {
                *b = 0;
            }
        }
    }
    Ok(out)
}
