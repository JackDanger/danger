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
const INSN_MRS_FPCR: u32 = 0xD53B_4400; // mrs x0, fpcr
const INSN_MSR_FPCR: u32 = 0xD51B_4400; // msr fpcr, x0
const INSN_MRS_DAIF: u32 = 0xD53B_4220; // mrs x0, daif
const INSN_MSR_DAIF: u32 = 0xD51B_4220; // msr daif, x0
const INSN_BRK_0: u32 = 0xD420_0000; // brk #0
const INSN_BRK_1: u32 = 0xD420_0020; // brk #1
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
    let text_off = 0x1000usize;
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
    buf.resize(text_off, 0);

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
            offset: 72,
        }
    );
    assert_eq!(
        decode_word(INSN_ADRP_X16),
        DecodedInsn::Adr {
            rd: 16,
            is_page: true,
            offset: 0,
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

    // Valid jump-table sequence: adr x16, +16 (table at 0x1010 containing +12 -> 0x101c);
    // ldrsw x9, [x16]; add x16, x16, x9; br x16
    let valid_switch = [
        0x1000_0090, // 0x1000: adr x16, +16 -> 0x1010
        0xB980_0209, // 0x1004: ldrsw x9, [x16] (= 0x14 -> 0x1010 + 0x04 = 0x1014)
        0x8B09_0210, // 0x1008: add x16, x16, x9
        INSN_BR_X16, // 0x100c: br x16
        0x0000_0004, // 0x1010: table entry (+4 bytes -> 0x1014)
        INSN_RET,    // 0x1014: target
    ];
    let elf_ok = build_synthetic_elf64(&valid_switch, &[("switch_fn", 0x1000, 24)]);
    let res = validate_binary_bytes(&elf_ok, &contract);
    assert!(res.is_ok(), "{res:?}");

    // Bare `adr x0, #0; br x0` is not a table load
    let bare_adr = [0x1000_0000, INSN_BR_X0, INSN_RET];
    let elf_bare = build_synthetic_elf64(&bare_adr, &[("bare_fn", 0x1000, 12)]);
    assert!(validate_binary_bytes(&elf_bare, &contract).is_err());

    // Clobbered register `adr x0, #0; movz x0, #0x4141; br x0` must fail
    let clobbered = [0x1000_0000, 0xD288_2820, INSN_BR_X0, INSN_RET];
    let elf_clob = build_synthetic_elf64(&clobbered, &[("clob_fn", 0x1000, 16)]);
    assert!(validate_binary_bytes(&elf_clob, &contract).is_err());

    // Arbitrary add `adr x16, #0; add x0, x16, x1; br x0` must fail
    let arb_add = [0x1000_0010, 0x8B01_0200, INSN_BR_X0, INSN_RET];
    let elf_arb = build_synthetic_elf64(&arb_add, &[("arb_fn", 0x1000, 16)]);
    assert!(validate_binary_bytes(&elf_arb, &contract).is_err());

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

#[test]
fn decode_fpcr_and_brk_variants() {
    assert_eq!(
        decode_word(INSN_MRS_FPCR),
        DecodedInsn::Mrs {
            sysreg: SYSREG_FPCR,
            rt: 0
        }
    );
    assert_eq!(
        decode_word(INSN_MSR_FPCR),
        DecodedInsn::Msr {
            sysreg: SYSREG_FPCR,
            rt: 0
        }
    );
    assert_eq!(decode_word(INSN_BRK_1), DecodedInsn::Brk(1));
}

#[test]
fn freestanding_rattle_runtime_justifications_pass_and_reject_unexplained_sysregs_and_traps() {
    // Models a verified user kernel linked alongside the freestanding Rattle
    // runtime (`runtime/runtime.c`): 8 FPCR accesses across the 4 FTZ/syscall
    // symbols and 2 `brk #0` fatal abort traps in `rattle_resource_abort` and
    // `end_out_of_stack`, plus `tpidr_el0` and `svc #0`.
    let words = [
        // 0x1000: sqlite3_kernel (16 bytes)
        INSN_LDAR,
        INSN_STLR,
        INSN_DMB_ISH,
        INSN_RET,
        // 0x1010: rattle_set_flush_to_zero (12 bytes)
        INSN_MRS_FPCR,
        INSN_MSR_FPCR,
        INSN_RET,
        // 0x101c: rattle_enable_flush_to_zero (12 bytes)
        INSN_MRS_FPCR,
        INSN_MSR_FPCR,
        INSN_RET,
        // 0x1028: rattle_disable_flush_to_zero (12 bytes)
        INSN_MRS_FPCR,
        INSN_MSR_FPCR,
        INSN_RET,
        // 0x1034: rattle_system_call (16 bytes)
        INSN_MRS_FPCR,
        INSN_MSR_FPCR,
        INSN_SVC_0,
        INSN_RET,
        // 0x1044: rattle_resource_abort (8 bytes)
        INSN_SVC_0,
        INSN_BRK_0,
        // 0x104c: end_out_of_stack (8 bytes)
        INSN_SVC_0,
        INSN_BRK_0,
        // 0x1054: rattle_thread_locals (8 bytes)
        INSN_MRS_TPIDR_EL0,
        INSN_RET,
    ];
    let elf_syms = [
        ("sqlite3_kernel", 0x1000, 16),
        ("rattle_set_flush_to_zero", 0x1010, 12),
        ("rattle_enable_flush_to_zero", 0x101c, 12),
        ("rattle_disable_flush_to_zero", 0x1028, 12),
        ("rattle_system_call", 0x1034, 16),
        ("rattle_resource_abort", 0x1044, 8),
        ("end_out_of_stack", 0x104c, 8),
        ("rattle_thread_locals", 0x1054, 8),
    ];
    let macho_syms = [
        ("_sqlite3_kernel", 0x1000),
        ("_rattle_set_flush_to_zero", 0x1010),
        ("_rattle_enable_flush_to_zero", 0x101c),
        ("_rattle_disable_flush_to_zero", 0x1028),
        ("_rattle_system_call", 0x1034),
        ("_rattle_resource_abort", 0x1044),
        ("_end_out_of_stack", 0x104c),
        ("_rattle_thread_locals", 0x1054),
    ];

    let elf = build_synthetic_elf64(&words, &elf_syms);
    let macho = build_synthetic_macho64(&words, &macho_syms, [0x42; 16], b"rt-sig");

    // Without runtime justifications, the strict default contract rejects all 10 sites.
    let strict = OrderingContract::verified_default();
    let strict_eval = evaluate_binary(&elf, &strict, &[]).unwrap();
    assert_eq!(strict_eval.violations.len(), 10);
    assert!(validate_binary_bytes(&elf, &strict).is_err());
    assert!(validate_binary_bytes(&macho, &strict).is_err());

    // With checked Rattle runtime justifications, both ELF64 and Mach-O64 pass.
    let mut rt_contract = OrderingContract::verified_default().with_rattle_runtime_justifications();
    rt_contract.require_svc = true;
    let elf_report = validate_binary_bytes(&elf, &rt_contract)
        .expect("freestanding ELF64 with justified Rattle runtime must pass");
    assert_eq!(elf_report.counts.sysreg_other, 8);
    assert_eq!(elf_report.counts.brk, 2);
    assert_eq!(elf_report.counts.sysreg_tpidr_el0, 1);
    assert_eq!(elf_report.justified_runtime.len(), 10);
    let json = elf_report.to_json(None);
    assert!(json.contains("\"justified_runtime\":["));
    assert!(json.contains("\"instruction\":\"mrs fpcr\""));
    assert!(json.contains("\"instruction\":\"msr fpcr\""));
    assert!(json.contains("\"instruction\":\"brk #0x0\""));

    let macho_report = validate_binary_bytes(&macho, &rt_contract)
        .expect("freestanding Mach-O64 with justified Rattle runtime must pass");
    assert_eq!(macho_report.justified_runtime.len(), 10);

    // Negative 1: unexplained `mrs fpcr` / `msr fpcr` inside a user kernel MUST fail.
    for (label, insn, needle) in [
        ("user kernel mrs fpcr", INSN_MRS_FPCR, "unexpected system register read `mrs`"),
        ("user kernel msr fpcr", INSN_MSR_FPCR, "forbidden system register write `msr`"),
        ("user kernel brk #0", INSN_BRK_0, "forbidden trap instruction `brk #0x0`"),
        ("user kernel mrs daif", INSN_MRS_DAIF, "unexpected system register read `mrs`"),
        ("user kernel msr daif", INSN_MSR_DAIF, "forbidden system register write `msr`"),
    ] {
        let mut bad = words;
        bad[2] = insn; // inside sqlite3_kernel
        let bin = build_synthetic_elf64(&bad, &elf_syms);
        let err = validate_binary_bytes(&bin, &rt_contract)
            .expect_err(&format!("{label} must fail even with runtime justifications"));
        assert!(err.contains(needle), "{label}: unexpected error: {err}");
        assert!(err.contains("sqlite3_kernel"), "{label}: missing symbol in error: {err}");
    }

    // Negative 2: unattributed `mrs fpcr` or `brk #0` (outside any symbol) MUST fail.
    for (label, insn) in [
        ("unattributed mrs fpcr", INSN_MRS_FPCR),
        ("unattributed brk #0", INSN_BRK_0),
    ] {
        let mut bad_words = words.to_vec();
        bad_words.push(insn);
        let bin = build_synthetic_elf64(&bad_words, &elf_syms);
        assert!(
            validate_binary_bytes(&bin, &rt_contract).is_err(),
            "{label} must fail validation"
        );
    }

    // Negative 3: privileged sysreg (`daif`) even INSIDE an allowlisted FPCR symbol MUST fail.
    let mut bad_sysreg = words;
    bad_sysreg[4] = INSN_MRS_DAIF; // inside rattle_set_flush_to_zero
    let bin = build_synthetic_elf64(&bad_sysreg, &elf_syms);
    let err = validate_binary_bytes(&bin, &rt_contract)
        .expect_err("privileged sysreg inside rattle_set_flush_to_zero must fail");
    assert!(err.contains("unexpected system register read `mrs`"), "err: {err}");

    let mut bad_msr = words;
    bad_msr[14] = INSN_MSR_DAIF; // inside rattle_system_call
    let bin = build_synthetic_elf64(&bad_msr, &elf_syms);
    let err = validate_binary_bytes(&bin, &rt_contract)
        .expect_err("privileged msr inside rattle_system_call must fail");
    assert!(err.contains("forbidden system register write `msr`"), "err: {err}");

    // Negative 4: non-zero `brk #1` or `hlt #0` even INSIDE `rattle_resource_abort` MUST fail.
    let mut bad_brk_imm = words;
    bad_brk_imm[18] = INSN_BRK_1; // inside rattle_resource_abort
    let bin = build_synthetic_elf64(&bad_brk_imm, &elf_syms);
    let err = validate_binary_bytes(&bin, &rt_contract)
        .expect_err("brk #1 inside rattle_resource_abort must fail");
    assert!(err.contains("forbidden trap instruction `brk #0x1`"), "err: {err}");

    let mut bad_hlt = words;
    bad_hlt[18] = INSN_HLT_0; // inside rattle_resource_abort
    let bin = build_synthetic_elf64(&bad_hlt, &elf_syms);
    let err = validate_binary_bytes(&bin, &rt_contract)
        .expect_err("hlt #0 inside rattle_resource_abort must fail");
    assert!(err.contains("forbidden halt trap `hlt #0x0`"), "err: {err}");

    // Negative 5: `brk #0` inside a non-allowlisted runtime symbol (`rattle_user_abort`) MUST fail.
    let mut extra_sym_words = words.to_vec();
    extra_sym_words.push(INSN_BRK_0);
    let mut extra_syms = elf_syms.to_vec();
    extra_syms.push(("rattle_user_abort", 0x105c, 4));
    let bin = build_synthetic_elf64(&extra_sym_words, &extra_syms);
    let err = validate_binary_bytes(&bin, &rt_contract)
        .expect_err("brk #0 inside rattle_user_abort must fail");
    assert!(err.contains("rattle_user_abort"), "err: {err}");

    // Negative 6: exceeding `max_count` inside an allowlisted symbol MUST fail.
    let mut excess_fpcr = words;
    excess_fpcr[6] = INSN_MRS_FPCR; // 2nd mrs fpcr in rattle_set_flush_to_zero
    let bin = build_synthetic_elf64(&excess_fpcr, &elf_syms);
    let err = validate_binary_bytes(&bin, &rt_contract)
        .expect_err("second mrs fpcr in rattle_set_flush_to_zero must fail");
    assert!(err.contains("runtime justification exceeded"), "err: {err}");

    let mut excess_brk = words;
    excess_brk[17] = INSN_BRK_0; // 2nd brk #0 in rattle_resource_abort
    let bin = build_synthetic_elf64(&excess_brk, &elf_syms);
    let err = validate_binary_bytes(&bin, &rt_contract)
        .expect_err("second brk #0 in rattle_resource_abort must fail");
    assert!(err.contains("runtime justification exceeded"), "err: {err}");

    let mut excess_stack_brk = words;
    excess_stack_brk[19] = INSN_BRK_0; // 2nd brk #0 in end_out_of_stack
    let bin = build_synthetic_elf64(&excess_stack_brk, &elf_syms);
    let err = validate_binary_bytes(&bin, &rt_contract)
        .expect_err("second brk #0 in end_out_of_stack must fail");
    assert!(err.contains("runtime justification exceeded"), "err: {err}");
}

#[test]
fn cli_validate_arm64_allow_rattle_runtime_flag() {
    let dir = std::env::temp_dir().join(format!(
        "danger-arm64-rt-cli-test-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();

    let words = [
        INSN_LDAR,
        INSN_RET,
        INSN_MRS_FPCR,
        INSN_MSR_FPCR,
        INSN_RET,
        INSN_SVC_0,
        INSN_BRK_0,
    ];
    let syms = [
        ("kernel", 0x1000, 8),
        ("rattle_set_flush_to_zero", 0x1008, 12),
        ("rattle_resource_abort", 0x1014, 8),
    ];
    let bin_path = dir.join("freestanding");
    let receipt_path = dir.join("freestanding.receipt.json");
    std::fs::write(&bin_path, build_synthetic_elf64(&words, &syms)).unwrap();

    // Without --allow-rattle-runtime, CLI must reject the runtime FPCR and BRK sites.
    let fail_code = run(&[
        bin_path.as_os_str().to_os_string(),
        OsString::from("--json"),
    ])
    .expect("CLI --json returns ExitCode(1) on validation failure");
    assert_eq!(fail_code, ExitCode::from(1));

    // With --allow-rattle-runtime, CLI must pass and emit a verifiable receipt.
    let ok_code = run(&[
        bin_path.as_os_str().to_os_string(),
        OsString::from("--allow-rattle-runtime"),
        OsString::from("--require-svc"),
        OsString::from("--receipt"),
        receipt_path.as_os_str().to_os_string(),
        OsString::from("--json"),
    ])
    .expect("CLI with --allow-rattle-runtime should succeed");
    assert_eq!(ok_code, ExitCode::SUCCESS);
    crate::cli::receipt::verify_receipt(&receipt_path, None)
        .expect("emitted freestanding runtime receipt must verify");

    // Injecting an unexplained BRK in `kernel` must still fail even with --allow-rattle-runtime.
    let mut bad_words = words;
    bad_words[0] = INSN_BRK_0;
    let bad_path = dir.join("freestanding_bad");
    std::fs::write(&bad_path, build_synthetic_elf64(&bad_words, &syms)).unwrap();
    let bad_code = run(&[
        bad_path.as_os_str().to_os_string(),
        OsString::from("--allow-rattle-runtime"),
        OsString::from("--json"),
    ])
    .expect("CLI --json returns ExitCode(1) on unexplained kernel trap");
    assert_eq!(bad_code, ExitCode::from(1));

    let _ = std::fs::remove_dir_all(&dir);
}

fn build_sectionless_elf64_with_rodata(
    rodata: &[u8],
    ro_flags: u32,
    text_words: &[u32],
    text_flags: u32,
) -> Vec<u8> {
    let ro_off = 0x1000usize;
    let ro_vaddr = 0x0u64;
    let text_off = 0x2000usize;
    let text_vaddr = 0x10000u64;
    let text_len = text_words.len() * 4;
    let total = text_off + text_len;
    let mut buf = vec![0u8; total];
    buf[0..4].copy_from_slice(&ELF_MAGIC);
    buf[4] = ELFCLASS64;
    buf[5] = ELFDATA2LSB;
    buf[6] = 1;
    buf[16..18].copy_from_slice(&2u16.to_le_bytes());
    buf[18..20].copy_from_slice(&EM_AARCH64.to_le_bytes());
    buf[20..24].copy_from_slice(&1u32.to_le_bytes());
    buf[24..32].copy_from_slice(&text_vaddr.to_le_bytes());
    buf[32..40].copy_from_slice(&64u64.to_le_bytes());
    buf[52..54].copy_from_slice(&64u16.to_le_bytes());
    buf[54..56].copy_from_slice(&56u16.to_le_bytes());
    buf[56..58].copy_from_slice(&2u16.to_le_bytes());

    let mut ph0 = [0u8; 56];
    ph0[0..4].copy_from_slice(&PT_LOAD.to_le_bytes());
    ph0[4..8].copy_from_slice(&ro_flags.to_le_bytes());
    ph0[8..16].copy_from_slice(&(0u64).to_le_bytes());
    ph0[16..24].copy_from_slice(&ro_vaddr.to_le_bytes());
    let ro_filesz = (ro_off + rodata.len()) as u64;
    ph0[32..40].copy_from_slice(&ro_filesz.to_le_bytes());
    ph0[40..48].copy_from_slice(&ro_filesz.to_le_bytes());
    buf[64..120].copy_from_slice(&ph0);

    let mut ph1 = [0u8; 56];
    ph1[0..4].copy_from_slice(&PT_LOAD.to_le_bytes());
    ph1[4..8].copy_from_slice(&text_flags.to_le_bytes());
    ph1[8..16].copy_from_slice(&(text_off as u64).to_le_bytes());
    ph1[16..24].copy_from_slice(&text_vaddr.to_le_bytes());
    ph1[32..40].copy_from_slice(&(text_len as u64).to_le_bytes());
    ph1[40..48].copy_from_slice(&(text_len as u64).to_le_bytes());
    buf[120..176].copy_from_slice(&ph1);

    buf[ro_off..ro_off + rodata.len()].copy_from_slice(rodata);
    for (i, &w) in text_words.iter().enumerate() {
        buf[text_off + i * 4..text_off + i * 4 + 4].copy_from_slice(&w.to_le_bytes());
    }
    buf
}

fn build_macho64_with_rodata(rodata: &[u8], text_words: &[u32]) -> Vec<u8> {
    let ro_off = 0x1000usize;
    let text_off = 0x2000usize;
    let base = 0x1_0000_0000u64;
    let text_len = text_words.len() * 4;
    let total = text_off + text_len;
    let mut buf = vec![0u8; total];
    let sizeofcmds: u32 = 152 + 24;
    buf[0..4].copy_from_slice(&MH_MAGIC_64.to_le_bytes());
    buf[4..8].copy_from_slice(&CPU_TYPE_ARM64.to_le_bytes());
    buf[12..16].copy_from_slice(&2u32.to_le_bytes());
    buf[16..20].copy_from_slice(&2u32.to_le_bytes());
    buf[20..24].copy_from_slice(&sizeofcmds.to_le_bytes());

    let mut seg = [0u8; 72];
    seg[0..4].copy_from_slice(&LC_SEGMENT_64.to_le_bytes());
    seg[4..8].copy_from_slice(&152u32.to_le_bytes());
    seg[8..14].copy_from_slice(b"__TEXT");
    seg[24..32].copy_from_slice(&base.to_le_bytes());
    seg[32..40].copy_from_slice(&(total as u64).to_le_bytes());
    seg[40..48].copy_from_slice(&(0u64).to_le_bytes());
    seg[48..56].copy_from_slice(&(total as u64).to_le_bytes());
    seg[56..60].copy_from_slice(&5u32.to_le_bytes());
    seg[60..64].copy_from_slice(&5u32.to_le_bytes());
    seg[64..68].copy_from_slice(&1u32.to_le_bytes());
    buf[32..104].copy_from_slice(&seg);

    let mut sect = [0u8; 80];
    sect[0..6].copy_from_slice(b"__text");
    sect[16..22].copy_from_slice(b"__TEXT");
    sect[32..40].copy_from_slice(&(base + text_off as u64).to_le_bytes());
    sect[40..48].copy_from_slice(&(text_len as u64).to_le_bytes());
    sect[48..52].copy_from_slice(&(text_off as u32).to_le_bytes());
    buf[104..184].copy_from_slice(&sect);

    buf[184..188].copy_from_slice(&LC_MAIN.to_le_bytes());
    buf[188..192].copy_from_slice(&24u32.to_le_bytes());
    buf[192..200].copy_from_slice(&(text_off as u64).to_le_bytes());

    buf[ro_off..ro_off + rodata.len()].copy_from_slice(rodata);
    for (i, &w) in text_words.iter().enumerate() {
        buf[text_off + i * 4..text_off + i * 4 + 4].copy_from_slice(&w.to_le_bytes());
    }
    buf
}

fn encode_b(byte_offset: i32) -> u32 {
    assert_eq!(byte_offset % 4, 0);
    let imm26 = ((byte_offset >> 2) as u32) & 0x03FF_FFFF;
    0x1400_0000 | imm26
}

fn encode_cbz_x0(byte_offset: i32) -> u32 {
    assert_eq!(byte_offset % 4, 0);
    let imm19 = ((byte_offset >> 2) as u32) & 0x7_FFFF;
    0xB400_0000 | (imm19 << 5)
}

fn encode_beq(byte_offset: i32) -> u32 {
    assert_eq!(byte_offset % 4, 0);
    let imm19 = ((byte_offset >> 2) as u32) & 0x7_FFFF;
    0x5400_0000 | (imm19 << 5)
}

fn rattle_unwind_text(table_off: u32) -> Vec<u32> {
    let lo = table_off & 0xFFFF;
    let hi = (table_off >> 16) & 0xFFFF;
    let mut words = vec![
        // lookup at word 0..24
        0xD340_7C00, // uxtw x0, w0
        0xD280_0009 | (lo << 5),
        0xF2A0_0009 | (hi << 5),
        0x8B09_0369, // add x9, x27, x9
        0xB940_012A, // ldr w10, [x9]
        0x9100_4129, // add x9, x9, #16
    ];
    words.extend_from_slice(&LOOKUP_TAIL);
    // real RT_UNWIND_STEP at word 25..68 (44 words)
    words.extend_from_slice(&PHASE2_STEP_WORDS);
    // phase2 prelude at word 69, loop_top at word 70, take_pad at word 88, abort at word 104
    let step_idx = 25i32;
    let loop_top_idx = 70i32;
    let take_pad_idx = 88i32;
    let abort_idx = 104i32;
    words.extend_from_slice(&[
        0xAA00_03F3, // 69: mov x19, x0
        0xF940_0260, // 70: ldr x0, [x19]
        0xCB1B_0000, // 71: sub x0, x0, x27
        encode_bl(-72 * 4), // 72: bl lookup (word 0)
        encode_cbz_x0((abort_idx - 73) * 4), // 73: cbz x0, abort
        0xAA00_03F4, // 74: mov x20, x0
        0xB940_0A89, // 75: ldr w9, [x20, #8]
        0xD350_5D29, // 76: ubfx x9, x9, #16, #8
        0xF100_053F, // 77: cmp x9, #1
        encode_beq((take_pad_idx - 78) * 4), // 78: b.eq take_pad
        0xF100_093F, // 79: cmp x9, #2
        encode_beq((take_pad_idx - 80) * 4), // 80: b.eq take_pad
        0xF100_0D3F, // 81: cmp x9, #3
        encode_beq((take_pad_idx - 82) * 4), // 82: b.eq take_pad
        0xAA13_03E0, // 83: mov x0, x19
        0xAA14_03E1, // 84: mov x1, x20
        encode_bl((step_idx - 85) * 4), // 85: bl step
        encode_cbz_x0((abort_idx - 86) * 4), // 86: cbz x0, abort
        encode_b((loop_top_idx - 87) * 4), // 87: b loop_top
    ]);
    words.extend_from_slice(&PHASE2_TAKE_PAD);
    words.push(0x0000_0000); // 104: UDF abort
    words.extend(std::iter::repeat_n(INSN_NOP, 8)); // 105..112: padding past abort_vaddr + 32
    words.push(encode_bl(-113 * 4)); // 113: sample BL so call_ret_off at word 114 follows BL
    words.push(INSN_RET); // 114: call_ret_off / pad_off target (0x1C8)
    words
}

fn encode_unwind_table(entries: &[(u32, u32, u32, u32)]) -> Vec<u8> {
    let mut out = Vec::with_capacity(16 + entries.len() * 16);
    out.extend_from_slice(&(entries.len() as u32).to_le_bytes());
    out.extend_from_slice(&0u32.to_le_bytes());
    out.extend_from_slice(&0u32.to_le_bytes());
    out.extend_from_slice(&0u32.to_le_bytes());
    for &(ret_off, pad_off, meta, res) in entries {
        out.extend_from_slice(&ret_off.to_le_bytes());
        out.extend_from_slice(&pad_off.to_le_bytes());
        out.extend_from_slice(&meta.to_le_bytes());
        out.extend_from_slice(&res.to_le_bytes());
    }
    out
}

#[test]
fn verifies_rattle_unwind_phase2_on_macho64_and_sectionless_elf64() {
    let contract = OrderingContract::verified_rattle_arm64();
    let elf_table = encode_unwind_table(&[(0x101C8, 0x101C8, 1u32 << 16, 0)]);
    let elf_words = rattle_unwind_text(0x1000);
    let elf = build_sectionless_elf64_with_rodata(&elf_table, 0x4, &elf_words, PF_X | 0x4);
    let report = validate_binary_bytes(&elf, &contract).expect("valid sectionless ELF64 unwind");
    assert_eq!(report.format, BinaryFormat::Elf64);
    assert!(report.wx_ok);

    let macho_table = encode_unwind_table(&[(0x21C8, 0x21C8, 1u32 << 16, 0)]);
    let macho_words = rattle_unwind_text(0x1000);
    let macho = build_macho64_with_rodata(&macho_table, &macho_words);
    let mreport = validate_binary_bytes(&macho, &contract).expect("valid Mach-O64 unwind");
    assert_eq!(mreport.format, BinaryFormat::MachO64);
    assert!(mreport.wx_ok);
}

#[test]
fn rejects_tampered_rattle_unwind_phase2_tables_and_wx_sectionless_elf64() {
    let contract = OrderingContract::verified_rattle_arm64();
    let good_table = encode_unwind_table(&[(0x101C8, 0x101C8, 2u32 << 16, 0)]);
    let good_words = rattle_unwind_text(0x1000);

    // Tampered take_pad (replace mov sp, x9 with nop)
    let mut bad_pad = good_words.clone();
    bad_pad[102] = INSN_NOP;
    let err = validate_binary_bytes(
        &build_sectionless_elf64_with_rodata(&good_table, 0x4, &bad_pad, PF_X | 0x4),
        &contract,
    )
    .unwrap_err();
    assert!(err.contains("unverified indirect branch"), "{err}");

    // Tampered RT_UNWIND_STEP rejected
    let mut bad_step = good_words.clone();
    bad_step[25] = INSN_RET;
    let err = validate_binary_bytes(
        &build_sectionless_elf64_with_rodata(&good_table, 0x4, &bad_step, PF_X | 0x4),
        &contract,
    )
    .unwrap_err();
    assert!(err.contains("RT_UNWIND_STEP"), "{err}");

    // Tampered abort target rejected
    let mut bad_abort = good_words.clone();
    bad_abort[104] = INSN_RET;
    let err = validate_binary_bytes(
        &build_sectionless_elf64_with_rodata(&good_table, 0x4, &bad_abort, PF_X | 0x4),
        &contract,
    )
    .unwrap_err();
    assert!(err.contains("emit_barrier_abort"), "{err}");

    // call_ret_off not following BL/BLR rejected
    let bad_ret = encode_unwind_table(&[(0x10008, 0x101A4, 2u32 << 16, 0)]);
    let err = validate_binary_bytes(
        &build_sectionless_elf64_with_rodata(&bad_ret, 0x4, &good_words, PF_X | 0x4),
        &contract,
    )
    .unwrap_err();
    assert!(err.contains("does not follow a BL/BLR"), "{err}");

    // Unwind table placed in a writable segment
    let err = validate_binary_bytes(
        &build_sectionless_elf64_with_rodata(&good_table, 0x4 | PF_W, &good_words, PF_X | 0x4),
        &contract,
    )
    .unwrap_err();
    assert!(err.contains("missing or resides in a writable segment"), "{err}");

    // Unsorted call_ret_off
    let unsorted = encode_unwind_table(&[
        (0x101C8, 0x101C8, 2u32 << 16, 0),
        (0x101C8, 0x101C8, 2u32 << 16, 0),
    ]);
    let err = validate_binary_bytes(
        &build_sectionless_elf64_with_rodata(&unsorted, 0x4, &good_words, PF_X | 0x4),
        &contract,
    )
    .unwrap_err();
    assert!(err.contains("not strictly sorted"), "{err}");

    // Out-of-bounds pad_off
    let oob_pad = encode_unwind_table(&[(0x101C8, 0x90000, 2u32 << 16, 0)]);
    let err = validate_binary_bytes(
        &build_sectionless_elf64_with_rodata(&oob_pad, 0x4, &good_words, PF_X | 0x4),
        &contract,
    )
    .unwrap_err();
    assert!(err.contains("pad_off"), "{err}");

    // Misaligned pad_off
    let mis_pad = encode_unwind_table(&[(0x101C8, 0x10002, 2u32 << 16, 0)]);
    let err = validate_binary_bytes(
        &build_sectionless_elf64_with_rodata(&mis_pad, 0x4, &good_words, PF_X | 0x4),
        &contract,
    )
    .unwrap_err();
    assert!(err.contains("pad_off"), "{err}");

    // Invalid action byte (6)
    let bad_action = encode_unwind_table(&[(0x101C8, 0x101C8, 6u32 << 16, 0)]);
    let err = validate_binary_bytes(
        &build_sectionless_elf64_with_rodata(&bad_action, 0x4, &good_words, PF_X | 0x4),
        &contract,
    )
    .unwrap_err();
    assert!(err.contains("frame_meta"), "{err}");

    // Missing pad_off on ACTION_CLEANUP (1)
    let no_pad = encode_unwind_table(&[(0x101C8, 0, 1u32 << 16, 0)]);
    let err = validate_binary_bytes(
        &build_sectionless_elf64_with_rodata(&no_pad, 0x4, &good_words, PF_X | 0x4),
        &contract,
    )
    .unwrap_err();
    assert!(err.contains("missing a landing pad"), "{err}");

    // ACTION_RESUME (4) legitimately has pad_off == 0
    let resume_ok = encode_unwind_table(&[(0x101C8, 0, 4u32 << 16, 0)]);
    assert!(validate_binary_bytes(
        &build_sectionless_elf64_with_rodata(&resume_ok, 0x4, &good_words, PF_X | 0x4),
        &contract,
    )
    .is_ok());

    // W^X violation on sectionless static ELF64
    let err = validate_binary_bytes(
        &build_sectionless_elf64_with_rodata(&good_table, 0x4, &good_words, PF_W | PF_X | 0x4),
        &contract,
    )
    .unwrap_err();
    assert!(err.contains("W^X violation"), "{err}");

    // action == 5 rejected
    let act5 = encode_unwind_table(&[(0x101C8, 0x101C8, 5u32 << 16, 0)]);
    let err = validate_binary_bytes(
        &build_sectionless_elf64_with_rodata(&act5, 0x4, &good_words, PF_X | 0x4),
        &contract,
    )
    .unwrap_err();
    assert!(err.contains("frame_meta"), "{err}");

    // action == 4 with non-zero pad_off rejected
    let act4_pad = encode_unwind_table(&[(0x101C8, 0x101C8, 4u32 << 16, 0)]);
    let err = validate_binary_bytes(
        &build_sectionless_elf64_with_rodata(&act4_pad, 0x4, &good_words, PF_X | 0x4),
        &contract,
    )
    .unwrap_err();
    assert!(err.contains("must have pad_off == 0"), "{err}");

    // pad_off pointing inside emit_phase2 / abort / lookup / step rejected
    for bad_pad_off in [0x10120u32, 0x101A0u32, 0x10000u32, 0x10064u32] {
        let pad_in_rt = encode_unwind_table(&[(0x101C8, bad_pad_off, 1u32 << 16, 0)]);
        let err = validate_binary_bytes(
            &build_sectionless_elf64_with_rodata(&pad_in_rt, 0x4, &good_words, PF_X | 0x4),
            &contract,
        )
        .unwrap_err();
        assert!(err.contains("inside emit_phase2"), "pad={bad_pad_off:#x}: {err}");
    }

    // Corrupted emit_lookup tail rejected
    let mut bad_lookup = good_words.clone();
    bad_lookup[10] = INSN_NOP;
    let err = validate_binary_bytes(
        &build_sectionless_elf64_with_rodata(&good_table, 0x4, &bad_lookup, PF_X | 0x4),
        &contract,
    )
    .unwrap_err();
    assert!(err.contains("diverges from expected binary search"), "{err}");

    // Tampered emit_phase2 dispatch rejected
    let mut bad_dispatch = good_words.clone();
    bad_dispatch[77] = INSN_NOP;
    let err = validate_binary_bytes(
        &build_sectionless_elf64_with_rodata(&good_table, 0x4, &bad_dispatch, PF_X | 0x4),
        &contract,
    )
    .unwrap_err();
    assert!(err.contains("action dispatch"), "{err}");
}

#[test]
fn hardens_switch_dataflow_long_jump_and_elf_phdr_overlaps() {
    let contract = OrderingContract::verified_default();

    // Unrelated adr x1 + add x0, x2, #16 must NOT authorize br x0
    let spoofed_switch = [INSN_ADRP_X16, INSN_ADD_IMM, INSN_BR_X0, INSN_RET];
    let err = validate_binary_bytes(
        &build_synthetic_elf64(&spoofed_switch, &[("spoof", 0x1000, 16)]),
        &contract,
    )
    .unwrap_err();
    assert!(err.contains("unverified indirect branch `br x0`"), "{err}");

    // Valid Rattle long jump: movz x16, #lo; movk x16, #hi, lsl #16; add x16, x27, x16; br x16
    let long_ok = [
        0xD280_0010 | (0x0010 << 5), // off = 0x10 -> 0x1000 + 0x10 = 0x1010
        0xF2A0_0010,
        0x8B10_0370,
        INSN_BR_X16,
        INSN_RET,
    ];
    let elf_long = build_synthetic_elf64(&long_ok, &[("long_fn", 0x1000, 20)]);
    assert!(validate_binary_bytes(&elf_long, &contract).is_err());
    assert!(validate_binary_bytes(&elf_long, &OrderingContract::verified_rattle_arm64()).is_ok());
    let long_clobber_x27 = [
        0xAA00_03FB, // mov x27, x0
        0xD280_0010 | (0x0014 << 5),
        0xF2A0_0010,
        0x8B10_0370,
        INSN_BR_X16,
        INSN_RET,
    ];
    assert!(validate_binary_bytes(
        &build_synthetic_elf64(&long_clobber_x27, &[("long_fn", 0x1000, 24)]),
        &OrderingContract::verified_rattle_arm64(),
    )
    .is_err());

    // Out-of-bounds Rattle long jump rejected
    let long_oob = [
        0xD280_0010 | (0x0400 << 5),
        0xF2A0_0010,
        0x8B10_0370,
        INSN_BR_X16,
        INSN_RET,
    ];
    assert!(validate_binary_bytes(
        &build_synthetic_elf64(&long_oob, &[("long_bad", 0x1000, 20)]),
        &contract,
    )
    .is_err());

    // ELF64 section-header spoofing: PT_LOAD is PF_W|PF_X while SHF_EXECINSTR hides PF_W
    let spoof_wx = build_synthetic_elf64_ex(
        &[INSN_RET],
        &[("main", 0x1000, 4)],
        SHF_EXECINSTR,
        PF_W | PF_X,
        0x1000,
    );
    let err = validate_binary_bytes(&spoof_wx, &contract).unwrap_err();
    assert!(err.contains("ELF64 W^X violation"), "{err}");

    // ELF64 overlapping writable PT_LOAD covering unwind table rejected
    let table = encode_unwind_table(&[(0x10004, 0x1001C, 2u32 << 16, 0)]);
    let words = rattle_unwind_text(0x1000);
    let mut overlap = build_sectionless_elf64_with_rodata(&table, 0x4, &words, PF_X | 0x4);
    let e_phoff = 64usize;
    let ph2_off = e_phoff + 2 * 56;
    overlap[56..58].copy_from_slice(&3u16.to_le_bytes());
    let mut ph_w = [0u8; 56];
    ph_w[0..4].copy_from_slice(&PT_LOAD.to_le_bytes());
    ph_w[4..8].copy_from_slice(&(PF_W | 0x4).to_le_bytes());
    ph_w[8..16].copy_from_slice(&0x1000u64.to_le_bytes());
    ph_w[16..24].copy_from_slice(&0x1000u64.to_le_bytes());
    ph_w[32..40].copy_from_slice(&(table.len() as u64).to_le_bytes());
    ph_w[40..48].copy_from_slice(&(table.len() as u64).to_le_bytes());
    overlap[ph2_off..ph2_off + 56].copy_from_slice(&ph_w);
    let err = validate_binary_bytes(&overlap, &OrderingContract::verified_rattle_arm64()).unwrap_err();
    assert!(err.contains("writable"), "{err}");
}

#[test]
fn rejects_privileged_ops_msr_tpidr_ldur_bad_symtab_and_sig_overlap() {
    let contract = OrderingContract::verified_default();

    // MSR TPIDR_EL0, x0 must be rejected without runtime justification
    let msr_tpidr = [0xD51B_D040, INSN_RET];
    let err = validate_binary_bytes(&build_synthetic_elf64(&msr_tpidr, &[("f", 0x1000, 8)]), &contract).unwrap_err();
    assert!(err.contains("msr"), "{err}");

    // HVC, SMC, ERET, and immediate MSR must be rejected
    for (name, word) in [
        ("hvc", 0xD400_0002u32),
        ("smc", 0xD400_0003u32),
        ("eret", 0xD69F_03E0u32),
        ("msr_imm", 0xD503_42FFu32),
    ] {
        let err = validate_binary_bytes(&build_synthetic_elf64(&[word, INSN_RET], &[("f", 0x1000, 8)]), &contract).unwrap_err();
        assert!(err.contains(name.split('_').next().unwrap()), "{name}: {err}");
    }

    // LDUR / STUR inside strict atomic symbol must fail
    let mut strict = contract.clone();
    strict.strict_atomic_symbols.push("atomic_fn".into());
    for word in [0xF840_0020u32, 0xF800_0020u32] {
        let err = validate_binary_bytes(&build_synthetic_elf64(&[word, INSN_RET], &[("atomic_fn", 0x1000, 8)]), &strict).unwrap_err();
        assert!(err.contains("strict") || err.contains("plain"), "{word:#x}: {err}");
    }

    // ELF64 non-STT_FUNC symbol must not claim strict/runtime identity
    let mut elf = build_synthetic_elf64(&[INSN_BRK_0, INSN_RET], &[("rattle_resource_abort", 0x1000, 8)]);
    // Set st_info byte of sym #1 (sym_off = 0x1000 + 8, +24 STN_UNDEF, +4 st_info) to STT_OBJECT (1)
    let st_info_off = 0x1000 + 8 + 24 + 4;
    elf[st_info_off] = 0x11;
    let err = validate_binary_bytes(&elf, &OrderingContract::verified_default().with_rattle_runtime_justifications()).unwrap_err();
    assert!(err.contains("brk"), "{err}");

    // Mach-O segment with vmsize == 0 && filesize > 0 must be rejected
    let table = encode_unwind_table(&[(0x21C8, 0x21C8, 1u32 << 16, 0)]);
    let mut macho = build_macho64_with_rodata(&table, &rattle_unwind_text(0x1000));
    macho[32 + 32..32 + 40].copy_from_slice(&0u64.to_le_bytes()); // zero __TEXT vmsize
    assert!(normalize_binary_for_relink(&macho).is_err());

    // Mach-O widened LC_CODE_SIGNATURE overlapping __TEXT must be rejected
    let mut sig_macho = build_synthetic_macho64_ex(&[INSN_RET], &[("_main", 0x1000)], [1u8; 16], b"sig", 5, 5, None);
    let ncmds = read_u32_le(&sig_macho, 16).unwrap() as usize;
    let mut c = 32usize;
    for _ in 0..ncmds {
        let cmd = read_u32_le(&sig_macho, c).unwrap();
        let sz = read_u32_le(&sig_macho, c + 4).unwrap() as usize;
        if cmd == LC_CODE_SIGNATURE {
            sig_macho[c + 8..c + 12].copy_from_slice(&0u32.to_le_bytes());
            sig_macho[c + 12..c + 16].copy_from_slice(&64u32.to_le_bytes());
        }
        c += sz;
    }
    let err = normalize_binary_for_relink(&sig_macho).unwrap_err();
    assert!(err.contains("overlaps"), "{err}");

    // CLI --json relink failure emits structured JSON and ExitCode(1)
    let dir = std::env::temp_dir().join(format!("danger-relink-json-{}", std::process::id()));
    let _ = std::fs::create_dir_all(&dir);
    let a = dir.join("a.elf");
    let b = dir.join("b.elf");
    let r = dir.join("r.json");
    std::fs::write(&a, build_synthetic_elf64(&[INSN_RET], &[("f", 0x1000, 4)])).unwrap();
    std::fs::write(&b, build_synthetic_elf64(&[INSN_NOP], &[("f", 0x1000, 4)])).unwrap();
    let code = run(&[
        a.into_os_string(),
        "--relink-check".into(),
        b.into_os_string(),
        "--receipt".into(),
        r.clone().into_os_string(),
        "--json".into(),
    ])
    .expect("CLI --json relink mismatch returns ExitCode(1)");
    assert_eq!(code, ExitCode::from(1));
    let receipt = std::fs::read_to_string(&r).unwrap();
    assert!(receipt.contains("\"relink_deterministic\":false") || receipt.contains("\"relink_deterministic\": false"), "{receipt}");
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn rejects_unaligned_section_vaddr_and_macho_aliasing_gaps() {
    let contract = OrderingContract::verified_default();

    let mut unaligned_elf = build_synthetic_elf64(&[INSN_RET, INSN_RET, INSN_RET], &[("f", 0x1002, 12)]);
    unaligned_elf[64 + 16..64 + 24].copy_from_slice(&0x1002u64.to_le_bytes());
    let err = validate_binary_bytes(&unaligned_elf, &contract).unwrap_err();
    assert!(err.contains("unaligned") || err.contains("congruence"), "{err}");

    let mut unaligned_macho = build_synthetic_macho64(&[INSN_RET], &[("_f", 0x1002)], [1u8; 16], b"s");
    unaligned_macho[32 + 24..32 + 32].copy_from_slice(&0x1002u64.to_le_bytes());
    unaligned_macho[104 + 32..104 + 40].copy_from_slice(&0x1002u64.to_le_bytes());
    let err = validate_binary_bytes(&unaligned_macho, &contract).unwrap_err();
    assert!(err.contains("unaligned"), "{err}");

    let mut alias_macho = build_synthetic_macho64(&[INSN_RET, INSN_RET], &[("_f", 0x1000)], [1u8; 16], b"s");
    alias_macho[32 + 48..32 + 56].copy_from_slice(&8u64.to_le_bytes());
    alias_macho[32 + 32..32 + 40].copy_from_slice(&8u64.to_le_bytes());
    alias_macho[104 + 40..104 + 48].copy_from_slice(&4u64.to_le_bytes());
    alias_macho[104 + 48..104 + 52].copy_from_slice(&((32 + 240 + 4) as u32).to_le_bytes());
    let err = validate_binary_bytes(&alias_macho, &contract).unwrap_err();
    assert!(err.contains("aliases"), "{err}");

    let mut extra_exec = build_synthetic_macho64(&[INSN_RET], &[("_f", 0x1000)], [1u8; 16], b"s");
    let mut seg2 = [0u8; 72];
    seg2[0..4].copy_from_slice(&LC_SEGMENT_64.to_le_bytes());
    seg2[4..8].copy_from_slice(&72u32.to_le_bytes());
    seg2[8..14].copy_from_slice(b"__EVIL");
    seg2[24..32].copy_from_slice(&0x1_0000u64.to_le_bytes());
    seg2[32..40].copy_from_slice(&0x4000u64.to_le_bytes());
    seg2[56..60].copy_from_slice(&5u32.to_le_bytes());
    seg2[60..64].copy_from_slice(&5u32.to_le_bytes());
    let old_sz = read_u32_le(&extra_exec, 20).unwrap();
    let old_ncmds = read_u32_le(&extra_exec, 16).unwrap();
    extra_exec[16..20].copy_from_slice(&(old_ncmds + 1).to_le_bytes());
    extra_exec[20..24].copy_from_slice(&(old_sz + 72).to_le_bytes());
    extra_exec.splice(32 + old_sz as usize..32 + old_sz as usize, seg2);
    let err = validate_binary_bytes(&extra_exec, &contract).unwrap_err();
    assert!(err.contains("forbidden outside __TEXT"), "{err}");

    let mut vmsz_mismatch = build_synthetic_macho64(&[INSN_RET], &[("_f", 0x1000)], [1u8; 16], b"s");
    vmsz_mismatch[32 + 32..32 + 40].copy_from_slice(&0x4000u64.to_le_bytes());
    let err = validate_binary_bytes(&vmsz_mismatch, &contract).unwrap_err();
    assert!(err.contains("vmsize"), "{err}");

    let mut wx16k = build_synthetic_macho64(&[INSN_RET], &[("_f", 0x1000)], [1u8; 16], b"s");
    let mut rw_seg = [0u8; 72];
    rw_seg[0..4].copy_from_slice(&LC_SEGMENT_64.to_le_bytes());
    rw_seg[4..8].copy_from_slice(&72u32.to_le_bytes());
    rw_seg[8..14].copy_from_slice(b"__DATA");
    rw_seg[24..32].copy_from_slice(&0x2000u64.to_le_bytes());
    rw_seg[32..40].copy_from_slice(&0x1000u64.to_le_bytes());
    rw_seg[56..60].copy_from_slice(&3u32.to_le_bytes());
    rw_seg[60..64].copy_from_slice(&3u32.to_le_bytes());
    let old_sz = read_u32_le(&wx16k, 20).unwrap();
    let old_ncmds = read_u32_le(&wx16k, 16).unwrap();
    wx16k[16..20].copy_from_slice(&(old_ncmds + 1).to_le_bytes());
    wx16k[20..24].copy_from_slice(&(old_sz + 72).to_le_bytes());
    wx16k.splice(32 + old_sz as usize..32 + old_sz as usize, rw_seg);
    let err = validate_binary_bytes(&wx16k, &contract).unwrap_err();
    assert!(err.contains("16 KiB"), "{err}");

    let mut dup_main = build_synthetic_macho64(&[INSN_RET], &[("_f", 0x1000)], [1u8; 16], b"s");
    let mut lc_main = [0u8; 24];
    lc_main[0..4].copy_from_slice(&LC_MAIN.to_le_bytes());
    lc_main[4..8].copy_from_slice(&24u32.to_le_bytes());
    let old_sz = read_u32_le(&dup_main, 20).unwrap();
    let old_ncmds = read_u32_le(&dup_main, 16).unwrap();
    dup_main[16..20].copy_from_slice(&(old_ncmds + 1).to_le_bytes());
    dup_main[20..24].copy_from_slice(&(old_sz + 24).to_le_bytes());
    dup_main.splice(32 + old_sz as usize..32 + old_sz as usize, lc_main);
    let err = validate_binary_bytes(&dup_main, &contract).unwrap_err();
    assert!(err.contains("duplicate LC_MAIN"), "{err}");

    let mut unixthread = build_synthetic_macho64(&[INSN_RET], &[("_f", 0x1000)], [1u8; 16], b"s");
    let mut lc_ut = [0u8; 16];
    lc_ut[0..4].copy_from_slice(&LC_UNIXTHREAD.to_le_bytes());
    lc_ut[4..8].copy_from_slice(&16u32.to_le_bytes());
    let old_sz = read_u32_le(&unixthread, 20).unwrap();
    let old_ncmds = read_u32_le(&unixthread, 16).unwrap();
    unixthread[16..20].copy_from_slice(&(old_ncmds + 1).to_le_bytes());
    unixthread[20..24].copy_from_slice(&(old_sz + 16).to_le_bytes());
    unixthread.splice(32 + old_sz as usize..32 + old_sz as usize, lc_ut);
    let err = validate_binary_bytes(&unixthread, &contract).unwrap_err();
    assert!(err.contains("LC_UNIXTHREAD"), "{err}");

    let mut trunc_main = build_synthetic_macho64(&[INSN_RET], &[("_f", 0x1000)], [1u8; 16], b"s");
    trunc_main[184 + 4..184 + 8].copy_from_slice(&16u32.to_le_bytes());
    assert!(validate_binary_bytes(&trunc_main, &contract).is_err());

    let mut bad_sec_attr = build_synthetic_macho64(&[INSN_RET], &[("_f", 0x1000)], [1u8; 16], b"s");
    let _ = S_ATTR_PURE_INSTRUCTIONS;
    bad_sec_attr[104 + 64..104 + 68].copy_from_slice(&S_ATTR_PURE_INSTRUCTIONS.to_le_bytes());
    assert!(validate_binary_bytes(&bad_sec_attr, &contract).is_ok());

    let oob_b = [encode_b(0x100), INSN_RET];
    let err = validate_binary_bytes(&build_synthetic_elf64(&oob_b, &[("f", 0x1000, 8)]), &contract).unwrap_err();
    assert!(err.contains("escapes aligned executable sections"), "{err}");
    let oob_bl = [encode_bl(0x100), INSN_RET];
    let err = validate_binary_bytes(&build_synthetic_elf64(&oob_bl, &[("f", 0x1000, 8)]), &contract).unwrap_err();
    assert!(err.contains("escapes aligned executable sections"), "{err}");
}

#[test]
fn rejects_fp_confusion_unbounded_switch_and_allows_bounded_table() {
    let contract = OrderingContract::verified_default();
    assert_eq!(decode_word(0xFD40_0020), DecodedInsn::FpLoad);
    assert_eq!(decode_word(0x3D80_0020), DecodedInsn::FpStore);

    let fp_spoof = [0x1000_0001u32, 0xFD40_0020, 0x8B00_0020, INSN_BR_X0, INSN_RET];
    let err = validate_binary_bytes(&build_synthetic_elf64(&fp_spoof, &[("f", 0x1000, 20)]), &contract).unwrap_err();
    assert!(err.contains("unverified indirect branch `br x0`"), "{err}");

    let reg_off_spoof = [0x1000_0000u32, 0xF861_6800, INSN_BR_X0, INSN_RET];
    let err = validate_binary_bytes(&build_synthetic_elf64(&reg_off_spoof, &[("f", 0x1000, 16)]), &contract).unwrap_err();
    assert!(err.contains("unverified indirect branch `br x0`"), "{err}");

    let add_w_spoof = [0x1000_0000u32, 0x1100_0000, 0xF940_0000, INSN_BR_X0, INSN_RET];
    assert!(validate_binary_bytes(&build_synthetic_elf64(&add_w_spoof, &[("f", 0x1000, 20)]), &contract).is_err());

    let add_lsl12_spoof = [0x1000_0000u32, 0x9140_4000, 0xF940_0000, INSN_BR_X0, INSN_RET];
    assert!(validate_binary_bytes(&build_synthetic_elf64(&add_lsl12_spoof, &[("f", 0x1000, 20)]), &contract).is_err());

    let disp_oob = [0x1000_0000u32, 0xF97F_FC00, INSN_BR_X0, INSN_RET];
    assert!(validate_binary_bytes(&build_synthetic_elf64(&disp_oob, &[("f", 0x1000, 16)]), &contract).is_err());

    let target = 0x1018u64;
    let tbl_ok = [
        0xF100_045F, // 0x1000: cmp x2, #1
        0x5400_00C8, // 0x1004: b.hi +24 -> 0x101c (ret)
        0x1000_00E1, // 0x1008: adr x1, +28 -> 0x1024 (table)
        0xF862_7820, // 0x100c: ldr x0, [x1, x2, lsl #3]
        INSN_BR_X0,  // 0x1010: br x0
        INSN_NOP,    // 0x1014
        INSN_RET,    // 0x1018: target 0
        INSN_RET,    // 0x101c: target 1
        INSN_NOP,    // 0x1020
        (target & 0xFFFF_FFFF) as u32,
        (target >> 32) as u32,
        (0x101Cu64 & 0xFFFF_FFFF) as u32,
        (0x101Cu64 >> 32) as u32,
        0x0000_0000, // udf #0 sentinel after embedded table data
    ];
    let elf_tbl = build_synthetic_elf64(&tbl_ok, &[("sw", 0x1000, (tbl_ok.len() * 4) as u64)]);
    let res = validate_binary_bytes(&elf_tbl, &contract);
    assert!(res.is_ok(), "{res:?}");

    let mut tbl_bad = tbl_ok;
    tbl_bad[11] = 0xDEAD_0000;
    assert!(validate_binary_bytes(
        &build_synthetic_elf64(&tbl_bad, &[("sw", 0x1000, (tbl_bad.len() * 4) as u64)]),
        &contract
    )
    .is_err());
}

#[test]
fn decodes_pac_privileged_exclusive_pairs_and_plain_ops() {
    let contract = OrderingContract::verified_default();
    let mut strict = contract.clone();
    strict.strict_atomic_symbols.push("atom".into());

    assert_eq!(decode_word(0xD61F_081F), DecodedInsn::Br { rn: 0 });
    assert_eq!(decode_word(0xD61F_0C1F), DecodedInsn::Br { rn: 0 });
    assert_eq!(decode_word(0xD71F_0800), DecodedInsn::Br { rn: 0 });
    assert_eq!(decode_word(0xD71F_0C00), DecodedInsn::Br { rn: 0 });
    assert_eq!(decode_word(0xD73F_0800), DecodedInsn::Blr { rn: 0 });
    assert_eq!(decode_word(0xD65F_0BFF), DecodedInsn::Ret { rn: 30 });
    assert_eq!(decode_word(0xD508_751F), DecodedInsn::Privileged("sys"));
    assert_eq!(decode_word(0xD528_0000), DecodedInsn::Privileged("sysl"));
    assert_eq!(decode_word(0xD6BF_03E0), DecodedInsn::Privileged("drps"));
    assert_eq!(decode_word(0xD4A0_0001), DecodedInsn::Privileged("dcps"));
    assert_eq!(decode_word(0xC87F_0020), DecodedInsn::Ldxr);
    assert_eq!(decode_word(0xC822_0020), DecodedInsn::Stxr);
    assert_eq!(decode_word(0xC87F_8020), DecodedInsn::Ldaxr);
    assert_eq!(decode_word(0xC822_8020), DecodedInsn::Stlxr);
    assert_eq!(decode_word(0xC8DF_7C20), DecodedInsn::Ldlar);
    assert_eq!(decode_word(0xC89F_7C20), DecodedInsn::Stllr);

    for bad in [
        0xD61F_081Fu32,
        0xD508_751Fu32,
        0xD528_0000u32,
        0xD6BF_03E0u32,
        0xD4A0_0001u32,
        0xC87F_0020u32,
        0xC822_0020u32,
        0xC8DF_7C20u32,
        0xC89F_7C20u32,
        0x5800_0040u32,
        0xA840_0420u32,
        0xA800_0420u32,
        0xF840_0820u32,
        0xF800_0820u32,
        0xA940_0420u32,
        0xA900_0420u32,
    ] {
        let bin = build_synthetic_elf64(&[bad, INSN_RET], &[("atom", 0x1000, 8)]);
        assert!(validate_binary_bytes(&bin, &strict).is_err(), "expected reject for {bad:#x}");
    }
    let exp = vec![MirSymbolExpectation {
        symbol: "atom".into(),
        forbid_relaxed_ops: true,
        ..Default::default()
    }];
    assert!(validate_mir_against_binary(
        &build_synthetic_elf64(&[0xA900_0420, INSN_RET], &[("atom", 0x1000, 8)]),
        &contract,
        &exp,
    )
    .is_err());
}

#[test]
fn rejects_overlapping_ro_segments_pt_gnu_stack_sig_linkedit_and_bad_uuid() {
    let table = encode_unwind_table(&[(0x101C8, 0x101C8, 1u32 << 16, 0)]);
    let words = rattle_unwind_text(0x1000);
    let mut ro_overlap = build_sectionless_elf64_with_rodata(&table, 0x4, &words, PF_X | 0x4);
    ro_overlap[56..58].copy_from_slice(&3u16.to_le_bytes());
    let mut ph2 = [0u8; 56];
    ph2[0..4].copy_from_slice(&PT_LOAD.to_le_bytes());
    ph2[4..8].copy_from_slice(&0x4u32.to_le_bytes());
    ph2[8..16].copy_from_slice(&0x1000u64.to_le_bytes());
    ph2[16..24].copy_from_slice(&0x1000u64.to_le_bytes());
    ph2[32..40].copy_from_slice(&(table.len() as u64).to_le_bytes());
    ph2[40..48].copy_from_slice(&(table.len() as u64).to_le_bytes());
    ro_overlap[64 + 2 * 56..64 + 3 * 56].copy_from_slice(&ph2);
    assert!(validate_binary_bytes(&ro_overlap, &OrderingContract::verified_rattle_arm64()).is_err());

    let mut gnu_stack = build_sectionless_elf64_with_rodata(&table, 0x4, &words, PF_X | 0x4);
    gnu_stack[56..58].copy_from_slice(&3u16.to_le_bytes());
    let mut ph_stk = [0u8; 56];
    ph_stk[0..4].copy_from_slice(&PT_GNU_STACK.to_le_bytes());
    ph_stk[4..8].copy_from_slice(&(PF_W | PF_X | 0x4).to_le_bytes());
    gnu_stack[64 + 2 * 56..64 + 3 * 56].copy_from_slice(&ph_stk);
    let err = validate_binary_bytes(&gnu_stack, &OrderingContract::verified_rattle_arm64()).unwrap_err();
    assert!(err.contains("PT_GNU_STACK"), "{err}");

    let mut ro_same_page = build_sectionless_elf64_with_rodata(&table, 0x4, &words, PF_X | 0x4);
    let mut ph_w = [0u8; 56];
    ph_w[0..4].copy_from_slice(&PT_LOAD.to_le_bytes());
    ph_w[4..8].copy_from_slice(&(PF_W | 0x4).to_le_bytes());
    ph_w[8..16].copy_from_slice(&0x1800u64.to_le_bytes());
    ph_w[16..24].copy_from_slice(&0x1800u64.to_le_bytes());
    ph_w[32..40].copy_from_slice(&16u64.to_le_bytes());
    ph_w[40..48].copy_from_slice(&16u64.to_le_bytes());
    ro_same_page[56..58].copy_from_slice(&3u16.to_le_bytes());
    ro_same_page[64 + 2 * 56..64 + 3 * 56].copy_from_slice(&ph_w);
    let err = validate_binary_bytes(&ro_same_page, &OrderingContract::verified_rattle_arm64()).unwrap_err();
    assert!(err.contains("writable"), "{err}");

    let mut sig_sym = build_synthetic_macho64(&[INSN_RET], &[("_main", 0x1000)], [1u8; 16], b"1234567890123456");
    let sym_off = read_u32_le(&sig_sym, 232 + 8).unwrap();
    let ncmds = read_u32_le(&sig_sym, 16).unwrap() as usize;
    let mut c = 32usize;
    for _ in 0..ncmds {
        let cmd = read_u32_le(&sig_sym, c).unwrap();
        let sz = read_u32_le(&sig_sym, c + 4).unwrap() as usize;
        if cmd == LC_CODE_SIGNATURE {
            sig_sym[c + 8..c + 12].copy_from_slice(&sym_off.to_le_bytes());
            sig_sym[c + 12..c + 16].copy_from_slice(&16u32.to_le_bytes());
        }
        c += sz;
    }
    let err = normalize_binary_for_relink(&sig_sym).unwrap_err();
    assert!(err.contains("LC_SYMTAB"), "{err}");

    let mut sig_fix = build_synthetic_macho64(&[INSN_RET], &[("_main", 0x1000)], [1u8; 16], b"1234567890123456");
    let mut fix = [0u8; 16];
    fix[0..4].copy_from_slice(&LC_DYLD_CHAINED_FIXUPS.to_le_bytes());
    fix[4..8].copy_from_slice(&16u32.to_le_bytes());
    let old_sz = read_u32_le(&sig_fix, 20).unwrap();
    let old_ncmds = read_u32_le(&sig_fix, 16).unwrap();
    sig_fix[16..20].copy_from_slice(&(old_ncmds + 1).to_le_bytes());
    sig_fix[20..24].copy_from_slice(&(old_sz + 16).to_le_bytes());
    sig_fix.splice(32 + old_sz as usize..32 + old_sz as usize, fix);
    let mut c = 32usize;
    let mut fix_off = 0u32;
    for _ in 0..(old_ncmds + 1) {
        let cmd = read_u32_le(&sig_fix, c).unwrap();
        let sz = read_u32_le(&sig_fix, c + 4).unwrap() as usize;
        if cmd == LC_CODE_SIGNATURE {
            fix_off = read_u32_le(&sig_fix, c + 8).unwrap();
        }
        c += sz;
    }
    let fix_cmd_off = 32 + old_sz as usize;
    sig_fix[fix_cmd_off + 8..fix_cmd_off + 12].copy_from_slice(&fix_off.to_le_bytes());
    sig_fix[fix_cmd_off + 12..fix_cmd_off + 16].copy_from_slice(&4u32.to_le_bytes());
    assert!(normalize_binary_for_relink(&sig_fix).is_err());

    let mut dup_uuid = build_synthetic_macho64(&[INSN_RET], &[("_main", 0x1000)], [1u8; 16], b"sig");
    let mut u2 = [0u8; 24];
    u2[0..4].copy_from_slice(&LC_UUID.to_le_bytes());
    u2[4..8].copy_from_slice(&24u32.to_le_bytes());
    let old_sz = read_u32_le(&dup_uuid, 20).unwrap();
    let old_ncmds = read_u32_le(&dup_uuid, 16).unwrap();
    dup_uuid[16..20].copy_from_slice(&(old_ncmds + 1).to_le_bytes());
    dup_uuid[20..24].copy_from_slice(&(old_sz + 24).to_le_bytes());
    dup_uuid.splice(32 + old_sz as usize..32 + old_sz as usize, u2);
    assert!(validate_binary_bytes(&dup_uuid, &OrderingContract::verified_default()).is_err());

    let mut bad_uuid = build_synthetic_macho64(&[INSN_RET], &[("_main", 0x1000)], [1u8; 16], b"sig");
    bad_uuid[208 + 4..208 + 8].copy_from_slice(&20u32.to_le_bytes());
    assert!(validate_binary_bytes(&bad_uuid, &OrderingContract::verified_default()).is_err());
}

#[test]
fn verifies_full_barrier_msg_and_long_jump_abort_stub() {
    let mut ro = encode_unwind_table(&[(0x101C8, 0x101C8, 1u32 << 16, 0)]);
    let msg_off = 0x1000u32 + ro.len() as u32;
    ro.extend_from_slice(BARRIER_MSG);

    let mut words = rattle_unwind_text(0x1000);
    let stub_off = 0x10000u32 + (words.len() as u32) * 4;
    let mlo = msg_off & 0xFFFF;
    let mhi = (msg_off >> 16) & 0xFFFF;
    words.extend_from_slice(&[
        0xD280_0040,
        0xD280_0001 | (mlo << 5),
        0xF2A0_0001 | (mhi << 5),
        0x8B01_0361,
        0xD280_0B22,
        0xD280_0808,
        0xD400_0001,
        0x0000_0000,
    ]);
    let slo = stub_off & 0xFFFF;
    let shi = (stub_off >> 16) & 0xFFFF;
    words[104] = 0xD280_0010 | (slo << 5);
    words[105] = 0xF2A0_0010 | (shi << 5);
    words[106] = 0x8B10_0370;
    words[107] = INSN_BR_X16;

    let ok = build_sectionless_elf64_with_rodata(&ro, 0x4, &words, PF_X | 0x4);
    let res = validate_binary_bytes(&ok, &OrderingContract::verified_rattle_arm64());
    assert!(res.is_ok(), "{res:?}");

    let trunc_ro = ro[..ro.len() - 32].to_vec();
    let bad = build_sectionless_elf64_with_rodata(&trunc_ro, 0x4, &words, PF_X | 0x4);
    assert!(validate_binary_bytes(&bad, &OrderingContract::verified_rattle_arm64()).is_err());
}

#[test]
fn macho_same_address_symbols_and_relink_digest_recomputed() {
    let words = [INSN_STR, INSN_RET, INSN_RET];
    let macho = build_synthetic_macho64(
        &words,
        &[("_alias_a", 0x1000), ("_main", 0x1000), ("_after", 0x1008)],
        [1u8; 16],
        b"sig",
    );
    let mut strict = OrderingContract::verified_default();
    strict.strict_atomic_symbols.push("alias_a".into());
    let err = validate_binary_bytes(&macho, &strict).unwrap_err();
    assert!(err.contains("alias_a"), "{err}");

    let dir = std::env::temp_dir().join(format!("danger-relink-digest-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let a = dir.join("a.elf");
    let b = dir.join("b.elf");
    let r = dir.join("r.json");
    let elf_a = build_synthetic_elf64(&[INSN_RET], &[("f", 0x1000, 4)]);
    let elf_b = build_synthetic_elf64(&[INSN_NOP], &[("f", 0x1000, 4)]);
    let pass_digest = validate_binary_bytes(&elf_a, &OrderingContract::verified_default())
        .unwrap()
        .verdict_digest;
    std::fs::write(&a, elf_a).unwrap();
    std::fs::write(&b, elf_b).unwrap();
    let code = run(&[
        a.into_os_string(),
        "--relink-check".into(),
        b.into_os_string(),
        "--receipt".into(),
        r.clone().into_os_string(),
        "--json".into(),
    ])
    .unwrap();
    assert_eq!(code, ExitCode::from(1));
    let receipt = crate::cargo::json::Json::parse(&std::fs::read_to_string(&r).unwrap()).unwrap();
    let fail_digest = receipt.get("arm64_validate_digest").text();
    assert_eq!(fail_digest.len(), 64);
    assert_ne!(fail_digest, pass_digest);
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn round4_hardens_switch_tables_x27_fallthrough_symbols_lor_neon_and_dysymtab() {
    let contract = OrderingContract::verified_default();

    // Finding 1: unvalidated relative offset (jumps outside .text) rejected
    let bad_rel = [
        0x1000_0010, // adr x16, #0 (word value is 0x1000_0010!)
        0xB940_0209, // ldr w9, [x16, #0]
        0x8B09_0210, // add x16, x16, x9
        INSN_BR_X16,
        INSN_RET,
    ];
    assert!(validate_binary_bytes(&build_synthetic_elf64(&bad_rel, &[("f", 0x1000, 20)]), &contract).is_err());

    // Finding 1: b.hi #4 (does not skip past br) rejected
    let bad_bhi = [
        0xF100_045F, // cmp x2, #1
        0x5400_0028, // b.hi +4 (next insn, NOT past br!)
        0x1000_00C1, // adr x1, +24
        0xF862_7820, // ldr x0, [x1, x2, lsl #3]
        INSN_BR_X0,
        INSN_RET,
        0x1014,
        0,
        0x1014,
        0,
        0,
    ];
    assert!(validate_binary_bytes(&build_synthetic_elf64(&bad_bhi, &[("f", 0x1000, (bad_bhi.len() * 4) as u64)]), &contract).is_err());

    // Finding 1: 32-bit cmp w2 with 64-bit lsl #3 rejected
    let bad_cmp_w = [
        0x7100_045F, // cmp w2, #1 (32-bit only!)
        0x5400_0088, // b.hi +16 -> 0x1014 (ret)
        0x1000_0081, // adr x1, +16 -> 0x1018 (table)
        0xF862_7820, // ldr x0, [x1, x2, lsl #3] (indexes by full X2!)
        INSN_BR_X0,
        INSN_RET,
        0x1014,
        0,
        0x1014,
        0,
        0,
    ];
    assert!(validate_binary_bytes(&build_synthetic_elf64(&bad_cmp_w, &[("f", 0x1000, (bad_cmp_w.len() * 4) as u64)]), &contract).is_err());

    // Finding 1: 32-bit sub w2 + cmp w2 + lsl #3 accepted
    let good_cmp_w = [
        0x5100_0442, // sub w2, w2, #1 (zero-extends x2)
        0x7100_045F, // cmp w2, #1
        0x5400_0088, // b.hi +16 -> 0x1018 (ret)
        0x1000_0081, // adr x1, +16 -> 0x101c (table)
        0xF862_7820, // ldr x0, [x1, x2, lsl #3]
        INSN_BR_X0,
        INSN_RET,
        0x1018,
        0,
        0x1018,
        0,
        0,
    ];
    let res = validate_binary_bytes(&build_synthetic_elf64(&good_cmp_w, &[("f", 0x1000, (good_cmp_w.len() * 4) as u64)]), &contract);
    assert!(res.is_ok(), "{res:?}");

    // Finding 1: base-register post-index writeback invalidates base_addrs
    let wb_base = [
        0x1000_00A1, // adr x1, +20
        0xF840_8423, // ldr x3, [x1], #8 (writeback mutates x1)
        0xF940_0020, // ldr x0, [x1]
        INSN_BR_X0,
        INSN_RET,
        0x1010,
        0,
        0,
    ];
    assert!(validate_binary_bytes(&build_synthetic_elf64(&wb_base, &[("f", 0x1000, (wb_base.len() * 4) as u64)]), &contract).is_err());

    // Finding 2: insn_writes_gpr covers FP-to-GPR, UMOV/SMOV, LDNP, LDAXP, CASPAL, writeback
    for (name, w) in [
        ("fmov_x27_d0", 0x9E66_001Bu32),
        ("fcvtzs_x27_d0", 0x9E78_001Bu32),
        ("umov_x27_v0d0", 0x4E08_3C1Bu32),
        ("smov_x27_v0s0", 0x4E04_2C1Bu32),
        ("ldnp_rt2_x27", 0xA840_6C20u32),
        ("ldaxp_rt2_x27", 0xC87F_EC20u32),
        ("caspal_rs1_x27", 0x487A_FC20u32),
        ("str_wb_x27", 0xF800_8760u32),
        ("stp_wb_x27", 0xA9BF_0760u32),
    ] {
        assert!(insn_writes_gpr(w, 27), "expected insn_writes_gpr({name} = {w:#x}, 27) == true");
    }

    // Finding 2: whole-binary x27 clobber >32 nops before long jump rejected
    let rattle_c = OrderingContract::verified_rattle_arm64();
    let mut far_clobber = vec![0xAA00_03FB]; // mov x27, x0
    far_clobber.extend(std::iter::repeat_n(INSN_NOP, 36));
    far_clobber.extend_from_slice(&[
        0xD280_0010,
        0xF2A0_0010 | ((0x10000u32 >> 16) << 5),
        0x8B10_0370,
        INSN_BR_X16,
        INSN_RET,
    ]);
    let mut far_elf = build_sectionless_elf64_with_rodata(&[0u8; 16], 0x4, &far_clobber, PF_X | 0x4);
    far_elf[56..58].copy_from_slice(&2u16.to_le_bytes());
    let err = validate_binary_bytes(&far_elf, &rattle_c).unwrap_err();
    assert!(err.contains("x27"), "{err}");

    // Finding 2: bl helper that clobbers x27 rejected
    let mut helper_clobber = vec![
        encode_bl(20),
        0xD280_0010,
        0xF2A0_0010,
        0x8B10_0370,
        INSN_BR_X16,
        0xAA00_03FB, // helper: mov x27, x0
        INSN_RET,
    ];
    helper_clobber[1] = 0xD280_0010;
    helper_clobber[2] = 0xF2A0_0010 | ((0x10000u32 >> 16) << 5);
    let helper_elf = build_sectionless_elf64_with_rodata(&[0u8; 16], 0x4, &helper_clobber, PF_X | 0x4);
    let err = validate_binary_bytes(&helper_elf, &rattle_c).unwrap_err();
    assert!(err.contains("x27"), "{err}");

    // Finding 3: ELF64 misaligned p_offset % 4096 != p_vaddr % 4096 rejected
    let mut miscong = build_synthetic_elf64(&[INSN_RET], &[("f", 0x1000, 4)]);
    miscong[64 + 8..64 + 16].copy_from_slice(&0x1004u64.to_le_bytes());
    assert!(validate_binary_bytes(&miscong, &contract).unwrap_err().contains("congruence"));

    // Finding 3: executable section fall-through ([nop]) rejected on ELF64 and Mach-O64
    assert!(validate_binary_bytes(&build_synthetic_elf64(&[INSN_NOP], &[("f", 0x1000, 4)]), &contract).unwrap_err().contains("fall through"));
    assert!(validate_binary_bytes(&build_synthetic_macho64(&[INSN_NOP], &[("_f", 0x1000)], [1u8; 16], b"s"), &contract).unwrap_err().contains("fall through"));

    // Finding 3: branch targeting trailing nop rejected
    let jmp_nop = [0x1400_0002, INSN_RET, INSN_NOP];
    assert!(validate_binary_bytes(&build_synthetic_elf64(&jmp_nop, &[("f", 0x1000, 12)]), &contract).unwrap_err().contains("fall through"));

    // Finding 4.2: Rattle Linux 9-word set_flush_to_zero accepted under verified_rattle_arm64
    let mut ftz = RATTLE_LINUX_SET_FTZ_WORDS.to_vec();
    ftz.push(INSN_RET);
    let ftz_elf = build_sectionless_elf64_with_rodata(&[0u8; 16], 0x4, &ftz, PF_X | 0x4);
    assert!(validate_binary_bytes(&ftz_elf, &rattle_c).is_ok());

    // Finding 4.3: indirect call with global argument does not extract @.str.0 as callee
    let ir = "define void @caller() {\n  call void %fn(ptr @.str.0)\n  call void @real_target(ptr @.str.1)\n  ret void\n}\n";
    let exps = extract_mir_expectations_from_ir(ir);
    assert_eq!(exps.len(), 1);
    assert_eq!(exps[0].expected_call_targets, vec!["real_target".to_string()]);

    // Finding 5: overlapping runtime-justified symbol rejected
    let forged_rt = build_synthetic_elf64(
        &[INSN_BRK_0, INSN_RET],
        &[("rattle_resource_abort", 0x1000, 8), ("decoy", 0x1000, 8)],
    );
    assert!(validate_binary_bytes(
        &forged_rt,
        &OrderingContract::verified_default().with_rattle_runtime_justifications()
    ).unwrap_err().contains("overlaps"));

    // Finding 5: invalid sh_link >= e_shnum rejected
    let mut bad_link = build_synthetic_elf64(&[INSN_RET], &[("f", 0x1000, 4)]);
    let shoff = u64::from_le_bytes(bad_link[40..48].try_into().unwrap()) as usize;
    bad_link[shoff + 2 * 64 + 40..shoff + 2 * 64 + 44].copy_from_slice(&99u32.to_le_bytes());
    assert!(validate_binary_bytes(&bad_link, &contract).unwrap_err().contains("sh_link"));

    // Finding 6: forbid_relaxed_ops rejects relaxed atomics even under --weak
    let weak = OrderingContract::verified_weak();
    let exp_strict = vec![MirSymbolExpectation {
        symbol: "atom".into(),
        forbid_relaxed_ops: true,
        ..Default::default()
    }];
    for w in [INSN_LDXR, INSN_STXR, INSN_LDADD, INSN_CAS, 0xC8DF_7C20, 0xC89F_7C20] {
        assert!(validate_mir_against_binary(
            &build_synthetic_elf64(&[w, INSN_RET], &[("atom", 0x1000, 8)]),
            &weak,
            &exp_strict,
        ).is_err(), "expected forbid_relaxed_ops to reject {w:#x}");
    }

    // Finding 6: NEON LD1/ST1 decoded as FpLoad/FpStore and rejected in strict atomic symbol
    assert_eq!(decode_word(0x4C40_7020), DecodedInsn::FpLoad); // ld1 {v0.16b}, [x1]
    assert_eq!(decode_word(0x4C00_7020), DecodedInsn::FpStore); // st1 {v0.16b}, [x1]
    assert_eq!(decode_word(0x4CDF_7020), DecodedInsn::FpLoad); // ld1 post-index

    // Finding 6: ARMv8.8 BC.cond decoded and OOB target rejected
    assert!(matches!(decode_word(0x5400_0030), DecodedInsn::BcCond { cond: 0, offset: 4 }));
    assert!(validate_binary_bytes(&build_synthetic_elf64(&[0x5400_0810, INSN_RET], &[("f", 0x1000, 8)]), &contract).is_err());

    // Finding 6: LC_DYSYMTAB overlap with LC_CODE_SIGNATURE rejected
    let mut macho_dy = build_synthetic_macho64(&[INSN_RET], &[("_main", 0x1000)], [1u8; 16], b"1234567890123456");
    let old_sz = read_u32_le(&macho_dy, 20).unwrap();
    let old_ncmds = read_u32_le(&macho_dy, 16).unwrap();
    let mut sig_off = 0u32;
    let mut cur = 32usize;
    for _ in 0..old_ncmds {
        let cmd = read_u32_le(&macho_dy, cur).unwrap();
        let sz = read_u32_le(&macho_dy, cur + 4).unwrap() as usize;
        if cmd == LC_SEGMENT_64 {
            let foff = u64::from_le_bytes(macho_dy[cur + 40..cur + 48].try_into().unwrap()) + 80;
            macho_dy[cur + 40..cur + 48].copy_from_slice(&foff.to_le_bytes());
            let soff = read_u32_le(&macho_dy, cur + 72 + 48).unwrap() + 80;
            macho_dy[cur + 72 + 48..cur + 72 + 52].copy_from_slice(&soff.to_le_bytes());
        } else if cmd == LC_SYMTAB {
            let symoff = read_u32_le(&macho_dy, cur + 8).unwrap() + 80;
            let stroff = read_u32_le(&macho_dy, cur + 16).unwrap() + 80;
            macho_dy[cur + 8..cur + 12].copy_from_slice(&symoff.to_le_bytes());
            macho_dy[cur + 16..cur + 20].copy_from_slice(&stroff.to_le_bytes());
        } else if cmd == LC_CODE_SIGNATURE {
            sig_off = read_u32_le(&macho_dy, cur + 8).unwrap() + 80;
            macho_dy[cur + 8..cur + 12].copy_from_slice(&sig_off.to_le_bytes());
        }
        cur += sz;
    }
    let mut dy = [0u8; 80];
    dy[0..4].copy_from_slice(&binary::LC_DYSYMTAB.to_le_bytes());
    dy[4..8].copy_from_slice(&80u32.to_le_bytes());
    dy[56..60].copy_from_slice(&sig_off.to_le_bytes()); // indirectsymoff
    dy[60..64].copy_from_slice(&4u32.to_le_bytes()); // nindirectsyms
    macho_dy[16..20].copy_from_slice(&(old_ncmds + 1).to_le_bytes());
    macho_dy[20..24].copy_from_slice(&(old_sz + 80).to_le_bytes());
    macho_dy.splice(32 + old_sz as usize..32 + old_sz as usize, dy);
    let err = normalize_binary_for_relink(&macho_dy).unwrap_err();
    assert!(err.contains("LC_DYSYMTAB"), "{err}");

    for (name, w) in [
        ("fadd_d27_d0_d1", 0x1E61_281Bu32),
        ("fmov_d27_x0", 0x9E67_001Bu32),
        ("scvtf_d27_x0", 0x9E62_001Bu32),
        ("clrex", 0xD503_3F5Fu32),
    ] {
        assert!(!insn_writes_gpr(w, 27), "expected insn_writes_gpr({name} = {w:#x}, 27) == false");
    }

    let mut stub_words = vec![
        0xD280_0010,
        0xF2A0_0030,
        0x8B10_0370,
        INSN_BR_X16,
    ];
    let overflow_start = stub_words.len();
    stub_words.extend_from_slice(&[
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
        0xD280_0808,
        0xD400_0001,
        0xD420_0040,
    ]);
    let overflow_msg_idx = stub_words.len();
    let mut ov_msg = bytes_to_padded_le_words(
        b"the program ran out of stack. Look for recursion that does not end, or do the work in a thread with a larger `stack_size`\n",
    );
    ov_msg.extend(bytes_to_padded_le_words(
        b"the program ran out of memory, or used a type that is too large\n",
    ));
    stub_words.extend_from_slice(&ov_msg);
    stub_words.extend_from_slice(&[
        0x1000_00C1,
        0xD280_0282,
        0xD280_0040,
        0xD280_0808,
        0xD400_0001,
        0x0000_0000,
    ]);
    stub_words.extend(bytes_to_padded_le_words(b"index out of bounds\n"));
    let _ = overflow_start;

    let stub_ok = build_sectionless_elf64_with_rodata(&[0u8; 16], 0x4, &stub_words, PF_X | 0x4);
    let res = validate_binary_bytes(&stub_ok, &rattle_c);
    assert!(res.is_ok(), "{res:?}");

    let mut stub_jump = stub_words.clone();
    let delta_words = (overflow_msg_idx as u32) & 0x03FF_FFFF;
    stub_jump[0] = 0x1400_0000 | delta_words;
    let stub_jump_elf = build_sectionless_elf64_with_rodata(&[0u8; 16], 0x4, &stub_jump, PF_X | 0x4);
    let err = validate_binary_bytes(&stub_jump_elf, &rattle_c).unwrap_err();
    assert!(err.contains("embedded Rattle runtime message bytes"), "{err}");

    let mut stub_tamper = stub_words;
    stub_tamper[overflow_msg_idx] ^= 1;
    let stub_tamper_elf = build_sectionless_elf64_with_rodata(&[0u8; 16], 0x4, &stub_tamper, PF_X | 0x4);
    assert!(validate_binary_bytes(&stub_tamper_elf, &rattle_c).is_err());
}
