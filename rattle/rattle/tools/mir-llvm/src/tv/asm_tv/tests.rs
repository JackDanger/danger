use super::*;

// Unit fixtures start after object binding. Full binary binding is tested below.
const ARM: &str = "\0E 0 0 _f\n\0kernel.o: file format mach-o arm64
Disassembly of section __TEXT,__text:
0000000000000000 <_f>:
0000000000000000 <ltmp0>:
";
const X86: &str = "\0E 0 0 f\n\0kernel.o: file format elf64-x86-64
Disassembly of section .text:
0000000000000000 <f>:
";

fn scalar(text: &str, target: Target) -> Result<Vec<Exit>> {
    let sig = Sig {
        name: "f".into(),
        params: vec![Param::Int {
            bits: 32,
            signed: false,
        }],
        ret: 32,
        signed: false,
    };
    lift(text, &sig, &sig.args(), target, target == Target::Aarch64)
}

fn assert_rejected(text: &str, target: Target) {
    if let Ok(exits) = scalar(text, target) {
        let mut failed = State::new();
        failed.require(&Bv::bool(false));
        assert!(
            exits.iter().any(|x| x.state.bad == failed.bad),
            "{text} was accepted"
        );
    }
}

#[test]
fn reads_actual_immediate_at_macho_alias() {
    let normal = format!("{ARM}0: 52800020\tmov\tw0, #1 ; =0x1\n4: d65f03c0\tret");
    let changed = normal.replace("52800020", "52800040").replace("#1", "#2");
    for (text, expected) in [(normal, 1), (changed, 2)] {
        let exits = scalar(&text, Target::Aarch64).unwrap();
        assert_eq!(exits.len(), 1);
        assert_eq!(exits[0].state.bad, Bv::bool(false));
        assert_eq!(exits[0].value.constant(), Some(expected));
    }
}

#[test]
fn refuses_unsafe_or_incomplete_control_flow() {
    for body in [
        "0: 14000000\tb\t0x0 <_f>",
        "0: 14000001\tb\t0x4 <_f+0x4>\n0: ARM64_RELOC_BRANCH26\t_bad\n4: d65f03c0\tret",
        "0: 14000001\tb\t0x4 <_g>\n4 <_g>:\n4: d65f03c0\tret",
        "0: 2a0003f3\tmov\tw19, w0\n4: d65f03c0\tret",
        "0: d503201f\tnop\n8: d65f03c0\tret",
        "0: d4200000\tbrk\t#0\n4: d65f03c0\tret",
        "0: 54000020\tb.eq\t0x4\n4: d65f03c0\tret",
    ] {
        assert_rejected(&format!("{ARM}{body}"), Target::Aarch64);
    }
    for body in [
        "0: 89 f8\tmov\teax, edi\n2: eb fd\tjmp\t0x1",
        "0: 89 fb\tmov\tebx, edi\n2: c3\tret",
        "0: b8 00 00 00 00\tmov\teax, 0\n1: R_X86_64_32\tfoo\n5: c3\tret",
        "0: 89 f8\tmov\teax, edi\n2: c2 08 00\tret\t8",
    ] {
        assert_rejected(&format!("{X86}{body}"), Target::X86_64);
    }
}

#[test]
fn unsupported_branch_still_has_a_failed_obligation() {
    let text = format!("{ARM}0: 34000040\tcbz\tw0, 0x8\n4: d65f03c0\tret\n8: d4200000\tbrk\t#0");
    let exits = scalar(&text, Target::Aarch64).unwrap();
    assert_eq!(exits.len(), 2);
    assert_eq!(exits[0].state.bad, Bv::bool(false));
    assert_rejected(&text, Target::Aarch64);
}

#[test]
fn intel_subregister_preserves_high_bits() {
    let text =
        format!("{X86}0: b8 34 12 00 00\tmov\teax, 4660\n5: b0 ff\tmov\tal, 255\n7: c3\tret");
    let exits = scalar(&text, Target::X86_64).unwrap();
    let expected = lit(56, 0x12).concat(&lit(8, 0xff)).trunc(32);
    assert_eq!(exits[0].state.bad, Bv::bool(false));
    assert_eq!(exits[0].value, expected);
}

#[test]
fn high_bytes_preserve_both_neighboring_parts_and_rex_changes_the_operand() {
    let decode = |body: &str| {
        let mut exits = scalar(&format!("{X86}{body}"), Target::X86_64).unwrap();
        assert_eq!(exits.len(), 1);
        let exit = exits.remove(0);
        assert!(
            exit.state.incomplete.is_none(),
            "{:?}",
            exit.state.incomplete
        );
        assert_eq!(exit.state.bad, Bv::bool(false));
        exit.value
    };
    let x = Bv::var(32, "arg0");
    let mut checker = super::super::smt::Checker::default();
    let expected = x.and(&lit(32, 0xffff00ff)).or(&lit(32, 0x5600));
    for code in [
        "0: 89 f8\tmov\teax, edi\n2: b4 56\tmov\tah, 86\n4: c3\tret",
        "0: 89 f9\tmov\tecx, edi\n2: b5 56\tmov\tch, 86\n4: 89 c8\tmov\teax, ecx\n6: c3\tret",
        "0: 89 fa\tmov\tedx, edi\n2: b6 56\tmov\tdh, 86\n4: 89 d0\tmov\teax, edx\n6: c3\tret",
    ] {
        checker
            .exclude("high byte write", &decode(code).ne(&expected))
            .unwrap();
    }
    let read = decode("0: 89 fa\tmov\tedx, edi\n2: 0f b6 c6\tmovzx\teax, dh\n5: c3\tret");
    checker
        .exclude("high byte read", &read.ne(&x.extract(15, 8).zext(32)))
        .unwrap();
    checker.feasible(&read.ne(&x.trunc(8).zext(32))).unwrap();
    let partial = decode("0: b4 56\tmov\tah, 86\n2: c3\tret");
    // Writing AH alone cannot turn an arbitrary EAX into a constant.
    checker.feasible(&partial.ne(&lit(32, 0x5600))).unwrap();
    checker
        .exclude(
            "known middle byte",
            &partial.extract(15, 8).ne(&lit(8, 0x56)),
        )
        .unwrap();
    for body in [
        "0: b7 56\tmov\tbh, 86\n2: 89 f8\tmov\teax, edi\n4: c3\tret",
        "0: 89 fa\tmov\tedx, edi\n2: 40 0f b6 c6\tmovzx\teax, dh\n6: c3\tret",
    ] {
        assert_rejected(&format!("{X86}{body}"), Target::X86_64);
    }
}

#[test]
fn induction_checks_loop_carried_counter_and_stride() {
    let sig = Sig {
        name: "f".into(),
        params: vec![
            Param::Ptr {
                len: 1,
                writable: false,
            },
            Param::Int {
                bits: 64,
                signed: false,
            },
        ],
        ret: 32,
        signed: false,
    };
    let args = sig.args();
    let plan = Plan {
        n: args[1].clone(),
        reverse: None,
    };
    let text = format!(
        "{ARM}0: b4000081\tcbz\tx1, 0x10
4: 38401408\tldrb\tw8, [x0], #1
8: f1000421\tsubs\tx1, x1, #1
c: 54ffffc1\tb.ne\t0x4
10: 52800020\tmov\tw0, #1
14: d65f03c0\tret"
    );
    let next = |code: &str| {
        let s = segments(code, &sig, &args, Target::Aarch64, true, &plan).unwrap();
        assert_eq!(s.entry.len(), 2);
        assert_eq!(s.bodies.len(), 1);
        s.bodies[0]
            .edges
            .iter()
            .find_map(|e| {
                if let End::Next { cursor, .. } = &e.end {
                    Some((cursor.clone(), e.state.bad.clone()))
                } else {
                    None
                }
            })
            .unwrap()
    };
    let (cursor, bad) = next(&text);
    let changed = next(
        &text
            .replace("f1000421", "f1000821")
            .replace("x1, x1, #1", "x1, x1, #2"),
    );
    assert_eq!(cursor, changed.0);
    assert_ne!(
        bad, changed.1,
        "tampering with the live counter went undetected"
    );
    let changed = next(
        &text
            .replace("38401408", "38402408")
            .replace("[x0], #1", "[x0], #2"),
    );
    assert_ne!(
        cursor, changed.0,
        "tampering with the post-index went undetected"
    );
}

// Minimal 64-bit Mach-O with an external and a private alias at address
// zero. These binary fixtures require no compiler or cross target to test.
fn put32(obj: &mut [u8], at: usize, value: u32) {
    obj[at..at + 4].copy_from_slice(&value.to_le_bytes());
}
fn arm_object() -> Vec<u8> {
    let mut b = vec![0; 292];
    for (at, x) in [
        (0, 0xfeedfacf),
        (4, 0x0100000c),
        (12, 1),
        (16, 3),
        (20, 200),
        (32, 0x19),
        (36, 152),
        (96, 1), // LC_SEGMENT_64
        (144, 8),
        (152, 232),
        (156, 2),
        (168, 0x80000400),
        (184, 2),
        (188, 24),
        (192, 240),
        (196, 2),
        (200, 272),
        (204, 10), // LC_SYMTAB
        (208, 0x32),
        (212, 24),
        (216, 1), // LC_BUILD_VERSION for macOS
        (232, 0x52800020),
        (236, 0xd65f03c0),
        (240, 1),
        (244, 0x10f),
        (256, 4),
        (260, 0x10e),
    ] {
        put32(&mut b, at, x);
    }
    b[104..110].copy_from_slice(b"__text");
    b[120..126].copy_from_slice(b"__TEXT");
    b[272..282].copy_from_slice(b"\0_f\0ltmp0\0");
    b
}

#[test]
fn binds_actual_bytes_aliases_and_relocation_sites() {
    let obj = arm_object();
    let text = format!(
        "{}0: 52800020\tmov\tw0, #1\n4: d65f03c0\tret",
        ARM.rsplit_once('\0').unwrap().1
    );
    let bind = |obj: &[u8]| bind_object(&text, obj, Target::Aarch64, true);
    let code = bind(&obj).unwrap();
    let exits = scalar(&code, Target::Aarch64).unwrap();
    assert_eq!(exits[0].value.constant(), Some(1));
    assert!(scalar(&text, Target::Aarch64).is_err());
    for (at, new) in [
        (8, 2),            // arm64e
        (16, 2),           // ignored build command
        (156, 1),          // underaligned instruction section
        (216, 2),          // iOS
        (228, 1),          // truncated build tool array
        (232, 0x52800040), // machine immediate
        (248, 4),          // exported entry
        (264, 4),          // alias entry
        (144, 4),          // dropped RET
        (152, u32::MAX),   // overflowing/truncated section
    ] {
        let mut tampered = obj.clone();
        put32(&mut tampered, at, new);
        assert!(bind(&tampered).is_err());
    }
    let mut extra = obj.clone();
    put32(&mut extra, 160, 284);
    put32(&mut extra, 164, 1);
    put32(&mut extra, 288, 0x2d000000);
    assert!(bind(&extra).is_err(), "omitted relocation accepted");
    let mut local = obj;
    local[244] = 0x0e;
    assert!(scalar(&bind(&local).unwrap(), Target::Aarch64).is_err());
}

#[test]
fn x86_padding_is_outside_the_export_and_undefined_flags_fail() {
    let text = format!("{X86}0: 89 f8\tmov\teax, edi\n2: c3\tret");
    assert_eq!(
        scalar(&text, Target::X86_64).unwrap()[0].state.bad,
        Bv::bool(false)
    );
    // Same disassembly, but RET lies in padding after the function.
    assert_rejected(&text.replace("E 0 0 f", "E 0 2 f"), Target::X86_64);
    for body in [
        "0: 89 f8\tmov\teax, edi\n1: R_X86_64_32\tfoo\n2: c3\tret",
        "0: 0f af ff\timul\tedi, edi\n3: 74 02\tje\t0x7\n5: 89 f8\tmov\teax, edi\n7: c3\tret",
        "0: 48 89 f8\tmov\trax, rdi\n3: 48 89 c4\tmov\trsp, rax\n6: c3\tret",
    ] {
        assert_rejected(&format!("{X86}{body}"), Target::X86_64);
    }
}

#[test]
fn sse_constants_come_from_local_aligned_read_only_relocations() {
    let text = format!(
        "{}0: 66 0f 6f 05 00 00 00 00\tmovdqa\txmm0, xmmword ptr [rip]
4: R_X86_64_PC32\t.LC-0x4
8: 89 f8\tmov\teax, edi
a: c3\tret",
        X86.rsplit_once('\0').unwrap().1
    );
    let mut obj = vec![0; 608];
    obj[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    for (at, n) in [
        (16, 1 | (62 << 16)),
        (20, 1),
        (40, 64),
        (52, 64),
        (58, 64 | (6 << 16)),
        (62, 3), // ELF header
        (128, 1),
        (132, 1),
        (136, 6),
        (152, 448),
        (160, 11), // text
        (196, 1),
        (200, 0x12),
        (216, 464),
        (224, 16),
        (240, 16),
        (248, 16), // constants
        (260, 3),
        (280, 480),
        (288, 13), // string table
        (324, 2),
        (344, 512),
        (352, 72),
        (360, 3),
        (376, 24), // symbols
        (388, 4),
        (408, 584),
        (416, 24),
        (424, 4),
        (428, 1),
        (440, 24), // RELA
        (536, 9),
        (540, 2 << 16), // .LC
        (560, 7),
        (564, 0x12 | (1 << 16)),
        (576, 11), // f
        (584, 4),
        (592, 2),
        (596, 1), // R_X86_64_PC32
    ] {
        put32(&mut obj, at, n);
    }
    obj[448..459].copy_from_slice(&[0x66, 0x0f, 0x6f, 0x05, 0, 0, 0, 0, 0x89, 0xf8, 0xc3]);
    obj[464..480].copy_from_slice(&0x1234_u128.to_le_bytes());
    obj[480..493].copy_from_slice(b"\0.text\0f\0.LC\0");
    obj[600..608].copy_from_slice(&(-4_i64).to_le_bytes());
    let bind = |obj: &[u8]| bind_object(&text, obj, Target::X86_64, false).unwrap();
    let value = |obj: &[u8]| {
        decode::parse(&bind(obj), "f", Target::X86_64, false)
            .unwrap()
            .insns[&0]
            .vector
    };
    assert_eq!(value(&obj), Some(0x1234));
    for (at, n) in [
        (7, 9),   // wrong OS ABI
        (8, 1),   // wrong ABI version
        (20, 2),  // unknown ELF version
        (48, 1),  // target-specific flags
        (52, 32), // header size
        (176, 3), // invalid .text alignment
    ] {
        let mut bad = obj.clone();
        put32(&mut bad, at, n);
        assert!(bind_object(&text, &bad, Target::X86_64, false).is_err());
    }
    let mut changed = obj.clone();
    changed[464] = 0xff;
    assert_eq!(value(&changed), Some(0x12ff));
    for (at, n) in [
        (540, 0x10 | (2 << 16)), // interposable
        (600, 0),                // addend changed
        (200, 3),                // writable
        (240, 8),                // insufficient alignment
    ] {
        let mut bad = obj.clone();
        put32(&mut bad, at, n);
        assert_eq!(value(&bad), None);
        assert_rejected(&bind(&bad), Target::X86_64);
    }
}

#[test]
fn arm_operands_are_bound_to_instruction_fields() {
    // Condition code 8 and register 17 exercise the low five bits next
    // to the signed branch displacement. Neither contributes to the PC.
    let check = |body: &str| scalar(&format!("{ARM}{body}"), Target::Aarch64);
    for (actual, forged) in [
        ("0: 54000428\tb.hi\t0x84", "0: 54000428\tb.hi\t0x85"),
        ("0: 54000428\tb.hi\t0x84", "0: 54000428\tb.ls\t0x84"),
        ("0: 34000051\tcbz\tw17, 0x8", "0: 34000051\tcbz\tw1, 0x8"),
        ("0: b5000051\tcbnz\tx17, 0x8", "0: b5000051\tcbnz\tw17, 0x8"),
        ("0: 14000002\tb\t0x8", "0: 14000002\tb\t0xc"),
        ("0: 52800020\tmov\tw0, #1", "0: 52800020\tmov\tw0, #2"),
        ("0: 12800000\tmov\tw0, #-1", "0: 12800000\tmov\tw0, #0"),
        (
            "0: f2c01e09\tmovk\tx9, #240, lsl #32",
            "0: f2c01e09\tmovk\tx9, #240, lsl #16",
        ),
        ("0: d65f03c0\tret", "0: d65f03c0\tnop"),
    ] {
        check(actual).unwrap();
        assert!(
            check(forged).unwrap_err().contains("operands disagree"),
            "{forged}"
        );
    }
    let backward = "0: 71000400\tsubs\tw0, w0, #1\n4: 54ffffe1\tb.ne\t0x0\n8: d65f03c0\tret";
    check(backward).unwrap();
    assert!(check(&backward.replace("0x0", "0x4")).is_err());
}

#[test]
fn x86_destinations_and_immediates_match_operand_bytes() {
    let check = |body: &str| scalar(&format!("{X86}{body}"), Target::X86_64);
    for (actual, forged) in [
        ("0: 73 06\tjae\t0x8", "0: 73 06\tjb\t0x8"),
        (
            "0: 0f 84 00 01 00 00\tje\t0x106",
            "0: 0f 84 00 01 00 00\tje\t0x100",
        ),
        ("0: eb fe\tjmp\t0x0", "0: eb fe\tjmp\t0x2"),
        ("0: e9 fb ff ff ff\tjmp\t0x0", "0: e9 fb ff ff ff\tjmp\t0x5"),
        ("0: b0 ff\tmov\tal, 255", "0: b0 ff\tmov\tal, 127"),
        (
            "0: b8 01 00 00 00\tmov\teax, 1",
            "0: b8 01 00 00 00\tmov\tedx, 1",
        ),
        (
            "0: 41 b9 01 00 00 00\tmov\tr9d, 1",
            "0: 41 b9 01 00 00 00\tmov\tecx, 1",
        ),
        (
            "0: 48 b8 23 00 00 00 f0 00 00 00\tmovabs\trax, 1030792151075",
            "0: 48 b8 23 00 00 00 f0 00 00 00\tmovabs\trax, 35",
        ),
        ("0: c3\tret", "0: c3\tnop"),
    ] {
        check(actual).unwrap();
        assert!(
            check(forged).unwrap_err().contains("operands disagree"),
            "{forged}"
        );
    }
}

#[test]
fn a64_word_checks_cover_scalar_vector_and_memory_forms() {
    // Independently assembled with llvm-mc. Change only the printed operand.
    for (word, text, old, new) in [
        ("0b20a10b", "add w11, w8, w0, sxth", "sxth", "uxth"),
        ("8b010c08", "add x8, x0, x1, lsl #3", "lsl", "lsr"),
        ("f148001f", "cmp x0, #512, lsl #12", "#512", "#513"),
        ("1a9fa7e0", "cset w0, lt", "lt", "le"),
        ("5ac00800", "rev w0, w0", "w0", "x0"),
        ("dac00c6a", "rev x10, x3", "x3", "x4"),
        ("5a805400", "cneg w0, w0, mi", "mi", "pl"),
        ("da8ac54c", "cneg x12, x10, le", "x10", "x11"),
        ("1a882508", "cinc w8, w8, lo", "lo", "hs"),
        ("1a880148", "csel w8, w10, w8, eq", "w10", "w11"),
        ("1b098108", "msub w8, w8, w9, w0", "msub", "madd"),
        ("9bc97d08", "umulh x8, x8, x9", "x9", "x10"),
        ("9bc17c00", "umulh x0, x0, x1", "umulh", "mul"),
        ("9ba27c28", "umull x8, w1, w2", "umull", "smull"),
        ("9ac12c00", "ror x0, x0, x1", "x1", "x2"),
        ("13880908", "ror w8, w8, #2", "#2", "#3"),
        ("13061808", "sbfx w8, w0, #6, #1", "sbfx", "ubfx"),
        (
            "927df109",
            "and x9, x8, #0xfffffffffffffff8",
            "fff8",
            "fffc",
        ),
        ("3205c3e0", "mov w0, #134744072", "134744072", "16843009"),
        ("6e263426", "cmhi.16b v6, v1, v6", "16b", "8b"),
        ("4e268484", "add v4.16b, v4.16b, v6.16b", "v6", "v5"),
        ("4f06e6e4", "movi v4.16b, #215", "#215", "#214"),
        ("ac811183", "stp q3, q4, [x12], #32", "#32", "#16"),
        ("29432468", "ldp w8, w9, [x3, #24]", "#24", "#20"),
        ("f9400409", "ldr x9, [x0, #8]", "x0", "x1"),
        ("38696909", "ldrb w9, [x8, x9]", "x8", "x10"),
        ("381ff54b", "strb w11, [x10], #-1", "#-1", "#1"),
        ("36180040", "tbz w0, #3, 0x8", "#3", "#4"),
        (
            "b7e7ffe8",
            "tbnz x8, #60, 0xfffffffffffffffc",
            "tbnz",
            "tbz",
        ),
    ] {
        let parse = |asm: &str| {
            let input = format!("{ARM}0: {word}\t{asm}");
            decode::parse(&input, "f", Target::Aarch64, true)
        };
        let valid = parse(text).unwrap_or_else(|e| panic!("{text}: {e}"));
        assert_eq!(valid.insns[&0].op, text.split_once(' ').unwrap().0);
        let changed = text.replace(old, new);
        assert!(parse(&changed).is_err(), "accepted {word} {changed}");
    }
}

#[test]
fn a64_bit_test_selects_the_encoded_path() {
    let text =
        format!("{ARM}0: 36180040\ttbz\tw0, #3, 0x8\n4: d65f03c0\tret\n8: d4200000\tbrk\t#0");
    let rows = scalar(&text, Target::Aarch64).unwrap();
    let trap = rows.iter().find(|e| e.state.incomplete.is_some()).unwrap();
    let x = Bv::var(32, "arg0");
    let low = x.and(&lit(32, 8)).eqv(&lit(32, 0));
    super::super::smt::Checker::default()
        .exclude("tbz", &trap.state.path.ne(&low))
        .unwrap();
}

#[test]
fn x86_reconstructs_prefixes_addresses_widths_and_vector_operations() {
    let parse = |bytes: &str, asm: &str| {
        let input = format!("{X86}0: {bytes}\t{asm}");
        decode::parse(&input, "f", Target::X86_64, false)
    };
    for (bytes, text, old, new) in [
        ("48 83 e0 f8", "and rax, -8", "-8", "248"),
        ("83 c0 02", "add eax, 2", "add", "adc"),
        ("40 80 fe 1a", "cmp sil, 26", "sil", "dh"),
        ("88 77 01", "mov byte ptr [rdi + 1], dh", "dh", "sil"),
        ("40 88 77 01", "mov byte ptr [rdi + 1], sil", "sil", "dh"),
        ("88 d4", "mov ah, dl", "ah", "al"),
        ("40 88 37", "mov byte ptr [rdi], sil", "byte", "word"),
        ("48 f7 e1", "mul rcx", "rcx", "rdx"),
        ("f7 e0", "mul eax", "eax", "rax"),
        ("49 f7 e1", "mul r9", "r9", "rcx"),
        ("0f c8", "bswap eax", "eax", "rax"),
        ("49 0f c9", "bswap r9", "r9", "rcx"),
        ("c1 c0 08", "rol eax, 8", "rol", "ror"),
        ("66 d3 c0", "rol ax, cl", "ax", "eax"),
        ("0f 43 f0", "cmovae esi, eax", "cmovae", "cmovb"),
        ("0f 95 c0", "setne al", "setne", "sete"),
        ("0f a3 f1", "bt ecx, esi", "esi", "ecx"),
        ("41 0f b6 f0", "movzx esi, r8b", "movzx", "movsx"),
        ("48 63 cf", "movsxd rcx, edi", "rcx", "ecx"),
        ("69 c7 7f 01 00 00", "imul eax, edi, 383", "383", "127"),
        ("48 c1 ef 38", "shr rdi, 56", "shr", "sar"),
        ("48 ff c9", "dec rcx", "dec", "inc"),
        ("44 8d 40 20", "lea r8d, [rax + 32]", "r8d", "eax"),
        ("8d 44 80 06", "lea eax, [rax + 4*rax + 6]", "4*", "2*"),
        (
            "0f b6 84 06 38 ff ff ff",
            "movzx eax, byte ptr [rsi + rax - 200]",
            "-",
            "+",
        ),
        (
            "66 0f 6f 15 00 00 00 00",
            "movdqa xmm2, xmmword ptr [rip]",
            "xmm2",
            "xmm1",
        ),
        (
            "f3 0f 7f 6c 37 10",
            "movdqu xmmword ptr [rdi + rsi + 16], xmm5",
            "16",
            "32",
        ),
        ("66 0f df ea", "pandn xmm5, xmm2", "pandn", "pand"),
        ("66 0f fc eb", "paddb xmm5, xmm3", "xmm3", "xmm1"),
        (
            "66 0f d6 2c 37",
            "movq qword ptr [rdi + rsi], xmm5",
            "rsi",
            "rdi",
        ),
        (
            "f3 0f 7e 1c 32",
            "movq xmm3, qword ptr [rdx + rsi]",
            "movq",
            "movdqu",
        ),
    ] {
        let code = parse(bytes, text).unwrap_or_else(|e| panic!("{bytes}: {e}"));
        assert_eq!(code.insns[&0].op, text.split_once(' ').unwrap().0);
        let changed = text.replace(old, new);
        assert!(
            parse(bytes, &changed).is_err(),
            "accepted {bytes} {changed}"
        );
        assert!(
            parse(&format!("{bytes} 90"), text).is_err(),
            "accepted extra byte after {bytes}"
        );
    }
    for bytes in ["90", "66 90", "0f 1f 00", "66 2e 0f 1f 84 00 00 00 00 00"] {
        let nop = parse(bytes, "nop").unwrap();
        assert_eq!(nop.insns[&0].op, "nop");
    }
    for bytes in [
        "41 90",
        "90 90",
        "f3 90",
        "0f 1f 44 00",
        "0f 1f 00 90",
        "0f 05",
    ] {
        if let Ok(code) = parse(bytes, "nop") {
            assert_ne!(code.insns[&0].op, "nop", "{bytes}");
        }
    }
}

#[test]
fn return_requires_exact_stack_restoration_on_every_reachable_path() {
    let arm = format!(
        "{ARM}0: a9bf7bfd\tstp\tx29, x30, [sp, #-16]!
4: 910003fd\tmov\tx29, sp
8: a8c17bfd\tldp\tx29, x30, [sp], #16
c: d65f03c0\tret"
    );
    let intel = format!(
        "{X86}0: 50\tpush\trax
1: 89 f8\tmov\teax, edi
3: 59\tpop\trcx
4: c3\tret"
    );
    for (target, normal, old, altered) in [
        (
            Target::Aarch64,
            &arm,
            "a8c17bfd\tldp\tx29, x30, [sp], #16",
            "d503201f\tnop",
        ),
        (Target::X86_64, &intel, "59\tpop\trcx", "90\tnop"),
    ] {
        let exits = scalar(normal, target).unwrap();
        assert_eq!(exits.len(), 1);
        assert_eq!(exits[0].state.bad, Bv::bool(false));
        assert_rejected(&normal.replace(old, altered), target);
    }
    assert_rejected(&arm.replace("a9bf7bfd", "a9bf7bfc"), Target::Aarch64);
    assert_rejected(&intel.replace("50\tpush\trax", "90\tnop"), Target::X86_64);
}

#[test]
fn leaf_stack_reservations_must_be_private_aligned_and_balanced() {
    let arm = format!(
        "{ARM}0: d10043ff\tsub\tsp, sp, #16
4: 910043ff\tadd\tsp, sp, #16
8: d65f03c0\tret"
    );
    let intel = format!(
        "{X86}0: 48 83 ec 18\tsub\trsp, 24
4: 89 f8\tmov\teax, edi
6: 48 83 c4 18\tadd\trsp, 24
a: c3\tret"
    );
    for (target, text) in [(Target::Aarch64, &arm), (Target::X86_64, &intel)] {
        let exits = scalar(text, target).unwrap();
        assert_eq!(exits.len(), 1);
        assert_eq!(exits[0].state.bad, Bv::bool(false));
    }
    assert_rejected(
        &arm.replace("910043ff\tadd\tsp, sp, #16", "910083ff\tadd\tsp, sp, #32"),
        Target::Aarch64,
    );
    assert_rejected(
        &arm.replace("0043ff", "0023ff").replace("#16", "#8"),
        Target::Aarch64,
    );
    assert_rejected(&arm.replace("910043ff", "910083ff"), Target::Aarch64);
    assert_rejected(
        &intel.replace("c4 18\tadd\trsp, 24", "c4 10\tadd\trsp, 16"),
        Target::X86_64,
    );
    assert_rejected(
        &intel.replace("89 f8\tmov\teax, edi", "89 e0\tmov\teax, esp"),
        Target::X86_64,
    );
    assert_rejected(
        &intel.replace("89 f8\tmov\teax, edi", "74 04\tje\t0xa <f+0xa>"),
        Target::X86_64,
    );
}

#[test]
fn darwin_saves_fp_and_lr_at_the_same_private_address() {
    let text = format!(
        "{ARM}0: d10083ff\tsub\tsp, sp, #32
4: a9017bfd\tstp\tx29, x30, [sp, #16]
8: 910043fd\tadd\tx29, sp, #16
c: a9417bfd\tldp\tx29, x30, [sp, #16]
10: 910083ff\tadd\tsp, sp, #32
14: d65f03c0\tret"
    );
    let target = Target::Aarch64;
    let exits = scalar(&text, target).unwrap();
    assert_eq!(exits.len(), 1);
    assert_eq!(exits[0].state.bad, Bv::bool(false));
    for (from, to) in [
        (
            "a9417bfd\tldp\tx29, x30, [sp, #16]",
            "a9427bfd\tldp\tx29, x30, [sp, #32]",
        ),
        ("910043fd\tadd\tx29, sp, #16", "910083fd\tadd\tx29, sp, #32"),
        ("a9017bfd\tstp\tx29, x30, [sp, #16]", "d503201f\tnop"),
        ("a9017bfd", "a9017bfc"),
    ] {
        assert_rejected(&text.replace(from, to), target);
    }
}

#[test]
fn division_tracks_architectural_exceptions_and_the_high_dividend() {
    use super::super::smt::Checker;
    let mut checker = Checker::default();
    let input = Bv::var(32, "arg0");
    let zero = lit(32, 0);
    let min = lit(32, 1 << 31);
    let arm = format!("{ARM}0: 1adf0800\tudiv\tw0, w0, wzr\n4: d65f03c0\tret");
    let rows = scalar(&arm, Target::Aarch64).unwrap();
    checker
        .exclude(
            "zero on A64",
            &rows[0].state.bad.or(&rows[0].value.ne(&zero)),
        )
        .unwrap();
    assert_rejected(&arm.replace("udiv", "sdiv"), Target::Aarch64);
    let signed = format!(
        "{X86}0: 89 f8\tmov\teax, edi
2: 99\tcdq
3: b9 ff ff ff ff\tmov\tecx, 4294967295
8: f7 f9\tidiv\tecx
a: c3\tret"
    );
    let row = |text: &str| scalar(text, Target::X86_64).unwrap().remove(0);
    let signed_row = row(&signed);
    checker
        .exclude("idiv overflow", &signed_row.state.bad.ne(&input.eqv(&min)))
        .unwrap();
    let trap = row(&signed
        .replace("ff ff ff ff", "00 00 00 00")
        .replace("4294967295", "0"));
    checker
        .exclude("divide error", &trap.state.bad.not())
        .unwrap();
    let wrong_high = row(&signed
        .replace("99\tcdq", "31 d2\txor\tedx, edx")
        .replace("3: b9", "4: b9")
        .replace("8: f7", "9: f7")
        .replace("a: c3", "b: c3"));
    checker
        .feasible(&wrong_high.state.bad.and(&input.ne(&min)))
        .unwrap();
}

#[test]
fn system_v_padding_cannot_supply_a_missing_extension() {
    let mut check = super::super::smt::Checker::default();
    for signed in [true, false] {
        let sig = Sig {
            name: "f".into(),
            params: vec![Param::Int { bits: 16, signed }],
            ret: 32,
            signed,
        };
        let args = sig.args();
        let mismatch = |text: &str| {
            let results =
                lift(&format!("{X86}{text}"), &sig, &args, Target::X86_64, false).unwrap();
            assert_eq!(results.len(), 1);
            let result = &results[0];
            assert!(result.state.incomplete.is_none());
            let expected = extend(&args[0], 32, signed);
            result.state.bad.or(&result.value.ne(&expected))
        };
        let signed_move = "0: 0f bf c7\tmovsx\teax, di\n3: c3\tret";
        let unsigned_move = "0: 0f b7 c7\tmovzx\teax, di\n3: c3\tret";
        let (good, wrong) = if signed {
            (signed_move, unsigned_move)
        } else {
            (unsigned_move, signed_move)
        };
        check.exclude("extend short", &mismatch(good)).unwrap();
        check.feasible(&mismatch(wrong)).unwrap();
        // Moving EDI to EAX could pass if we assumed extended inputs.
        check
            .feasible(&mismatch("0: 89 f8\tmov\teax, edi\n2: c3\tret"))
            .unwrap();
    }
}

#[test]
fn a_one_bit_result_must_encode_a_valid_boolean_byte() {
    let sig = Sig {
        name: "f".into(),
        params: vec![],
        ret: 1,
        signed: false,
    };
    let mut check = super::super::smt::Checker::default();
    let a64 = "\0E 0 0 f\n\0kernel.o: file format elf64-littleaarch64
Disassembly of section .text:
0000000000000000 <f>:
";
    for (target, good, invalid) in [
        (
            Target::X86_64,
            format!("{X86}0: b0 01\tmov\tal, 1\n2: c3\tret"),
            format!("{X86}0: b0 03\tmov\tal, 3\n2: c3\tret"),
        ),
        (
            Target::Aarch64,
            format!("{a64}0: 52800020\tmov\tw0, #1\n4: d65f03c0\tret"),
            format!("{a64}0: 52800060\tmov\tw0, #3\n4: d65f03c0\tret"),
        ),
    ] {
        let bad = |text: &str| {
            let rows = lift(text, &sig, &[], target, false).unwrap();
            assert_eq!(rows.len(), 1);
            assert!(rows[0].state.incomplete.is_none());
            rows[0].state.bad.or(&rows[0].value.ne(&Bv::bool(true)))
        };
        check.exclude("true byte", &bad(&good)).unwrap();
        check.feasible(&bad(&invalid)).unwrap();
    }
}

#[test]
fn a_zero_masked_shift_count_keeps_the_preceding_comparison() {
    let word = Param::Int {
        bits: 32,
        signed: false,
    };
    let sig = Sig {
        name: "f".into(),
        params: vec![word.clone(), word],
        ret: 8,
        signed: false,
    };
    let args = sig.args();
    let (x, count) = (&args[0], &args[1]);
    let run = |text: &str| {
        let rows = lift(&format!("{X86}{text}"), &sig, &args, Target::X86_64, false).unwrap();
        assert_eq!(rows.len(), 1);
        assert!(rows[0].state.incomplete.is_none());
        rows[0].value.clone()
    };
    let result = run("0: 89 f1\tmov\tecx, esi
2: 89 f8\tmov\teax, edi
4: 83 ff 01\tcmp\tedi, 1
7: d3 e8\tshr\teax, cl
9: 0f 94 c0\tsete\tal
c: c3\tret");
    let k = count.and(&lit(32, 31));
    let old = x.eqv(&lit(32, 1));
    let shifted = x.lshr(&k).eqv(&lit(32, 0));
    let expected = k.eqv(&lit(32, 0)).ite(&old, &shifted).zext(8);
    let mut check = super::super::smt::Checker::default();
    check
        .exclude("conditional ZF", &result.ne(&expected))
        .unwrap();
    check
        .feasible(&count.eqv(&lit(32, 32)).and(&result.ne(&shifted.zext(8))))
        .unwrap();

    let byte = x.trunc(8);
    for (instruction, left) in [("d2 c8\tror", false), ("d2 c0\trol", true)] {
        let rotated = run(&format!(
            "0: 89 f1\tmov\tecx, esi
2: 89 f8\tmov\teax, edi
4: {instruction}\tal, cl
6: c3\tret"
        ));
        for n in 0..8 {
            let selected = count.and(&lit(32, 7)).eqv(&lit(32, n));
            let expected = rotate_right(&byte, if left { 8 - n } else { n });
            check
                .exclude("byte rotate", &selected.and(&rotated.ne(&expected)))
                .unwrap();
        }
    }
}

#[test]
fn narrow_write_preserves_the_live_part_of_a_loop_accumulator() {
    let sig = Sig {
        name: "f".into(),
        params: vec![],
        ret: 32,
        signed: false,
    };
    let text = format!("{X86}0: c3\tret");
    let ctx = Context::new(&text, &sig, &[], Target::X86_64, false).unwrap();
    let mut machine = Machine::new();
    machine.write("rdi", lit(32, 0x10203040));
    let write = Insn {
        op: "mov".into(),
        pc: 0,
        next: 3,
        args: vec!["dil".into(), "5".into()],
        relocated: false,
        vector: None,
    };
    machine.step(&ctx, &write).unwrap();
    assert!(machine.read("rdi", 64).is_err());
    super::super::smt::Checker::default()
        .exclude(
            "partial accumulator write",
            &machine.read("rdi", 32).unwrap().ne(&lit(32, 0x10203005)),
        )
        .unwrap();
}

#[test]
fn four_byte_neon_reduction_uses_all_lanes_and_checked_encodings() {
    let code = format!(
        "{ARM}0: 6f00e401\tmovi.2d\tv1, #0000000000000000
4: 4e041c01\tmov.s\tv1[0], w0
8: 2f08a421\tushll.8h\tv1, v1, #0
c: 6f00e400\tmovi.2d\tv0, #0000000000000000
10: 2e611000\tuaddw.4s\tv0, v0, v1
14: 4eb1b800\taddv.4s\ts0, v0
18: 1e260000\tfmov\tw0, s0
1c: d65f03c0\tret"
    );
    let elf_spelling = code
        .replace("movi.2d\tv1,", "movi\tv1.2d,")
        .replace("movi.2d\tv0,", "movi\tv0.2d,")
        .replace("mov.s\tv1[0]", "mov\tv1.s[0]")
        .replace("ushll.8h\tv1, v1,", "ushll\tv1.8h, v1.8b,")
        .replace("uaddw.4s\tv0, v0, v1", "uaddw\tv0.4s, v0.4s, v1.4h")
        .replace("addv.4s\ts0, v0", "addv\ts0, v0.4s");
    let x = Bv::var(32, "arg0");
    let sum = (0..4).fold(Bv::lit(32, 0), |acc, i| {
        acc.add(&x.extract(i * 8 + 7, i * 8).zext(32))
    });
    for text in [&code, &elf_spelling] {
        let exits = scalar(text, Target::Aarch64).unwrap();
        assert_eq!(exits.len(), 1);
        let e = &exits[0];
        super::super::smt::Checker::default()
            .exclude("sum", &e.state.bad.or(&e.value.ne(&sum)))
            .unwrap();
    }
    for (old, new) in [
        ("v1[0]", "v1[1]"),
        ("2f08a421", "2f09a421"),
        ("2e611000", "2e601000"),
        ("4eb1b800", "4eb1b820"),
        ("1e260000", "1e260001"),
    ] {
        assert_rejected(&code.replace(old, new), Target::Aarch64);
    }
}

#[test]
fn paired_load_needs_distinct_destinations_but_store_can_repeat_a_source() {
    let sig = Sig {
        name: "f".into(),
        params: vec![
            Param::Ptr {
                len: 1,
                writable: true,
            },
            Param::Int {
                bits: 64,
                signed: false,
            },
            Param::Int {
                bits: 64,
                signed: false,
            },
        ],
        ret: 32,
        signed: false,
    };
    let args = sig.args();
    let pair = |line: &str| {
        let text = format!("{ARM}0: {line}\n4: 52800000\tmov\tw0, #0\n8: d65f03c0\tret");
        lift(&text, &sig, &args, Target::Aarch64, true)
    };
    for (word, second) in [
        ("a9400401", "x1"),
        ("a9400401", "x01"),
        ("a9400401", "x+1"),
        ("a9400801", "x02"),
        ("a9400801", "x+2"),
    ] {
        let text = format!("{word}\tldp\tx1, {second}, [x0]");
        if let Ok(rows) = pair(&text) {
            assert_eq!(rows.len(), 1);
            assert!(rows[0].state.incomplete.is_some(), "{text}");
        }
    }
    let rows = pair("a9000802\tstp\tx2, x2, [x0]").unwrap();
    assert_eq!(rows.len(), 1);
    let state = &rows[0].state;
    assert_eq!(state.incomplete, None);
    assert_eq!(state.mem.writes.len(), 16);
    let mut incorrect = state.bad.clone();
    for (i, (at, byte)) in state.mem.writes.iter().enumerate() {
        let lo = (i as u32 % 8) * 8;
        incorrect = incorrect
            .or(&at.ne(&args[0].add(&lit(64, i as u64))))
            .or(&byte.ne(&args[2].extract(lo + 7, lo)));
    }
    let valid = sig.valid(&args).and(&args[1].uge(&lit(64, 16)));
    super::super::smt::Checker::default()
        .exclude("stp", &valid.and(&incorrect))
        .unwrap();
}

#[test]
fn wide_multiply_uses_both_old_registers_and_defines_only_carry_and_overflow() {
    let mut c = super::super::smt::Checker::default();
    let base = format!(
        "{X86}0: 89 f8\tmov\teax, edi
2: ba 02 00 00 00\tmov\tedx, 2
7: f7 e2\tmul\tedx"
    );
    let run = |tail: &str| {
        let rows = scalar(&format!("{base}\n{tail}"), Target::X86_64).unwrap();
        assert_eq!(rows.len(), 1);
        assert!(rows[0].state.incomplete.is_none());
        rows[0].value.clone()
    };
    let x = Bv::var(32, "arg0");
    // Adding the high bit of a doubled word back into its low half
    // is a one-bit left rotation for every value of EDI.
    let sum = run("9: 01 d0\tadd\teax, edx\nb: c3\tret");
    let expected = x.extract(30, 0).concat(&x.extract(31, 31));
    c.exclude("high and low words", &sum.ne(&expected)).unwrap();
    for insn in ["0f 92 c0\tsetb", "0f 90 c0\tseto"] {
        let flag = run(&format!(
            "9: {insn}\tal\nc: 0f b6 c0\tmovzx\teax, al\nf: c3\tret"
        ));
        c.exclude(
            "high word is nonzero",
            &flag.ne(&x.extract(31, 31).zext(32)),
        )
        .unwrap();
    }
    assert_rejected(
        &format!("{base}\n9: 0f 94 c0\tsete\tal\nc: c3\tret"),
        Target::X86_64,
    );
    let word = Param::Int {
        bits: 64,
        signed: false,
    };
    let sig = Sig {
        name: "f".into(),
        params: vec![word.clone(), word],
        ret: 64,
        signed: false,
    };
    let max = lit(64, u64::MAX);
    let arm = format!("{ARM}0: 9bc17c00\tumulh\tx0, x0, x1\n4: d65f03c0\tret");
    let rows = lift(&arm, &sig, &[max.clone(), max], Target::Aarch64, true).unwrap();
    assert_eq!(rows.len(), 1);
    c.exclude(
        "high half is unsigned",
        &rows[0]
            .state
            .bad
            .or(&rows[0].value.ne(&lit(64, u64::MAX - 1))),
    )
    .unwrap();
}

#[test]
fn private_bytes_require_an_initialized_address_and_exact_reservation() {
    use super::super::smt::Checker;
    let arm = format!(
        "{ARM}0: d10083ff\tsub\tsp, sp, #32
4: a9017bfd\tstp\tx29, x30, [sp, #16]
8: 390033e0\tstrb\tw0, [sp, #12]
c: 910033e8\tadd\tx8, sp, #12
10: a9417bfd\tldp\tx29, x30, [sp, #16]
14: 39400100\tldrb\tw0, [x8]
18: 910083ff\tadd\tsp, sp, #32
1c: d65f03c0\tret"
    );
    let x86 = format!(
        "{X86}0: 48 83 ec 18\tsub\trsp, 24
4: 40 88 7c 24 04\tmov\tbyte ptr [rsp + 4], dil
9: 0f b6 44 24 04\tmovzx\teax, byte ptr [rsp + 4]
e: 48 83 c4 18\tadd\trsp, 24
12: c3\tret"
    );
    let mut c = Checker::default();
    for (target, text, from, to) in [
        (
            Target::Aarch64,
            &arm,
            "910033e8\tadd\tx8, sp, #12",
            "910037e8\tadd\tx8, sp, #13",
        ),
        (
            Target::X86_64,
            &x86,
            "44 24 04\tmovzx\teax, byte ptr [rsp + 4]",
            "44 24 05\tmovzx\teax, byte ptr [rsp + 5]",
        ),
    ] {
        let exit = scalar(text, target).unwrap().remove(0);
        let low = Bv::var(32, "arg0").and(&lit(32, 255));
        assert!(exit.state.incomplete.is_none() && exit.state.mem.writes.is_empty());
        c.exclude(
            "recover the low byte",
            &exit.state.bad.or(&exit.value.ne(&low)),
        )
        .unwrap();
        let moved = scalar(&text.replace(from, to), target).unwrap().remove(0);
        assert!(moved.state.incomplete.is_none());
        c.exclude("all reads are now uninitialized", &moved.state.bad.not())
            .unwrap();
    }
    for (from, to) in [
        (
            "390033e0\tstrb\tw0, [sp, #12]",
            "390043e0\tstrb\tw0, [sp, #16]",
        ),
        (
            "390033e0\tstrb\tw0, [sp, #12]",
            "39007fe0\tstrb\tw0, [sp, #31]",
        ),
        ("[sp, #12]", "[xzr, #12]"),
        ("910033e8", "910037e8"),
        ("39400100\tldrb\tw0, [x8]", "aa0803e0\tmov\tx0, x8"),
    ] {
        assert_rejected(&arm.replace(from, to), Target::Aarch64);
    }
    assert_rejected(
        &x86.replace(
            "7c 24 04\tmov\tbyte ptr [rsp + 4]",
            "7c 24 18\tmov\tbyte ptr [rsp + 24]",
        ),
        Target::X86_64,
    );
    // The same numeric frame offset is uninitialized after release.
    let mut m = Machine::new();
    m.adjust_stack("sub", "32", 16).unwrap();
    m.write("x8", lit(64, 42));
    m.save_byte(12, lit(8, 7)).unwrap();
    m.stack_bases.insert("x8".into(), 12);
    m.write("x8", lit(64, 1));
    assert!(!m.stack_bases.contains_key("x8"));
    m.stack_bases.insert("x9".into(), 12);
    m.adjust_stack("add", "32", 16).unwrap();
    assert!(m.stack_bases.is_empty());
    m.adjust_stack("sub", "32", 16).unwrap();
    m.load_byte(12, None).unwrap();
    c.exclude("no stale bytes", &m.state.bad.not()).unwrap();
}

#[test]
fn unit_return_ignores_result_register_but_still_checks_stack_and_memory() {
    let sig = Sig {
        name: "f".into(),
        params: vec![],
        ret: 0,
        signed: false,
    };
    for (target, text, before) in [
        (
            Target::Aarch64,
            format!("{ARM}0: d65f03c0\tret"),
            "d10043ff\tsub\tsp, sp, #16\n4: ",
        ),
        (
            Target::X86_64,
            format!("{X86}0: c3\tret"),
            "48 83 ec 18\tsub\trsp, 24\n4: ",
        ),
    ] {
        let exec = |s| lift(s, &sig, &[], target, target == Target::Aarch64);
        let row = exec(&text).unwrap().remove(0);
        assert_eq!(row.value, Bv::bool(false));
        assert_eq!(row.state.bad, Bv::bool(false));
        let broken = text.replace("0: ", &format!("0: {before}"));
        let bad = exec(&broken).unwrap().remove(0);
        assert!(bad.state.incomplete.is_some());
    }
    let store = format!("{X86}0: 88 07\tmov\tbyte ptr [rdi], al\n2: c3\tret");
    let bad = lift(&store, &sig, &[], Target::X86_64, false)
        .unwrap()
        .remove(0);
    assert!(bad.state.incomplete.is_some());
}

#[test]
fn implicit_multiply_snapshots_inputs_and_preserves_unwritten_bits() {
    let x = Bv::var(32, "arg0");
    let mut checker = super::super::smt::Checker::default();
    let mut check = |insns: &str, expected: Bv| {
        let rows = scalar(&format!("{X86}{insns}"), Target::X86_64).unwrap();
        assert_eq!(rows.len(), 1);
        assert!(rows[0].state.incomplete.is_none());
        let wrong = rows[0].state.bad.or(&rows[0].value.ne(&expected));
        checker.exclude("x86 partial multiply", &wrong).unwrap();
    };
    let upper = x.extract(31, 16);
    let byte = x.trunc(8).sext(16);
    // One-operand IMUL reads AL twice, writes AH:AL, and leaves EAX[31:16].
    check(
        "0: 89 f8\tmov\teax, edi\n2: f6 e8\timul\tal\n4: c3\tret",
        upper.concat(&byte.mul(&byte)),
    );
    let word = x.trunc(16).zext(32);
    // DX is both the multiplier and the high half of the destination.
    check(
        "0: 89 fa\tmov\tedx, edi\n2: 89 f8\tmov\teax, edi\n4: 66 f7 e2\tmul\tdx\n7: 89 d0\tmov\teax, edx\n9: c3\tret",
        upper.concat(&word.mul(&word).extract(31, 16)),
    );
    for (set, mnemonic) in [("90", "seto"), ("92", "setb")] {
        check(
            &format!(
                "0: 6b c7 ff\timul\teax, edi, -1\n3: 0f {set} c0\t{mnemonic}\tal\n6: 0f b6 c0\tmovzx\teax, al\n9: c3\tret"
            ),
            x.eqv(&lit(32, 1 << 31)).zext(32),
        );
    }
    for body in [
        "0: 6b c7 ff\timul\teax, edi, -1\n3: 0f 94 c0\tsete\tal\n6: c3\tret",
        "0: 89 f8\tmov\teax, edi\n2: f6 e8\tmul\tal\n4: c3\tret",
        "0: 89 f8\tmov\teax, edi\n2: f6 e8\timul\tal\n4: 0f 98 c0\tsets\tal\n7: c3\tret",
    ] {
        assert_rejected(&format!("{X86}{body}"), Target::X86_64);
    }
}

#[test]
fn arm_signed_fields_must_agree_with_bytes_and_use_the_right_source_width() {
    let mut checker = super::super::smt::Checker::default();
    let x = Bv::var(32, "arg0");
    for (bits, extension, rhs) in [
        ("0b208000", "sxtb", x.trunc(8).sext(32)),
        ("0b200000", "uxtb", x.trunc(8).zext(32)),
    ] {
        let text = format!("{ARM}0: {bits}\tadd\tw0, w0, w0, {extension}\n4: d65f03c0\tret");
        let row = &scalar(&text, Target::Aarch64).unwrap()[0];
        checker
            .exclude(
                "extended byte",
                &row.state.bad.or(&row.value.ne(&x.add(&rhs))),
            )
            .unwrap();
        assert_rejected(&text.replace(extension, "sxth"), Target::Aarch64);
    }
    let word = Param::Int {
        bits: 64,
        signed: false,
    };
    let sig = Sig {
        name: "f".into(),
        params: vec![word.clone(), word],
        ret: 64,
        signed: false,
    };
    let text = format!("{ARM}0: 9b417c00\tsmulh\tx0, x0, x1\n4: d65f03c0\tret");
    let max = lit(64, u64::MAX);
    let args = [max.clone(), lit(64, 2)];
    let rows = lift(&text, &sig, &args, Target::Aarch64, true).unwrap();
    checker
        .exclude(
            "high half of -1 times 2",
            &rows[0].state.bad.or(&rows[0].value.ne(&max)),
        )
        .unwrap();
    assert_rejected(&text.replace("smulh", "umulh"), Target::Aarch64);
    for (bits, extension, result) in [("eb20c01f", "sxtw", 1), ("eb20401f", "uxtw", 0)] {
        let code = format!(
            "{ARM}0: {bits}\tcmp\tx0, w0, {extension}\n4: 1a9f17e0\tcset\tw0, eq\n8: d65f03c0\tret"
        );
        let rows = lift(&code, &sig, &args, Target::Aarch64, true).unwrap();
        checker
            .exclude(
                "extended word",
                &rows[0].state.bad.or(&rows[0].value.ne(&lit(64, result))),
            )
            .unwrap();
        assert_rejected(&code.replace("x0, w0", "x0, x0"), Target::Aarch64);
    }
}
