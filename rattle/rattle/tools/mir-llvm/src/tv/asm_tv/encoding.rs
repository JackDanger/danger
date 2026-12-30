//! Bind control flow and values to the instruction bits. AArch64 operands
//! must round-trip through the independent encoder. Check Intel operands
//! and lengths against a second, independent x86-64 decoder.
mod a64;
mod x64;
use super::{Insn, Result, Target, branch, number};

fn relative(i: &Insn, op: &str, target: u64, prefix: &[&str]) -> bool {
    i.op == op
        && i.args.len() == prefix.len() + 1
        && i.args[..prefix.len()] == *prefix
        && branch(&i.args[prefix.len()]).is_ok_and(|addr| addr == target)
}

fn arm_register(word: u32) -> String {
    let reg = word & 31;
    let kind = if word >> 31 == 0 { 'w' } else { 'x' };
    if reg == 31 {
        format!("{kind}zr")
    } else {
        format!("{kind}{reg}")
    }
}

fn arm(i: &mut Insn, word: u32) -> bool {
    // The PC is the address of the instruction itself. Branch offsets
    // are signed numbers of four-byte instructions.
    let target = |low, bits| {
        let words = ((word << (32u32 - bits - low)) as i32) >> (32u32 - bits);
        i.pc.wrapping_add_signed(i64::from(words) * 4)
    };
    if word & 0xfc00_0000 == 0x1400_0000 {
        return relative(i, "b", target(0, 26), &[]);
    }
    if word & 0xff00_0010 == 0x5400_0000 {
        const CONDS: [&str; 16] = [
            "b.eq", "b.ne", "b.hs", "b.lo", "b.mi", "b.pl", "b.vs", "b.vc", "b.hi", "b.ls", "b.ge",
            "b.lt", "b.gt", "b.le", "b.al", "b.nv",
        ];
        let op = match (word & 15, i.op.as_str()) {
            (2, "b.cs") => "b.cs",
            (3, "b.cc") => "b.cc",
            (n, _) => CONDS[n as usize],
        };
        return relative(i, op, target(5, 19), &[]);
    }
    if word & 0x7e00_0000 == 0x3400_0000 {
        let op = if word & (1 << 24) == 0 { "cbz" } else { "cbnz" };
        return relative(i, op, target(5, 19), &[&arm_register(word)]);
    }
    if word & 0x7e00_0000 == 0x3600_0000 {
        let op = if word & (1 << 24) == 0 { "tbz" } else { "tbnz" };
        let bit = (word >> 31) * 32 + ((word >> 19) & 31);
        let [reg, n, to] = i.args.as_slice() else {
            return false;
        };
        return i.op == op
            && *reg == arm_register(word)
            && number(n).ok() == Some(u64::from(bit))
            && branch(to).ok() == Some(target(5, 14));
    }
    if i.op == "ret" || word == 0xd65f_03c0 {
        return word == 0xd65f_03c0 && i.op == "ret" && i.args.is_empty();
    }
    if i.op == "nop" || word == 0xd503_201f {
        return word == 0xd503_201f && i.op == "nop" && i.args.is_empty();
    }
    if word & 0x1f80_0000 == 0x1280_0000 {
        // MOVZ and MOVN are printed as MOV of the complete immediate.
        // MOVK modifies one halfword and retains the register's other bits.
        let kind = (word >> 29) & 3;
        let shift = ((word >> 21) & 3) * 16;
        let half = u64::from((word >> 5) & 0xffff);
        let mask = if word >> 31 == 1 {
            u64::MAX
        } else {
            u64::from(u32::MAX)
        };
        let [dst, operand, extra @ ..] = i.args.as_slice() else {
            return false;
        };
        let Ok(value) = number(operand) else {
            return false;
        };
        if *dst != arm_register(word) || (shift >= 32 && word >> 31 == 0) {
            return false;
        }
        if kind == 3 && i.op == "movk" {
            return value == half
                && match extra {
                    [] => shift == 0,
                    [s] => {
                        s.strip_prefix("lsl ").and_then(|n| number(n).ok())
                            == Some(u64::from(shift))
                    }
                    _ => false,
                };
        }
        let expected = match kind {
            0 => !(half << shift),
            2 => half << shift,
            _ => return false,
        };
        return i.op == "mov" && extra.is_empty() && value & mask == expected & mask;
    }
    if matches!(
        i.op.as_str(),
        "b" | "cbz" | "cbnz" | "tbz" | "tbnz" | "movk"
    ) || i.op.starts_with("b.")
    {
        return false;
    }
    match a64::encode(i) {
        Some(encoded) => word == encoded,
        None => {
            // Do not interpret text we cannot confirm. An instruction on
            // a dead path may still be excluded by a coverage proof.
            i.op = format!("unmodeled A64 word {word:#010x}");
            true
        }
    }
}

fn x86(i: &mut Insn, bytes: &[u8]) -> bool {
    // x86 displacements are relative to the following instruction.
    const CONDS: [&str; 16] = [
        "jo", "jno", "jb", "jae", "je", "jne", "jbe", "ja", "js", "jns", "jp", "jnp", "jl", "jge",
        "jle", "jg",
    ];
    let branch = |op, offset| relative(i, op, i.next.wrapping_add_signed(offset), &[]);
    match bytes {
        [0xc3] => return i.op == "ret" && i.args.is_empty(),
        [0xeb, d] => return branch("jmp", i64::from(*d as i8)),
        [0xe9, a, b, c, d] => {
            return branch("jmp", i64::from(i32::from_le_bytes([*a, *b, *c, *d])));
        }
        [op @ 0x70..=0x7f, d] => return branch(CONDS[(op & 15) as usize], i64::from(*d as i8)),
        [0x0f, op @ 0x80..=0x8f, a, b, c, d] => {
            return branch(
                CONDS[(op & 15) as usize],
                i64::from(i32::from_le_bytes([*a, *b, *c, *d])),
            );
        }
        _ => {}
    }
    if i.op.starts_with('j') || i.op == "ret" {
        return false;
    }
    match x64::check(i, bytes) {
        Some(ok) => ok,
        None => {
            i.op = format!("unmodeled x86 bytes {bytes:02x?}");
            i.vector = None;
            true
        }
    }
}

pub(super) fn check(i: &mut Insn, bytes: &[u8], target: Target) -> Result<()> {
    // Relocations are checked separately. A relocated branch may never
    // be followed as if the printed placeholder were its destination.
    if i.relocated {
        return Ok(());
    }
    let ok = match target {
        Target::Aarch64 => arm(
            i,
            u32::from_le_bytes(bytes.try_into().map_err(|_| "bad ARM instruction length")?),
        ),
        Target::X86_64 => x86(i, bytes),
        _ => false,
    };
    if !ok {
        return Err(format!(
            "instruction operands disagree with object at {:#x} ({})",
            i.pc, i.op
        ));
    }
    Ok(())
}
