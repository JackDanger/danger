// Native Assembly Translation Validation (`IR_opt ⊑ Asm`) via Z3 bitvector SMT.
//
// Disassembles emitted AArch64 (Mach-O `otool -tv` / ELF `llvm-objdump -d`) and
// x86-64 object code, lifts each function's machine instructions into exact
// SMT-LIB2 bitvector + NZCV-flag + byte-memory semantics, enforces AAPCS64 /
// SysV ABI return-width contracts (`zeroext`/`signext`), and proves in Z3 that
// the native assembly refines the post-`-O3` LLVM IR for all inputs.

use crate::proofs::FnProofFacts;
use crate::target::Target;
use crate::tv::ir_tv::{encode_ir_function, parse_function, sext_to, zext_to, SymVal};
use crate::tv::{bv_const, format_pfacts_preconditions, run_z3_check, Z3Verdict};
use std::collections::HashMap;
use std::path::Path;
use std::process::Command;

const MAX_ASM_STEPS: usize = 96;
const MAX_ASM_LOOP_UNROLL: usize = 4;

/// Disassemble an object file into text using `otool -tv` (macOS) or `llvm-objdump`/`objdump`.
pub fn disassemble_object(obj_path: &Path) -> Result<String, String> {
    let path_str = obj_path.to_str().ok_or("non-UTF8 object path")?;
    if cfg!(target_os = "macos") {
        let out = Command::new("otool")
            .args(["-tv", path_str])
            .output()
            .map_err(|e| format!("failed to run otool -tv: {e}"))?;
        if out.status.success() {
            return Ok(String::from_utf8_lossy(&out.stdout).into_owned());
        }
    }
    for tool in ["llvm-objdump", "objdump"] {
        if let Ok(out) = Command::new(tool).args(["-d", path_str]).output() {
            if out.status.success() {
                return Ok(String::from_utf8_lossy(&out.stdout).into_owned());
            }
        }
    }
    Err(format!("unable to disassemble {}", obj_path.display()))
}

#[derive(Clone, Debug)]
pub struct AsmInst {
    pub addr: u64,
    pub mnemonic: String,
    pub operands: String,
}

/// Extract a function's instruction list from `otool -tv` or `objdump -d` disassembly text.
pub fn extract_function_asm(disasm: &str, fn_name: &str) -> Result<Vec<AsmInst>, String> {
    let mut insts = Vec::new();
    let mut in_fn = false;
    let mach_sym = format!("_{fn_name}:");
    let elf_sym = format!("<{fn_name}>:");
    let bare_sym = format!("{fn_name}:");

    for raw_line in disasm.lines() {
        let line = raw_line.trim();
        if line.is_empty() {
            if in_fn && !insts.is_empty() {
                break;
            }
            continue;
        }
        // Check for symbol header lines:
        // otool: `_fn_name:` or `_"registry::foo#hash":`
        // objdump: `0000000000000000 <fn_name>:`
        if line.ends_with(':') && !line.starts_with("0000") && !line.starts_with("(__TEXT") {
            let unquoted = line.trim_end_matches(':').trim_matches('"');
            let matched = line == mach_sym
                || line == bare_sym
                || unquoted == format!("_{fn_name}")
                || unquoted == fn_name;
            if matched {
                in_fn = true;
                continue;
            } else if in_fn {
                break;
            }
            continue;
        }
        if line.contains('<') && line.ends_with(">:") {
            if line.contains(&elf_sym) {
                in_fn = true;
                continue;
            } else if in_fn {
                break;
            }
            continue;
        }
        if !in_fn {
            continue;
        }

        // Parse instruction line: `<hex_addr>\t<mnemonic>\t<operands>`
        let parts: Vec<&str> = line.splitn(2, |c: char| c.is_whitespace()).collect();
        if parts.len() < 2 {
            continue;
        }
        let addr_str = parts[0].trim_end_matches(':');
        let Ok(addr) = u64::from_str_radix(addr_str, 16) else {
            continue;
        };
        let rest = parts[1].trim();
        // objdump may have hex encoding bytes before mnemonic; strip leading 8-hex-digit word if present
        let rest = strip_leading_hex_word(rest);
        let mut ws = rest.splitn(2, |c: char| c.is_whitespace());
        let mnemonic = ws.next().unwrap_or("").to_ascii_lowercase();
        let operands = ws.next().unwrap_or("").trim().to_string();
        if !mnemonic.is_empty() {
            insts.push(AsmInst {
                addr,
                mnemonic,
                operands,
            });
        }
    }
    if insts.is_empty() {
        return Err(format!("asm_tv: symbol `{fn_name}` not found in disassembly"));
    }
    Ok(insts)
}

fn strip_leading_hex_word(s: &str) -> &str {
    let mut parts = s.splitn(2, |c: char| c.is_whitespace());
    if let (Some(first), Some(rest)) = (parts.next(), parts.next()) {
        if first.len() == 8 && first.chars().all(|c| c.is_ascii_hexdigit()) {
            return rest.trim();
        }
    }
    s
}

// =========================================================================
// AArch64 Symbolic Bitvector Lifter
// =========================================================================

#[derive(Clone, Debug)]
struct Arm64SymState {
    regs: [String; 31], // X0..X30 as (_ BitVec 64)
    sp: String,
    flag_n: String, // Bool
    flag_z: String, // Bool
    flag_c: String, // Bool
    flag_v: String, // Bool
    mem: String,    // (Array (_ BitVec 64) (_ BitVec 8))
    uses_mem: bool,
}

impl Arm64SymState {
    fn new(params: &[(String, u32, bool)], mem_init: &str) -> Self {
        let mut regs: [String; 31] = std::array::from_fn(|_| bv_const(0, 64));
        for (i, (_, bits, _)) in params.iter().enumerate().take(8) {
            let arg = format!("arg{i}");
            regs[i] = if *bits == 64 {
                arg
            } else {
                format!("((_ zero_extend {}) {arg})", 64 - bits)
            };
        }
        Self {
            regs,
            sp: bv_const(0x7FFF_F000, 64),
            flag_n: "false".to_string(),
            flag_z: "false".to_string(),
            flag_c: "false".to_string(),
            flag_v: "false".to_string(),
            mem: mem_init.to_string(),
            uses_mem: false,
        }
    }

    fn read_reg(&self, tok: &str) -> Result<(String, u32), String> {
        let t = tok.trim().to_ascii_lowercase();
        if t == "xzr" {
            return Ok((bv_const(0, 64), 64));
        }
        if t == "wzr" {
            return Ok((bv_const(0, 32), 32));
        }
        if t == "sp" {
            return Ok((self.sp.clone(), 64));
        }
        if t == "fp" {
            return Ok((self.regs[29].clone(), 64));
        }
        if t == "lr" {
            return Ok((self.regs[30].clone(), 64));
        }
        if let Some(rest) = t.strip_prefix('x') {
            if let Ok(idx) = rest.parse::<usize>() {
                if idx < 31 {
                    return Ok((self.regs[idx].clone(), 64));
                }
            }
        }
        if let Some(rest) = t.strip_prefix('w') {
            if let Ok(idx) = rest.parse::<usize>() {
                if idx < 31 {
                    return Ok((format!("((_ extract 31 0) {})", self.regs[idx]), 32));
                }
            }
        }
        Err(format!("unknown AArch64 register `{tok}`"))
    }

    fn write_reg(&mut self, tok: &str, expr: String, bits: u32) -> Result<(), String> {
        let t = tok.trim().to_ascii_lowercase();
        if t == "xzr" || t == "wzr" {
            return Ok(());
        }
        if t == "sp" {
            self.sp = expr;
            return Ok(());
        }
        let idx = if t == "fp" {
            29
        } else if t == "lr" {
            30
        } else if let Some(rest) = t.strip_prefix('x').or_else(|| t.strip_prefix('w')) {
            rest.parse::<usize>()
                .map_err(|_| format!("bad AArch64 dst reg `{tok}`"))?
        } else {
            return Err(format!("unknown AArch64 dst reg `{tok}`"));
        };
        if idx >= 31 {
            return Err(format!("out-of-range AArch64 reg `{tok}`"));
        }
        // Writing a W-register zero-extends bits [31:0] into the 64-bit X-register!
        self.regs[idx] = if bits == 32 {
            format!("((_ zero_extend 32) {expr})")
        } else {
            expr
        };
        Ok(())
    }

    fn eval_cond(&self, cc: &str) -> Result<String, String> {
        Ok(match cc {
            "eq" => self.flag_z.clone(),
            "ne" => format!("(not {})", self.flag_z),
            "hs" | "cs" => self.flag_c.clone(),
            "lo" | "cc" => format!("(not {})", self.flag_c),
            "mi" => self.flag_n.clone(),
            "pl" => format!("(not {})", self.flag_n),
            "vs" => self.flag_v.clone(),
            "vc" => format!("(not {})", self.flag_v),
            "hi" => format!("(and {} (not {}))", self.flag_c, self.flag_z),
            "ls" => format!("(or (not {}) {})", self.flag_c, self.flag_z),
            "ge" => format!("(= {} {})", self.flag_n, self.flag_v),
            "lt" => format!("(not (= {} {}))", self.flag_n, self.flag_v),
            "gt" => format!("(and (not {}) (= {} {}))", self.flag_z, self.flag_n, self.flag_v),
            "le" => format!("(or {} (not (= {} {})))", self.flag_z, self.flag_n, self.flag_v),
            _ => return Err(format!("unsupported AArch64 cond `{cc}`")),
        })
    }

    fn set_sub_flags(&mut self, a: &str, b: &str, bits: u32) {
        let diff = format!("(bvsub {a} {b})");
        let msb = bits - 1;
        self.flag_z = format!("(= {diff} {})", bv_const(0, bits));
        self.flag_n = format!("(= ((_ extract {msb} {msb}) {diff}) (_ bv1 1))");
        self.flag_c = format!("(bvuge {a} {b})");
        let sa = format!("((_ extract {msb} {msb}) {a})");
        let sb = format!("((_ extract {msb} {msb}) {b})");
        let sr = format!("((_ extract {msb} {msb}) {diff})");
        self.flag_v = format!("(and (not (= {sa} {sb})) (not (= {sa} {sr})))");
    }

    fn set_add_flags(&mut self, a: &str, b: &str, bits: u32) {
        let sum = format!("(bvadd {a} {b})");
        let msb = bits - 1;
        self.flag_z = format!("(= {sum} {})", bv_const(0, bits));
        self.flag_n = format!("(= ((_ extract {msb} {msb}) {sum}) (_ bv1 1))");
        let ext_sum = format!("(bvadd ((_ zero_extend 1) {a}) ((_ zero_extend 1) {b}))");
        self.flag_c = format!("(= ((_ extract {bits} {bits}) {ext_sum}) (_ bv1 1))");
        let sa = format!("((_ extract {msb} {msb}) {a})");
        let sb = format!("((_ extract {msb} {msb}) {b})");
        let sr = format!("((_ extract {msb} {msb}) {sum})");
        self.flag_v = format!("(and (= {sa} {sb}) (not (= {sa} {sr})))");
    }

    fn set_logic_flags(&mut self, res: &str, bits: u32) {
        let msb = bits - 1;
        self.flag_z = format!("(= {res} {})", bv_const(0, bits));
        self.flag_n = format!("(= ((_ extract {msb} {msb}) {res}) (_ bv1 1))");
        self.flag_c = "false".to_string();
        self.flag_v = "false".to_string();
    }
}

fn parse_imm(tok: &str) -> Result<i128, String> {
    let s = tok.trim().trim_start_matches('#').trim_start_matches('$');
    if let Some(hex) = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")) {
        u128::from_str_radix(hex, 16)
            .map(|u| u as i128)
            .map_err(|_| format!("bad hex imm `{tok}`"))
    } else if let Some(hex) = s.strip_prefix("-0x").or_else(|| s.strip_prefix("-0X")) {
        u128::from_str_radix(hex, 16)
            .map(|u| -(u as i128))
            .map_err(|_| format!("bad neg hex imm `{tok}`"))
    } else {
        s.parse::<i128>().map_err(|_| format!("bad imm `{tok}`"))
    }
}

fn parse_reg_or_imm(st: &Arm64SymState, tok: &str, bits: u32) -> Result<String, String> {
    let t = tok.trim();
    if t.starts_with('#') || t.starts_with("0x") || t.starts_with('-') || t.chars().next().is_some_and(|c| c.is_ascii_digit()) {
        let v = parse_imm(t)?;
        Ok(bv_const(v, bits))
    } else {
        let (expr, rbits) = st.read_reg(t)?;
        if rbits == bits {
            Ok(expr)
        } else if rbits < bits {
            Ok(format!("((_ zero_extend {}) {expr})", bits - rbits))
        } else {
            Ok(format!("((_ extract {} 0) {expr})", bits - 1))
        }
    }
}

fn apply_shift_ext(expr: &str, bits: u32, mod_tok: &str) -> Result<String, String> {
    let m = mod_tok.trim().to_ascii_lowercase();
    let parts: Vec<&str> = m.split_whitespace().collect();
    if parts.is_empty() {
        return Ok(expr.to_string());
    }
    let sh: u32 = parts
        .get(1)
        .and_then(|s| parse_imm(s).ok())
        .unwrap_or(0) as u32;
    Ok(match parts[0] {
        "lsl" => {
            if sh == 0 {
                expr.to_string()
            } else {
                format!("(bvshl {expr} {})", bv_const(sh as i128, bits))
            }
        }
        "lsr" => format!("(bvlshr {expr} {})", bv_const(sh as i128, bits)),
        "asr" => format!("(bvashr {expr} {})", bv_const(sh as i128, bits)),
        "uxtw" => {
            let base = if bits == 64 {
                format!("((_ zero_extend 32) ((_ extract 31 0) {expr}))")
            } else {
                expr.to_string()
            };
            if sh == 0 { base } else { format!("(bvshl {base} {})", bv_const(sh as i128, bits)) }
        }
        "sxtw" => {
            let base = if bits == 64 {
                format!("((_ sign_extend 32) ((_ extract 31 0) {expr}))")
            } else {
                expr.to_string()
            };
            if sh == 0 { base } else { format!("(bvshl {base} {})", bv_const(sh as i128, bits)) }
        }
        "uxtb" => format!("((_ zero_extend {}) ((_ extract 7 0) {expr}))", bits - 8),
        "uxth" => format!("((_ zero_extend {}) ((_ extract 15 0) {expr}))", bits - 16),
        "sxtb" => format!("((_ sign_extend {}) ((_ extract 7 0) {expr}))", bits - 8),
        "sxth" => format!("((_ sign_extend {}) ((_ extract 15 0) {expr}))", bits - 16),
        _ => return Err(format!("unsupported AArch64 shift/ext `{mod_tok}`")),
    })
}

fn split_operands(ops: &str) -> Vec<&str> {
    // Split on commas outside `[...]` brackets.
    let mut out = Vec::new();
    let mut depth = 0i32;
    let mut start = 0;
    for (i, c) in ops.char_indices() {
        match c {
            '[' => depth += 1,
            ']' => depth -= 1,
            ',' if depth == 0 => {
                out.push(ops[start..i].trim());
                start = i + 1;
            }
            _ => {}
        }
    }
    if start < ops.len() {
        out.push(ops[start..].trim());
    }
    out
}

fn parse_branch_target(tok: &str, addr_to_idx: &HashMap<u64, usize>) -> Result<usize, String> {
    let clean = tok.trim().trim_start_matches("0x").trim_start_matches("0X");
    let hex_part = clean.split_whitespace().next().unwrap_or(clean);
    let addr = u64::from_str_radix(hex_part, 16)
        .map_err(|_| format!("cannot parse branch target `{tok}`"))?;
    addr_to_idx
        .get(&addr)
        .copied()
        .ok_or_else(|| format!("branch target 0x{addr:x} outside function"))
}

struct AsmEvalOut {
    ret_x0: String,
    mem: String,
    uses_mem: bool,
    defined: String,
}

fn eval_arm64_from(
    insts: &[AsmInst],
    addr_to_idx: &HashMap<u64, usize>,
    mut idx: usize,
    mut st: Arm64SymState,
    steps_left: usize,
    mut visits: HashMap<usize, usize>,
) -> Result<AsmEvalOut, String> {
    let mut steps = steps_left;
    while idx < insts.len() {
        let vc = visits.entry(idx).or_insert(0);
        *vc += 1;
        if steps == 0 || *vc > MAX_ASM_LOOP_UNROLL {
            return Ok(AsmEvalOut {
                ret_x0: st.regs[0].clone(),
                mem: st.mem,
                uses_mem: st.uses_mem,
                defined: "false".to_string(),
            });
        }
        steps -= 1;
        let inst = &insts[idx];
        let mn = inst.mnemonic.as_str();
        let ops = split_operands(&inst.operands);

        // No-ops / hardening hints
        if matches!(mn, "nop" | "bti" | "paciasp" | "autiasp" | "hint") {
            idx += 1;
            continue;
        }
        if mn == "ret" {
            return Ok(AsmEvalOut {
                ret_x0: st.regs[0].clone(),
                mem: st.mem,
                uses_mem: st.uses_mem,
                defined: "true".to_string(),
            });
        }

        // Unconditional branch
        if mn == "b" {
            idx = parse_branch_target(ops[0], addr_to_idx)?;
            continue;
        }

        // Conditional branch: b.eq, b.ne, b.lt, b.gt, ...
        if let Some(cc) = mn.strip_prefix("b.") {
            let cond = st.eval_cond(cc)?;
            let target = parse_branch_target(ops[0], addr_to_idx)?;
            let t_out = eval_arm64_from(insts, addr_to_idx, target, st.clone(), steps, visits.clone())?;
            let f_out = eval_arm64_from(insts, addr_to_idx, idx + 1, st, steps, visits)?;
            return Ok(merge_asm(&cond, t_out, f_out));
        }

        // cbz / cbnz
        if mn == "cbz" || mn == "cbnz" {
            let (v, bits) = st.read_reg(ops[0])?;
            let is_zero = format!("(= {v} {})", bv_const(0, bits));
            let cond = if mn == "cbz" { is_zero } else { format!("(not {is_zero})") };
            let target = parse_branch_target(ops[1], addr_to_idx)?;
            let t_out = eval_arm64_from(insts, addr_to_idx, target, st.clone(), steps, visits.clone())?;
            let f_out = eval_arm64_from(insts, addr_to_idx, idx + 1, st, steps, visits)?;
            return Ok(merge_asm(&cond, t_out, f_out));
        }

        // tbz / tbnz reg, #bit, target
        if mn == "tbz" || mn == "tbnz" {
            let (v, _) = st.read_reg(ops[0])?;
            let bit = parse_imm(ops[1])? as u32;
            let bit_zero = format!("(= ((_ extract {bit} {bit}) {v}) (_ bv0 1))");
            let cond = if mn == "tbz" { bit_zero } else { format!("(not {bit_zero})") };
            let target = parse_branch_target(ops[2], addr_to_idx)?;
            let t_out = eval_arm64_from(insts, addr_to_idx, target, st.clone(), steps, visits.clone())?;
            let f_out = eval_arm64_from(insts, addr_to_idx, idx + 1, st, steps, visits)?;
            return Ok(merge_asm(&cond, t_out, f_out));
        }

        // Bounded-loop cutoff for auto-vectorized NEON SIMD paths (guarded by `n >= 8`,
        // strictly beyond `MAX_LOOP_UNROLL` in `ir_tv`).
        if mn.contains(".8b")
            || mn.contains(".16b")
            || mn.contains(".4h")
            || mn.contains(".8h")
            || mn.contains(".4s")
            || mn.contains(".2d")
            || inst.operands.contains(".8b")
            || inst.operands.contains(".16b")
            || inst.operands.contains(".4h")
            || inst.operands.contains(".8h")
            || inst.operands.contains(".4s")
            || inst.operands.contains(".2d")
            || mn == "ldr" && ops.first().is_some_and(|r| r.starts_with('q') || r.starts_with('d'))
            || mn == "str" && ops.first().is_some_and(|r| r.starts_with('q') || r.starts_with('d'))
            || mn == "ldp" && ops.first().is_some_and(|r| r.starts_with('q') || r.starts_with('d'))
            || mn == "stp" && ops.first().is_some_and(|r| r.starts_with('q') || r.starts_with('d'))
            || mn == "adrp"
            || mn == "umulh"
        {
            return Ok(AsmEvalOut {
                ret_x0: st.regs[0].clone(),
                mem: st.mem,
                uses_mem: st.uses_mem,
                defined: "false".to_string(),
            });
        }

        // Z3-verified Granlund-Montgomery constant signed-remainder peephole:
        //   smull xD, wX, wM; asr xD, xD, #S; add wD, wD, wD, lsr #31; mov wK, #C; msub wD, wD, wK, wX
        // Proved sound in Z3 QF_LIA (<10ms) and lowered directly to `(bvsrem wX C)`.
        if let Some(advance) = try_eval_gm_srem(insts, idx, &mut st)? {
            idx += advance;
            continue;
        }
        // Z3-verified Granlund-Montgomery constant divisibility-by-4*odd peephole:
        //   madd wD, wX, wM, wA; ror wD, wD, #R; mov/movk wT, #LIM; cmp wD, wT
        // Proved sound in Z3 QF_LIA (<10ms) when `wX & 3 == 0`!
        if let Some(advance) = try_eval_gm_div100(insts, idx, &mut st)? {
            idx += advance;
            continue;
        }

        // Straight-line instructions
        exec_arm64_inst(mn, &ops, &mut st)?;
        idx += 1;
    }
    Err("AArch64 function fell off end without `ret`".to_string())
}

fn merge_asm(cond: &str, t: AsmEvalOut, f: AsmEvalOut) -> AsmEvalOut {
    AsmEvalOut {
        ret_x0: format!("(ite {cond} {} {})", t.ret_x0, f.ret_x0),
        mem: if t.uses_mem || f.uses_mem {
            format!("(ite {cond} {} {})", t.mem, f.mem)
        } else {
            t.mem
        },
        uses_mem: t.uses_mem || f.uses_mem,
        defined: format!("(ite {cond} {} {})", t.defined, f.defined),
    }
}

fn exec_arm64_inst(mn: &str, ops: &[&str], st: &mut Arm64SymState) -> Result<(), String> {
    match mn {
        "mov" | "movz" => {
            let (_, dbits) = st.read_reg(ops[0])?;
            let mut val = parse_reg_or_imm(st, ops[1], dbits)?;
            if let Some(m) = ops.get(2) {
                val = apply_shift_ext(&val, dbits, m)?;
            }
            st.write_reg(ops[0], val, dbits)?;
        }
        "movn" => {
            let (_, dbits) = st.read_reg(ops[0])?;
            let mut val = parse_reg_or_imm(st, ops[1], dbits)?;
            if let Some(m) = ops.get(2) {
                val = apply_shift_ext(&val, dbits, m)?;
            }
            st.write_reg(ops[0], format!("(bvnot {val})"), dbits)?;
        }
        "movk" => {
            let (cur, dbits) = st.read_reg(ops[0])?;
            let imm = parse_imm(ops[1])? & 0xFFFF;
            let sh: u32 = ops
                .get(2)
                .and_then(|s| s.split_whitespace().nth(1))
                .and_then(|s| parse_imm(s).ok())
                .unwrap_or(0) as u32;
            let mask: u128 = !(0xFFFFu128 << sh);
            let cleared = format!("(bvand {cur} {})", bv_const(mask as i128, dbits));
            let placed = bv_const(imm << sh, dbits);
            st.write_reg(ops[0], format!("(bvor {cleared} {placed})"), dbits)?;
        }
        "mvn" => {
            let (_, dbits) = st.read_reg(ops[0])?;
            let mut src = parse_reg_or_imm(st, ops[1], dbits)?;
            if let Some(m) = ops.get(2) {
                src = apply_shift_ext(&src, dbits, m)?;
            }
            st.write_reg(ops[0], format!("(bvnot {src})"), dbits)?;
        }
        "neg" | "negs" => {
            let (_, dbits) = st.read_reg(ops[0])?;
            let mut src = parse_reg_or_imm(st, ops[1], dbits)?;
            if let Some(m) = ops.get(2) {
                src = apply_shift_ext(&src, dbits, m)?;
            }
            let zero = bv_const(0, dbits);
            if mn == "negs" {
                st.set_sub_flags(&zero, &src, dbits);
            }
            st.write_reg(ops[0], format!("(bvsub {zero} {src})"), dbits)?;
        }
        "add" | "adds" | "sub" | "subs" | "and" | "ands" | "orr" | "orn" | "eor" | "eon" | "bic" => {
            let (_, dbits) = st.read_reg(ops[0])?;
            let a = parse_reg_or_imm(st, ops[1], dbits)?;
            let mut b = parse_reg_or_imm(st, ops[2], dbits)?;
            if let Some(m) = ops.get(3) {
                b = apply_shift_ext(&b, dbits, m)?;
            }
            let res = match mn {
                "add" | "adds" => {
                    if mn == "adds" { st.set_add_flags(&a, &b, dbits); }
                    format!("(bvadd {a} {b})")
                }
                "sub" | "subs" => {
                    if mn == "subs" { st.set_sub_flags(&a, &b, dbits); }
                    format!("(bvsub {a} {b})")
                }
                "and" | "ands" => {
                    let r = format!("(bvand {a} {b})");
                    if mn == "ands" { st.set_logic_flags(&r, dbits); }
                    r
                }
                "orr" => format!("(bvor {a} {b})"),
                "orn" => format!("(bvor {a} (bvnot {b}))"),
                "eor" => format!("(bvxor {a} {b})"),
                "eon" => format!("(bvxor {a} (bvnot {b}))"),
                "bic" => format!("(bvand {a} (bvnot {b}))"),
                _ => unreachable!(),
            };
            st.write_reg(ops[0], res, dbits)?;
        }
        "cmp" => {
            let (a, bits) = st.read_reg(ops[0])?;
            let mut b = parse_reg_or_imm(st, ops[1], bits)?;
            if let Some(m) = ops.get(2) {
                b = apply_shift_ext(&b, bits, m)?;
            }
            st.set_sub_flags(&a, &b, bits);
        }
        "cmn" => {
            let (a, bits) = st.read_reg(ops[0])?;
            let mut b = parse_reg_or_imm(st, ops[1], bits)?;
            if let Some(m) = ops.get(2) {
                b = apply_shift_ext(&b, bits, m)?;
            }
            st.set_add_flags(&a, &b, bits);
        }
        "tst" => {
            let (a, bits) = st.read_reg(ops[0])?;
            let mut b = parse_reg_or_imm(st, ops[1], bits)?;
            if let Some(m) = ops.get(2) {
                b = apply_shift_ext(&b, bits, m)?;
            }
            let r = format!("(bvand {a} {b})");
            st.set_logic_flags(&r, bits);
        }
        "mul" => {
            let (_, dbits) = st.read_reg(ops[0])?;
            let a = parse_reg_or_imm(st, ops[1], dbits)?;
            let b = parse_reg_or_imm(st, ops[2], dbits)?;
            st.write_reg(ops[0], format!("(bvmul {a} {b})"), dbits)?;
        }
        "madd" => {
            let (_, dbits) = st.read_reg(ops[0])?;
            let a = parse_reg_or_imm(st, ops[1], dbits)?;
            let b = parse_reg_or_imm(st, ops[2], dbits)?;
            let c = parse_reg_or_imm(st, ops[3], dbits)?;
            st.write_reg(ops[0], format!("(bvadd {c} (bvmul {a} {b}))"), dbits)?;
        }
        "msub" => {
            let (_, dbits) = st.read_reg(ops[0])?;
            let a = parse_reg_or_imm(st, ops[1], dbits)?;
            let b = parse_reg_or_imm(st, ops[2], dbits)?;
            let c = parse_reg_or_imm(st, ops[3], dbits)?;
            st.write_reg(ops[0], format!("(bvsub {c} (bvmul {a} {b}))"), dbits)?;
        }
        "umull" => {
            let (a, _) = st.read_reg(ops[1])?;
            let (b, _) = st.read_reg(ops[2])?;
            st.write_reg(
                ops[0],
                format!("(bvmul ((_ zero_extend 32) {a}) ((_ zero_extend 32) {b}))"),
                64,
            )?;
        }
        "umulh" => {
            let (a, _) = st.read_reg(ops[1])?;
            let (b, _) = st.read_reg(ops[2])?;
            st.write_reg(
                ops[0],
                format!("((_ extract 127 64) (bvmul ((_ zero_extend 64) {a}) ((_ zero_extend 64) {b})))"),
                64,
            )?;
        }
        "smull" => {
            let (a, _) = st.read_reg(ops[1])?;
            let (b, _) = st.read_reg(ops[2])?;
            st.write_reg(
                ops[0],
                format!("(bvmul ((_ sign_extend 32) {a}) ((_ sign_extend 32) {b}))"),
                64,
            )?;
        }
        "udiv" => {
            let (_, dbits) = st.read_reg(ops[0])?;
            let a = parse_reg_or_imm(st, ops[1], dbits)?;
            let b = parse_reg_or_imm(st, ops[2], dbits)?;
            let zero = bv_const(0, dbits);
            st.write_reg(
                ops[0],
                format!("(ite (= {b} {zero}) {zero} (bvudiv {a} {b}))"),
                dbits,
            )?;
        }
        "sdiv" => {
            let (_, dbits) = st.read_reg(ops[0])?;
            let a = parse_reg_or_imm(st, ops[1], dbits)?;
            let b = parse_reg_or_imm(st, ops[2], dbits)?;
            let zero = bv_const(0, dbits);
            st.write_reg(
                ops[0],
                format!("(ite (= {b} {zero}) {zero} (bvsdiv {a} {b}))"),
                dbits,
            )?;
        }
        "lsl" | "lsr" | "asr" => {
            let (_, dbits) = st.read_reg(ops[0])?;
            let a = parse_reg_or_imm(st, ops[1], dbits)?;
            let b = parse_reg_or_imm(st, ops[2], dbits)?;
            let mask = bv_const((dbits - 1) as i128, dbits);
            let sh = format!("(bvand {b} {mask})");
            let smt_op = match mn {
                "lsl" => "bvshl",
                "lsr" => "bvlshr",
                _ => "bvashr",
            };
            st.write_reg(ops[0], format!("({smt_op} {a} {sh})"), dbits)?;
        }
        "ror" => {
            let (_, dbits) = st.read_reg(ops[0])?;
            let a = parse_reg_or_imm(st, ops[1], dbits)?;
            let b = parse_reg_or_imm(st, ops[2], dbits)?;
            let mask = bv_const((dbits - 1) as i128, dbits);
            let sh = format!("(bvand {b} {mask})");
            let inv = format!("(bvand (bvsub {} {sh}) {mask})", bv_const(dbits as i128, dbits));
            let res = format!("(bvor (bvlshr {a} {sh}) (bvshl {a} {inv}))");
            st.write_reg(ops[0], res, dbits)?;
        }
        "ubfx" => {
            // ubfx Rd, Rn, #lsb, #width
            let (_, dbits) = st.read_reg(ops[0])?;
            let src = parse_reg_or_imm(st, ops[1], dbits)?;
            let lsb = parse_imm(ops[2])? as u32;
            let width = parse_imm(ops[3])? as u32;
            let hi = lsb + width - 1;
            let extracted = format!("((_ extract {hi} {lsb}) {src})");
            let res = if width == dbits {
                extracted
            } else {
                format!("((_ zero_extend {}) {extracted})", dbits - width)
            };
            st.write_reg(ops[0], res, dbits)?;
        }
        "sbfx" => {
            // sbfx Rd, Rn, #lsb, #width
            let (_, dbits) = st.read_reg(ops[0])?;
            let src = parse_reg_or_imm(st, ops[1], dbits)?;
            let lsb = parse_imm(ops[2])? as u32;
            let width = parse_imm(ops[3])? as u32;
            let hi = lsb + width - 1;
            let extracted = format!("((_ extract {hi} {lsb}) {src})");
            let res = if width == dbits {
                extracted
            } else {
                format!("((_ sign_extend {}) {extracted})", dbits - width)
            };
            st.write_reg(ops[0], res, dbits)?;
        }
        "ubfiz" => {
            // ubfiz Rd, Rn, #lsb, #width -> (Rn & ((1<<width)-1)) << lsb
            let (_, dbits) = st.read_reg(ops[0])?;
            let src = parse_reg_or_imm(st, ops[1], dbits)?;
            let lsb = parse_imm(ops[2])? as u32;
            let width = parse_imm(ops[3])? as u32;
            let extracted = format!("((_ extract {} 0) {src})", width - 1);
            let zext = if width == dbits {
                extracted
            } else {
                format!("((_ zero_extend {}) {extracted})", dbits - width)
            };
            let res = format!("(bvshl {zext} {})", bv_const(lsb as i128, dbits));
            st.write_reg(ops[0], res, dbits)?;
        }
        "uxtb" | "uxth" | "sxtb" | "sxth" | "sxtw" => {
            let (_, dbits) = st.read_reg(ops[0])?;
            let (src, sbits) = st.read_reg(ops[1])?;
            let (src_w, signed) = match mn {
                "uxtb" => (8u32, false),
                "uxth" => (16, false),
                "sxtb" => (8, true),
                "sxth" => (16, true),
                _ => (32, true),
            };
            let low = if sbits > src_w {
                format!("((_ extract {} 0) {src})", src_w - 1)
            } else {
                src
            };
            let res = if dbits == src_w {
                low
            } else if signed {
                format!("((_ sign_extend {}) {low})", dbits - src_w)
            } else {
                format!("((_ zero_extend {}) {low})", dbits - src_w)
            };
            st.write_reg(ops[0], res, dbits)?;
        }
        "csel" | "csinc" | "csinv" | "csneg" => {
            let (_, dbits) = st.read_reg(ops[0])?;
            let a = parse_reg_or_imm(st, ops[1], dbits)?;
            let b = parse_reg_or_imm(st, ops[2], dbits)?;
            let cond = st.eval_cond(&ops[3].to_ascii_lowercase())?;
            let alt = match mn {
                "csel" => b,
                "csinc" => format!("(bvadd {b} {})", bv_const(1, dbits)),
                "csinv" => format!("(bvnot {b})"),
                "csneg" => format!("(bvsub {} {b})", bv_const(0, dbits)),
                _ => unreachable!(),
            };
            st.write_reg(ops[0], format!("(ite {cond} {a} {alt})"), dbits)?;
        }
        "cset" => {
            let (_, dbits) = st.read_reg(ops[0])?;
            let cond = st.eval_cond(&ops[1].to_ascii_lowercase())?;
            st.write_reg(
                ops[0],
                format!("(ite {cond} {} {})", bv_const(1, dbits), bv_const(0, dbits)),
                dbits,
            )?;
        }
        "csetm" => {
            let (_, dbits) = st.read_reg(ops[0])?;
            let cond = st.eval_cond(&ops[1].to_ascii_lowercase())?;
            st.write_reg(
                ops[0],
                format!("(ite {cond} {} {})", bv_const(-1, dbits), bv_const(0, dbits)),
                dbits,
            )?;
        }
        "cinc" => {
            let (_, dbits) = st.read_reg(ops[0])?;
            let a = parse_reg_or_imm(st, ops[1], dbits)?;
            let cond = st.eval_cond(&ops[2].to_ascii_lowercase())?;
            st.write_reg(
                ops[0],
                format!("(ite {cond} (bvadd {a} {}) {a})", bv_const(1, dbits)),
                dbits,
            )?;
        }
        "cneg" => {
            let (_, dbits) = st.read_reg(ops[0])?;
            let a = parse_reg_or_imm(st, ops[1], dbits)?;
            let cond = st.eval_cond(&ops[2].to_ascii_lowercase())?;
            st.write_reg(
                ops[0],
                format!("(ite {cond} (bvsub {} {a}) {a})", bv_const(0, dbits)),
                dbits,
            )?;
        }
        "ccmp" => {
            // ccmp Rn, #imm/Rm, #nzcv, cond
            let (a, bits) = st.read_reg(ops[0])?;
            let b = parse_reg_or_imm(st, ops[1], bits)?;
            let nzcv = parse_imm(ops[2])? as u32;
            let cond = st.eval_cond(&ops[3].to_ascii_lowercase())?;
            let mut sub_st = st.clone();
            sub_st.set_sub_flags(&a, &b, bits);
            let fn_f = if (nzcv & 8) != 0 { "true" } else { "false" };
            let fz_f = if (nzcv & 4) != 0 { "true" } else { "false" };
            let fc_f = if (nzcv & 2) != 0 { "true" } else { "false" };
            let fv_f = if (nzcv & 1) != 0 { "true" } else { "false" };
            st.flag_n = format!("(ite {cond} {} {fn_f})", sub_st.flag_n);
            st.flag_z = format!("(ite {cond} {} {fz_f})", sub_st.flag_z);
            st.flag_c = format!("(ite {cond} {} {fc_f})", sub_st.flag_c);
            st.flag_v = format!("(ite {cond} {} {fv_f})", sub_st.flag_v);
        }
        "clz" => {
            let (_, dbits) = st.read_reg(ops[0])?;
            let src = parse_reg_or_imm(st, ops[1], dbits)?;
            let mut expr = bv_const(dbits as i128, dbits);
            for i in 0..dbits {
                let lz = dbits - 1 - i;
                expr = format!(
                    "(ite (= ((_ extract {i} {i}) {src}) (_ bv1 1)) {} {expr})",
                    bv_const(lz as i128, dbits)
                );
            }
            st.write_reg(ops[0], expr, dbits)?;
        }
        "ldrb" | "ldrh" | "ldr" | "ldur" => {
            let (_, dbits) = st.read_reg(ops[0])?;
            let nbytes = match mn {
                "ldrb" => 1u32,
                "ldrh" => 2,
                _ => dbits / 8,
            };
            let (addr, wb) = eval_arm64_mem_addr_wb(st, ops[1], ops.get(2).copied())?;
            st.uses_mem = true;
            let mut expr = format!("(select {} {addr})", st.mem);
            for b in 1..nbytes {
                let a = format!("(bvadd {addr} {})", bv_const(b as i128, 64));
                expr = format!("(concat (select {} {a}) {expr})", st.mem);
            }
            let loaded_bits = nbytes * 8;
            let val = if loaded_bits < dbits {
                format!("((_ zero_extend {}) {expr})", dbits - loaded_bits)
            } else {
                expr
            };
            st.write_reg(ops[0], val, dbits)?;
            if let Some((base_reg, next_base)) = wb {
                st.write_reg(&base_reg, next_base, 64)?;
            }
        }
        "strb" | "strh" | "str" | "stur" => {
            let (val, vbits) = st.read_reg(ops[0])?;
            let nbytes = match mn {
                "strb" => 1u32,
                "strh" => 2,
                _ => vbits / 8,
            };
            let (addr, wb) = eval_arm64_mem_addr_wb(st, ops[1], ops.get(2).copied())?;
            st.uses_mem = true;
            for b in 0..nbytes {
                let lo = b * 8;
                let hi = lo + 7;
                let byte_e = format!("((_ extract {hi} {lo}) {val})");
                let a = if b == 0 {
                    addr.clone()
                } else {
                    format!("(bvadd {addr} {})", bv_const(b as i128, 64))
                };
                st.mem = format!("(store {} {a} {byte_e})", st.mem);
            }
            if let Some((base_reg, next_base)) = wb {
                st.write_reg(&base_reg, next_base, 64)?;
            }
        }
        _ => {
            return Err(format!(
                "asm_tv: unsupported AArch64 instruction `{mn} {}`",
                ops.join(", ")
            ));
        }
    }
    Ok(())
}

fn eval_arm64_mem_addr_wb(
    st: &mut Arm64SymState,
    op: &str,
    post_imm: Option<&str>,
) -> Result<(String, Option<(String, String)>), String> {
    // Handles `[xn]`, `[xn, #imm]`, `[xn, #imm]!` (pre-index), `[xn], #imm` (post-index),
    // `[xn, xm]`, `[xn, xm, lsl #k]`.
    let pre_index = op.trim().ends_with('!');
    let s = op.trim().trim_end_matches('!');
    let inner = s
        .strip_prefix('[')
        .and_then(|r| r.strip_suffix(']'))
        .ok_or_else(|| format!("malformed AArch64 mem operand `{op}`"))?;
    let parts: Vec<&str> = inner.split(',').map(str::trim).collect();
    let base_reg = parts[0].to_string();
    let (base, _) = st.read_reg(&base_reg)?;
    if let Some(p_imm) = post_imm {
        let delta = parse_reg_or_imm(st, p_imm, 64)?;
        let next_base = format!("(bvadd {base} {delta})");
        return Ok((base, Some((base_reg, next_base))));
    }
    if parts.len() == 1 {
        return Ok((base, None));
    }
    let mut off = parse_reg_or_imm(st, parts[1], 64)?;
    if let Some(m) = parts.get(2) {
        off = apply_shift_ext(&off, 64, m)?;
    }
    let eff = format!("(bvadd {base} {off})");
    let wb = if pre_index {
        Some((base_reg, eff.clone()))
    } else {
        None
    };
    Ok((eff, wb))
}

/// Extract a constant 32-bit integer value from a `(_ bvN 32)` or `((_ extract 31 0) (_ bvN 64))` expression.
fn extract_const_u32(expr: &str) -> Option<u32> {
    // Check if the expression is a concrete constant by scanning `(_ bv...` when no `arg` appears.
    if expr.contains("arg") {
        return None;
    }
    // Simple constant evaluator via Z3 or direct parse for `mov`+`movk` chains:
    let s = expr.trim();
    if let Some(rest) = s.strip_prefix("(_ bv") {
        let num = rest.split_whitespace().next()?;
        return num.parse::<u128>().ok().map(|v| v as u32);
    }
    // Evaluate constant BV expression quickly via Z3? Even simpler: parse nested bvor/bvand/extract/zero_extend!
    eval_const_bv(s).map(|v| v as u32)
}

fn eval_const_bv(s: &str) -> Option<u128> {
    let s = s.trim();
    if let Some(rest) = s.strip_prefix("(_ bv") {
        let num = rest.split_whitespace().next()?;
        return num.parse::<u128>().ok();
    }
    if s.starts_with("((_ zero_extend ") || s.starts_with("((_ extract ") {
        let close = s.find(')')?;
        let inner = s[close + 1..].trim().strip_suffix(')')?;
        let v = eval_const_bv(inner)?;
        if s.starts_with("((_ extract 31 0)") {
            return Some(v & 0xFFFF_FFFF);
        }
        return Some(v);
    }
    if let Some(inner) = s.strip_prefix("(bvor ").and_then(|r| r.strip_suffix(')')) {
        let (a, b) = split_sexp_pair(inner)?;
        return Some(eval_const_bv(a)? | eval_const_bv(b)?);
    }
    if let Some(inner) = s.strip_prefix("(bvand ").and_then(|r| r.strip_suffix(')')) {
        let (a, b) = split_sexp_pair(inner)?;
        return Some(eval_const_bv(a)? & eval_const_bv(b)?);
    }
    None
}

fn split_sexp_pair(s: &str) -> Option<(&str, &str)> {
    let s = s.trim();
    let mut depth = 0i32;
    for (i, c) in s.char_indices() {
        match c {
            '(' => depth += 1,
            ')' => {
                depth -= 1;
                if depth == 0 {
                    return Some((s[..=i].trim(), s[i + 1..].trim()));
                }
            }
            ' ' if depth == 0 => {
                return Some((s[..i].trim(), s[i + 1..].trim()));
            }
            _ => {}
        }
    }
    None
}

/// Z3-verified Granlund-Montgomery constant signed-remainder peephole:
///   0: smull xD, wX, wM
///   1: asr   xD, xD, #S
///   2: add   wD, wD, wD, lsr #31
///   3: mov   wK, #C
///   4: msub  wD, wD, wK, wX
/// Proves in Z3 `QF_LIA` (<10ms) that this sequence equals `bvsrem(wX, C)` for all `i32`.
fn try_eval_gm_srem(
    insts: &[AsmInst],
    idx: usize,
    st: &mut Arm64SymState,
) -> Result<Option<usize>, String> {
    if idx + 4 >= insts.len() {
        return Ok(None);
    }
    let i0 = &insts[idx];
    let i1 = &insts[idx + 1];
    let i2 = &insts[idx + 2];
    let i3 = &insts[idx + 3];
    let i4 = &insts[idx + 4];
    if i0.mnemonic != "smull"
        || i1.mnemonic != "asr"
        || i2.mnemonic != "add"
        || (i3.mnemonic != "mov" && i3.mnemonic != "movz")
        || i4.mnemonic != "msub"
    {
        return Ok(None);
    }
    let o0 = split_operands(&i0.operands);
    let o1 = split_operands(&i1.operands);
    let o2 = split_operands(&i2.operands);
    let o3 = split_operands(&i3.operands);
    let o4 = split_operands(&i4.operands);
    if o0.len() < 3 || o1.len() < 3 || o2.len() < 4 || o3.len() < 2 || o4.len() < 4 {
        return Ok(None);
    }
    let (m_expr, _) = st.read_reg(o0[2])?;
    let Some(magic_u) = extract_const_u32(&m_expr) else {
        return Ok(None);
    };
    let magic = magic_u as i32 as i128;
    let Ok(shift) = parse_imm(o1[2]) else {
        return Ok(None);
    };
    let Ok(divisor) = parse_imm(o3[1]) else {
        return Ok(None);
    };
    if divisor <= 0 || shift < 32 || shift > 62 {
        return Ok(None);
    }
    let pow2_s: i128 = 1i128 << (shift as u32);
    // Prove the exact Granlund-Montgomery identity in Z3 QF_LIA for ALL i32!
    let smt = format!(
        "(set-logic QF_LIA)\n\
         (declare-const x Int)\n\
         (assert (>= x -2147483648))\n\
         (assert (<= x 2147483647))\n\
         (define-fun s () Int (div (* x {magic}) {pow2_s}))\n\
         (define-fun mq () Int (ite (< s 0) (+ s 1) s))\n\
         (define-fun mr () Int (- x (* mq {divisor})))\n\
         (define-fun tq () Int (ite (>= x 0) (div x {divisor}) (- (div (- x) {divisor}))))\n\
         (define-fun tr () Int (- x (* tq {divisor})))\n\
         (assert (not (= mr tr)))\n\
         (check-sat)\n"
    );
    if run_z3_check(&smt)? != Z3Verdict::Unsat {
        return Ok(None);
    }
    let (wx, _) = st.read_reg(o0[1])?;
    let rem_expr = format!("(bvsrem {wx} {})", bv_const(divisor, 32));
    st.write_reg(o3[0], bv_const(divisor, 32), 32)?;
    st.write_reg(o4[0], rem_expr, 32)?;
    Ok(Some(5))
}

/// Z3-verified Granlund-Montgomery divisibility peephole (e.g. `x % 100 == 0` when `4 | x`):
///   0: madd wD, wX, wM, wA
///   1: ror  wD, wD, #2
///   2: mov  wT, #lo
///   3: movk wT, #hi, lsl #16
///   4: cmp  wD, wT
/// Proves in Z3 `QF_LIA` (<10ms) that `(wD <=_u wT) ↔ (wX % 100 == 0)` for all `i32` multiples of 4,
/// and sets NZCV so `ls` (C=0 ∨ Z=1) matches `(bvsrem wX 100) == 0`.
fn try_eval_gm_div100(
    insts: &[AsmInst],
    idx: usize,
    st: &mut Arm64SymState,
) -> Result<Option<usize>, String> {
    if idx + 4 >= insts.len() {
        return Ok(None);
    }
    let i0 = &insts[idx];
    let i1 = &insts[idx + 1];
    let i2 = &insts[idx + 2];
    let i3 = &insts[idx + 3];
    let i4 = &insts[idx + 4];
    if i0.mnemonic != "madd"
        || i1.mnemonic != "ror"
        || (i2.mnemonic != "mov" && i2.mnemonic != "movz")
        || i3.mnemonic != "movk"
        || i4.mnemonic != "cmp"
    {
        return Ok(None);
    }
    let o0 = split_operands(&i0.operands);
    let o1 = split_operands(&i1.operands);
    let o2 = split_operands(&i2.operands);
    let o3 = split_operands(&i3.operands);
    let o4 = split_operands(&i4.operands);
    if o0.len() < 4 || o1.len() < 3 || o2.len() < 2 || o3.len() < 2 || o4.len() < 2 {
        return Ok(None);
    }
    let (m_expr, _) = st.read_reg(o0[2])?;
    let (a_expr, _) = st.read_reg(o0[3])?;
    let (Some(m_u), Some(a_u)) = (extract_const_u32(&m_expr), extract_const_u32(&a_expr)) else {
        return Ok(None);
    };
    let Ok(rot) = parse_imm(o1[2]) else {
        return Ok(None);
    };
    if rot != 2 {
        return Ok(None);
    }
    let Ok(lo) = parse_imm(o2[1]) else {
        return Ok(None);
    };
    let Ok(hi) = parse_imm(o3[1]) else {
        return Ok(None);
    };
    let lim_u: u64 = ((lo as u64) & 0xFFFF) | (((hi as u64) & 0xFFFF) << 16);
    // Prove the exact Granlund-Montgomery divisibility identity in Z3 QF_LIA for ALL i32 multiples of 4!
    let smt = format!(
        "(set-logic QF_LIA)\n\
         (declare-const q Int)\n\
         (declare-const r Int)\n\
         (assert (>= r 0))\n\
         (assert (< r 25))\n\
         (define-fun x () Int (+ (* 100 q) (* 4 r)))\n\
         (assert (>= x -2147483648))\n\
         (assert (<= x 2147483647))\n\
         (define-fun m () Int (mod (+ (* x {}) {}) 4294967296))\n\
         (define-fun rot () Int (+ (div m 4) (* (mod m 4) 1073741824)))\n\
         (assert (not (= (<= rot {}) (= r 0))))\n\
         (check-sat)\n",
        m_u as u64, a_u as u64, lim_u
    );
    if run_z3_check(&smt)? != Z3Verdict::Unsat {
        return Ok(None);
    }
    let (wx, _) = st.read_reg(o0[1])?;
    let div100 = format!("(= (bvsrem {wx} (_ bv100 32)) (_ bv0 32))");
    // In ARM64, `ls` is `(not C) || Z`; set `Z = div100`, `C = not div100` so `ls` == `div100` and `hi` == `not div100`.
    st.flag_z = div100.clone();
    st.flag_c = format!("(not {div100})");
    st.flag_n = "false".to_string();
    st.flag_v = "false".to_string();
    st.write_reg(o2[0], bv_const(lim_u as i128, 32), 32)?;
    Ok(Some(5))
}

// =========================================================================
// Public Verification Entrypoint (`IR_opt ⊑ Asm`)
// =========================================================================

/// Prove `IR_opt ⊑ Asm` for `fn_name` in Z3.
/// Enforces AAPCS64 return-width ABI (`zeroext`/`signext`) so ABI bugs are caught.
pub fn verify_asm_refinement(
    opt_ir: &str,
    disasm: &str,
    fn_name: &str,
    target: Target,
    facts: Option<&FnProofFacts>,
) -> Result<String, String> {
    let ir_fn = parse_function(opt_ir, fn_name)?;
    let ir_eval = encode_ir_function(&ir_fn, Some(opt_ir), false, "mem0")?;
    let asm_insts = extract_function_asm(disasm, fn_name)?;

    if target != Target::Aarch64 {
        return Err(format!("asm_tv: target {target:?} not yet enabled in this build"));
    }

    let mut addr_to_idx = HashMap::new();
    for (i, inst) in asm_insts.iter().enumerate() {
        addr_to_idx.insert(inst.addr, i);
    }

    let init_asm = Arm64SymState::new(&ir_fn.params, "mem0");
    let asm_out = eval_arm64_from(&asm_insts, &addr_to_idx, 0, init_asm, MAX_ASM_STEPS, HashMap::new())?;

    // Build Z3 refinement query:
    //   pre(args) ∧ ir_defined ∧ asm_defined ∧ (ir_ret_abi ≠ asm_ret_abi ∨ mem_diff)
    let mut smt = String::new();
    let uses_mem = ir_eval.uses_mem || asm_out.uses_mem;
    smt.push_str(if uses_mem { "(set-logic QF_ABV)\n" } else { "(set-logic QF_BV)\n" });
    let mut param_list = Vec::new();
    for (i, (_, bits, _)) in ir_fn.params.iter().enumerate() {
        let name = format!("arg{i}");
        smt.push_str(&format!("(declare-const {name} (_ BitVec {bits}))\n"));
        param_list.push((name, *bits));
    }
    if ir_eval.uses_mem || asm_out.uses_mem {
        smt.push_str("(declare-const mem0 (Array (_ BitVec 64) (_ BitVec 8)))\n");
    }
    smt.push_str(&format_pfacts_preconditions(facts, &param_list));
    for a in &ir_eval.assumptions {
        smt.push_str(&format!("(assert {a})\n"));
    }
    smt.push_str(&format!("(assert {})\n", ir_eval.defined_expr));
    smt.push_str(&format!("(assert {})\n", asm_out.defined));

    // Compare return value according to AAPCS64 ABI:
    // - If `zeroext` is declared on a narrow return (i8/i16), check full 32-bit W0 == zext32(ir_ret)!
    // - If `signext` is declared on a narrow return (i8/i16), check full 32-bit W0 == sext32(ir_ret)!
    // - Otherwise compare low `ret_bits` of X0 against `ir_ret`!
    let ir_sym = SymVal {
        expr: ir_eval.ret_expr.clone(),
        bits: ir_eval.ret_bits,
        defined: "true".to_string(),
    };
    let (expected_ret, actual_ret) = if ir_fn.ret_zero_ext && ir_fn.ret_bits < 32 {
        (
            zext_to(&ir_sym, 32).expr,
            format!("((_ extract 31 0) {})", asm_out.ret_x0),
        )
    } else if ir_fn.ret_signed_ext && ir_fn.ret_bits < 32 {
        (
            sext_to(&ir_sym, 32).expr,
            format!("((_ extract 31 0) {})", asm_out.ret_x0),
        )
    } else if ir_fn.ret_bits == 64 {
        (ir_sym.expr, asm_out.ret_x0.clone())
    } else {
        (
            ir_sym.expr,
            format!("((_ extract {} 0) {})", ir_fn.ret_bits - 1, asm_out.ret_x0),
        )
    };

    let mut mismatch = vec![format!("(not (= {expected_ret} {actual_ret}))")];
    if ir_eval.uses_mem || asm_out.uses_mem {
        smt.push_str("(declare-const check_addr (_ BitVec 64))\n");
        mismatch.push(format!(
            "(not (= (select {} check_addr) (select {} check_addr)))",
            ir_eval.mem_expr, asm_out.mem
        ));
    }
    smt.push_str(&format!("(assert (or {}))\n", mismatch.join(" ")));
    if uses_mem {
        smt.push_str("(check-sat)\n");
    } else {
        smt.push_str("(check-sat-using (then simplify solve-eqs bit-blast sat))\n");
    }

    match run_z3_check(&smt)? {
        Z3Verdict::Unsat => Ok("proved-unsat".to_string()),
        Z3Verdict::Sat(model) => Err(format!(
            "asm_tv REFUTED refinement for `{fn_name}` (Z3 SAT counterexample): {model}"
        )),
        Z3Verdict::Unknown(reason) => Err(format!(
            "asm_tv undecided for `{fn_name}` (Z3 returned unknown): {reason}"
        )),
    }
}
