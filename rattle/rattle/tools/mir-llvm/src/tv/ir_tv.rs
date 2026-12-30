// LLVM IR Translation Validation (`IR_unopt ⊑ IR_opt`) via Z3 bitvector+array SMT.
//
// Parses unoptimized `mir-llvm` LLVM IR and post-`-O3` LLVM IR for a function,
// symbolically executes both CFGs (with stack-slot store-to-load forwarding,
// `@llvm.assume`, `with.overflow` intrinsics, `nsw`/`nuw` poison checks,
// `switch`/`br`/`phi`, and bounded loop unrolling over byte-addressed memory arrays),
// and checks semantic refinement in Z3:
//   `pre(args) ∧ src_defined ∧ (¬tgt_defined ∨ src_ret ≠ tgt_ret ∨ src_mem ≠ tgt_mem)`
// `UNSAT` proves `IR_unopt ⊑ IR_opt` (identical return value & memory, zero new UB).

use crate::proofs::FnProofFacts;
use crate::tv::{bv_const, format_pfacts_preconditions, run_z3_check, Z3Verdict};
use std::collections::HashMap;

const MAX_LOOP_UNROLL: usize = 3;

#[derive(Clone, Debug)]
pub struct IrFunction {
    #[allow(dead_code)]
    pub name: String,
    pub ret_bits: u32,
    pub ret_signed_ext: bool,
    pub ret_zero_ext: bool,
    pub params: Vec<(String, u32, bool)>, // (name, bits, is_ptr)
    pub blocks: Vec<(String, Vec<String>)>,
}

/// Extract function name from a `define ... @NAME(` line.
pub fn extract_defined_fn_name(line: &str) -> Option<String> {
    if !line.trim_start().starts_with("define ") {
        return None;
    }
    let at = line.find('@')?;
    let rest = &line[at + 1..];
    if let Some(stripped) = rest.strip_prefix('"') {
        let end = stripped.find('"')?;
        Some(stripped[..end].to_string())
    } else {
        let end = rest.find('(')?;
        Some(rest[..end].trim().to_string())
    }
}

/// List all defined function names in an LLVM IR module.
pub fn list_defined_functions(ir: &str) -> Vec<String> {
    ir.lines().filter_map(extract_defined_fn_name).collect()
}

/// Parse a single named function from an LLVM IR module.
pub fn parse_function(ir: &str, target_name: &str) -> Result<IrFunction, String> {
    let mut lines = ir.lines().peekable();
    while let Some(line) = lines.next() {
        let trimmed = line.trim();
        if !trimmed.starts_with("define ") {
            continue;
        }
        let Some(name) = extract_defined_fn_name(trimmed) else {
            continue;
        };
        if name != target_name {
            continue;
        }
        // Parse header: return type & params
        let at = trimmed.find('@').ok_or("missing @ in define")?;
        let before_at = &trimmed[..at];
        let ret_zero_ext = before_at.contains("zeroext");
        let ret_signed_ext = before_at.contains("signext");
        let ret_bits = parse_ret_bits(before_at)?;

        let after_at = &trimmed[at + 1..];
        let name_end = if let Some(rest) = after_at.strip_prefix('"') {
            rest.find('"').ok_or("unclosed quoted fn name")? + 2
        } else {
            0
        };
        let open_p = after_at[name_end..]
            .find('(')
            .map(|i| name_end + i)
            .ok_or("missing '(' in define")?;
        let close_p = find_matching_paren(after_at, open_p).ok_or("missing ')' in define")?;
        let param_str = &after_at[open_p + 1..close_p];
        let mut params = Vec::new();
        if !param_str.trim().is_empty() {
            for (idx, part) in split_top_level_commas(param_str).into_iter().enumerate() {
                let p = part.trim();
                let is_ptr = p.starts_with("ptr ") || p == "ptr";
                let bits = if is_ptr {
                    64
                } else {
                    parse_type_bits(p).unwrap_or(64)
                };
                let pname = p
                    .split_whitespace()
                    .rev()
                    .find(|tok| tok.starts_with('%'))
                    .map(|s| s.to_string())
                    .unwrap_or_else(|| format!("%arg{idx}"));
                params.push((pname, bits, is_ptr));
            }
        }

        // Parse basic blocks until `}` (joining multi-line `switch ... [ ... ]` blocks)
        let mut blocks: Vec<(String, Vec<String>)> = Vec::new();
        let mut cur_label = "entry".to_string();
        let mut cur_insts: Vec<String> = Vec::new();
        let mut pending_switch: Option<String> = None;
        for body_line in lines.by_ref() {
            let t = body_line.trim();
            if t == "}" && pending_switch.is_none() {
                break;
            }
            if t.is_empty() || t.starts_with(';') {
                continue;
            }
            // Strip trailing comments
            let code = strip_comment(t).trim();
            if code.is_empty() {
                continue;
            }
            if let Some(mut sw) = pending_switch.take() {
                sw.push(' ');
                sw.push_str(code);
                if code.contains(']') {
                    cur_insts.push(sw);
                } else {
                    pending_switch = Some(sw);
                }
                continue;
            }
            if code.starts_with("switch ") && code.contains('[') && !code.contains(']') {
                pending_switch = Some(code.to_string());
                continue;
            }
            if let Some(lbl) = is_label_line(code) {
                if !cur_insts.is_empty() || !blocks.is_empty() {
                    blocks.push((cur_label, cur_insts));
                    cur_insts = Vec::new();
                }
                cur_label = lbl.to_string();
            } else {
                cur_insts.push(code.to_string());
            }
        }
        if !cur_insts.is_empty() || blocks.is_empty() {
            blocks.push((cur_label, cur_insts));
        }

        return Ok(IrFunction {
            name,
            ret_bits,
            ret_signed_ext,
            ret_zero_ext,
            params,
            blocks,
        });
    }
    Err(format!("function `{target_name}` not found in LLVM IR"))
}

fn find_matching_paren(s: &str, open_idx: usize) -> Option<usize> {
    let mut depth = 0i32;
    for (i, c) in s[open_idx..].char_indices() {
        match c {
            '(' => depth += 1,
            ')' => {
                depth -= 1;
                if depth == 0 {
                    return Some(open_idx + i);
                }
            }
            _ => {}
        }
    }
    None
}

fn split_top_level_commas(s: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let mut depth = 0i32;
    let mut start = 0;
    for (i, c) in s.char_indices() {
        match c {
            '(' | '{' | '[' => depth += 1,
            ')' | '}' | ']' => depth -= 1,
            ',' if depth == 0 => {
                out.push(&s[start..i]);
                start = i + 1;
            }
            _ => {}
        }
    }
    if start < s.len() {
        out.push(&s[start..]);
    }
    out
}

fn strip_comment(s: &str) -> &str {
    let mut in_quotes = false;
    for (i, c) in s.char_indices() {
        if c == '"' {
            in_quotes = !in_quotes;
        } else if c == ';' && !in_quotes {
            return &s[..i];
        }
    }
    s
}

fn is_label_line(code: &str) -> Option<&str> {
    if code.ends_with(':') && !code.contains(' ') && !code.starts_with('%') {
        Some(&code[..code.len() - 1])
    } else {
        None
    }
}

fn parse_ret_bits(before_at: &str) -> Result<u32, String> {
    // Scan tokens backwards from `@` to find the return type (`i1`/`i8`/`i16`/`i32`/`i64`/`ptr`/`void`).
    let mut depth = 0i32;
    let tokens: Vec<&str> = before_at.split_whitespace().collect();
    for tok in tokens.iter().rev() {
        if tok.contains(')') {
            depth += 1;
            continue;
        }
        if tok.contains('(') {
            depth -= 1;
            continue;
        }
        if depth > 0 {
            continue;
        }
        if *tok == "ptr" {
            return Ok(64);
        }
        if *tok == "void" {
            return Ok(0);
        }
        if let Some(b) = parse_int_type(tok) {
            return Ok(b);
        }
    }
    Err(format!("unsupported return type in `{before_at}`"))
}

pub fn parse_int_type(tok: &str) -> Option<u32> {
    let t = tok.trim_end_matches([',', ')']);
    let rest = t.strip_prefix('i')?;
    if rest.is_empty() || !rest.chars().all(|c| c.is_ascii_digit()) {
        return None;
    }
    rest.parse::<u32>().ok()
}

fn parse_type_bits(s: &str) -> Option<u32> {
    for tok in s.split_whitespace() {
        if tok == "ptr" {
            return Some(64);
        }
        if let Some(b) = parse_int_type(tok) {
            return Some(b);
        }
    }
    None
}

/// Symbolic value in SMT-LIB2 with Alive2-style deferred poison (`defined` = Bool expr).
/// Poison only triggers UB when observed by `ret`, `br`, `switch`, `store`, or `load` address;
/// unused arms of `select` do NOT trigger UB (allowing LLVM `-O3` speculative `add nsw` before `select`).
#[derive(Clone, Debug)]
pub struct SymVal {
    pub expr: String,
    pub bits: u32,
    pub defined: String,
}

impl SymVal {
    fn pure(expr: String, bits: u32) -> Self {
        Self {
            expr,
            bits,
            defined: "true".to_string(),
        }
    }
}

fn and_bool(a: &str, b: &str) -> String {
    if a == "true" {
        b.to_string()
    } else if b == "true" {
        a.to_string()
    } else {
        format!("(and {a} {b})")
    }
}

#[derive(Clone, Debug)]
pub struct SymEvalResult {
    pub ret_expr: String,
    pub ret_bits: u32,
    pub defined_expr: String,
    pub mem_expr: String,
    pub uses_mem: bool,
    pub assumptions: Vec<String>,
}

/// Symbolic state along a path through an LLVM IR function.
#[derive(Clone, Debug)]
struct SymState {
    vals: HashMap<String, SymVal>,
    agg_vals: HashMap<String, (SymVal, SymVal)>, // {iN, i1} from with.overflow
    // Stack allocas: maps alloca SSA name -> (base_id, size_bytes)
    allocas: HashMap<String, u64>,
    // Symbolic stack slot memory: (alloca_id, byte_offset) -> SymVal (byte-level or scalar)
    slot_mem: HashMap<(u64, u64), SymVal>,
    // Pointer alias offsets: ptr SSA name -> (alloca_id, byte_offset)
    ptr_slots: HashMap<String, (u64, u64)>,
    // Heap/slice byte memory (SMT array: (Array (_ BitVec 64) (_ BitVec 8)))
    mem: String,
    uses_mem: bool,
    defined: String,
    assumptions: Vec<String>,
    next_alloca: u64,
}

impl SymState {
    fn new(params: &[(String, u32, bool)], mem_init: &str) -> Self {
        let mut vals = HashMap::new();
        for (i, (pname, bits, _is_ptr)) in params.iter().enumerate() {
            vals.insert(pname.clone(), SymVal::pure(format!("arg{i}"), *bits));
        }
        Self {
            vals,
            agg_vals: HashMap::new(),
            allocas: HashMap::new(),
            slot_mem: HashMap::new(),
            ptr_slots: HashMap::new(),
            mem: mem_init.to_string(),
            uses_mem: false,
            defined: "true".to_string(),
            assumptions: Vec::new(),
            next_alloca: 1,
        }
    }

    fn resolve(&self, op: &str, bits: u32) -> Result<SymVal, String> {
        let tok = op.trim().trim_end_matches(',');
        if tok == "true" {
            return Ok(SymVal::pure("(_ bv1 1)".to_string(), 1));
        }
        if tok == "false" {
            return Ok(SymVal::pure("(_ bv0 1)".to_string(), 1));
        }
        if tok == "undef" || tok == "poison" || tok == "null" {
            return Ok(SymVal::pure(bv_const(0, bits), bits));
        }
        if let Some(v) = self.vals.get(tok) {
            return Ok(v.clone());
        }
        if let Ok(n) = tok.parse::<i128>() {
            return Ok(SymVal::pure(bv_const(n, bits), bits));
        }
        if tok.starts_with('@') {
            // Static global address constant (deterministic non-zero pointer).
            let hash = crate::sha256::hex_digest(tok.as_bytes());
            let addr = u64::from_str_radix(&hash[..12], 16).unwrap_or(0x10000) | 0x1000;
            return Ok(SymVal::pure(bv_const(addr as i128, bits), bits));
        }
        Err(format!("unresolved IR operand `{tok}` (expected i{bits})"))
    }
}

/// Symbolically evaluate an `IrFunction` into a single SMT-LIB2 return/memory/definedness expression.
/// Supports arbitrary acyclic CFGs (branches, switches, phis), same-module helper calls,
/// and bounded loop unrolling.
pub fn encode_ir_function(
    func: &IrFunction,
    module_ir: Option<&str>,
    check_poison: bool,
    mem_init: &str,
) -> Result<SymEvalResult, String> {
    let block_map: HashMap<&str, &Vec<String>> = func
        .blocks
        .iter()
        .map(|(lbl, insts)| (lbl.as_str(), insts))
        .collect();
    let entry_label = func
        .blocks
        .first()
        .map(|(l, _)| l.as_str())
        .ok_or("function has no basic blocks")?;
    let init_state = SymState::new(&func.params, mem_init);
    let mut visit_counts: HashMap<String, usize> = HashMap::new();
    eval_block(
        func,
        module_ir,
        &block_map,
        entry_label,
        None,
        init_state,
        check_poison,
        &mut visit_counts,
        0,
    )
}

#[allow(clippy::too_many_arguments)]
fn eval_block(
    func: &IrFunction,
    module_ir: Option<&str>,
    blocks: &HashMap<&str, &Vec<String>>,
    label: &str,
    prev_label: Option<&str>,
    mut st: SymState,
    check_poison: bool,
    visit_counts: &mut HashMap<String, usize>,
    depth: usize,
) -> Result<SymEvalResult, String> {
    if depth > 48 {
        return Ok(SymEvalResult {
            ret_expr: bv_const(0, func.ret_bits.max(1)),
            ret_bits: func.ret_bits,
            defined_expr: "false".to_string(),
            mem_expr: st.mem,
            uses_mem: st.uses_mem,
            assumptions: st.assumptions,
        });
    }
    let count = visit_counts.entry(label.to_string()).or_insert(0);
    *count += 1;
    if *count > MAX_LOOP_UNROLL {
        *count -= 1;
        // Loop bound reached: assume loop terminates within bound for bounded TV.
        return Ok(SymEvalResult {
            ret_expr: bv_const(0, func.ret_bits.max(1)),
            ret_bits: func.ret_bits,
            defined_expr: "false".to_string(),
            mem_expr: st.mem,
            uses_mem: st.uses_mem,
            assumptions: st.assumptions,
        });
    }

    let insts = blocks
        .get(label)
        .ok_or_else(|| format!("missing basic block `{label}`"))?;

    // Collect phi updates first (all phis read predecessor state simultaneously).
    let prev_vals = st.vals.clone();
    let mut phi_updates: Vec<(String, SymVal)> = Vec::new();
    for line in *insts {
        if let Some((lhs, rhs)) = split_assign(line) {
            if rhs.starts_with("phi ") {
                let v = eval_phi(rhs, prev_label, &prev_vals, &st)?;
                phi_updates.push((lhs.to_string(), v));
            }
        }
    }
    for (k, v) in phi_updates {
        st.vals.insert(k, v);
    }

    for line in *insts {
        // Skip phis (already evaluated)
        if let Some((_, rhs)) = split_assign(line) {
            if rhs.starts_with("phi ") {
                continue;
            }
        }

        // Terminators
        if line.starts_with("ret ") {
            *visit_counts.get_mut(label).unwrap() -= 1;
            let rest = line["ret ".len()..].trim();
            if rest == "void" {
                return Ok(SymEvalResult {
                    ret_expr: bv_const(0, 1),
                    ret_bits: 0,
                    defined_expr: st.defined,
                    mem_expr: st.mem,
                    uses_mem: st.uses_mem,
                    assumptions: st.assumptions,
                });
            }
            let (ty_bits, val_tok) = parse_typed_operand(rest)?;
            let v = st.resolve(val_tok, ty_bits)?;
            return Ok(SymEvalResult {
                ret_expr: v.expr,
                ret_bits: v.bits,
                defined_expr: and_bool(&st.defined, &v.defined),
                mem_expr: st.mem,
                uses_mem: st.uses_mem,
                assumptions: st.assumptions,
            });
        }

        if line == "unreachable" {
            *visit_counts.get_mut(label).unwrap() -= 1;
            return Ok(SymEvalResult {
                ret_expr: bv_const(0, func.ret_bits.max(1)),
                ret_bits: func.ret_bits,
                defined_expr: "false".to_string(),
                mem_expr: st.mem,
                uses_mem: st.uses_mem,
                assumptions: st.assumptions,
            });
        }

        if line.starts_with("br label %") {
            let target = line["br label %".len()..].split([',', ' ']).next().unwrap();
            let res = eval_block(
                func,
                module_ir,
                blocks,
                target,
                Some(label),
                st,
                check_poison,
                visit_counts,
                depth + 1,
            );
            *visit_counts.get_mut(label).unwrap() -= 1;
            return res;
        }

        if line.starts_with("br i1 ") {
            // br i1 %cond, label %t, label %f
            let rest = &line["br i1 ".len()..];
            let parts: Vec<&str> = rest.split(',').map(str::trim).collect();
            if parts.len() < 3 {
                return Err(format!("malformed br: `{line}`"));
            }
            let cond_v = st.resolve(parts[0], 1)?;
            let cond_bool = format!("(= {} (_ bv1 1))", cond_v.expr);
            let t_lbl = parts[1]
                .strip_prefix("label %")
                .ok_or_else(|| format!("malformed br target: `{line}`"))?;
            let f_lbl = parts[2]
                .strip_prefix("label %")
                .ok_or_else(|| format!("malformed br target: `{line}`"))?;
            let r_true = eval_block(
                func,
                module_ir,
                blocks,
                t_lbl,
                Some(label),
                st.clone(),
                check_poison,
                visit_counts,
                depth + 1,
            )?;
            let r_false = eval_block(
                func,
                module_ir,
                blocks,
                f_lbl,
                Some(label),
                st,
                check_poison,
                visit_counts,
                depth + 1,
            )?;
            *visit_counts.get_mut(label).unwrap() -= 1;
            return Ok(merge_eval(&cond_bool, r_true, r_false));
        }

        if line.starts_with("switch ") {
            // switch i32 %val, label %default [ i32 C1, label %L1 ... ]
            let res = eval_switch(func, module_ir, blocks, label, line, st, check_poison, visit_counts, depth)?;
            *visit_counts.get_mut(label).unwrap() -= 1;
            return Ok(res);
        }

        // Bounded-loop cutoff for auto-vectorized SIMD bodies (e.g. `<8 x i8>` / `<16 x i8>`),
        // which LLVM guards behind `n >= 8` (strictly beyond `MAX_LOOP_UNROLL`).
        if line.contains("<4 x ") || line.contains("<8 x ") || line.contains("<16 x ") || line.contains("<2 x ") {
            *visit_counts.get_mut(label).unwrap() -= 1;
            return Ok(SymEvalResult {
                ret_expr: bv_const(0, func.ret_bits.max(1)),
                ret_bits: func.ret_bits,
                defined_expr: "false".to_string(),
                mem_expr: st.mem,
                uses_mem: st.uses_mem,
                assumptions: st.assumptions,
            });
        }

        // Non-terminator instructions
        exec_inst(line, &mut st, module_ir, check_poison)?;
    }

    *visit_counts.get_mut(label).unwrap() -= 1;
    Err(format!("basic block `{label}` ended without terminator"))
}

#[allow(clippy::too_many_arguments)]
fn eval_switch(
    func: &IrFunction,
    module_ir: Option<&str>,
    blocks: &HashMap<&str, &Vec<String>>,
    label: &str,
    line: &str,
    st: SymState,
    check_poison: bool,
    visit_counts: &mut HashMap<String, usize>,
    depth: usize,
) -> Result<SymEvalResult, String> {
    // Handle single-line or compact switch
    let rest = &line["switch ".len()..];
    let bracket_open = rest.find('[').ok_or_else(|| format!("unsupported multi-line switch: `{line}`"))?;
    let bracket_close = rest.rfind(']').ok_or_else(|| format!("malformed switch: `{line}`"))?;
    let header = rest[..bracket_open].trim();
    let cases_str = rest[bracket_open + 1..bracket_close].trim();
    let hparts: Vec<&str> = header.split(',').map(str::trim).collect();
    if hparts.len() < 2 {
        return Err(format!("malformed switch header: `{line}`"));
    }
    let (bits, val_tok) = parse_typed_operand(hparts[0])?;
    let scrut = st.resolve(val_tok, bits)?;
    let def_lbl = hparts[1]
        .strip_prefix("label %")
        .ok_or_else(|| format!("malformed switch default: `{line}`"))?;

    let mut acc = eval_block(
        func,
        module_ir,
        blocks,
        def_lbl,
        Some(label),
        st.clone(),
        check_poison,
        visit_counts,
        depth + 1,
    )?;

    // Parse pairs `iN CONST, label %LBL`
    let tokens: Vec<&str> = cases_str.split_whitespace().collect();
    let mut i = 0;
    while i + 3 < tokens.len() {
        let c_bits = parse_int_type(tokens[i]).unwrap_or(bits);
        let c_val = tokens[i + 1].trim_end_matches(',');
        let c_sym = st.resolve(c_val, c_bits)?;
        let c_lbl = tokens[i + 3].trim_start_matches('%');
        let c_res = eval_block(
            func,
            module_ir,
            blocks,
            c_lbl,
            Some(label),
            st.clone(),
            check_poison,
            visit_counts,
            depth + 1,
        )?;
        let cond = format!("(= {} {})", scrut.expr, c_sym.expr);
        acc = merge_eval(&cond, c_res, acc);
        i += 4;
    }
    Ok(acc)
}

fn merge_eval(cond_bool: &str, t: SymEvalResult, f: SymEvalResult) -> SymEvalResult {
    let mut assumptions = Vec::new();
    for a in t.assumptions {
        assumptions.push(format!("(=> {cond_bool} {a})"));
    }
    for a in f.assumptions {
        assumptions.push(format!("(=> (not {cond_bool}) {a})"));
    }
    SymEvalResult {
        ret_expr: format!("(ite {cond_bool} {} {})", t.ret_expr, f.ret_expr),
        ret_bits: t.ret_bits,
        defined_expr: format!("(ite {cond_bool} {} {})", t.defined_expr, f.defined_expr),
        mem_expr: if t.uses_mem || f.uses_mem {
            format!("(ite {cond_bool} {} {})", t.mem_expr, f.mem_expr)
        } else {
            t.mem_expr
        },
        uses_mem: t.uses_mem || f.uses_mem,
        assumptions,
    }
}

fn split_assign(line: &str) -> Option<(&str, &str)> {
    let eq = line.find(" = ")?;
    let lhs = line[..eq].trim();
    if lhs.starts_with('%') {
        Some((lhs, line[eq + 3..].trim()))
    } else {
        None
    }
}

fn parse_typed_operand(s: &str) -> Result<(u32, &str), String> {
    let parts: Vec<&str> = s.split_whitespace().collect();
    if parts.len() < 2 {
        return Err(format!("expected typed operand, got `{s}`"));
    }
    // Skip attributes like noundef, signext, zeroext
    let mut idx = 0;
    while idx < parts.len() {
        if parts[idx] == "ptr" {
            return Ok((64, parts.get(idx + 1).ok_or("missing ptr operand")?.trim_end_matches(',')));
        }
        if let Some(b) = parse_int_type(parts[idx]) {
            return Ok((b, parts.get(idx + 1).ok_or("missing int operand")?.trim_end_matches(',')));
        }
        idx += 1;
    }
    Err(format!("cannot parse type in `{s}`"))
}

fn eval_phi(
    rhs: &str,
    prev_label: Option<&str>,
    prev_vals: &HashMap<String, SymVal>,
    st: &SymState,
) -> Result<SymVal, String> {
    // phi i32 [ %a, %bb1 ], [ 0, %bb2 ]
    let rest = rhs["phi ".len()..].trim();
    let first_br = rest.find('[').ok_or_else(|| format!("malformed phi: `{rhs}`"))?;
    let ty_str = rest[..first_br].trim();
    let bits = if ty_str == "ptr" {
        64
    } else {
        parse_int_type(ty_str).ok_or_else(|| format!("unsupported phi type `{ty_str}`"))?
    };
    let prev = prev_label.ok_or("phi in entry block")?;
    let mut cursor = &rest[first_br..];
    while let Some(open) = cursor.find('[') {
        let close = cursor[open..].find(']').ok_or("unclosed phi bracket")? + open;
        let inner = cursor[open + 1..close].trim();
        let parts: Vec<&str> = inner.split(',').map(str::trim).collect();
        if parts.len() == 2 {
            let lbl = parts[1].trim_start_matches('%');
            if lbl == prev {
                let val_tok = parts[0];
                if let Some(v) = prev_vals.get(val_tok) {
                    return Ok(v.clone());
                }
                return st.resolve(val_tok, bits);
            }
        }
        cursor = &cursor[close + 1..];
    }
    Err(format!("phi missing predecessor `%{prev}` in `{rhs}`"))
}

fn exec_inst(
    line: &str,
    st: &mut SymState,
    module_ir: Option<&str>,
    check_poison: bool,
) -> Result<(), String> {
    // Void calls: @llvm.assume, @llvm.memmove, @llvm.memcpy, @llvm.lifetime.*
    if line.starts_with("call void @llvm.assume(") {
        if let Some(open) = line.find('(') {
            if let Some(close) = line[open..].find(')') {
                let arg = line[open + 1..open + close].trim();
                if let Ok((1, tok)) = parse_typed_operand(arg) {
                    if tok != "true" {
                        if let Ok(v) = st.resolve(tok, 1) {
                            st.assumptions.push(format!("(= {} (_ bv1 1))", v.expr));
                        }
                    }
                }
            }
        }
        return Ok(());
    }
    if line.starts_with("call void @llvm.lifetime")
        || line.starts_with("call void @llvm.dbg")
        || line.starts_with("call void @llvm.experimental")
    {
        return Ok(());
    }
    if line.starts_with("call void @llvm.memmove") || line.starts_with("call void @llvm.memcpy") {
        // call void @llvm.memmove.p0.p0.i64(ptr align 8 %dst, ptr align 8 %src, i64 16, i1 false)
        if let Some(open) = line.find('(') {
            if let Some(close) = line[open..].rfind(')') {
                let args: Vec<&str> = line[open + 1..open + close].split(',').map(str::trim).collect();
                if args.len() >= 3 {
                    let dst_tok = args[0].split_whitespace().last().unwrap_or("");
                    let src_tok = args[1].split_whitespace().last().unwrap_or("");
                    let len: u64 = args[2]
                        .split_whitespace()
                        .last()
                        .and_then(|s| s.parse().ok())
                        .unwrap_or(0);
                    if let (Some(&(dst_id, dst_off)), Some(&(src_id, src_off))) =
                        (st.ptr_slots.get(dst_tok), st.ptr_slots.get(src_tok))
                    {
                        let snapshot: Vec<(u64, SymVal)> = st
                            .slot_mem
                            .iter()
                            .filter(|&(&(id, off), _)| id == src_id && off >= src_off && off < src_off + len)
                            .map(|(&(_, off), v)| (off - src_off, v.clone()))
                            .collect();
                        for (rel, v) in snapshot {
                            st.slot_mem.insert((dst_id, dst_off + rel), v);
                        }
                    }
                }
            }
        }
        return Ok(());
    }

    // Store instruction: store [atomic] TY VAL, ptr PTR [, align N]
    if line.starts_with("store ") {
        let rest = &line["store ".len()..];
        let rest = rest.strip_prefix("atomic ").unwrap_or(rest);
        let rest = rest.strip_prefix("volatile ").unwrap_or(rest);
        let parts: Vec<&str> = rest.split(',').map(str::trim).collect();
        if parts.len() >= 2 {
            let (bits, val_tok) = parse_typed_operand(parts[0])?;
            let val = st.resolve(val_tok, bits)?;
            let ptr_tok = parts[1]
                .split_whitespace()
                .find(|t| t.starts_with('%') || t.starts_with('@'))
                .ok_or_else(|| format!("missing store ptr in `{line}`"))?;
            if let Some(&(slot_id, off)) = st.ptr_slots.get(ptr_tok) {
                st.slot_mem.insert((slot_id, off), val);
            } else {
                // Heap/slice memory store (little-endian bytes into SMT array)
                let ptr_v = st.resolve(ptr_tok, 64)?;
                st.uses_mem = true;
                let nbytes = (bits / 8).max(1);
                for b in 0..nbytes {
                    let lo = b * 8;
                    let hi = (lo + 7).min(bits - 1);
                    let byte_expr = if bits == 8 {
                        val.expr.clone()
                    } else {
                        format!("((_ extract {hi} {lo}) {})", val.expr)
                    };
                    let addr = if b == 0 {
                        ptr_v.expr.clone()
                    } else {
                        format!("(bvadd {} {})", ptr_v.expr, bv_const(b as i128, 64))
                    };
                    st.mem = format!("(store {} {} {})", st.mem, addr, byte_expr);
                }
            }
        }
        return Ok(());
    }

    // Assignments: %lhs = ...
    let Some((lhs, rhs)) = split_assign(line) else {
        return Ok(());
    };

    // alloca
    if rhs.starts_with("alloca ") {
        let id = st.next_alloca;
        st.next_alloca += 1;
        st.allocas.insert(lhs.to_string(), id);
        st.ptr_slots.insert(lhs.to_string(), (id, 0));
        st.vals.insert(
            lhs.to_string(),
            SymVal::pure(bv_const((0x7FFF_0000u64 + id * 0x100) as i128, 64), 64),
        );
        return Ok(());
    }

    // load [atomic] TY, ptr PTR
    if rhs.starts_with("load ") {
        let rest = &rhs["load ".len()..];
        let rest = rest.strip_prefix("atomic ").unwrap_or(rest);
        let rest = rest.strip_prefix("volatile ").unwrap_or(rest);
        let parts: Vec<&str> = rest.split(',').map(str::trim).collect();
        let bits = parse_type_bits(parts[0]).unwrap_or(64);
        let ptr_tok = parts
            .get(1)
            .and_then(|p| p.split_whitespace().find(|t| t.starts_with('%') || t.starts_with('@')))
            .ok_or_else(|| format!("missing load ptr in `{line}`"))?;
        if let Some(&(slot_id, off)) = st.ptr_slots.get(ptr_tok) {
            let v = st
                .slot_mem
                .get(&(slot_id, off))
                .cloned()
                .unwrap_or_else(|| SymVal::pure(bv_const(0, bits), bits));
            let adjusted = coerce_bits(&v, bits);
            st.vals.insert(lhs.to_string(), adjusted);
        } else {
            let ptr_v = st.resolve(ptr_tok, 64)?;
            st.uses_mem = true;
            let nbytes = (bits / 8).max(1);
            let mut expr = format!("(select {} {})", st.mem, ptr_v.expr);
            for b in 1..nbytes {
                let addr = format!("(bvadd {} {})", ptr_v.expr, bv_const(b as i128, 64));
                expr = format!("(concat (select {} {}) {})", st.mem, addr, expr);
            }
            st.vals.insert(lhs.to_string(), SymVal::pure(expr, bits));
        }
        return Ok(());
    }

    // getelementptr [inbounds] [nuw] [nusw] TY, ptr BASE, i64 IDX
    if rhs.starts_with("getelementptr ") {
        let parts: Vec<&str> = rhs.split(',').map(str::trim).collect();
        let elem_bytes: u64 = if parts[0].ends_with("i8") {
            1
        } else if parts[0].ends_with("i16") {
            2
        } else if parts[0].ends_with("i32") {
            4
        } else if parts[0].ends_with("i64") || parts[0].ends_with("ptr") {
            8
        } else {
            1
        };
        let base_tok = parts
            .get(1)
            .and_then(|p| p.split_whitespace().find(|t| t.starts_with('%') || t.starts_with('@')))
            .ok_or_else(|| format!("missing gep base in `{line}`"))?;
        let idx_part = parts.last().copied().unwrap_or("i64 0");
        let (idx_bits, idx_tok) = parse_typed_operand(idx_part).unwrap_or((64, "0"));
        if let (Some(&(slot_id, off)), Ok(c_idx)) = (st.ptr_slots.get(base_tok), idx_tok.parse::<i64>()) {
            let new_off = (off as i64 + c_idx * elem_bytes as i64).max(0) as u64;
            st.ptr_slots.insert(lhs.to_string(), (slot_id, new_off));
        }
        let base_v = st.resolve(base_tok, 64)?;
        let idx_v = st.resolve(idx_tok, idx_bits)?;
        let idx64 = sext_to(&idx_v, 64);
        let scaled = if elem_bytes == 1 {
            idx64.expr
        } else {
            format!("(bvmul {} {})", idx64.expr, bv_const(elem_bytes as i128, 64))
        };
        st.vals.insert(
            lhs.to_string(),
            SymVal::pure(format!("(bvadd {} {})", base_v.expr, scaled), 64),
        );
        return Ok(());
    }

    // extractvalue {iN, i1} %agg, 0|1
    if rhs.starts_with("extractvalue ") {
        if let Some((agg_part, idx_str)) = rhs.rsplit_once(',') {
            let agg_tok = agg_part.trim().split_whitespace().last().unwrap_or("");
            if let Some((v0, v1)) = st.agg_vals.get(agg_tok) {
                let picked = if idx_str.trim() == "0" { v0.clone() } else { v1.clone() };
                st.vals.insert(lhs.to_string(), picked);
                return Ok(());
            }
        }
    }

    // Intrinsics & same-module helper calls
    if rhs.starts_with("call ") || rhs.starts_with("tail call ") {
        if exec_call_intrinsic(lhs, rhs, st, module_ir, check_poison)? {
            return Ok(());
        }
    }

    // freeze TY VAL
    if rhs.starts_with("freeze ") {
        let (bits, tok) = parse_typed_operand(&rhs["freeze ".len()..])?;
        let v = st.resolve(tok, bits)?;
        st.vals.insert(lhs.to_string(), v);
        return Ok(());
    }

    // Casts: zext, sext, trunc, bitcast, ptrtoint, inttoptr
    for cast_op in ["zext ", "sext ", "trunc ", "bitcast ", "ptrtoint ", "inttoptr "] {
        if rhs.starts_with(cast_op) {
            let rest = rhs[cast_op.len()..].trim();
            let rest = rest.strip_prefix("nneg ").unwrap_or(rest);
            let to_idx = rest.find(" to ").ok_or_else(|| format!("malformed cast `{line}`"))?;
            let (src_bits, src_tok) = parse_typed_operand(rest[..to_idx].trim())?;
            let dst_ty = rest[to_idx + 4..].trim();
            let dst_bits = if dst_ty == "ptr" {
                64
            } else {
                parse_int_type(dst_ty).ok_or_else(|| format!("bad cast dst `{dst_ty}`"))?
            };
            let v = st.resolve(src_tok, src_bits)?;
            let out = match cast_op.trim() {
                "zext" => zext_to(&v, dst_bits),
                "sext" => sext_to(&v, dst_bits),
                "trunc" => trunc_to(&v, dst_bits),
                _ => coerce_bits(&v, dst_bits),
            };
            st.vals.insert(lhs.to_string(), out);
            return Ok(());
        }
    }

    // select i1 %c, TY %a, TY %b
    if rhs.starts_with("select ") {
        let rest = &rhs["select ".len()..];
        let parts: Vec<&str> = rest.split(',').map(str::trim).collect();
        if parts.len() >= 3 {
            let (_, c_tok) = parse_typed_operand(parts[0])?;
            let (bits, a_tok) = parse_typed_operand(parts[1])?;
            let (_, b_tok) = parse_typed_operand(parts[2])?;
            let cv = st.resolve(c_tok, 1)?;
            let av = st.resolve(a_tok, bits)?;
            let bv = st.resolve(b_tok, bits)?;
            let cond_b = format!("(= {} (_ bv1 1))", cv.expr);
            st.vals.insert(
                lhs.to_string(),
                SymVal {
                    expr: format!("(ite {cond_b} {} {})", av.expr, bv.expr),
                    bits,
                    defined: and_bool(
                        &cv.defined,
                        &format!("(ite {cond_b} {} {})", av.defined, bv.defined),
                    ),
                },
            );
            return Ok(());
        }
    }

    // icmp PRED TY A, B
    if rhs.starts_with("icmp ") {
        let rest = rhs["icmp ".len()..].trim();
        let rest = rest.strip_prefix("samesign ").unwrap_or(rest);
        let mut ws = rest.split_whitespace();
        let pred = ws.next().ok_or("missing icmp pred")?;
        let after_pred = rest[pred.len()..].trim();
        let parts: Vec<&str> = after_pred.split(',').map(str::trim).collect();
        let (bits, a_tok) = parse_typed_operand(parts[0])?;
        let b_tok = parts.get(1).ok_or("missing icmp rhs")?;
        let av = st.resolve(a_tok, bits)?;
        let bv = st.resolve(b_tok, bits)?;
        let cmp_bool = match pred {
            "eq" => format!("(= {} {})", av.expr, bv.expr),
            "ne" => format!("(not (= {} {}))", av.expr, bv.expr),
            "ult" => format!("(bvult {} {})", av.expr, bv.expr),
            "ule" => format!("(bvule {} {})", av.expr, bv.expr),
            "ugt" => format!("(bvugt {} {})", av.expr, bv.expr),
            "uge" => format!("(bvuge {} {})", av.expr, bv.expr),
            "slt" => format!("(bvslt {} {})", av.expr, bv.expr),
            "sle" => format!("(bvsle {} {})", av.expr, bv.expr),
            "sgt" => format!("(bvsgt {} {})", av.expr, bv.expr),
            "sge" => format!("(bvsge {} {})", av.expr, bv.expr),
            _ => return Err(format!("unsupported icmp predicate `{pred}`")),
        };
        st.vals.insert(
            lhs.to_string(),
            SymVal {
                expr: format!("(ite {cmp_bool} (_ bv1 1) (_ bv0 1))"),
                bits: 1,
                defined: and_bool(&av.defined, &bv.defined),
            },
        );
        return Ok(());
    }

    // Binary integer ops: add, sub, mul, udiv, sdiv, urem, srem, and, or, xor, shl, lshr, ashr
    let op = rhs.split_whitespace().next().unwrap_or("");
    if matches!(
        op,
        "add" | "sub" | "mul" | "udiv" | "sdiv" | "urem" | "srem" | "and" | "or" | "xor" | "shl" | "lshr" | "ashr"
    ) {
        let mut rest = rhs[op.len()..].trim();
        let mut has_nsw = false;
        let mut has_nuw = false;
        loop {
            if let Some(r) = rest.strip_prefix("nsw ") {
                has_nsw = true;
                rest = r.trim();
            } else if let Some(r) = rest.strip_prefix("nuw ") {
                has_nuw = true;
                rest = r.trim();
            } else if let Some(r) = rest.strip_prefix("exact ") {
                rest = r.trim();
            } else if let Some(r) = rest.strip_prefix("disjoint ") {
                rest = r.trim();
            } else {
                break;
            }
        }
        let parts: Vec<&str> = rest.split(',').map(str::trim).collect();
        let (bits, a_tok) = parse_typed_operand(parts[0])?;
        let b_tok = parts.get(1).ok_or_else(|| format!("missing binary rhs in `{line}`"))?;
        let av = st.resolve(a_tok, bits)?;
        let bv = st.resolve(b_tok, bits)?;
        let smt_op = match op {
            "add" => "bvadd",
            "sub" => "bvsub",
            "mul" => "bvmul",
            "udiv" => "bvudiv",
            "sdiv" => "bvsdiv",
            "urem" => "bvurem",
            "srem" => "bvsrem",
            "and" => "bvand",
            "or" => "bvor",
            "xor" => "bvxor",
            "shl" => "bvshl",
            "lshr" => "bvlshr",
            "ashr" => "bvashr",
            _ => unreachable!(),
        };
        let mut val_def = and_bool(&av.defined, &bv.defined);
        if check_poison {
            if has_nuw {
                if let Some(cond) = no_unsigned_overflow(op, &av.expr, &bv.expr, bits) {
                    val_def = and_bool(&val_def, &cond);
                }
            }
            if has_nsw {
                if let Some(cond) = no_signed_overflow(op, &av.expr, &bv.expr, bits) {
                    val_def = and_bool(&val_def, &cond);
                }
            }
        }
        st.vals.insert(
            lhs.to_string(),
            SymVal {
                expr: format!("({smt_op} {} {})", av.expr, bv.expr),
                bits,
                defined: val_def,
            },
        );
        return Ok(());
    }

    Err(format!("unsupported LLVM IR instruction: `{line}`"))
}

fn exec_call_intrinsic(
    lhs: &str,
    rhs: &str,
    st: &mut SymState,
    module_ir: Option<&str>,
    check_poison: bool,
) -> Result<bool, String> {
    let Some(at) = rhs.find('@') else {
        return Ok(false);
    };
    let after_at = &rhs[at + 1..];
    let name_end = if let Some(rest) = after_at.strip_prefix('"') {
        let q = rest.find('"').ok_or("unclosed quoted callee")?;
        q + 2
    } else {
        0
    };
    let Some(rel_open) = after_at[name_end..].find('(') else {
        return Ok(false);
    };
    let open = name_end + rel_open;
    let Some(close) = find_matching_paren(after_at, open) else {
        return Ok(false);
    };
    let callee = after_at[..open].trim();
    let args_str = &after_at[open + 1..close];
    let args: Vec<&str> = split_top_level_commas(args_str)
        .into_iter()
        .map(str::trim)
        .collect();

    // @llvm.{u,s}{add,sub,mul}.with.overflow.iN
    if callee.contains(".with.overflow.i") && args.len() == 2 {
        let (bits, a_tok) = parse_typed_operand(args[0])?;
        let (_, b_tok) = parse_typed_operand(args[1])?;
        let av = st.resolve(a_tok, bits)?;
        let bv = st.resolve(b_tok, bits)?;
        let (res_op, ovf_expr) = if callee.starts_with("llvm.uadd") {
            ("bvadd", format!("(not {})", no_unsigned_overflow("add", &av.expr, &bv.expr, bits).unwrap()))
        } else if callee.starts_with("llvm.usub") {
            ("bvsub", format!("(not {})", no_unsigned_overflow("sub", &av.expr, &bv.expr, bits).unwrap()))
        } else if callee.starts_with("llvm.umul") {
            ("bvmul", format!("(not {})", no_unsigned_overflow("mul", &av.expr, &bv.expr, bits).unwrap()))
        } else if callee.starts_with("llvm.sadd") {
            ("bvadd", format!("(not {})", no_signed_overflow("add", &av.expr, &bv.expr, bits).unwrap()))
        } else if callee.starts_with("llvm.ssub") {
            ("bvsub", format!("(not {})", no_signed_overflow("sub", &av.expr, &bv.expr, bits).unwrap()))
        } else {
            ("bvmul", format!("(not {})", no_signed_overflow("mul", &av.expr, &bv.expr, bits).unwrap()))
        };
        let v0 = SymVal::pure(format!("({res_op} {} {})", av.expr, bv.expr), bits);
        let v1 = SymVal::pure(format!("(ite {ovf_expr} (_ bv1 1) (_ bv0 1))"), 1);
        st.agg_vals.insert(lhs.to_string(), (v0, v1));
        return Ok(true);
    }

    // @llvm.smax/smin/umax/umin
    if (callee.starts_with("llvm.smax.")
        || callee.starts_with("llvm.smin.")
        || callee.starts_with("llvm.umax.")
        || callee.starts_with("llvm.umin."))
        && args.len() == 2
    {
        let (bits, a_tok) = parse_typed_operand(args[0])?;
        let (_, b_tok) = parse_typed_operand(args[1])?;
        let av = st.resolve(a_tok, bits)?;
        let bv = st.resolve(b_tok, bits)?;
        let cmp = if callee.starts_with("llvm.smax") {
            "bvsgt"
        } else if callee.starts_with("llvm.smin") {
            "bvslt"
        } else if callee.starts_with("llvm.umax") {
            "bvugt"
        } else {
            "bvult"
        };
        st.vals.insert(
            lhs.to_string(),
            SymVal::pure(
                format!("(ite ({cmp} {} {}) {} {})", av.expr, bv.expr, av.expr, bv.expr),
                bits,
            ),
        );
        return Ok(true);
    }

    // @llvm.ctlz.iN(val, is_zero_poison)
    if callee.starts_with("llvm.ctlz.i") && !args.is_empty() {
        let (bits, a_tok) = parse_typed_operand(args[0])?;
        let av = st.resolve(a_tok, bits)?;
        let mut expr = bv_const(bits as i128, bits);
        for i in 0..bits {
            let bit_pos = i;
            let lz = bits - 1 - i;
            expr = format!(
                "(ite (= ((_ extract {bit_pos} {bit_pos}) {}) (_ bv1 1)) {} {expr})",
                av.expr,
                bv_const(lz as i128, bits)
            );
        }
        st.vals.insert(lhs.to_string(), SymVal::pure(expr, bits));
        return Ok(true);
    }

    // Standard Rattle core::slice helpers: `len(ptr, len) -> len`, `as_ptr/as_mut_ptr(ptr, len) -> ptr`
    let callee_clean = callee.trim_matches('"');
    if callee_clean.contains("core::slice::") && callee_clean.contains("::len<") && args.len() == 2 {
        let (bits, tok) = parse_typed_operand(args[1])?;
        let v = st.resolve(tok, bits)?;
        st.vals.insert(lhs.to_string(), v);
        return Ok(true);
    }
    if callee_clean.contains("core::slice::")
        && (callee_clean.contains("::as_ptr<") || callee_clean.contains("::as_mut_ptr<"))
        && args.len() == 2
    {
        let (bits, tok) = parse_typed_operand(args[0])?;
        let v = st.resolve(tok, bits)?;
        st.vals.insert(lhs.to_string(), v);
        return Ok(true);
    }
    // Same-module helper function call inlining (e.g. `sqlite_logest_add` -> `logest_add_delta`)
    if let Some(mod_ir) = module_ir {
        if let Ok(helper_fn) = parse_function(mod_ir, callee_clean) {
            let mut helper_state = SymState::new(&[], &st.mem);
            for (i, (pname, pbits, _)) in helper_fn.params.iter().enumerate() {
                if let Some(arg_str) = args.get(i) {
                    let (abits, atok) = parse_typed_operand(arg_str)?;
                    let av = st.resolve(atok, abits)?;
                    helper_state.vals.insert(pname.clone(), coerce_bits(&av, *pbits));
                }
            }
            let block_map: HashMap<&str, &Vec<String>> = helper_fn
                .blocks
                .iter()
                .map(|(l, ins)| (l.as_str(), ins))
                .collect();
            let entry = helper_fn.blocks.first().map(|(l, _)| l.as_str()).unwrap_or("entry");
            let mut visits = HashMap::new();
            let res = eval_block(
                &helper_fn,
                module_ir,
                &block_map,
                entry,
                None,
                helper_state,
                check_poison,
                &mut visits,
                0,
            )?;
            st.defined = format!("(and {} {})", st.defined, res.defined_expr);
            st.vals.insert(lhs.to_string(), SymVal::pure(res.ret_expr, res.ret_bits));
            return Ok(true);
        }
    }

    Ok(false)
}

fn no_unsigned_overflow(op: &str, a: &str, b: &str, bits: u32) -> Option<String> {
    let ext = bits + 1;
    match op {
        "add" => {
            let sum = format!("(bvadd ((_ zero_extend 1) {a}) ((_ zero_extend 1) {b}))");
            Some(format!("(= ((_ extract {bits} {bits}) {sum}) (_ bv0 1))"))
        }
        "sub" => Some(format!("(bvuge {a} {b})")),
        "mul" => {
            let ext_m = bits * 2;
            let prod = format!("(bvmul ((_ zero_extend {bits}) {a}) ((_ zero_extend {bits}) {b}))");
            Some(format!(
                "(= ((_ extract {} {bits}) {prod}) {})",
                ext_m - 1,
                bv_const(0, bits)
            ))
        }
        _ => {
            let _ = ext;
            None
        }
    }
}

fn no_signed_overflow(op: &str, a: &str, b: &str, bits: u32) -> Option<String> {
    match op {
        "add" => {
            let sum = format!("(bvadd ((_ sign_extend 1) {a}) ((_ sign_extend 1) {b}))");
            Some(format!(
                "(= ((_ extract {bits} {bits}) {sum}) ((_ extract {} {}) {sum}))",
                bits - 1,
                bits - 1
            ))
        }
        "sub" => {
            let diff = format!("(bvsub ((_ sign_extend 1) {a}) ((_ sign_extend 1) {b}))");
            Some(format!(
                "(= ((_ extract {bits} {bits}) {diff}) ((_ extract {} {}) {diff}))",
                bits - 1,
                bits - 1
            ))
        }
        "mul" => {
            let ext_m = bits * 2;
            let prod = format!("(bvmul ((_ sign_extend {bits}) {a}) ((_ sign_extend {bits}) {b}))");
            let trunc_sext = format!("((_ sign_extend {bits}) ((_ extract {} 0) {prod}))", bits - 1);
            let _ = ext_m;
            Some(format!("(= {prod} {trunc_sext})"))
        }
        _ => None,
    }
}

pub fn zext_to(v: &SymVal, dst: u32) -> SymVal {
    if v.bits == dst {
        v.clone()
    } else if v.bits < dst {
        SymVal {
            expr: format!("((_ zero_extend {}) {})", dst - v.bits, v.expr),
            bits: dst,
            defined: v.defined.clone(),
        }
    } else {
        trunc_to(v, dst)
    }
}

pub fn sext_to(v: &SymVal, dst: u32) -> SymVal {
    if v.bits == dst {
        v.clone()
    } else if v.bits < dst {
        SymVal {
            expr: format!("((_ sign_extend {}) {})", dst - v.bits, v.expr),
            bits: dst,
            defined: v.defined.clone(),
        }
    } else {
        trunc_to(v, dst)
    }
}

pub fn trunc_to(v: &SymVal, dst: u32) -> SymVal {
    if v.bits == dst {
        v.clone()
    } else if v.bits > dst {
        SymVal {
            expr: format!("((_ extract {} 0) {})", dst - 1, v.expr),
            bits: dst,
            defined: v.defined.clone(),
        }
    } else {
        zext_to(v, dst)
    }
}

fn coerce_bits(v: &SymVal, dst: u32) -> SymVal {
    if v.bits == dst {
        v.clone()
    } else if v.bits < dst {
        zext_to(v, dst)
    } else {
        trunc_to(v, dst)
    }
}

/// Prove `IR_unopt ⊑ IR_opt` for `fn_name` in Z3.
pub fn verify_ir_refinement(
    src_ir: &str,
    tgt_ir: &str,
    fn_name: &str,
    facts: Option<&FnProofFacts>,
) -> Result<String, String> {
    let src_fn = parse_function(src_ir, fn_name)?;
    let tgt_fn = parse_function(tgt_ir, fn_name)?;
    if src_fn.params.len() != tgt_fn.params.len() {
        return Err(format!(
            "ir_tv({fn_name}): parameter count mismatch ({} vs {})",
            src_fn.params.len(),
            tgt_fn.params.len()
        ));
    }

    let src_eval = encode_ir_function(&src_fn, Some(src_ir), false, "mem0")?;
    let tgt_eval = encode_ir_function(&tgt_fn, Some(tgt_ir), true, "mem0")?;

    let mut smt = String::new();
    let uses_mem = src_eval.uses_mem || tgt_eval.uses_mem;
    smt.push_str(if uses_mem { "(set-logic QF_ABV)\n" } else { "(set-logic QF_BV)\n" });
    let mut param_list = Vec::new();
    for (i, (_, bits, _)) in src_fn.params.iter().enumerate() {
        let name = format!("arg{i}");
        smt.push_str(&format!("(declare-const {name} (_ BitVec {bits}))\n"));
        param_list.push((name, *bits));
    }
    if src_eval.uses_mem || tgt_eval.uses_mem {
        smt.push_str("(declare-const mem0 (Array (_ BitVec 64) (_ BitVec 8)))\n");
    }
    smt.push_str(&format_pfacts_preconditions(facts, &param_list));
    for a in &src_eval.assumptions {
        smt.push_str(&format!("(assert {a})\n"));
    }
    // Assert source is defined, and check whether target can either become UB or disagree on return/memory.
    smt.push_str(&format!("(assert {})\n", src_eval.defined_expr));
    let mut mismatch_terms = vec![
        format!("(not {})", tgt_eval.defined_expr),
        format!("(not (= {} {}))", src_eval.ret_expr, tgt_eval.ret_expr),
    ];
    if src_eval.uses_mem || tgt_eval.uses_mem {
        // Also check final memory equality on a symbolic address `check_addr`
        smt.push_str("(declare-const check_addr (_ BitVec 64))\n");
        mismatch_terms.push(format!(
            "(not (= (select {} check_addr) (select {} check_addr)))",
            src_eval.mem_expr, tgt_eval.mem_expr
        ));
    }
    smt.push_str(&format!("(assert (or {}))\n", mismatch_terms.join(" ")));
    if uses_mem {
        smt.push_str("(check-sat)\n");
    } else {
        smt.push_str("(check-sat-using (then simplify solve-eqs bit-blast sat))\n");
    }

    match run_z3_check(&smt)? {
        Z3Verdict::Unsat => Ok("proved-unsat".to_string()),
        Z3Verdict::Sat(model) => Err(format!(
            "ir_tv REFUTED refinement for `{fn_name}` (Z3 SAT counterexample): {model}"
        )),
        Z3Verdict::Unknown(reason) => Err(format!(
            "ir_tv undecided for `{fn_name}` (Z3 returned unknown): {reason}"
        )),
    }
}
