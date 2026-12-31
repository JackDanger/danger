//! Statement and process-body lowering from Danger AST to Go.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

use crate::ast::*;
use crate::lexer::{Kind, Token};
use crate::sema::Symbols;

use super::expr::{
    render_tokens_raw, split_range, split_range_inclusive, split_top_tokens,
    translate_expr_prefixed, translate_log_macro, translate_rust_stmt, EnumDef,
};
use super::{go_atomic_storage, go_atomic_type, go_type, Imports};

#[derive(Default)]
pub(super) struct HelperFlags {
    pub(super) fetch_sub_u64: bool,
    pub(super) fetch_sub_i64: bool,
    pub(super) fetch_sub_u32: bool,
    pub(super) fetch_sub_i32: bool,
    pub(super) fetch_bit_u64: bool,
    pub(super) fetch_bit_i64: bool,
}

pub(super) struct GoProcEmitter<'a> {
    pub(super) out: String,
    pub(super) depth: usize,
    pub(super) prefix: &'a str,
    pub(super) program: &'a Program,
    pub(super) symbols: &'a Symbols,
    pub(super) enums: &'a BTreeMap<String, EnumDef>,
    pub(super) prefixed_consts: &'a BTreeSet<String>,
    pub(super) lock_waits: &'a BTreeSet<String>,
    pub(super) imports: &'a mut Imports,
    pub(super) helpers: &'a mut HelperFlags,
    pub(super) local_types: BTreeMap<String, String>,
    pub(super) declared_locals: BTreeSet<String>,
    pub(super) referenced_idents: BTreeSet<String>,
}

impl GoProcEmitter<'_> {
    pub(super) fn line(&mut self, text: &str) {
        for _ in 0..self.depth {
            self.out.push('\t');
        }
        self.out.push_str(text);
        self.out.push('\n');
    }

    fn place(&mut self, place: &Place) -> String {
        match &place.index {
            Some(index) => {
                let idx = translate_expr_prefixed(index, self.enums, self.prefixed_consts, self.prefix, self.imports);
                format!("g.{}[{idx}]", place.name)
            }
            None => format!("g.{}", place.name),
        }
    }

    fn place_prim(&self, place: &Place) -> &str {
        self.symbols
            .atomics
            .get(&place.name)
            .map(|(p, _)| p.as_str())
            .unwrap_or("u64")
    }

    fn emit_op(&mut self, op: &Op) -> String {
        match op {
            Op::Load { place, until: None, .. } => {
                let prim = self.place_prim(place).to_string();
                let (_, gty, narrow) = go_atomic_type(&prim);
                let p = self.place(place);
                if narrow {
                    format!("{gty}({p}.Load())")
                } else {
                    format!("{p}.Load()")
                }
            }
            Op::Load { place, until: Some((name, cond)), .. } => {
                self.imports.runtime = true;
                let prim = self.place_prim(place).to_string();
                let (_, gty, narrow) = go_atomic_type(&prim);
                let p = self.place(place);
                let load_expr = if narrow {
                    format!("{gty}({p}.Load())")
                } else {
                    format!("{p}.Load()")
                };
                let cond_expr = translate_expr_prefixed(cond, self.enums, self.prefixed_consts, self.prefix, self.imports);
                format!("func() {gty} {{ for {{ {name} := {load_expr}; if {cond_expr} {{ return {name} }}; runtime.Gosched() }} }}()")
            }
            Op::Store { place, value, .. } => {
                let prim = self.place_prim(place).to_string();
                let storage = go_atomic_storage(&prim);
                let p = self.place(place);
                let val = translate_expr_prefixed(value, self.enums, self.prefixed_consts, self.prefix, self.imports);
                if prim == "bool" {
                    format!("{p}.Store({val})")
                } else {
                    format!("{p}.Store({storage}({val}))")
                }
            }
            Op::Swap { place, value, .. } => {
                let prim = self.place_prim(place).to_string();
                let storage = go_atomic_storage(&prim);
                let (_, gty, narrow) = go_atomic_type(&prim);
                let p = self.place(place);
                let val = translate_expr_prefixed(value, self.enums, self.prefixed_consts, self.prefix, self.imports);
                let call = if prim == "bool" {
                    format!("{p}.Swap({val})")
                } else {
                    format!("{p}.Swap({storage}({val}))")
                };
                if narrow {
                    format!("{gty}({call})")
                } else {
                    call
                }
            }
            Op::Fetch { place, kind, value, .. } => {
                let prim = self.place_prim(place).to_string();
                let storage = go_atomic_storage(&prim);
                let p = self.place(place);
                let val = translate_expr_prefixed(value, self.enums, self.prefixed_consts, self.prefix, self.imports);
                match kind {
                    FetchOp::Add => format!("({p}.Add({storage}({val})) - {storage}({val}))"),
                    FetchOp::Sub => match storage {
                        "uint64" => {
                            self.helpers.fetch_sub_u64 = true;
                            format!("{}_fetchSubU64(&{p}, uint64({val}))", self.prefix)
                        }
                        "int64" => {
                            self.helpers.fetch_sub_i64 = true;
                            format!("{}_fetchSubI64(&{p}, int64({val}))", self.prefix)
                        }
                        "uint32" => {
                            self.helpers.fetch_sub_u32 = true;
                            format!("{}_fetchSubU32(&{p}, uint32({val}))", self.prefix)
                        }
                        _ => {
                            self.helpers.fetch_sub_i32 = true;
                            format!("{}_fetchSubI32(&{p}, int32({val}))", self.prefix)
                        }
                    },
                    FetchOp::And | FetchOp::Or | FetchOp::Xor => {
                        let op_ch = match kind {
                            FetchOp::And => '&',
                            FetchOp::Or => '|',
                            FetchOp::Xor => '^',
                            _ => unreachable!(),
                        };
                        if storage == "int64" {
                            self.helpers.fetch_bit_i64 = true;
                            format!("{}_fetchBitI64(&{p}, '{op_ch}', int64({val}))", self.prefix)
                        } else {
                            self.helpers.fetch_bit_u64 = true;
                            format!("{}_fetchBitU64(&{p}, '{op_ch}', uint64({val}))", self.prefix)
                        }
                    }
                }
            }
            Op::Cas { place, old, new, .. } => {
                let prim = self.place_prim(place).to_string();
                let storage = go_atomic_storage(&prim);
                let p = self.place(place);
                let old_e = translate_expr_prefixed(old, self.enums, self.prefixed_consts, self.prefix, self.imports);
                let new_e = translate_expr_prefixed(new, self.enums, self.prefixed_consts, self.prefix, self.imports);
                if prim == "bool" {
                    format!("{p}.CompareAndSwap({old_e}, {new_e})")
                } else {
                    format!("{p}.CompareAndSwap({storage}({old_e}), {storage}({new_e}))")
                }
            }
            Op::Fence { .. } => "// memory fence (Go sync/atomic is sequentially consistent)".into(),
            Op::Choose(range) => {
                self.imports.rand = true;
                if let Some((lo, hi)) = split_range(range) {
                    let lo_e = translate_expr_prefixed(lo, self.enums, self.prefixed_consts, self.prefix, self.imports);
                    let hi_e = translate_expr_prefixed(hi, self.enums, self.prefixed_consts, self.prefix, self.imports);
                    format!("(uint64({lo_e}) + uint64(rand.Int63n(int64(uint64({hi_e}) - uint64({lo_e})))))")
                } else {
                    "uint64(0)".into()
                }
            }
        }
    }

    pub(super) fn stmts(&mut self, stmts: &[Stmt]) {
        for s in stmts {
            self.stmt(s);
        }
    }

    fn stmt(&mut self, s: &Stmt) {
        match &s.kind {
            // Erase all verification-only constructs!
            StmtKind::Let { aux: true, .. } | StmtKind::Aux(_) | StmtKind::Label(_) | StmtKind::Pause => {}

            StmtKind::Let { name, ty, rhs, .. } => {
                let gty = ty.as_ref().map(|t| go_type(&render_tokens_raw(t)));
                let val = match rhs {
                    Rhs::Expr(e) => {
                        translate_expr_prefixed(e, self.enums, self.prefixed_consts, self.prefix, self.imports)
                    }
                    Rhs::Op(op) => self.emit_op(op),
                };
                if let Some(ref t) = gty {
                    if !t.is_empty() {
                        self.local_types.insert(name.clone(), t.clone());
                    }
                }
                if name == "_" {
                    self.line(&format!("_ = {val}"));
                } else if self.declared_locals.contains(name) {
                    self.line(&format!("{name} = {val}"));
                } else {
                    self.declared_locals.insert(name.clone());
                    match gty.as_deref() {
                        Some(t) if !t.is_empty() => self.line(&format!("var {name} {t} = {val}")),
                        _ => self.line(&format!("{name} := {val}")),
                    }
                    self.line(&format!("_ = {name}"));
                }
            }

            StmtKind::Assign { name, op } => {
                let rhs = self.emit_op(op);
                self.line(&format!("{name} = {rhs}"));
            }

            StmtKind::OpStmt(op) => {
                let code = self.emit_op(op);
                match op {
                    Op::Store { .. } | Op::Fence { .. } => self.line(&code),
                    _ => self.line(&format!("_ = {code}")),
                }
            }

            StmtKind::Lock { guard, lock, until, body, .. } => {
                self.line("{");
                self.depth += 1;
                self.line(&format!("g.{lock}_mu.Lock()"));
                if let Some(cond) = until {
                    let cond_e = translate_expr_prefixed(cond, self.enums, self.prefixed_consts, self.prefix, self.imports);
                    self.line(&format!("for !({cond_e}) {{ g.{lock}_cond.Wait() }}"));
                }
                self.line(&format!("{guard} := &g.{lock}"));
                self.line(&format!("_ = {guard}"));
                self.stmts(body);
                if self.lock_waits.contains(lock) {
                    self.line(&format!("g.{lock}_cond.Broadcast()"));
                }
                self.line(&format!("g.{lock}_mu.Unlock()"));
                self.depth -= 1;
                self.line("}");
            }

            StmtKind::Send { target, message, .. } => {
                let target_idx = self.target_pid_expr(target);
                let msg = translate_expr_prefixed(message, self.enums, self.prefixed_consts, self.prefix, self.imports);
                self.line(&format!(
                    "__rt.inbox[{target_idx}] <- {}_envelope{{from: __me, payload: {msg}}}",
                    self.prefix
                ));
            }

            StmtKind::Start { proc, member } => {
                let target_idx = match member {
                    Some(m) => {
                        let m_e = translate_expr_prefixed(m, self.enums, self.prefixed_consts, self.prefix, self.imports);
                        format!("{}_base_{proc}() + uint64({m_e})", self.prefix)
                    }
                    None => format!("{}_base_{proc}()", self.prefix),
                };
                self.line(&format!(
                    "__rt.gateOnce[{target_idx}].Do(func() {{ close(__rt.gates[{target_idx}]) }})"
                ));
            }

            StmtKind::Receive { arms, timeout, .. } => {
                if let Some(t) = timeout {
                    self.imports.time = true;
                    let dur = match &t.duration {
                        Some(d) => translate_expr_prefixed(d, self.enums, self.prefixed_consts, self.prefix, self.imports),
                        None => "20 * time.Millisecond".into(),
                    };
                    self.line("select {");
                    self.line("case __env := <-__rt.inbox[__me]:");
                    self.depth += 1;
                    self.emit_receive_arms(arms);
                    self.depth -= 1;
                    self.line(&format!("case <-time.After({dur}):"));
                    self.depth += 1;
                    self.stmts(&t.body);
                    self.depth -= 1;
                    self.line("}");
                } else {
                    self.line("{");
                    self.depth += 1;
                    self.line("__env := <-__rt.inbox[__me]");
                    self.emit_receive_arms(arms);
                    self.depth -= 1;
                    self.line("}");
                }
            }

            StmtKind::Goto(_) => {}

            StmtKind::If { cond, then, otherwise } => {
                let cond_e = translate_expr_prefixed(cond, self.enums, self.prefixed_consts, self.prefix, self.imports);
                self.line(&format!("if {cond_e} {{"));
                self.depth += 1;
                self.stmts(then);
                self.depth -= 1;
                if let Some(o) = otherwise {
                    self.line("} else {");
                    self.depth += 1;
                    self.stmts(o);
                    self.depth -= 1;
                }
                self.line("}");
            }

            StmtKind::While { cond, body } => {
                let cond_e = translate_expr_prefixed(cond, self.enums, self.prefixed_consts, self.prefix, self.imports);
                self.line(&format!("for {cond_e} {{"));
                self.depth += 1;
                self.stmts(body);
                self.depth -= 1;
                self.line("}");
            }

            StmtKind::Loop { body } => {
                self.line("for {");
                self.depth += 1;
                self.stmts(body);
                self.depth -= 1;
                self.line("}");
            }

            StmtKind::For { var, iter, body } => {
                if let Some((lo, hi)) = split_range_inclusive(iter) {
                    let lo_e = translate_expr_prefixed(lo, self.enums, self.prefixed_consts, self.prefix, self.imports);
                    let hi_e = translate_expr_prefixed(hi, self.enums, self.prefixed_consts, self.prefix, self.imports);
                    let iv = if var == "_" { "__for_i" } else { var.as_str() };
                    self.line(&format!("for {iv} := uint64({lo_e}); {iv} <= uint64({hi_e}); {iv}++ {{"));
                } else if let Some((lo, hi)) = split_range(iter) {
                    let lo_e = translate_expr_prefixed(lo, self.enums, self.prefixed_consts, self.prefix, self.imports);
                    let hi_e = translate_expr_prefixed(hi, self.enums, self.prefixed_consts, self.prefix, self.imports);
                    let iv = if var == "_" { "__for_i" } else { var.as_str() };
                    self.line(&format!("for {iv} := uint64({lo_e}); {iv} < uint64({hi_e}); {iv}++ {{"));
                } else {
                    let it_e = translate_expr_prefixed(iter, self.enums, self.prefixed_consts, self.prefix, self.imports);
                    self.line(&format!("for _, {var} := range {it_e} {{"));
                }
                self.depth += 1;
                if var != "_" && !self.referenced_idents.contains(var) {
                    self.line(&format!("_ = {var}"));
                }
                self.stmts(body);
                self.depth -= 1;
                self.line("}");
            }

            StmtKind::Match { scrutinee, arms, .. } => {
                let sc_e = translate_expr_prefixed(scrutinee, self.enums, self.prefixed_consts, self.prefix, self.imports);
                self.line(&format!("switch {sc_e} {{"));
                for (pat, body) in arms {
                    let pat_str = render_tokens_raw(pat);
                    if pat_str.trim() == "_" {
                        self.line("default:");
                    } else {
                        let p_e = translate_expr_prefixed(pat, self.enums, self.prefixed_consts, self.prefix, self.imports);
                        self.line(&format!("case {p_e}:"));
                    }
                    self.depth += 1;
                    self.stmts(body);
                    self.depth -= 1;
                }
                self.line("}");
            }

            StmtKind::Block(body) => {
                self.line("{");
                self.depth += 1;
                self.stmts(body);
                self.depth -= 1;
                self.line("}");
            }

            StmtKind::Break => self.line("break"),
            StmtKind::Continue => self.line("continue"),
            StmtKind::Return => self.line("return"),

            StmtKind::Rust(tokens) => {
                if let Some(log_stmt) = translate_log_macro(tokens, self.enums, self.prefixed_consts, self.prefix, self.imports) {
                    self.line(&log_stmt);
                } else if let Some(stmt_code) = translate_rust_stmt(tokens, self.enums, self.prefixed_consts, self.prefix, self.imports) {
                    if !stmt_code.is_empty() {
                        self.line(&stmt_code);
                    }
                }
            }
        }
    }

    fn target_pid_expr(&mut self, target: &[Token]) -> String {
        if target.len() == 1 {
            let name = &target[0].text;
            if self.symbols.procs.contains_key(name) {
                return format!("{}_base_{name}()", self.prefix);
            }
            return name.clone();
        }
        // Indexed proc: `worker[i]`
        if target.len() >= 4 && target[1].is("[") && target.last().is_some_and(|t| t.is("]")) {
            let name = &target[0].text;
            if let Some(proc) = self.program.procs.iter().find(|p| p.name == *name) {
                let idx_e = translate_expr_prefixed(&target[2..target.len() - 1], self.enums, self.prefixed_consts, self.prefix, self.imports);
                let lo_e = proc
                    .index
                    .as_ref()
                    .map(|(_, lo, _)| translate_expr_prefixed(lo, self.enums, self.prefixed_consts, self.prefix, self.imports))
                    .unwrap_or_else(|| "0".into());
                return format!("{}_base_{name}() + (uint64({idx_e}) - uint64({lo_e}))", self.prefix);
            }
        }
        translate_expr_prefixed(target, self.enums, self.prefixed_consts, self.prefix, self.imports)
    }

    fn emit_receive_arms(&mut self, arms: &[ReceiveArm]) {
        self.line("_ = __env");
        let mut first = true;
        for arm in arms {
            let (cond, bindings) = translate_receive_pattern(&arm.pattern, self.enums);
            let mut full_cond = cond;
            if let Some(guard) = &arm.guard {
                let g_e = translate_expr_prefixed(guard, self.enums, self.prefixed_consts, self.prefix, self.imports);
                if bindings.is_empty() && arm.from.is_none() {
                    full_cond = if full_cond == "true" {
                        g_e
                    } else {
                        format!("({full_cond}) && ({g_e})")
                    };
                } else {
                    // Wrap guard in an immediately-invoked func so bound variables are in scope.
                    let mut bind_lines = String::new();
                    if let Some(from) = &arm.from {
                        writeln!(bind_lines, "{from} := __env.from; _ = {from};").unwrap();
                    }
                    for b in &bindings {
                        bind_lines.push_str(b);
                        bind_lines.push_str("; ");
                    }
                    let guard_fn = format!("func() bool {{ {bind_lines} return {g_e} }}()");
                    full_cond = if full_cond == "true" {
                        guard_fn
                    } else {
                        format!("({full_cond}) && ({guard_fn})")
                    };
                }
            }
            if first {
                self.line(&format!("if {full_cond} {{"));
                first = false;
            } else if full_cond == "true" {
                self.line("} else {");
            } else {
                self.line(&format!("}} else if {full_cond} {{"));
            }
            self.depth += 1;
            if let Some(from) = &arm.from {
                self.line(&format!("{from} := __env.from"));
                self.line(&format!("_ = {from}"));
            }
            for b in &bindings {
                self.line(b);
            }
            self.stmts(&arm.body);
            self.depth -= 1;
        }
        if !first {
            self.line("}");
        }
    }
}

fn translate_receive_pattern(pattern: &[Token], enums: &BTreeMap<String, EnumDef>) -> (String, Vec<String>) {
    // Check for `Enum::Variant { field, field2: local, .. }` or `Enum::Variant(a, b)`
    if pattern.len() >= 3 && pattern[1].is("::") {
        let enum_name = &pattern[0].text;
        let variant_name = &pattern[2].text;
        if let Some(def) = enums.get(enum_name) {
            let mut conds = vec![format!(
                "__m, __ok := __env.payload.({enum_name}); __ok && __m.__tag == {enum_name}_{variant_name}_tag"
            )];
            // Go `if` can't combine `:=` with `else if` easily, so use a helper predicate.
            conds[0] = format!(
                "func() bool {{ __m, __ok := __env.payload.({enum_name}); return __ok && __m.__tag == {enum_name}_{variant_name}_tag }}()"
            );
            let mut bindings = vec![format!("__msg := __env.payload.({enum_name})"), "_ = __msg".into()];
            if let Some(variant) = def.variants.iter().find(|v| v.name == *variant_name) {
                if pattern.get(3).is_some_and(|t| t.is("{")) {
                    let inner = &pattern[4..pattern.len().saturating_sub(1)];
                    for part in split_top_tokens(inner, ",") {
                        if part.is_empty() || part[0].is("..") {
                            continue;
                        }
                        if part.len() == 1 && part[0].is_ident() {
                            let fname = &part[0].text;
                            let go_field = format!("{variant_name}_{fname}");
                            bindings.push(format!("{fname} := __msg.{go_field}"));
                            bindings.push(format!("_ = {fname}"));
                        } else if part.len() >= 3 && part[1].is(":") {
                            let fname = &part[0].text;
                            let go_field = format!("{variant_name}_{fname}");
                            if part[2].text == "_" {
                                continue;
                            }
                            if part.len() == 3 && part[2].is_ident() && !matches!(part[2].text.as_str(), "true" | "false") {
                                let local = &part[2].text;
                                bindings.push(format!("{local} := __msg.{go_field}"));
                                bindings.push(format!("_ = {local}"));
                            } else {
                                // Literal pattern match on field value!
                                let lit = render_tokens_raw(&part[2..]);
                                conds.push(format!("__env.payload.({enum_name}).{go_field} == {lit}"));
                            }
                        }
                    }
                } else if pattern.get(3).is_some_and(|t| t.is("(")) {
                    let inner = &pattern[4..pattern.len().saturating_sub(1)];
                    for (idx, part) in split_top_tokens(inner, ",").iter().enumerate() {
                        if part.is_empty() || part[0].text == "_" {
                            continue;
                        }
                        if let Some((fkey, _)) = variant.fields.get(idx) {
                            let go_field = format!("{variant_name}_{fkey}");
                            if part.len() == 1 && part[0].is_ident() && !matches!(part[0].text.as_str(), "true" | "false") {
                                let local = &part[0].text;
                                bindings.push(format!("{local} := __msg.{go_field}"));
                                bindings.push(format!("_ = {local}"));
                            } else {
                                let lit = render_tokens_raw(part);
                                conds.push(format!("__env.payload.({enum_name}).{go_field} == {lit}"));
                            }
                        }
                    }
                }
            }
            return (conds.join(" && "), bindings);
        }
    }
    if pattern.len() == 1 && pattern[0].text == "_" {
        return ("true".into(), Vec::new());
    }
    if pattern.len() == 1 && pattern[0].is_ident() {
        let local = &pattern[0].text;
        return ("true".into(), vec![format!("{local} := __env.payload"), format!("_ = {local}")]);
    }
    ("true".into(), Vec::new())
}

pub(super) fn collect_lock_waits(body: &[Stmt], waits: &mut BTreeSet<String>) {
    for stmt in body {
        if let StmtKind::Lock { lock, until: Some(_), .. } = &stmt.kind {
            waits.insert(lock.clone());
        }
        for child in stmt.children() {
            collect_lock_waits(child, waits);
        }
    }
}

pub(super) fn collect_referenced_idents(body: &[Stmt]) -> BTreeSet<String> {
    let mut refs = BTreeSet::new();
    fn visit_tokens(tokens: &[Token], refs: &mut BTreeSet<String>) {
        for t in tokens {
            if t.kind == Kind::Ident {
                refs.insert(t.text.clone());
            } else if t.kind == Kind::Literal && t.text.starts_with('"') {
                // Scan `{ident}` inside format strings like `log!("sum {sum}")`
                let s = &t.text;
                let mut rest = s.as_str();
                while let Some(open) = rest.find('{') {
                    rest = &rest[open + 1..];
                    if let Some(close) = rest.find('}') {
                        let inner = &rest[..close];
                        let name = inner.split(':').next().unwrap_or("").trim();
                        if !name.is_empty() && name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') {
                            refs.insert(name.to_string());
                        }
                        rest = &rest[close + 1..];
                    } else {
                        break;
                    }
                }
            }
        }
    }
    fn visit_op(op: &Op, refs: &mut BTreeSet<String>) {
        if let Some(place) = op.place() {
            if let Some(idx) = &place.index {
                visit_tokens(idx, refs);
            }
        }
        match op {
            Op::Load { until: Some((_, cond)), .. } => visit_tokens(cond, refs),
            Op::Store { value, .. } | Op::Swap { value, .. } | Op::Fetch { value, .. } => visit_tokens(value, refs),
            Op::Cas { old, new, .. } => {
                visit_tokens(old, refs);
                visit_tokens(new, refs);
            }
            Op::Choose(r) => visit_tokens(r, refs),
            _ => {}
        }
    }
    walk(body, &mut |s| match &s.kind {
        StmtKind::Let { aux: true, .. } | StmtKind::Aux(_) | StmtKind::Label(_) | StmtKind::Pause => {}
        StmtKind::Let { rhs: Rhs::Expr(e), .. } => visit_tokens(e, &mut refs),
        StmtKind::Let { rhs: Rhs::Op(op), .. } | StmtKind::Assign { op, .. } | StmtKind::OpStmt(op) => {
            visit_op(op, &mut refs);
        }
        StmtKind::Lock { until: Some(c), .. } => visit_tokens(c, &mut refs),
        StmtKind::Send { target, message, .. } => {
            visit_tokens(target, &mut refs);
            visit_tokens(message, &mut refs);
        }
        StmtKind::Receive { arms, timeout, .. } => {
            for a in arms {
                if let Some(g) = &a.guard {
                    visit_tokens(g, &mut refs);
                }
            }
            if let Some(t) = timeout {
                if let Some(d) = &t.duration {
                    visit_tokens(d, &mut refs);
                }
            }
        }
        StmtKind::Start { member: Some(m), .. } => visit_tokens(m, &mut refs),
        StmtKind::If { cond, .. } | StmtKind::While { cond, .. } => visit_tokens(cond, &mut refs),
        StmtKind::For { iter, .. } => visit_tokens(iter, &mut refs),
        StmtKind::Match { scrutinee, .. } => visit_tokens(scrutinee, &mut refs),
        StmtKind::Rust(tokens) => visit_tokens(tokens, &mut refs),
        _ => {}
    });
    refs
}
