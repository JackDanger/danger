//! Native Go code emitter for `.dg` models.
//!
//! Compiles a checked Danger `.dg` program into idiomatic, zero-dependency Go:
//! - `param` / `variant` -> `const`
//! - `shared` atomics -> `sync/atomic` (`atomic.Uint64`, `atomic.Int64`, `atomic.Bool`, ...)
//! - `shared` `Mutex<T>` -> `sync.Mutex` (plus `sync.Cond` when `lock ... until` is used)
//! - `mailbox` + `send`/`receive` -> buffered Go `chan` + `select`
//! - `proc` / `proc name[i in lo..hi]` -> goroutines + `sync.WaitGroup`
//! - `log!(...)` -> `fmt.Printf(...)`
//! - `aux`, `invariant`, `property`, `spec`, `refines`, `monitor`, `expect` -> completely erased.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

use crate::ast::*;
use crate::sema::Symbols;

mod expr;
mod proc;

use self::expr::{
    emit_const_item, emit_enum_go, emit_fn_item, emit_struct_item, extract_array_literal,
    parse_enum_def, proc_count_expr, render_tokens_raw, sanitize_ident, split_closure,
    translate_expr, translate_expr_prefixed, EnumDef,
};
use self::proc::{collect_lock_waits, collect_referenced_idents, GoProcEmitter, HelperFlags};

/// Options controlling how a `.dg` file is emitted to Go.
pub struct EmitOptions<'a> {
    /// Target Go package name (e.g., `"main"` or sibling package name).
    pub package: &'a str,
    /// Model stem used to name `Run<ModelName>()` and internal symbols uniquely per file.
    pub stem: &'a str,
    /// Active `--variant` names (evaluated to `const <name> bool = true`).
    pub variants: &'a [String],
    /// Whether to emit `func main() { Run<ModelName>() }`.
    pub emit_main: bool,
}

/// Converts a snake_case or kebab-case identifier to Go PascalCase (`handoff` -> `Handoff`,
/// `gzippy_ring` -> `GzippyRing`).
pub fn pascal_case(name: &str) -> String {
    let mut out = String::new();
    let mut upper_next = true;
    for ch in name.chars() {
        if ch == '_' || ch == '-' {
            upper_next = true;
        } else if upper_next {
            out.push(ch.to_ascii_uppercase());
            upper_next = false;
        } else {
            out.push(ch);
        }
    }
    if out.is_empty() {
        out.push_str("Model");
    }
    out
}

/// Maps a Danger/Rust primitive type name to its idiomatic Go type.
pub(super) fn go_type(ty: &str) -> String {
    let trimmed = ty.trim();
    if let Some(inner) = trimmed.strip_prefix('&') {
        let inner = inner.trim().strip_prefix("mut ").unwrap_or(inner.trim());
        return format!("*{}", go_type(inner));
    }
    if let Some(rest) = trimmed.strip_prefix('[').and_then(|s| s.strip_suffix(']')) {
        if let Some((elem, len)) = rest.rsplit_once(';') {
            return format!("[{}]{}", len.trim(), go_type(elem.trim()));
        }
        return format!("[]{}", go_type(rest));
    }
    match trimmed {
        "u64" | "usize" => "uint64".into(),
        "i64" | "isize" => "int64".into(),
        "u32" => "uint32".into(),
        "i32" => "int32".into(),
        "u16" => "uint16".into(),
        "i16" => "int16".into(),
        "u8" => "uint8".into(),
        "i8" => "int8".into(),
        "f64" => "float64".into(),
        "f32" => "float32".into(),
        "bool" => "bool".into(),
        "()" => "".into(),
        other => other.to_string(),
    }
}

/// Maps an atomic primitive type to its Go `sync/atomic` type and backing Go primitive.
pub(super) fn go_atomic_type(prim: &str) -> (&'static str, &'static str, bool) {
    // Returns (atomic_type, native_go_type, needs_narrow_cast)
    match prim {
        "bool" => ("atomic.Bool", "bool", false),
        "u64" | "usize" => ("atomic.Uint64", "uint64", false),
        "i64" | "isize" => ("atomic.Int64", "int64", false),
        "u32" => ("atomic.Uint32", "uint32", false),
        "i32" => ("atomic.Int32", "int32", false),
        "u16" => ("atomic.Uint32", "uint16", true),
        "u8" => ("atomic.Uint32", "uint8", true),
        "i16" => ("atomic.Int32", "int16", true),
        "i8" => ("atomic.Int32", "int8", true),
        _ => ("atomic.Uint64", "uint64", false),
    }
}

pub(super) fn go_atomic_storage(prim: &str) -> &'static str {
    match prim {
        "bool" => "bool",
        "u64" | "usize" => "uint64",
        "i64" | "isize" => "int64",
        "u32" | "u16" | "u8" => "uint32",
        "i32" | "i16" | "i8" => "int32",
        _ => "uint64",
    }
}


#[derive(Default)]
pub(super) struct Imports {
    pub(super) fmt: bool,
    pub(super) sync: bool,
    pub(super) atomic: bool,
    pub(super) time: bool,
    pub(super) runtime: bool,
    pub(super) rand: bool,
}

/// Emits a complete Go source file for a checked native `Program`.
pub fn generate(program: &Program, symbols: &Symbols, opts: &EmitOptions<'_>) -> String {
    let prefix = format!("__dg_{}", sanitize_ident(opts.stem));
    let mut imports = Imports::default();
    let mut helpers_needed = HelperFlags::default();

    // Inspect locks with `until` conditions.
    let mut lock_waits = BTreeSet::new();
    for proc in &program.procs {
        collect_lock_waits(&proc.body, &mut lock_waits);
    }

    let has_procs = !program.procs.is_empty();
    let has_non_daemon = program.procs.iter().any(|p| !p.daemon);
    let has_mailboxes = program.procs.iter().any(|p| p.mailbox.is_some());
    let has_dormant = program.procs.iter().any(|p| p.dormant);
    if has_non_daemon || !symbols.mutexes.is_empty() || has_dormant {
        imports.sync = true;
    }
    if !symbols.atomics.is_empty() {
        imports.atomic = true;
    }

    // Collect enum definitions from rust_items.
    let mut enums: BTreeMap<String, EnumDef> = BTreeMap::new();
    let mut struct_code = String::new();
    let mut fn_code = String::new();

    for item in &program.rust_items {
        if item.only.is_some_and(|only| only != Only::Native) {
            continue;
        }
        match item.keyword.as_str() {
            "enum" => {
                if let Some(def) = parse_enum_def(&item.body) {
                    enums.insert(def.name.clone(), def);
                }
            }
            "struct" => {
                emit_struct_item(&item.body, &mut struct_code);
            }
            "fn" => {
                emit_fn_item(&item.body, &enums, &mut fn_code, &mut imports);
            }
            "const" => {
                emit_const_item(&item.body, &mut struct_code);
            }
            _ => {}
        }
    }

    // Build body first so we know exact imports & helpers required.
    let mut body = String::new();

    // Constants for params & variants.
    let active_variants: BTreeSet<&str> = opts.variants.iter().map(String::as_str).collect();
    if !program.params.is_empty() || !program.variants.is_empty() {
        body.push_str("const (\n");
        for p in &program.params {
            let gty = go_type(&render_tokens_raw(&p.ty));
            let val = translate_expr(&p.value, &enums, &BTreeSet::new(), &mut imports);
            writeln!(body, "\t{}_{} {} = {}", prefix, p.name, gty, val).unwrap();
        }
        for v in &program.variants {
            let active = active_variants.contains(v.name.as_str());
            writeln!(body, "\t{}_{} bool = {}", prefix, v.name, active).unwrap();
        }
        body.push_str(")\n\n");
    }

    // Emit enums as tagged structs.
    for def in enums.values() {
        emit_enum_go(def, &mut body);
    }
    if !struct_code.is_empty() {
        body.push_str(&struct_code);
        body.push('\n');
    }
    if !fn_code.is_empty() {
        body.push_str(&fn_code);
        body.push('\n');
    }

    // Scope names that should be prefixed with `{prefix}_` when referenced inside procs.
    let mut prefixed_consts: BTreeSet<String> = BTreeSet::new();
    for p in &program.params {
        prefixed_consts.insert(p.name.clone());
    }
    for v in &program.variants {
        prefixed_consts.insert(v.name.clone());
    }

    // Shared globals struct.
    writeln!(body, "type {prefix}_globals struct {{").unwrap();
    for s in &program.shared {
        match &s.kind {
            SharedKind::Atomic { prim } => {
                let (aty, _, _) = go_atomic_type(prim);
                writeln!(body, "\t{} {}", s.name, aty).unwrap();
            }
            SharedKind::AtomicArray { prim, len } => {
                let (aty, _, _) = go_atomic_type(prim);
                let len_expr = translate_expr_prefixed(len, &enums, &prefixed_consts, &prefix, &mut imports);
                writeln!(body, "\t{} [{}]{}", s.name, len_expr, aty).unwrap();
            }
            SharedKind::Mutex { inner, .. } => {
                let gty = go_type(&render_tokens_raw(inner));
                writeln!(body, "\t{}_mu sync.Mutex", s.name).unwrap();
                if lock_waits.contains(&s.name) {
                    writeln!(body, "\t{}_cond *sync.Cond", s.name).unwrap();
                }
                writeln!(body, "\t{} {}", s.name, gty).unwrap();
            }
        }
    }
    body.push_str("}\n\n");

    // Globals constructor.
    writeln!(body, "func {prefix}_newGlobals() *{prefix}_globals {{").unwrap();
    writeln!(body, "\tg := &{prefix}_globals{{}}").unwrap();
    for s in &program.shared {
        match &s.kind {
            SharedKind::Atomic { prim } => {
                let init = translate_expr_prefixed(&s.init, &enums, &prefixed_consts, &prefix, &mut imports);
                let storage = go_atomic_storage(prim);
                if prim == "bool" {
                    writeln!(body, "\tg.{}.Store({})", s.name, init).unwrap();
                } else {
                    writeln!(body, "\tg.{}.Store({}({}))", s.name, storage, init).unwrap();
                }
            }
            SharedKind::AtomicArray { prim, len } => {
                let len_expr = translate_expr_prefixed(len, &enums, &prefixed_consts, &prefix, &mut imports);
                let storage = go_atomic_storage(prim);
                if s.init_by_index() {
                    let (idx_var, body_tokens) = split_closure(&s.init);
                    let init_expr = translate_expr_prefixed(body_tokens, &enums, &prefixed_consts, &prefix, &mut imports);
                    let idx = if idx_var == "_" { "__k" } else { idx_var };
                    writeln!(body, "\tfor {idx} := uint64(0); {idx} < uint64({len_expr}); {idx}++ {{").unwrap();
                    if prim == "bool" {
                        writeln!(body, "\t\tg.{}[{idx}].Store({init_expr})", s.name).unwrap();
                    } else {
                        writeln!(body, "\t\tg.{}[{idx}].Store({storage}({init_expr}))", s.name).unwrap();
                    }
                    body.push_str("\t}\n");
                } else {
                    // Array literal: [v0, v1, ...]
                    let elems = extract_array_literal(&s.init);
                    for (i, elem) in elems.iter().enumerate() {
                        let init_expr = translate_expr_prefixed(elem, &enums, &prefixed_consts, &prefix, &mut imports);
                        if prim == "bool" {
                            writeln!(body, "\tg.{}[{i}].Store({init_expr})", s.name).unwrap();
                        } else {
                            writeln!(body, "\tg.{}[{i}].Store({storage}({init_expr}))", s.name).unwrap();
                        }
                    }
                }
            }
            SharedKind::Mutex { .. } => {
                let init = translate_expr_prefixed(&s.init, &enums, &prefixed_consts, &prefix, &mut imports);
                writeln!(body, "\tg.{} = {}", s.name, init).unwrap();
                if lock_waits.contains(&s.name) {
                    writeln!(body, "\tg.{}_cond = sync.NewCond(&g.{}_mu)", s.name, s.name).unwrap();
                }
            }
        }
    }
    body.push_str("\treturn g\n}\n\n");

    // Mailbox infrastructure if any proc declares a mailbox.
    if has_mailboxes {
        writeln!(body, "type {prefix}_envelope struct {{").unwrap();
        body.push_str("\tfrom uint64\n\tpayload any\n}\n\n");
    }

    // PID helpers if mailboxes or dormant procs exist.
    let need_pids = has_mailboxes || has_dormant;
    if need_pids {
        let mut base = String::from("uint64(0)");
        for proc in &program.procs {
            let count = proc_count_expr(proc, &enums, &prefixed_consts, &prefix, &mut imports);
            writeln!(body, "func {prefix}_count_{}() uint64 {{ return {count} }}", proc.name).unwrap();
            writeln!(body, "func {prefix}_base_{}() uint64 {{ return {base} }}", proc.name).unwrap();
            base = format!("{prefix}_base_{0}() + {prefix}_count_{0}()", proc.name);
        }
        writeln!(body, "func {prefix}_totalPids() uint64 {{ return {base} }}\n").unwrap();
    }

    // Runtime context passed to every proc goroutine.
    writeln!(body, "type {prefix}_rt struct {{").unwrap();
    writeln!(body, "\tg *{prefix}_globals").unwrap();
    if has_mailboxes {
        writeln!(body, "\tinbox []chan {prefix}_envelope").unwrap();
    }
    if has_dormant {
        body.push_str("\tgates []chan struct{}\n\tgateOnce []sync.Once\n");
    }
    body.push_str("}\n\n");

    // Emit each proc function.
    for proc in &program.procs {
        let idx_param = proc
            .index
            .as_ref()
            .map(|(v, _, _)| format!(", {v} uint64"))
            .unwrap_or_default();
        let me_param = if need_pids { ", __me uint64" } else { "" };
        writeln!(
            body,
            "func {prefix}_proc_{}(__rt *{prefix}_rt{me_param}{idx_param}) {{",
            proc.name
        )
        .unwrap();
        if !program.shared.is_empty() {
            body.push_str("\tg := __rt.g\n\t_ = g\n");
        }
        if need_pids {
            body.push_str("\tme := __me\n\t_ = me\n");
        }
        if proc.dormant {
            body.push_str("\t<-__rt.gates[__me]\n");
        }
        let mut emitter = GoProcEmitter {
            out: String::new(),
            depth: 1,
            prefix: &prefix,
            program,
            symbols,
            enums: &enums,
            prefixed_consts: &prefixed_consts,
            lock_waits: &lock_waits,
            imports: &mut imports,
            helpers: &mut helpers_needed,
            local_types: BTreeMap::new(),
            declared_locals: BTreeSet::new(),
            referenced_idents: collect_referenced_idents(&proc.body),
        };
        if let Some((v, _, _)) = &proc.index {
            emitter.local_types.insert(v.clone(), "uint64".into());
            if !emitter.referenced_idents.contains(v) {
                emitter.line(&format!("_ = {v}"));
            }
        }
        emitter.stmts(&proc.body);
        body.push_str(&emitter.out);
        body.push_str("}\n\n");
    }

    // Emit Run<ModelName>() entry function!
    let run_fn = format!("Run{}", pascal_case(opts.stem));
    writeln!(body, "// {run_fn} runs the compiled `{}` Danger model concurrently.", opts.stem).unwrap();
    writeln!(body, "func {run_fn}() {{").unwrap();
    if has_procs {
        writeln!(body, "\trt := &{prefix}_rt{{g: {prefix}_newGlobals()}}").unwrap();
        if has_mailboxes {
            writeln!(body, "\ttotal := {prefix}_totalPids()").unwrap();
            writeln!(body, "\trt.inbox = make([]chan {prefix}_envelope, total)").unwrap();
            writeln!(body, "\tfor __i := uint64(0); __i < total; __i++ {{").unwrap();
            writeln!(body, "\t\trt.inbox[__i] = make(chan {prefix}_envelope, 64)").unwrap();
            body.push_str("\t}\n");
        }
        if has_dormant {
            if !has_mailboxes {
                writeln!(body, "\ttotal := {prefix}_totalPids()").unwrap();
            }
            body.push_str("\trt.gates = make([]chan struct{}, total)\n");
            body.push_str("\trt.gateOnce = make([]sync.Once, total)\n");
            body.push_str("\tfor __i := uint64(0); __i < total; __i++ {\n\t\trt.gates[__i] = make(chan struct{})\n\t}\n");
        }
        if has_non_daemon {
            body.push_str("\tvar wg sync.WaitGroup\n");
        }
        for proc in &program.procs {
            let n = &proc.name;
            let is_wait = !proc.daemon && !proc.dormant;
            if let Some((_, lo, hi)) = &proc.index {
                let lo_e = translate_expr_prefixed(lo, &enums, &prefixed_consts, &prefix, &mut imports);
                let hi_e = translate_expr_prefixed(hi, &enums, &prefixed_consts, &prefix, &mut imports);
                writeln!(body, "\tfor __idx := uint64({lo_e}); __idx < uint64({hi_e}); __idx++ {{").unwrap();
                writeln!(body, "\t\t__i := __idx").unwrap();
                if is_wait {
                    body.push_str("\t\twg.Add(1)\n");
                }
                let me_arg = if need_pids {
                    format!(", {prefix}_base_{n}() + (__i - uint64({lo_e}))")
                } else {
                    String::new()
                };
                if is_wait {
                    writeln!(
                        body,
                        "\t\tgo func(idx uint64) {{ defer wg.Done(); {prefix}_proc_{n}(rt{me_arg}, idx) }}(__i)"
                    )
                    .unwrap();
                } else {
                    writeln!(
                        body,
                        "\t\tgo func(idx uint64) {{ {prefix}_proc_{n}(rt{me_arg}, idx) }}(__i)"
                    )
                    .unwrap();
                }
                body.push_str("\t}\n");
            } else {
                if is_wait {
                    body.push_str("\twg.Add(1)\n");
                }
                let me_arg = if need_pids {
                    format!(", {prefix}_base_{n}()")
                } else {
                    String::new()
                };
                if is_wait {
                    writeln!(
                        body,
                        "\tgo func() {{ defer wg.Done(); {prefix}_proc_{n}(rt{me_arg}) }}()"
                    )
                    .unwrap();
                } else {
                    writeln!(body, "\tgo func() {{ {prefix}_proc_{n}(rt{me_arg}) }}()").unwrap();
                }
            }
        }
        if has_non_daemon {
            body.push_str("\twg.Wait()\n");
        }
    }
    body.push_str("}\n");

    if opts.emit_main {
        writeln!(body, "\nfunc main() {{\n\t{run_fn}()\n}}").unwrap();
    }

    // Emit any needed atomic fetch helper functions.
    let mut helpers = String::new();
    if helpers_needed.fetch_sub_u64 {
        writeln!(
            helpers,
            "\nfunc {prefix}_fetchSubU64(a *atomic.Uint64, v uint64) uint64 {{\n\treturn a.Add(^v + 1) + v\n}}"
        )
        .unwrap();
    }
    if helpers_needed.fetch_sub_i64 {
        writeln!(
            helpers,
            "\nfunc {prefix}_fetchSubI64(a *atomic.Int64, v int64) int64 {{\n\treturn a.Add(-v) + v\n}}"
        )
        .unwrap();
    }
    if helpers_needed.fetch_sub_u32 {
        writeln!(
            helpers,
            "\nfunc {prefix}_fetchSubU32(a *atomic.Uint32, v uint32) uint32 {{\n\treturn a.Add(^v + 1) + v\n}}"
        )
        .unwrap();
    }
    if helpers_needed.fetch_sub_i32 {
        writeln!(
            helpers,
            "\nfunc {prefix}_fetchSubI32(a *atomic.Int32, v int32) int32 {{\n\treturn a.Add(-v) + v\n}}"
        )
        .unwrap();
    }
    if helpers_needed.fetch_bit_u64 {
        writeln!(
            helpers,
            "\nfunc {prefix}_fetchBitU64(a *atomic.Uint64, op byte, v uint64) uint64 {{\n\tfor {{\n\t\told := a.Load()\n\t\tvar next uint64\n\t\tswitch op {{\n\t\tcase '&': next = old & v\n\t\tcase '|': next = old | v\n\t\tcase '^': next = old ^ v\n\t\t}}\n\t\tif a.CompareAndSwap(old, next) {{ return old }}\n\t}}\n}}"
        )
        .unwrap();
    }
    if helpers_needed.fetch_bit_i64 {
        writeln!(
            helpers,
            "\nfunc {prefix}_fetchBitI64(a *atomic.Int64, op byte, v int64) int64 {{\n\tfor {{\n\t\told := a.Load()\n\t\tvar next int64\n\t\tswitch op {{\n\t\tcase '&': next = old & v\n\t\tcase '|': next = old | v\n\t\tcase '^': next = old ^ v\n\t\t}}\n\t\tif a.CompareAndSwap(old, next) {{ return old }}\n\t}}\n}}"
        )
        .unwrap();
    }

    // Assemble final Go file with header & minimal imports.
    let mut out = String::new();
    out.push_str("// Code generated by danger; DO NOT EDIT.\n\n");
    writeln!(out, "package {}\n", opts.package).unwrap();

    let mut import_list = Vec::new();
    if imports.fmt {
        import_list.push("\"fmt\"");
    }
    if imports.rand {
        import_list.push("\"math/rand\"");
    }
    if imports.runtime {
        import_list.push("\"runtime\"");
    }
    if imports.sync {
        import_list.push("\"sync\"");
    }
    if imports.atomic {
        import_list.push("\"sync/atomic\"");
    }
    if imports.time {
        import_list.push("\"time\"");
    }
    if import_list.len() == 1 {
        writeln!(out, "import {}\n", import_list[0]).unwrap();
    } else if import_list.len() > 1 {
        out.push_str("import (\n");
        for imp in import_list {
            writeln!(out, "\t{imp}").unwrap();
        }
        out.push_str(")\n\n");
    }

    out.push_str(&body);
    out.push_str(&helpers);
    out
}
