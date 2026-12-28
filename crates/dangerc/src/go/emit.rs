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
use crate::lexer::{Kind, Token};
use crate::sema::Symbols;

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
fn go_type(ty: &str) -> String {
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
fn go_atomic_type(prim: &str) -> (&'static str, &'static str, bool) {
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

fn go_atomic_storage(prim: &str) -> &'static str {
    match prim {
        "bool" => "bool",
        "u64" | "usize" => "uint64",
        "i64" | "isize" => "int64",
        "u32" | "u16" | "u8" => "uint32",
        "i32" | "i16" | "i8" => "int32",
        _ => "uint64",
    }
}

/// Tracks enum definitions so `Enum::Variant { ... }` and match arms lower cleanly to Go.
#[derive(Clone)]
struct EnumDef {
    name: String,
    variants: Vec<EnumVariant>,
}

#[derive(Clone)]
struct EnumVariant {
    name: String,
    /// Named fields `(field_name, go_type)` or tuple fields `("f0", go_type)`.
    fields: Vec<(String, String)>,
}

#[derive(Default)]
struct Imports {
    fmt: bool,
    sync: bool,
    atomic: bool,
    time: bool,
    runtime: bool,
    rand: bool,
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
                let len_expr =
                    translate_expr_prefixed(len, &enums, &prefixed_consts, &prefix, &mut imports);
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
                let init = translate_expr_prefixed(
                    &s.init,
                    &enums,
                    &prefixed_consts,
                    &prefix,
                    &mut imports,
                );
                let storage = go_atomic_storage(prim);
                if prim == "bool" {
                    writeln!(body, "\tg.{}.Store({})", s.name, init).unwrap();
                } else {
                    writeln!(body, "\tg.{}.Store({}({}))", s.name, storage, init).unwrap();
                }
            }
            SharedKind::AtomicArray { prim, len } => {
                let len_expr =
                    translate_expr_prefixed(len, &enums, &prefixed_consts, &prefix, &mut imports);
                let storage = go_atomic_storage(prim);
                if s.init_by_index() {
                    let (idx_var, body_tokens) = split_closure(&s.init);
                    let init_expr = translate_expr_prefixed(
                        body_tokens,
                        &enums,
                        &prefixed_consts,
                        &prefix,
                        &mut imports,
                    );
                    let idx = if idx_var == "_" { "__k" } else { idx_var };
                    writeln!(
                        body,
                        "\tfor {idx} := uint64(0); {idx} < uint64({len_expr}); {idx}++ {{"
                    )
                    .unwrap();
                    if prim == "bool" {
                        writeln!(body, "\t\tg.{}[{idx}].Store({init_expr})", s.name).unwrap();
                    } else {
                        writeln!(
                            body,
                            "\t\tg.{}[{idx}].Store({storage}({init_expr}))",
                            s.name
                        )
                        .unwrap();
                    }
                    body.push_str("\t}\n");
                } else {
                    // Array literal: [v0, v1, ...]
                    let elems = extract_array_literal(&s.init);
                    for (i, elem) in elems.iter().enumerate() {
                        let init_expr = translate_expr_prefixed(
                            elem,
                            &enums,
                            &prefixed_consts,
                            &prefix,
                            &mut imports,
                        );
                        if prim == "bool" {
                            writeln!(body, "\tg.{}[{i}].Store({init_expr})", s.name).unwrap();
                        } else {
                            writeln!(body, "\tg.{}[{i}].Store({storage}({init_expr}))", s.name)
                                .unwrap();
                        }
                    }
                }
            }
            SharedKind::Mutex { .. } => {
                let init = translate_expr_prefixed(
                    &s.init,
                    &enums,
                    &prefixed_consts,
                    &prefix,
                    &mut imports,
                );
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
            writeln!(
                body,
                "func {prefix}_count_{}() uint64 {{ return {count} }}",
                proc.name
            )
            .unwrap();
            writeln!(
                body,
                "func {prefix}_base_{}() uint64 {{ return {base} }}",
                proc.name
            )
            .unwrap();
            base = format!("{prefix}_base_{0}() + {prefix}_count_{0}()", proc.name);
        }
        writeln!(
            body,
            "func {prefix}_totalPids() uint64 {{ return {base} }}\n"
        )
        .unwrap();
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
    writeln!(
        body,
        "// {run_fn} runs the compiled `{}` Danger model concurrently.",
        opts.stem
    )
    .unwrap();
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
                let lo_e =
                    translate_expr_prefixed(lo, &enums, &prefixed_consts, &prefix, &mut imports);
                let hi_e =
                    translate_expr_prefixed(hi, &enums, &prefixed_consts, &prefix, &mut imports);
                writeln!(
                    body,
                    "\tfor __idx := uint64({lo_e}); __idx < uint64({hi_e}); __idx++ {{"
                )
                .unwrap();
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

#[derive(Default)]
struct HelperFlags {
    fetch_sub_u64: bool,
    fetch_sub_i64: bool,
    fetch_sub_u32: bool,
    fetch_sub_i32: bool,
    fetch_bit_u64: bool,
    fetch_bit_i64: bool,
}

struct GoProcEmitter<'a> {
    out: String,
    depth: usize,
    prefix: &'a str,
    program: &'a Program,
    symbols: &'a Symbols,
    enums: &'a BTreeMap<String, EnumDef>,
    prefixed_consts: &'a BTreeSet<String>,
    lock_waits: &'a BTreeSet<String>,
    imports: &'a mut Imports,
    helpers: &'a mut HelperFlags,
    local_types: BTreeMap<String, String>,
    declared_locals: BTreeSet<String>,
    referenced_idents: BTreeSet<String>,
}

impl GoProcEmitter<'_> {
    fn line(&mut self, text: &str) {
        for _ in 0..self.depth {
            self.out.push('\t');
        }
        self.out.push_str(text);
        self.out.push('\n');
    }

    fn place(&mut self, place: &Place) -> String {
        match &place.index {
            Some(index) => {
                let idx = translate_expr_prefixed(
                    index,
                    self.enums,
                    self.prefixed_consts,
                    self.prefix,
                    self.imports,
                );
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
            Op::Load {
                place, until: None, ..
            } => {
                let prim = self.place_prim(place).to_string();
                let (_, gty, narrow) = go_atomic_type(&prim);
                let p = self.place(place);
                if narrow {
                    format!("{gty}({p}.Load())")
                } else {
                    format!("{p}.Load()")
                }
            }
            Op::Load {
                place,
                until: Some((name, cond)),
                ..
            } => {
                self.imports.runtime = true;
                let prim = self.place_prim(place).to_string();
                let (_, gty, narrow) = go_atomic_type(&prim);
                let p = self.place(place);
                let load_expr = if narrow {
                    format!("{gty}({p}.Load())")
                } else {
                    format!("{p}.Load()")
                };
                let cond_expr = translate_expr_prefixed(
                    cond,
                    self.enums,
                    self.prefixed_consts,
                    self.prefix,
                    self.imports,
                );
                format!("func() {gty} {{ for {{ {name} := {load_expr}; if {cond_expr} {{ return {name} }}; runtime.Gosched() }} }}()")
            }
            Op::Store { place, value, .. } => {
                let prim = self.place_prim(place).to_string();
                let storage = go_atomic_storage(&prim);
                let p = self.place(place);
                let val = translate_expr_prefixed(
                    value,
                    self.enums,
                    self.prefixed_consts,
                    self.prefix,
                    self.imports,
                );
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
                let val = translate_expr_prefixed(
                    value,
                    self.enums,
                    self.prefixed_consts,
                    self.prefix,
                    self.imports,
                );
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
            Op::Fetch {
                place, kind, value, ..
            } => {
                let prim = self.place_prim(place).to_string();
                let storage = go_atomic_storage(&prim);
                let p = self.place(place);
                let val = translate_expr_prefixed(
                    value,
                    self.enums,
                    self.prefixed_consts,
                    self.prefix,
                    self.imports,
                );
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
                            format!(
                                "{}_fetchBitU64(&{p}, '{op_ch}', uint64({val}))",
                                self.prefix
                            )
                        }
                    }
                }
            }
            Op::Cas {
                place, old, new, ..
            } => {
                let prim = self.place_prim(place).to_string();
                let storage = go_atomic_storage(&prim);
                let p = self.place(place);
                let old_e = translate_expr_prefixed(
                    old,
                    self.enums,
                    self.prefixed_consts,
                    self.prefix,
                    self.imports,
                );
                let new_e = translate_expr_prefixed(
                    new,
                    self.enums,
                    self.prefixed_consts,
                    self.prefix,
                    self.imports,
                );
                if prim == "bool" {
                    format!("{p}.CompareAndSwap({old_e}, {new_e})")
                } else {
                    format!("{p}.CompareAndSwap({storage}({old_e}), {storage}({new_e}))")
                }
            }
            Op::Fence => "// memory fence (Go sync/atomic is sequentially consistent)".into(),
            Op::Choose(range) => {
                self.imports.rand = true;
                if let Some((lo, hi)) = split_range(range) {
                    let lo_e = translate_expr_prefixed(
                        lo,
                        self.enums,
                        self.prefixed_consts,
                        self.prefix,
                        self.imports,
                    );
                    let hi_e = translate_expr_prefixed(
                        hi,
                        self.enums,
                        self.prefixed_consts,
                        self.prefix,
                        self.imports,
                    );
                    format!("(uint64({lo_e}) + uint64(rand.Int63n(int64(uint64({hi_e}) - uint64({lo_e})))))")
                } else {
                    "uint64(0)".into()
                }
            }
        }
    }

    fn stmts(&mut self, stmts: &[Stmt]) {
        for s in stmts {
            self.stmt(s);
        }
    }

    fn stmt(&mut self, s: &Stmt) {
        match &s.kind {
            // Erase all verification-only constructs!
            StmtKind::Let { aux: true, .. }
            | StmtKind::Aux(_)
            | StmtKind::Label(_)
            | StmtKind::Pause => {}

            StmtKind::Let { name, ty, rhs, .. } => {
                let gty = ty.as_ref().map(|t| go_type(&render_tokens_raw(t)));
                let val = match rhs {
                    Rhs::Expr(e) => translate_expr_prefixed(
                        e,
                        self.enums,
                        self.prefixed_consts,
                        self.prefix,
                        self.imports,
                    ),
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
                    Op::Store { .. } | Op::Fence => self.line(&code),
                    _ => self.line(&format!("_ = {code}")),
                }
            }

            StmtKind::Lock {
                guard,
                lock,
                until,
                body,
                ..
            } => {
                self.line("{");
                self.depth += 1;
                self.line(&format!("g.{lock}_mu.Lock()"));
                if let Some(cond) = until {
                    let cond_e = translate_expr_prefixed(
                        cond,
                        self.enums,
                        self.prefixed_consts,
                        self.prefix,
                        self.imports,
                    );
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

            StmtKind::Send {
                target, message, ..
            } => {
                let target_idx = self.target_pid_expr(target);
                let msg = translate_expr_prefixed(
                    message,
                    self.enums,
                    self.prefixed_consts,
                    self.prefix,
                    self.imports,
                );
                self.line(&format!(
                    "__rt.inbox[{target_idx}] <- {}_envelope{{from: __me, payload: {msg}}}",
                    self.prefix
                ));
            }

            StmtKind::Start { proc, member } => {
                let target_idx = match member {
                    Some(m) => {
                        let m_e = translate_expr_prefixed(
                            m,
                            self.enums,
                            self.prefixed_consts,
                            self.prefix,
                            self.imports,
                        );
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
                        Some(d) => translate_expr_prefixed(
                            d,
                            self.enums,
                            self.prefixed_consts,
                            self.prefix,
                            self.imports,
                        ),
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

            StmtKind::If {
                cond,
                then,
                otherwise,
            } => {
                let cond_e = translate_expr_prefixed(
                    cond,
                    self.enums,
                    self.prefixed_consts,
                    self.prefix,
                    self.imports,
                );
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
                let cond_e = translate_expr_prefixed(
                    cond,
                    self.enums,
                    self.prefixed_consts,
                    self.prefix,
                    self.imports,
                );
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
                    let lo_e = translate_expr_prefixed(
                        lo,
                        self.enums,
                        self.prefixed_consts,
                        self.prefix,
                        self.imports,
                    );
                    let hi_e = translate_expr_prefixed(
                        hi,
                        self.enums,
                        self.prefixed_consts,
                        self.prefix,
                        self.imports,
                    );
                    let iv = if var == "_" { "__for_i" } else { var.as_str() };
                    self.line(&format!(
                        "for {iv} := uint64({lo_e}); {iv} <= uint64({hi_e}); {iv}++ {{"
                    ));
                } else if let Some((lo, hi)) = split_range(iter) {
                    let lo_e = translate_expr_prefixed(
                        lo,
                        self.enums,
                        self.prefixed_consts,
                        self.prefix,
                        self.imports,
                    );
                    let hi_e = translate_expr_prefixed(
                        hi,
                        self.enums,
                        self.prefixed_consts,
                        self.prefix,
                        self.imports,
                    );
                    let iv = if var == "_" { "__for_i" } else { var.as_str() };
                    self.line(&format!(
                        "for {iv} := uint64({lo_e}); {iv} < uint64({hi_e}); {iv}++ {{"
                    ));
                } else {
                    let it_e = translate_expr_prefixed(
                        iter,
                        self.enums,
                        self.prefixed_consts,
                        self.prefix,
                        self.imports,
                    );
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

            StmtKind::Match {
                scrutinee, arms, ..
            } => {
                let sc_e = translate_expr_prefixed(
                    scrutinee,
                    self.enums,
                    self.prefixed_consts,
                    self.prefix,
                    self.imports,
                );
                self.line(&format!("switch {sc_e} {{"));
                for (pat, body) in arms {
                    let pat_str = render_tokens_raw(pat);
                    if pat_str.trim() == "_" {
                        self.line("default:");
                    } else {
                        let p_e = translate_expr_prefixed(
                            pat,
                            self.enums,
                            self.prefixed_consts,
                            self.prefix,
                            self.imports,
                        );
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
                if let Some(log_stmt) = translate_log_macro(
                    tokens,
                    self.enums,
                    self.prefixed_consts,
                    self.prefix,
                    self.imports,
                ) {
                    self.line(&log_stmt);
                } else if let Some(stmt_code) = translate_rust_stmt(
                    tokens,
                    self.enums,
                    self.prefixed_consts,
                    self.prefix,
                    self.imports,
                ) {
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
                let idx_e = translate_expr_prefixed(
                    &target[2..target.len() - 1],
                    self.enums,
                    self.prefixed_consts,
                    self.prefix,
                    self.imports,
                );
                let lo_e = proc
                    .index
                    .as_ref()
                    .map(|(_, lo, _)| {
                        translate_expr_prefixed(
                            lo,
                            self.enums,
                            self.prefixed_consts,
                            self.prefix,
                            self.imports,
                        )
                    })
                    .unwrap_or_else(|| "0".into());
                return format!(
                    "{}_base_{name}() + (uint64({idx_e}) - uint64({lo_e}))",
                    self.prefix
                );
            }
        }
        translate_expr_prefixed(
            target,
            self.enums,
            self.prefixed_consts,
            self.prefix,
            self.imports,
        )
    }

    fn emit_receive_arms(&mut self, arms: &[ReceiveArm]) {
        self.line("_ = __env");
        let mut first = true;
        for arm in arms {
            let (cond, bindings) = translate_receive_pattern(&arm.pattern, self.enums);
            let mut full_cond = cond;
            if let Some(guard) = &arm.guard {
                let g_e = translate_expr_prefixed(
                    guard,
                    self.enums,
                    self.prefixed_consts,
                    self.prefix,
                    self.imports,
                );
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

fn translate_receive_pattern(
    pattern: &[Token],
    enums: &BTreeMap<String, EnumDef>,
) -> (String, Vec<String>) {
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
            let mut bindings = vec![
                format!("__msg := __env.payload.({enum_name})"),
                "_ = __msg".into(),
            ];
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
                            if part.len() == 3
                                && part[2].is_ident()
                                && !matches!(part[2].text.as_str(), "true" | "false")
                            {
                                let local = &part[2].text;
                                bindings.push(format!("{local} := __msg.{go_field}"));
                                bindings.push(format!("_ = {local}"));
                            } else {
                                // Literal pattern match on field value!
                                let lit = render_tokens_raw(&part[2..]);
                                conds.push(format!(
                                    "__env.payload.({enum_name}).{go_field} == {lit}"
                                ));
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
                            if part.len() == 1
                                && part[0].is_ident()
                                && !matches!(part[0].text.as_str(), "true" | "false")
                            {
                                let local = &part[0].text;
                                bindings.push(format!("{local} := __msg.{go_field}"));
                                bindings.push(format!("_ = {local}"));
                            } else {
                                let lit = render_tokens_raw(part);
                                conds.push(format!(
                                    "__env.payload.({enum_name}).{go_field} == {lit}"
                                ));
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
        return (
            "true".into(),
            vec![format!("{local} := __env.payload"), format!("_ = {local}")],
        );
    }
    ("true".into(), Vec::new())
}

fn collect_lock_waits(body: &[Stmt], waits: &mut BTreeSet<String>) {
    for stmt in body {
        if let StmtKind::Lock {
            lock,
            until: Some(_),
            ..
        } = &stmt.kind
        {
            waits.insert(lock.clone());
        }
        for child in stmt.children() {
            collect_lock_waits(child, waits);
        }
    }
}

fn collect_referenced_idents(body: &[Stmt]) -> BTreeSet<String> {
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
                        if !name.is_empty()
                            && name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
                        {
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
            Op::Load {
                until: Some((_, cond)),
                ..
            } => visit_tokens(cond, refs),
            Op::Store { value, .. } | Op::Swap { value, .. } | Op::Fetch { value, .. } => {
                visit_tokens(value, refs)
            }
            Op::Cas { old, new, .. } => {
                visit_tokens(old, refs);
                visit_tokens(new, refs);
            }
            Op::Choose(r) => visit_tokens(r, refs),
            _ => {}
        }
    }
    walk(body, &mut |s| match &s.kind {
        StmtKind::Let { aux: true, .. }
        | StmtKind::Aux(_)
        | StmtKind::Label(_)
        | StmtKind::Pause => {}
        StmtKind::Let {
            rhs: Rhs::Expr(e), ..
        } => visit_tokens(e, &mut refs),
        StmtKind::Let {
            rhs: Rhs::Op(op), ..
        }
        | StmtKind::Assign { op, .. }
        | StmtKind::OpStmt(op) => {
            visit_op(op, &mut refs);
        }
        StmtKind::Lock { until: Some(c), .. } => visit_tokens(c, &mut refs),
        StmtKind::Send {
            target, message, ..
        } => {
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
        StmtKind::Start {
            member: Some(m), ..
        } => visit_tokens(m, &mut refs),
        StmtKind::If { cond, .. } | StmtKind::While { cond, .. } => visit_tokens(cond, &mut refs),
        StmtKind::For { iter, .. } => visit_tokens(iter, &mut refs),
        StmtKind::Match { scrutinee, .. } => visit_tokens(scrutinee, &mut refs),
        StmtKind::Rust(tokens) => visit_tokens(tokens, &mut refs),
        _ => {}
    });
    refs
}

fn sanitize_ident(raw: &str) -> String {
    raw.chars()
        .map(|c| {
            if c.is_ascii_alphanumeric() || c == '_' {
                c
            } else {
                '_'
            }
        })
        .collect()
}

fn render_tokens_raw(tokens: &[Token]) -> String {
    crate::lexer::render(tokens)
}

fn proc_count_expr(
    proc: &Proc,
    enums: &BTreeMap<String, EnumDef>,
    prefixed: &BTreeSet<String>,
    prefix: &str,
    imports: &mut Imports,
) -> String {
    match &proc.index {
        Some((_, lo, hi)) => {
            let lo_e = translate_expr_prefixed(lo, enums, prefixed, prefix, imports);
            let hi_e = translate_expr_prefixed(hi, enums, prefixed, prefix, imports);
            format!("(uint64({hi_e}) - uint64({lo_e}))")
        }
        None => "1".into(),
    }
}

fn split_closure(tokens: &[Token]) -> (&str, &[Token]) {
    if tokens.len() >= 3 && tokens[0].is("|") {
        if let Some(end) = tokens[1..].iter().position(|t| t.is("|")) {
            let var = if end >= 1 {
                tokens[1].text.as_str()
            } else {
                "_"
            };
            return (var, &tokens[end + 2..]);
        }
    }
    ("_", tokens)
}

fn extract_array_literal(tokens: &[Token]) -> Vec<&[Token]> {
    if tokens.first().is_some_and(|t| t.is("[")) && tokens.last().is_some_and(|t| t.is("]")) {
        split_top_tokens(&tokens[1..tokens.len() - 1], ",")
    } else {
        vec![tokens]
    }
}

fn split_range(tokens: &[Token]) -> Option<(&[Token], &[Token])> {
    let mut depth = 0usize;
    for (i, t) in tokens.iter().enumerate() {
        match t.text.as_str() {
            "(" | "[" | "{" => depth += 1,
            ")" | "]" | "}" => depth = depth.saturating_sub(1),
            ".." if depth == 0 => return Some((&tokens[..i], &tokens[i + 1..])),
            _ => {}
        }
    }
    None
}

fn split_range_inclusive(tokens: &[Token]) -> Option<(&[Token], &[Token])> {
    let mut depth = 0usize;
    for (i, t) in tokens.iter().enumerate() {
        match t.text.as_str() {
            "(" | "[" | "{" => depth += 1,
            ")" | "]" | "}" => depth = depth.saturating_sub(1),
            "..=" if depth == 0 => return Some((&tokens[..i], &tokens[i + 1..])),
            _ => {}
        }
    }
    None
}

fn split_top_tokens<'a>(tokens: &'a [Token], sep: &str) -> Vec<&'a [Token]> {
    let mut parts = Vec::new();
    let mut depth = 0usize;
    let mut start = 0usize;
    for (i, t) in tokens.iter().enumerate() {
        match t.text.as_str() {
            "(" | "[" | "{" => depth += 1,
            ")" | "]" | "}" => depth = depth.saturating_sub(1),
            s if s == sep && depth == 0 => {
                parts.push(&tokens[start..i]);
                start = i + 1;
            }
            _ => {}
        }
    }
    if start < tokens.len() {
        parts.push(&tokens[start..]);
    }
    parts
}

fn parse_enum_def(body: &[Token]) -> Option<EnumDef> {
    let enum_pos = body.iter().position(|t| t.is("enum"))?;
    let name = body.get(enum_pos + 1)?.text.clone();
    let open = body.iter().position(|t| t.is("{"))?;
    let close = body.iter().rposition(|t| t.is("}"))?;
    let inner = &body[open + 1..close];
    let mut variants = Vec::new();
    for part in split_top_tokens(inner, ",") {
        // Strip leading attributes on variants.
        let mut i = 0;
        while part.get(i).is_some_and(|t| t.is("#")) {
            i += 1;
            if part.get(i).is_some_and(|t| t.is("[")) {
                let mut d = 0;
                while i < part.len() {
                    if part[i].is("[") {
                        d += 1;
                    } else if part[i].is("]") {
                        d -= 1;
                        if d == 0 {
                            i += 1;
                            break;
                        }
                    }
                    i += 1;
                }
            }
        }
        let Some(vname) = part.get(i).filter(|t| t.is_ident()).map(|t| t.text.clone()) else {
            continue;
        };
        let mut fields = Vec::new();
        if part.get(i + 1).is_some_and(|t| t.is("{")) {
            let end = part.len().saturating_sub(1);
            for f in split_top_tokens(&part[i + 2..end], ",") {
                if let Some(colon) = f.iter().position(|t| t.is(":")) {
                    let fname = f[0].text.clone();
                    let fty = go_type(&render_tokens_raw(&f[colon + 1..]));
                    fields.push((fname, fty));
                }
            }
        } else if part.get(i + 1).is_some_and(|t| t.is("(")) {
            let end = part.len().saturating_sub(1);
            for (k, f) in split_top_tokens(&part[i + 2..end], ",").iter().enumerate() {
                if !f.is_empty() {
                    fields.push((format!("f{k}"), go_type(&render_tokens_raw(f))));
                }
            }
        }
        variants.push(EnumVariant {
            name: vname,
            fields,
        });
    }
    Some(EnumDef { name, variants })
}

fn emit_enum_go(def: &EnumDef, out: &mut String) {
    out.push_str("const (\n");
    for (idx, v) in def.variants.iter().enumerate() {
        if idx == 0 {
            writeln!(out, "\t{}_{}_tag = iota", def.name, v.name).unwrap();
        } else {
            writeln!(out, "\t{}_{}_tag", def.name, v.name).unwrap();
        }
    }
    out.push_str(")\n\n");
    writeln!(out, "type {} struct {{", def.name).unwrap();
    out.push_str("\t__tag int\n");
    for v in &def.variants {
        for (fname, fty) in &v.fields {
            writeln!(out, "\t{}_{} {}", v.name, fname, fty).unwrap();
        }
    }
    out.push_str("}\n\n");
}

fn emit_struct_item(body: &[Token], out: &mut String) {
    let Some(pos) = body.iter().position(|t| t.is("struct")) else {
        return;
    };
    let Some(name) = body.get(pos + 1).map(|t| &t.text) else {
        return;
    };
    let Some(open) = body.iter().position(|t| t.is("{")) else {
        return;
    };
    let Some(close) = body.iter().rposition(|t| t.is("}")) else {
        return;
    };
    writeln!(out, "type {name} struct {{").unwrap();
    for f in split_top_tokens(&body[open + 1..close], ",") {
        let f = if f.first().is_some_and(|t| t.is("pub")) {
            &f[1..]
        } else {
            f
        };
        if let Some(colon) = f.iter().position(|t| t.is(":")) {
            let fname = &f[0].text;
            let fty = go_type(&render_tokens_raw(&f[colon + 1..]));
            writeln!(out, "\t{fname} {fty}").unwrap();
        }
    }
    out.push_str("}\n");
}

fn emit_const_item(body: &[Token], out: &mut String) {
    let Some(pos) = body.iter().position(|t| t.is("const")) else {
        return;
    };
    let Some(name) = body.get(pos + 1).map(|t| &t.text) else {
        return;
    };
    let Some(colon) = body.iter().position(|t| t.is(":")) else {
        return;
    };
    let Some(eq) = body.iter().position(|t| t.is("=")) else {
        return;
    };
    let ty = go_type(&render_tokens_raw(&body[colon + 1..eq]));
    let end = body
        .len()
        .saturating_sub(usize::from(body.last().is_some_and(|t| t.is(";"))));
    let val = render_tokens_raw(&body[eq + 1..end]);
    writeln!(out, "const {name} {ty} = {val}").unwrap();
}

fn emit_fn_item(
    body: &[Token],
    enums: &BTreeMap<String, EnumDef>,
    out: &mut String,
    imports: &mut Imports,
) {
    let is_pub = body.first().is_some_and(|t| t.is("pub"));
    let Some(fn_pos) = body.iter().position(|t| t.is("fn")) else {
        return;
    };
    let Some(name) = body.get(fn_pos + 1).map(|t| t.text.as_str()) else {
        return;
    };
    let Some(lparen) = body.iter().position(|t| t.is("(")) else {
        return;
    };
    let mut depth = 0usize;
    let mut rparen = lparen;
    for (i, t) in body.iter().enumerate().skip(lparen) {
        if t.is("(") {
            depth += 1;
        } else if t.is(")") {
            depth -= 1;
            if depth == 0 {
                rparen = i;
                break;
            }
        }
    }
    let Some(lbrace) = body
        .iter()
        .enumerate()
        .skip(rparen)
        .find(|(_, t)| t.is("{"))
        .map(|(i, _)| i)
    else {
        return;
    };
    let Some(rbrace) = body.iter().rposition(|t| t.is("}")) else {
        return;
    };

    let mut params = Vec::new();
    let mut param_names = Vec::new();
    for p in split_top_tokens(&body[lparen + 1..rparen], ",") {
        if p.is_empty() {
            continue;
        }
        if let Some(colon) = p.iter().position(|t| t.is(":")) {
            let pname = &p[0].text;
            let pty = go_type(&render_tokens_raw(&p[colon + 1..]));
            params.push(format!("{pname} {pty}"));
            param_names.push(pname.clone());
        }
    }
    let ret_ty = body[rparen + 1..lbrace]
        .iter()
        .position(|t| t.is("->"))
        .map(|arrow| go_type(&render_tokens_raw(&body[rparen + 1 + arrow + 1..lbrace])))
        .unwrap_or_default();

    let sig_ret = if ret_ty.is_empty() {
        String::new()
    } else {
        format!(" {ret_ty}")
    };
    let inner = &body[lbrace + 1..rbrace];
    let go_body = translate_fn_body(inner, !ret_ty.is_empty(), enums, imports);

    writeln!(
        out,
        "func {name}({}){sig_ret} {{\n{go_body}}}",
        params.join(", ")
    )
    .unwrap();
    // If declared `pub fn foo(...)` with lowercase name, also export `Foo(...)` for Go callers!
    if is_pub && name.chars().next().is_some_and(|c| c.is_ascii_lowercase()) {
        let exported = pascal_case(name);
        if exported != name {
            let ret_kw = if ret_ty.is_empty() { "" } else { "return " };
            writeln!(
                out,
                "func {exported}({}){sig_ret} {{\n\t{ret_kw}{name}({})\n}}",
                params.join(", "),
                param_names.join(", ")
            )
            .unwrap();
        }
    }
}

fn translate_fn_body(
    tokens: &[Token],
    has_return: bool,
    enums: &BTreeMap<String, EnumDef>,
    imports: &mut Imports,
) -> String {
    // Split into semicolon-separated statements, with optional trailing tail expression.
    let mut stmts = Vec::new();
    let mut depth = 0usize;
    let mut start = 0usize;
    for (i, t) in tokens.iter().enumerate() {
        match t.text.as_str() {
            "(" | "[" | "{" => depth += 1,
            ")" | "]" | "}" => depth = depth.saturating_sub(1),
            ";" if depth == 0 => {
                stmts.push((&tokens[start..i], true));
                start = i + 1;
            }
            _ => {}
        }
    }
    if start < tokens.len() {
        stmts.push((&tokens[start..], false));
    }
    let mut out = String::new();
    let empty = BTreeSet::new();
    for (i, (part, ended_semi)) in stmts.iter().enumerate() {
        if part.is_empty() {
            continue;
        }
        let is_last = i + 1 == stmts.len();
        if !ended_semi && is_last && has_return && !part[0].is("return") {
            let expr = translate_expr(part, enums, &empty, imports);
            writeln!(out, "\treturn {expr}").unwrap();
        } else if part[0].is("return") {
            if part.len() == 1 {
                out.push_str("\treturn\n");
            } else {
                let expr = translate_expr(&part[1..], enums, &empty, imports);
                writeln!(out, "\treturn {expr}").unwrap();
            }
        } else if part[0].is("let") {
            let rest = if part.get(1).is_some_and(|t| t.is("mut")) {
                &part[2..]
            } else {
                &part[1..]
            };
            if let Some(eq) = rest.iter().position(|t| t.is("=")) {
                let name = &rest[0].text;
                let expr = translate_expr(&rest[eq + 1..], enums, &empty, imports);
                if let Some(colon) = rest[..eq].iter().position(|t| t.is(":")) {
                    let gty = go_type(&render_tokens_raw(&rest[colon + 1..eq]));
                    writeln!(out, "\tvar {name} {gty} = {expr}").unwrap();
                } else {
                    writeln!(out, "\t{name} := {expr}").unwrap();
                }
            }
        } else {
            let expr = translate_expr(part, enums, &empty, imports);
            writeln!(out, "\t{expr}").unwrap();
        }
    }
    out
}

fn translate_log_macro(
    tokens: &[Token],
    enums: &BTreeMap<String, EnumDef>,
    prefixed: &BTreeSet<String>,
    prefix: &str,
    imports: &mut Imports,
) -> Option<String> {
    if tokens.len() < 4 || !tokens[0].is("log") || !tokens[1].is("!") || !tokens[2].is("(") {
        return None;
    }
    let close = tokens.iter().rposition(|t| t.is(")"))?;
    let args = split_top_tokens(&tokens[3..close], ",");
    let first = args.first()?;
    if first.len() != 1 || first[0].kind != Kind::Literal || !first[0].text.starts_with('"') {
        return None;
    }
    imports.fmt = true;
    let raw_lit = &first[0].text;
    let inner = raw_lit.strip_prefix('"')?.strip_suffix('"')?;
    let mut fmt_str = String::new();
    let mut go_args: Vec<String> = Vec::new();
    let mut extra_idx = 1usize;

    let bytes = inner.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'%' {
            fmt_str.push_str("%%");
            i += 1;
        } else if bytes[i] == b'{' {
            if i + 1 < bytes.len() && bytes[i + 1] == b'{' {
                fmt_str.push('{');
                i += 2;
                continue;
            }
            if let Some(rel_close) = inner[i + 1..].find('}') {
                let spec = &inner[i + 1..i + 1 + rel_close];
                let name = spec.split(':').next().unwrap_or("").trim();
                fmt_str.push_str("%v");
                if !name.is_empty() {
                    if prefixed.contains(name) {
                        go_args.push(format!("{prefix}_{name}"));
                    } else {
                        go_args.push(name.to_string());
                    }
                } else if let Some(arg) = args.get(extra_idx) {
                    extra_idx += 1;
                    go_args.push(translate_expr_prefixed(
                        arg, enums, prefixed, prefix, imports,
                    ));
                }
                i = i + 1 + rel_close + 1;
                continue;
            }
            fmt_str.push('{');
            i += 1;
        } else if bytes[i] == b'}' && i + 1 < bytes.len() && bytes[i + 1] == b'}' {
            fmt_str.push('}');
            i += 2;
        } else {
            fmt_str.push(bytes[i] as char);
            i += 1;
        }
    }
    while extra_idx < args.len() {
        go_args.push(translate_expr_prefixed(
            args[extra_idx],
            enums,
            prefixed,
            prefix,
            imports,
        ));
        extra_idx += 1;
    }

    if go_args.is_empty() {
        Some(format!("fmt.Println(\"{fmt_str}\")"))
    } else {
        Some(format!(
            "fmt.Printf(\"{fmt_str}\\n\", {})",
            go_args.join(", ")
        ))
    }
}

fn translate_rust_stmt(
    tokens: &[Token],
    enums: &BTreeMap<String, EnumDef>,
    prefixed: &BTreeSet<String>,
    prefix: &str,
    imports: &mut Imports,
) -> Option<String> {
    if tokens.is_empty() {
        return None;
    }
    let end = tokens
        .len()
        .saturating_sub(usize::from(tokens.last().is_some_and(|t| t.is(";"))));
    let slice = &tokens[..end];
    if slice.is_empty() {
        return None;
    }
    // Erase standalone `assert!(...)` or `debug_assert!(...)` if any slipped into native?
    // Keep non-aux `assert!` as panic check, erase `announce(...)`.
    if slice[0].is("announce") {
        return None;
    }
    // Handle `x += 1` / `x -= 1` / `x = expr` / `*guard = expr`
    let code = translate_expr_prefixed(slice, enums, prefixed, prefix, imports);
    Some(code)
}

fn translate_expr(
    tokens: &[Token],
    enums: &BTreeMap<String, EnumDef>,
    prefixed: &BTreeSet<String>,
    imports: &mut Imports,
) -> String {
    translate_expr_prefixed(tokens, enums, prefixed, "", imports)
}

#[allow(clippy::only_used_in_recursion)]
fn translate_expr_prefixed(
    tokens: &[Token],
    enums: &BTreeMap<String, EnumDef>,
    prefixed: &BTreeSet<String>,
    prefix: &str,
    imports: &mut Imports,
) -> String {
    // Handle Rust casts (`expr as T`), `.wrapping_add(v)`, `.wrapping_sub(v)`,
    // `Enum::Variant { ... }`, `Enum::Variant(...)`, and prefixed params/variants.
    let mut out = String::new();
    let mut i = 0;
    while i < tokens.len() {
        let t = &tokens[i];

        // 1. `Enum::Variant { field: val, .. }` or `Enum::Variant(args...)` or `Enum::Variant`
        if t.is_ident()
            && tokens.get(i + 1).is_some_and(|n| n.is("::"))
            && tokens.get(i + 2).is_some_and(|n| n.is_ident())
        {
            let ename = &t.text;
            let vname = &tokens[i + 2].text;
            if let Some(def) = enums.get(ename) {
                if let Some(variant) = def.variants.iter().find(|v| v.name == *vname) {
                    if tokens.get(i + 3).is_some_and(|n| n.is("{")) {
                        if let Some(close) = find_matching(tokens, i + 3, "{", "}") {
                            let inner = &tokens[i + 4..close];
                            let mut fields = vec![format!("__tag: {ename}_{vname}_tag")];
                            for part in split_top_tokens(inner, ",") {
                                if part.is_empty() {
                                    continue;
                                }
                                if part.len() == 1 && part[0].is_ident() {
                                    let f = &part[0].text;
                                    let v = if !prefix.is_empty() && prefixed.contains(f) {
                                        format!("{prefix}_{f}")
                                    } else {
                                        f.clone()
                                    };
                                    fields.push(format!("{vname}_{f}: {v}"));
                                } else if let Some(colon) = part.iter().position(|tk| tk.is(":")) {
                                    let f = &part[0].text;
                                    let v = translate_expr_prefixed(
                                        &part[colon + 1..],
                                        enums,
                                        prefixed,
                                        prefix,
                                        imports,
                                    );
                                    fields.push(format!("{vname}_{f}: {v}"));
                                }
                            }
                            out.push_str(&format!("{ename}{{{}}}", fields.join(", ")));
                            i = close + 1;
                            continue;
                        }
                    } else if tokens.get(i + 3).is_some_and(|n| n.is("(")) {
                        if let Some(close) = find_matching(tokens, i + 3, "(", ")") {
                            let inner = &tokens[i + 4..close];
                            let mut fields = vec![format!("__tag: {ename}_{vname}_tag")];
                            for (idx, part) in split_top_tokens(inner, ",").iter().enumerate() {
                                if let Some((fkey, _)) = variant.fields.get(idx) {
                                    let v = translate_expr_prefixed(
                                        part, enums, prefixed, prefix, imports,
                                    );
                                    fields.push(format!("{vname}_{fkey}: {v}"));
                                }
                            }
                            out.push_str(&format!("{ename}{{{}}}", fields.join(", ")));
                            i = close + 1;
                            continue;
                        }
                    } else {
                        out.push_str(&format!("{ename}{{__tag: {ename}_{vname}_tag}}"));
                        i += 3;
                        continue;
                    }
                }
            }
        }

        // 2. `.wrapping_add(x)` / `.wrapping_sub(x)` / `.wrapping_mul(x)`
        if t.is(".")
            && tokens.get(i + 1).is_some_and(|n| {
                matches!(
                    n.text.as_str(),
                    "wrapping_add" | "wrapping_sub" | "wrapping_mul"
                )
            })
            && tokens.get(i + 2).is_some_and(|n| n.is("("))
        {
            if let Some(close) = find_matching(tokens, i + 2, "(", ")") {
                let op = match tokens[i + 1].text.as_str() {
                    "wrapping_add" => "+",
                    "wrapping_sub" => "-",
                    _ => "*",
                };
                let rhs = translate_expr_prefixed(
                    &tokens[i + 3..close],
                    enums,
                    prefixed,
                    prefix,
                    imports,
                );
                out.push_str(&format!(" {op} ({rhs})"));
                i = close + 1;
                continue;
            }
        }

        // 3. `.is_ok()` / `.is_err()` after CAS (in Go, CompareAndSwap returns bool directly)
        if t.is(".")
            && tokens
                .get(i + 1)
                .is_some_and(|n| matches!(n.text.as_str(), "is_ok" | "is_err"))
            && tokens.get(i + 2).is_some_and(|n| n.is("("))
            && tokens.get(i + 3).is_some_and(|n| n.is(")"))
        {
            if tokens[i + 1].text == "is_err" {
                out = format!("!({out})");
            }
            i += 4;
            continue;
        }

        // 4. `as TYPE` cast on the immediately preceding atom/parenthesized expr
        if t.is("as") && tokens.get(i + 1).is_some_and(|n| n.is_ident()) {
            let gty = go_type(&tokens[i + 1].text);
            out = wrap_last_atom_with_cast(&out, &gty);
            i += 2;
            continue;
        }

        // 5. Numeric literal suffixes like `0u64`, `1usize`, `2u8` -> strip Rust suffix
        if t.kind == Kind::Literal && t.text.chars().next().is_some_and(|c| c.is_ascii_digit()) {
            let cleaned = strip_rust_int_suffix(&t.text);
            push_spaced(&mut out, cleaned);
            i += 1;
            continue;
        }

        // 6. Prefixed param/variant ident
        if t.kind == Kind::Ident && !prefix.is_empty() && prefixed.contains(&t.text) {
            // Don't prefix if preceded by `.` (field access)
            let after_dot = i > 0 && tokens[i - 1].is(".");
            if after_dot {
                push_spaced(&mut out, &t.text);
            } else {
                push_spaced(&mut out, &format!("{prefix}_{}", t.text));
            }
            i += 1;
            continue;
        }

        push_spaced(&mut out, &t.text);
        i += 1;
    }
    out.trim().to_string()
}

fn find_matching(tokens: &[Token], open_idx: usize, open: &str, close: &str) -> Option<usize> {
    let mut depth = 0usize;
    for (i, t) in tokens.iter().enumerate().skip(open_idx) {
        if t.is(open) {
            depth += 1;
        } else if t.is(close) {
            depth -= 1;
            if depth == 0 {
                return Some(i);
            }
        }
    }
    None
}

fn strip_rust_int_suffix(lit: &str) -> &str {
    for suffix in [
        "usize", "isize", "u128", "i128", "u64", "i64", "u32", "i32", "u16", "i16", "u8", "i8",
    ] {
        if let Some(stem) = lit.strip_suffix(suffix) {
            if !stem.is_empty() && stem.chars().next().is_some_and(|c| c.is_ascii_digit()) {
                return stem.trim_end_matches('_');
            }
        }
    }
    lit
}

fn wrap_last_atom_with_cast(s: &str, gty: &str) -> String {
    let trimmed = s.trim_end();
    if trimmed.ends_with(')') {
        let mut depth = 0usize;
        let bytes = trimmed.as_bytes();
        let mut idx = bytes.len();
        while idx > 0 {
            idx -= 1;
            if bytes[idx] == b')' {
                depth += 1;
            } else if bytes[idx] == b'(' {
                depth -= 1;
                if depth == 0 {
                    // Check if preceded by a function/ident name like `foo(...)`
                    let mut start = idx;
                    while start > 0
                        && (bytes[start - 1].is_ascii_alphanumeric()
                            || bytes[start - 1] == b'_'
                            || bytes[start - 1] == b'.')
                    {
                        start -= 1;
                    }
                    return format!("{}{gty}({})", &trimmed[..start], &trimmed[start..]);
                }
            }
        }
    }
    // Otherwise wrap the last identifier/number token.
    let bytes = trimmed.as_bytes();
    let mut start = bytes.len();
    while start > 0
        && (bytes[start - 1].is_ascii_alphanumeric()
            || bytes[start - 1] == b'_'
            || bytes[start - 1] == b'.')
    {
        start -= 1;
    }
    format!("{}{gty}({})", &trimmed[..start], &trimmed[start..])
}

fn push_spaced(out: &mut String, tok: &str) {
    if out.is_empty() {
        out.push_str(tok);
        return;
    }
    let last = out.as_bytes()[out.len() - 1];
    let first = tok.as_bytes()[0];
    let no_space = matches!(last, b'(' | b'[' | b'.' | b'!' | b'&' | b'*')
        || matches!(first, b')' | b']' | b',' | b';' | b'.' | b'(' | b'[');
    if !no_space && last != b' ' {
        out.push(' ');
    }
    out.push_str(tok);
}
